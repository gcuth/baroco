"""The golden fixture files are the responses that the oracle describes."""

import json
from fractions import Fraction

import pytest

from tests import oracle

CASES = oracle.cases()
STOCK = "STY-W02"
RULES = sum(1 for rule in oracle.catalogue() if not rule.get("off") and "needs" not in rule)
"""The number of the style rules of the executable that run with no annotation: those that
are not off by default and that need no layer of a reader."""


def default_status(rule: oracle.Json) -> str:
    """Return the status of a rule with no setting, in a version with no annotation."""
    return "off" if rule.get("off") else "not-run" if "needs" in rule else "run"


def refined_line(response: oracle.Json, layer: str) -> str:
    """Return the line of a result about the rules that ran without a layer."""
    rules = [rule["id"] for rule in response["rules"] if layer in rule.get("without", [])]
    return f"Run without the layer {layer}: {', '.join(rules)}."


def of_check(response: oracle.Json, *checks: str) -> list[oracle.Json]:
    """Return the findings of some checks in a response, in the order of the response."""
    return [item for item in response["findings"] if item["check"] in checks]


def not_of_check(response: oracle.Json, check: str) -> list[oracle.Json]:
    """Return the findings of a response without those of one check."""
    return [item for item in response["findings"] if item["check"] != check]


PARAMETERS = [pytest.param(key, id="/".join(key)) for key in sorted(CASES)]


@pytest.mark.parametrize("key", PARAMETERS)
def test_fixture_files_are_the_cases_of_the_oracle(key: tuple[str, str]) -> None:
    """Each case of the oracle has two files with the request and the response of the oracle."""
    subcommand, case = key
    request, response = CASES[key]
    directory = oracle.GOLDEN / subcommand
    assert (directory / f"{case}.in.json").read_text(encoding="utf-8") == oracle.file_text(request)
    assert (directory / f"{case}.out.json").read_text(encoding="utf-8") == oracle.file_text(
        response
    )


def test_oracle_describes_the_worked_example() -> None:
    """The worked example has the 34 words of appendix C, and 29 of them are not punctuation."""
    _, response = CASES["doc_open", "worked-example"]
    words = response["records"]["p01.words"]["words"]
    assert len(words) == 34  # noqa: PLR2004
    assert [word["form"] for word in words[6:10]] == ["So", "there", "is", "something"]
    assert response["paras"] == [{"id": "p01", "kind": "para", "words": 29}]


def test_oracle_limits_the_findings_of_a_response() -> None:
    """A response has 30 findings at most, and counts all of them."""
    _, response = CASES["doc_open", "more-findings-than-the-limit"]
    more = response["findings_total"] - oracle.FINDING_LIMIT
    assert len(response["findings"]) == oracle.FINDING_LIMIT
    assert more > 0
    assert (
        f"... and {oracle.plural(more, 'more finding')}. Call report for all findings."
        in response["text"].splitlines()
    )


def test_oracle_numbers_the_words_of_a_contraction() -> None:
    """The two words of a contraction have numbers that follow each other."""
    _, response = CASES["doc_open", "two-paragraphs"]
    words = response["records"]["p01.words"]["words"]
    assert [(word["w"], word["tok"], word["form"]) for word in words] == [
        (0, 0, "It"),
        (1, 1, "does"),
        (2, 1, "n't"),
        (3, 2, "follow"),
        (4, 3, "."),
    ]


def test_oracle_keeps_the_ids_and_the_states_of_the_log() -> None:
    """A finding of the log keeps its id and its last decision; only a new finding is appended."""
    _, response = CASES["style_check", "log-keeps-ids-and-states"]
    assert [oracle.FOLLOW, oracle.CAFE, oracle.LAST_ID] == ["F-0002", "F-0004", "F-0004"]
    assert [(item["id"], item["quote"], item["status"]) for item in of_check(response, STOCK)] == [
        (oracle.FOLLOW, "follow", "open"),
        ("F-0005", "Naïve", "open"),
        (oracle.CAFE, "café", "waived"),
    ]
    assert [item["id"] for item in response["append"]] == ["F-0005"]
    assert response["text"].startswith(f"Style: 5 findings from {RULES} rules; 4 open.")


def test_oracle_matches_multiword_members_and_counts_tagged_members() -> None:
    """A multiword member gives one finding over its words; a tagged member gives none."""
    _, response = CASES["style_check", "multiword-and-tagged-members"]
    assert [(item["span"], item["quote"]) for item in of_check(response, STOCK)] == [
        ([0, 3], "It doesn't"),
        ([0, 1], "Naïve"),
    ]
    assert response["inactive_entries"] == 2  # noqa: PLR2004
    assert response["text"].endswith(
        "2 lexicon entries with a part of speech did not apply: they need the layer syntax."
    )


def test_oracle_drops_members_and_lists_the_drops() -> None:
    """A dropped member gives no finding, also when a later document adds it again."""
    _, checked = CASES["style_check", "dropped-members"]
    assert [item["quote"] for item in of_check(checked, STOCK)] == ["follow", "Naïve"]
    _, response = CASES["report", "lexicon-drops-json"]
    assert response["report"]["drops"] == [
        {"cls": "stock", "member": "café"},
        {"cls": "stock", "member": ["it", "does"]},
    ]
    _, markdown = CASES["report", "lexicon-drops"]
    assert (
        '- The class stock does not have "it does": a lexicon document drops it.'
        in markdown["text"].splitlines()
    )


def test_oracle_applies_the_settings_of_the_owner() -> None:
    """A setting changes the severity and the budget of a rule, or turns the rule off."""
    _, response = CASES["style_check", "settings-of-the-owner"]
    assert [(item["quote"], item["severity"]) for item in of_check(response, STOCK)] == [
        ("Naïve", "note"),
        ("café", "note"),
    ]
    assert of_check(response, STOCK)[0]["message"].endswith(
        "This is hit 2 of 3; the budget is 1 for each document."
    )
    changed = {
        "STY-W02": ("note", "run"),
        "STY-W08": ("warn", "off"),
        "STY-F01": ("warn", "run"),
        "STY-P01": ("note", "run"),
    }
    assert [(rule["id"], rule["severity"], rule["status"]) for rule in response["rules"]] == [
        (
            rule["id"],
            *changed.get(rule["id"], (rule["severity"], default_status(rule))),
        )
        for rule in oracle.catalogue()
    ]
    (dashes,) = [rule for rule in response["rules"] if rule["id"] == "STY-F01"]
    assert dashes["budget"] == {"limit": 1, "per": 500}
    assert response["text"].splitlines()[0] == f"Style: 4 findings from {RULES - 1} rules."
    assert "Off: STY-W08, STY-F05." in response["text"].splitlines()


def test_oracle_orders_the_findings_of_several_rules() -> None:
    """Findings are in text order; at one word, by the end of the span and then by the rule."""
    _, response = CASES["style_check", "several-rules-in-text-order"]
    assert [(item["check"], item["para"], item["span"]) for item in response["findings"]] == [
        ("STY-P01", "p01", [0, 5]),
        ("STY-W08", "p01", [1, 2]),
        ("STY-W02", "p01", [3, 4]),
        ("STY-W03", "p02", [0, 1]),
        ("STY-W07", "p02", [0, 1]),
        ("STY-W02", "p02", [0, 2]),
        ("STY-P01", "p02", [0, 5]),
        ("STY-W03", "p02", [1, 2]),
    ]
    _, exempt = CASES["style_check", "technical-use-is-exempt"]
    assert ("STY-W03", "café") not in [
        (item["check"], item["quote"]) for item in exempt["findings"]
    ]
    assert len(exempt["findings"]) == len(response["findings"]) - 1


def test_oracle_compares_a_form_by_its_key() -> None:
    """Either apostrophe and each hyphen match; only an ASCII letter changes its case."""
    assert oracle.key("Here") == "here"
    assert oracle.key("\u2019S") == "'s"
    assert oracle.key("Cutting\u2011Edge\u2010x") == "cutting-edge-x"
    assert oracle.key("ÉCOLE") == "École"
    assert oracle.key("\u2019") == "\u2019"
    _, response = CASES["doc_open", "forms-match-by-key"]
    assert [(item["check"], item["quote"]) for item in not_of_check(response, "STY-P01")] == [
        ("STY-T01", "Here\u2019s the thing"),
        ("STY-T09", "cutting\u2011edge"),
    ]


def test_fixture_files_show_the_characters_that_look_like_others() -> None:
    """A fixture file writes the hyphens that are not the hyphen-minus as escapes."""
    text = oracle.file_text({"text": "a\u2011b\u2010c\u00a0d \u2019 é"})
    assert text == '{\n  "text": "a\\u2011b\\u2010c\\u00a0d \u2019 é"\n}\n'
    assert json.loads(text) == {"text": "a\u2011b\u2010c\u00a0d \u2019 é"}


def test_oracle_counts_the_hits_of_a_rule_in_text_order() -> None:
    """A budget permits the first hits of the text, not the hits of the first class of a rule."""
    _, response = CASES["style_check", "budget-counts-hits-in-text-order"]
    hits = of_check(response, "STY-T09")
    assert [(item["quote"], item["evidence"]["why"]) for item in hits] == [("Naïve", "class hype")]
    assert hits[0]["message"].endswith("This is hit 2 of 2; the budget is 1 for each document.")


def test_oracle_finds_the_patterns_of_words() -> None:
    """Each pattern rule gives its hit, and names the layer that refines it."""
    _, response = CASES["doc_open", "patterns-of-words"]
    assert [(item["check"], item["quote"]) for item in response["findings"]] == [
        ("STY-T05", "Clearly"),
        ("STY-W04", "does a lot of work"),
        ("STY-W06", "serves as"),
        ("STY-T06", "key factor"),
        ("STY-T06", "broader trend"),
    ]
    without = {rule["id"]: rule["without"] for rule in response["rules"] if "without" in rule}
    assert {rule: without[rule] for rule in ("STY-W04", "STY-W06", "STY-T05", "STY-T06")} == {
        "STY-W04": ["syntax"],
        "STY-W06": ["syntax"],
        "STY-T05": ["reading"],
        "STY-T06": ["syntax"],
    }
    assert response["text"].splitlines()[-2:] == [
        refined_line(response, "syntax"),
        refined_line(response, "reading"),
    ]
    assert refined_line(response, "reading") == (
        "Run without the layer reading: STY-S03, STY-T05, STY-E01, STY-E04."
    )


def test_oracle_finds_the_patterns_of_sentences() -> None:
    """Each rule that reads sentences gives its hit, and a long quote has its short form."""
    _, response = CASES["doc_open", "sentences"]
    others = of_check(response, "STY-S02", "STY-S03", "STY-S04", "STY-S05", "STY-P03")
    assert [(item["check"], item["para"], item["span"]) for item in others] == [
        ("STY-S02", "p01", [0, 12]),
        ("STY-S03", "p01", [12, 21]),
        ("STY-S04", "p02", [0, 12]),
        ("STY-S05", "p02", [12, 21]),
        ("STY-P03", "p03", [0, 15]),
    ]
    assert others[1]["quote"] == "Why does this matter? Because it does."
    assert (
        f'{others[4]["id"]} STY-P03 warn p03 [0, 15) "First, we plan. Second ... we test.": '
        "List written as prose (3 sentences open with an ordinal)."
    ) in response["text"].splitlines()


def test_oracle_gives_short_sentences_two_reactions() -> None:
    """A short sentence over the budget is a warning; a short paragraph of one sentence is a ban."""
    _, response = CASES["doc_open", "sentences"]
    short = of_check(response, "STY-P01")
    assert {item["severity"] for item in short} == {"warn"}
    assert short[0]["quote"] == "Not a feature."
    assert short[0]["message"] == (
        "Short sentence for effect (a sentence of 3 words). "
        "This is hit 2 of 11; the budget is 1 for each 300 words."
    )
    _, two = CASES["style_check", "findings"]
    assert [
        (item["quote"], item["severity"], item["message"]) for item in of_check(two, "STY-P01")
    ] == [
        (
            "It doesn't follow.",
            "error",
            "Short sentence for effect (a paragraph of one sentence with 4 words).",
        ),
        (
            "Naïve café — 3.14!",
            "error",
            "Short sentence for effect (a paragraph of one sentence with 3 words).",
        ),
    ]
    _, owner = CASES["style_check", "settings-of-the-owner"]
    assert [item["severity"] for item in of_check(owner, "STY-P01")] == ["note", "note"]


def test_oracle_cuts_tokens_by_the_rules_of_the_specification() -> None:
    """A token is a run of letters and digits with its joiners, a run of `-` or `.`, or one mark."""

    def forms(text: str) -> list[str]:
        return [token["form"] for token in oracle.words_record("p01", text, {})["tokens"]]

    # A run of letters and digits is one token.
    assert forms("end1 3rd x2") == ["end1", "3rd", "x2"]
    # An apostrophe or a hyphen between two word characters joins.
    assert forms("well-known catch-22 o'clock") == ["well-known", "catch-22", "o'clock"]
    assert forms("well- known -x 'a'") == ["well", "-", "known", "-", "x", "'", "a", "'"]
    # A full stop or a comma between two digits joins.
    assert forms("3.14 1,000.50 v1.2 a.b 1.a 2.") == [
        "3.14",
        "1,000.50",
        "v1.2",
        "a",
        ".",
        "b",
        "1",
        ".",
        "a",
        "2",
        ".",
    ]
    # A run of `-` or of `.` is one token. Each other mark is a token by itself.
    assert forms("code--or it... then?! part_2") == [
        "code",
        "--",
        "or",
        "it",
        "...",
        "then",
        "?",
        "!",
        "part",
        "_",
        "2",
    ]
    assert forms(oracle.MIXED_TOKENS) == [
        "The",
        "v1.2",
        "build",
        "of",
        "3rd-party",
        "code",
        "--",
        "or",
        "part",
        "_",
        "2",
        "of",
        "it",
        "...",
        "costs",
        "1,000.50",
        "at",
        "9-5",
        ".",
    ]


def test_oracle_splits_sentences_and_finds_runs() -> None:
    """The sentences of the oracle end at end marks, and runs are maximal."""
    record = oracle.words_record("p01", "Really?! yes, so. No. Then more", {})
    assert oracle.sentences_of(record) == [(0, 7), (7, 9), (9, 11)]
    asked = oracle.words_record("p01", "Really?! Yes.", {})
    assert oracle.sentences_of(asked) == [(0, 3), (3, 5)]
    assert oracle.is_question(asked, (0, 3))
    assert not oracle.is_question(asked, (3, 5))
    assert oracle.runs([1, 1, 2, 1, 1, 1]) == [(0, 2), (2, 3), (3, 6)]
    assert oracle.runs([]) == []


def test_oracle_finds_decorative_characters() -> None:
    """A character of the class `decor` is a hit alone and inside a word."""
    _, response = CASES["doc_open", "decorative-characters"]
    assert [(item["span"], item["quote"]) for item in of_check(response, "STY-F03")] == [
        ([0, 1], "\u201c"),
        ([2, 3], "\u201d"),
        ([3, 4], "\u2192"),
        ([7, 8], "n\u2019t"),
        ([8, 9], "\u2022"),
    ]
    assert not_of_check(response, "STY-F03") == []


def test_oracle_gives_a_finding_about_the_document() -> None:
    """Flat rhythm is a finding with no place, after the findings in words."""
    _, response = CASES["doc_open", "flat-rhythm"]
    (finding,) = response["findings"]
    assert (finding["check"], finding["severity"]) == ("STY-C07", "note")
    assert not {"para", "span", "quote"} & set(finding)
    assert response["text"].splitlines()[4] == (
        "F-0001 STY-C07 note: Flat rhythm "
        "(the lengths of the sentences vary by less than 35% of their mean)."
    )
    _, report = CASES["report", "finding-about-the-document"]
    lines = report["text"].splitlines()
    assert lines[lines.index("## Document") + 2] == (
        "- F-0001 STY-C07 note. Flat rhythm (the lengths of the sentences vary by less than "
        "35% of their mean). Repair: Vary the length of the sentences."
    )
    _, structured = CASES["report", "finding-about-the-document-json"]
    assert [item["check"] for item in structured["report"]["document"]] == ["STY-C07"]
    assert structured["report"]["paragraphs"] == []


def test_oracle_judges_the_rhythm_with_exact_numbers() -> None:
    """The coefficient of variation 0.35 is not under 0.35."""

    def record(lengths: list[int]) -> oracle.Json:
        text = " ".join(" ".join(["Word"] * length) + "." for length in lengths)
        return oracle.words_record("p01", text, {})

    assert oracle.flat_rhythm([record([14] * 6 + [26] * 6)]) != []
    assert oracle.flat_rhythm([record([13] * 6 + [27] * 6)]) == []
    assert oracle.flat_rhythm([record([10] * 11)]) == []


def test_oracle_finds_duplicated_text() -> None:
    """A paragraph that is nearly a copy is a hit, and so is a run of 12 words or more."""
    _, response = CASES["doc_open", "duplicated-text"]
    copies = of_check(response, "STY-C02")
    assert [(item["para"], item["span"], item["evidence"]["why"]) for item in copies] == [
        ("p02", [0, 11], "shares 5 runs of 5 words with p01"),
        ("p04", [20, 33], "a run of 13 words repeats words of p03"),
    ]
    assert copies[1]["quote"] == (
        "the conclusion follows only if each premise is true in the same sense"
    )
    # A word that is there 31 times is a run of 12 words that the text has again and again.
    _, many = CASES["doc_open", "more-findings-than-the-limit"]
    (run,) = [item for item in many["append"] if item["check"] == "STY-C02"]
    assert (run["span"], run["evidence"]["why"]) == (
        [1, 31],
        "a run of 30 words repeats words of p01",
    )


def test_oracle_finds_estimative_language() -> None:
    """Each rule of the pack `estimative` gives its hit in the paragraph of estimates."""
    _, response = CASES["doc_open", "estimates"]
    assert [(item["check"], item["quote"]) for item in response["findings"]] == [
        ("STY-E03", "likely tomorrow, and we judge this with high confidence"),
        ("STY-E02", "probable"),
        ("STY-E01", "may"),
        ("STY-E04", "certain"),
    ]
    assert {item["severity"] for item in response["findings"]} == {"warn"}
    # The word `certain` in `almost certain`, at the words 28 and 29, is a part of a term of
    # the scale: the hit is the last word `certain` of the paragraph.
    assert response["findings"][3]["span"] == [39, 40]


def test_oracle_runs_the_packs_that_a_request_names() -> None:
    """With the field `packs`, the rules and the findings are those of the named packs."""
    _, response = CASES["style_check", "two-packs"]
    assert response["packs"] == ["tropes", "format"]
    assert {rule["pack"] for rule in response["rules"]} == {"tropes", "format"}
    _, every = CASES["style_check", "several-rules-in-text-order"]
    assert every["packs"] == list(oracle.PACKS)
    assert response["findings"] == every["findings"]
    _, one = CASES["doc_open", "one-pack"]
    assert {item["check"][:5] for item in one["findings"]} == {"STY-E"}
    assert one["text"].splitlines()[2] == "Style: 4 findings from 4 rules."
    # Each rule of the pack `clarity` in this build needs the syntax layer or a reading.
    _, clarity = CASES["style_check", "pack-that-needs-syntax"]
    assert {rule["status"] for rule in clarity["rules"]} == {"not-run"}
    assert clarity["findings"] == []
    absent = {
        layer: ", ".join(rule["id"] for rule in clarity["rules"] if rule["needs"] == layer)
        for layer in ("syntax", "reading")
    }
    assert absent["syntax"].startswith("STY-S10, STY-S11, STY-S12, STY-S13")
    assert absent["reading"] == "STY-P04, STY-P05, STY-P06"
    assert clarity["text"].splitlines() == [
        "Style: 0 findings from 0 rules.",
        f"Not run, because the layer syntax is absent: {absent['syntax']}.",
        f"Not run, because the layer reading is absent: {absent['reading']}.",
    ]


def test_oracle_lists_the_findings_of_the_named_paragraphs() -> None:
    """With the field `paras`, the result lists the findings in these paragraphs only."""
    _, every = CASES["style_check", "several-rules-in-text-order"]
    _, response = CASES["style_check", "one-paragraph"]
    assert response["findings"] == [item for item in every["findings"] if item["para"] == "p02"]
    assert response["findings_total"] == len(response["findings"])
    # The log gets each new finding of the document.
    assert response["append"] == every["append"]
    assert response["text"].splitlines()[0] == (f"Style: 5 findings in p02 from {RULES} rules.")
    _, both = CASES["style_check", "paragraphs-in-request-order"]
    assert both["text"].splitlines()[0] == (
        f"Style: 4 findings in p01, p02 from {RULES} rules; 3 open."
    )


def test_oracle_describes_the_blocks_of_a_markdown_source() -> None:
    """A source with Markdown has blocks of each kind, and markers are no words."""
    _, response = CASES["doc_open", "markdown-blocks"]
    assert [(para["id"], para["kind"], para["words"]) for para in response["paras"]] == [
        ("p01", "heading", 2),
        ("p02", "para", 11),
        ("p03", "item", 2),
        ("p04", "item", 6),
        ("p05", "quote", 8),
        ("p06", "footnote", 5),
    ]
    assert response["other_blocks"] == {"code": 1, "comment": 1, "unsupported": 2}
    kinds = [block["kind"] for block in response["records"]["blocks"]["blocks"]]
    assert kinds == [
        "heading", "para", "item", "item", "quote", "footnote", "code", "comment",
        "unsupported", "unsupported",
    ]  # fmt: skip
    quotation = response["records"]["p05.words"]["words"]
    assert [word["form"] for word in quotation][:2] == ["A", "quotation"]
    assert [word["form"] for word in quotation][-4:] == ["in", "two", "lines", "."]
    # Each construct that the segmenter does not read gives a finding about the source.
    assert [item["check"] for item in response["findings"]] == ["SRC-UNSUPPORTED"] * 2
    assert response["findings"][0]["evidence"] == {
        "what": "a table",
        "first": "| a | b |",
        "occurrence": 1,
    }
    lines = response["text"].splitlines()
    assert lines[1:10] == [
        "p01 (heading): 2 words",
        "p02: 11 words",
        "p03 (item): 2 words",
        "p04 (item): 6 words",
        "p05 (quote): 8 words",
        "p06 (footnote): 5 words",
        "Not read as text: 1 code block, 1 HTML comment, 2 unsupported constructs.",
        "Source: 2 findings.",
        f"Style: 0 findings from {RULES} rules.",
    ]
    _, checked = CASES["style_check", "markdown-blocks"]
    assert checked["findings"] == []
    _, report = CASES["report", "source-findings"]
    document = report["text"].split("## Document")[1].split("## Checks")[0].strip().splitlines()
    assert [line.split(".")[0] for line in document] == [
        "- F-0001 SRC-UNSUPPORTED warn",
        "- F-0002 SRC-UNSUPPORTED warn",
    ]


def test_oracle_describes_the_inline_spans_of_a_block() -> None:
    """The delimiters of emphasis and of a link are no words; an opaque span has no words."""
    _, response = CASES["words", "inline-spans"]
    assert response["paras"][0]["words"] == [
        "A", "b", "c", "e", "f", "h", ",", "and", "so", "the", "text", "goes", "on", "for", "more",
        "words", ".",
    ]  # fmt: skip
    assert response["paras"][1]["words"] == ["It", "is", "not", "so", "at", "all", "."]
    _, opened = CASES["doc_open", "inline-spans"]
    spans = opened["records"]["blocks"]["blocks"][0]["spans"]
    assert [span["type"] for span in spans] == [
        "emph", "strong", "code", "link", "cite", "note", "math", "comment",
    ]  # fmt: skip
    assert spans[3] == {"type": "link", "start": 16, "end": 22, "text_end": 18}
    assert oracle.hidden_bytes(spans[0]) == [(2, 3), (4, 5)]
    assert oracle.hidden_bytes(spans[1]) == [(6, 8), (9, 11)]
    assert oracle.hidden_bytes(spans[3]) == [(16, 17), (18, 22)]
    assert oracle.hidden_bytes(spans[2]) == [(12, 15)]


def test_oracle_leaves_out_the_inside_of_a_quotation() -> None:
    """A rule does not read quoted words; a rule of the pack `format` reads them."""
    _, response = CASES["doc_open", "quotations"]
    assert [(item["check"], item["para"], item["span"]) for item in response["findings"]] == [
        ("STY-W02", "p01", [17, 18]),
        ("STY-F03", "p03", [3, 4]),
        ("STY-F03", "p03", [5, 6]),
        ("STY-F03", "p03", [7, 8]),
    ]
    record = oracle.words_record("p01", 'A "b c" d "e f.', {})
    assert oracle.quoted_spans(record) == [(2, 4)]


def test_oracle_reads_the_waivers_of_a_source() -> None:
    """A rule leaves out its hits in a block that the source waives; a wrong comment is a fault."""
    _, opened = CASES["doc_open", "waivers-in-the-source"]
    assert [(item["check"], item.get("para")) for item in opened["findings"]] == [
        ("STY-W02", "p02"),
        ("SRC-WAIVER", None),
        ("SRC-WAIVER", None),
        ("SRC-WAIVER", None),
        ("SRC-WAIVER", None),
    ]
    # The findings about the comments are in source order.
    assert [item["evidence"]["fault"] for item in opened["findings"][1:]] == [
        "rule",
        "form",
        "inline",
        "no block",
    ]
    lines = opened["text"].splitlines()
    assert lines[5:7] == ["Source: 4 findings.", f"Style: 1 finding from {RULES} rules."]
    assert "Waived in the source: STY-W02 in p01, STY-F01 in p01, STY-F03 in p03." in lines
    waived = {rule["id"]: rule["waived"] for rule in opened["rules"] if "waived" in rule}
    assert waived == {"STY-W02": ["p01"], "STY-F01": ["p01"], "STY-F03": ["p03"]}
    # A check of one pack names only the waivers of the rules of this pack.
    _, one_pack = CASES["style_check", "waivers-of-another-pack"]
    assert "Waived in the source: STY-W02 in p01." in one_pack["text"].splitlines()
    _, report = CASES["report", "waivers-in-the-source"]
    section = report["text"].split("## Waivers")[1].split("## Lexicon overrides")[0].split("\n")
    assert [line for line in section if line] == [
        "- STY-W02 in p01 (comment in the source, 1 hit left out): the word is in a title",
        "- STY-F01 in p01 (comment in the source, 3 hits left out): the dashes are in a title",
        "- STY-F03 in p03 (comment in the source, 0 hits left out): no such character is here",
    ]


def test_oracle_does_not_count_a_waived_hit_for_a_budget() -> None:
    """The dashes of a waived block do not use the budget of the document."""
    source, paras, lexicon = oracle.WAIVED_SOURCE, oracle.WAIVED, oracle.WAIVED_LEXICON
    _, records = oracle.layers(source, paras, {})
    dashes = [
        item["para"]
        for item in oracle.style_findings(records, paras, lexicon)
        if item["check"] == "STY-F01"
    ]
    # With no waiver, the budget of 2 covers the first two of the five dashes.
    assert dashes == ["p01", "p02", "p02"]
    waivers, _ = oracle.source_waivers(source, paras)
    found = oracle.style_findings(records, paras, lexicon, oracle.PACKS, waivers)
    assert [item["check"] for item in found] == ["STY-W02"]


def test_oracle_reads_what_a_comment_says() -> None:
    """A comment is a waiver, a comment for the checker with another form, or another comment."""
    assert oracle.directive("<!-- baroco: allow STY-F01 because a b -->") == ("STY-F01", "a b")
    assert oracle.directive("<!--baroco: allow STY-F01\n because a-->") == ("STY-F01", "a")
    assert oracle.directive("<!-- baroco: allow STY-F01 -->") == oracle.MALFORMED
    assert oracle.directive("<!-- baroco: allow STY-F01 because -->") == oracle.MALFORMED
    assert oracle.directive("<!-- a note -->") is None
    assert oracle.directive("<!-- no end") is None


def test_oracle_reports_a_block_with_no_end() -> None:
    """Text after a comment, and the lines after an open comment or fence, give a finding."""
    _, opened = CASES["doc_open", "comments-with-no-end"]
    assert [(item["check"], item["evidence"]["what"]) for item in opened["findings"]] == [
        ("SRC-UNSUPPORTED", "an HTML comment with text after its end"),
        ("SRC-UNSUPPORTED", 'an HTML comment that no "-->" closes'),
    ]
    assert "Style: 0 findings from" in opened["text"]
    assert opened["other_blocks"] == {"code": 0, "comment": 0, "unsupported": 2}
    assert [para["id"] for para in opened["paras"]] == ["p01", "p02"]
    _, code = CASES["doc_open", "code-block-with-no-end"]
    assert [item["evidence"] for item in code["findings"]] == [
        {"what": "a code block that no fence closes", "first": "```lean", "occurrence": 1}
    ]
    assert code["other_blocks"] == {"code": 0, "comment": 0, "unsupported": 1}


def test_oracle_finds_the_emphasis_at_the_start_of_a_block() -> None:
    """A list item that starts with strong emphasis and a paragraph that starts with emphasis."""
    _, opened = CASES["doc_open", "emphasis-at-the-start"]
    found = [item for item in opened["findings"] if item["check"] in {"STY-F02", "STY-F04"}]
    assert [(item["check"], item["para"], item["span"], item["quote"]) for item in found] == [
        ("STY-F02", "p01", [0, 2], "Speed:"),
        ("STY-F04", "p03", [0, 3], "In short."),
        ("STY-F04", "p04", [0, 2], "Note:"),
    ]
    assert [item["evidence"]["why"] for item in found] == [
        "strong emphasis at the start of a list item",
        "strong emphasis at the start of a paragraph",
        "emphasis at the start of a paragraph",
    ]
    record = oracle.words_record("p01", "`a` *b* c", {}, [oracle.inline("code", 0, 3)])
    assert oracle.opening_emphasis(record) is None


def test_oracle_has_a_rule_that_is_off_by_default() -> None:
    """The rule about headings is off, and a setting of the owner turns it on."""
    _, by_default = CASES["doc_open", "markdown-blocks"]
    assert [rule["status"] for rule in by_default["rules"] if rule["id"] == "STY-F05"] == ["off"]
    assert "Off: STY-F05." in by_default["text"].splitlines()
    assert not_of_check(by_default, "STY-F05") == by_default["findings"]
    _, turned_on = CASES["doc_open", "headings"]
    assert [rule["status"] for rule in turned_on["rules"] if rule["id"] == "STY-F05"] == ["run"]
    found = of_check(turned_on, "STY-F05")
    assert [(item["para"], item["span"], item["quote"], item["severity"]) for item in found] == [
        ("p01", [0, 2], "A title", "warn")
    ]
    assert [item["message"] for item in found] == ["Heading (level 1)."]
    assert f"Style: 1 finding from {RULES + 1} rules." in turned_on["text"].splitlines()
    assert not any(line.startswith("Off:") for line in turned_on["text"].splitlines())


def test_oracle_starts_a_sentence_at_a_span_that_stands_for_a_word() -> None:
    """A code span and a citation key with no brackets can start a sentence."""
    _, records = oracle.layers(oracle.STAND_INS_SOURCE, oracle.STAND_INS, {})
    assert oracle.stand_ins(records[0]) == {16, 27, 38}
    assert oracle.sentences_of(records[0]) == [(0, 16), (16, 27), (27, 38), (38, 49)]
    # A citation in brackets starts no sentence: the words after it go on in lower case.
    assert oracle.stand_ins(records[1]) == {10}
    assert oracle.sentences_of(records[1]) == [(0, 10), (10, 29)]
    # Three sentences in a row start with the words "reads the".
    _, opened = CASES["doc_open", "sentences-after-spans"]
    found = of_check(opened, "STY-S04")
    assert [(item["para"], item["span"]) for item in found] == [("p01", [16, 49])]


def test_oracle_finds_a_citation_with_no_locator_for_a_quotation() -> None:
    """A sentence with quoted words and a citation needs a page or a section."""
    _, records = oracle.layers(oracle.CITED_SOURCE, oracle.CITED, {})
    cites = [
        (cite["key"], cite["bracketed"], cite["located"])
        for record in records
        for cite in oracle.citations_of(record)
    ]
    assert cites == [
        ("smith2020", True, False),
        ("jones2021", True, True),
        ("lee2019", False, True),
        ("smith2020", True, False),
        ("jones2021", True, False),
        ("lee2019", False, False),
    ]
    _, opened = CASES["doc_open", "citations"]
    found = of_check(opened, "STY-Q03")
    assert [(item["para"], item["span"], item["quote"]) for item in found] == [
        ("p01", [4, 8], "the result is robust"),
        ("p02", [8, 16], "It gives no answer of its own."),
        ("p03", [9, 14], "a view of the past"),
    ]
    assert [item["evidence"]["why"] for item in found] == [
        "the citation @smith2020 has no page or section",
        "the citation @smith2020 has no page or section",
        "the citation @lee2019 has no page or section",
    ]
    assert {item["severity"] for item in found} == {"warn"}


def test_oracle_reports_a_source_that_is_not_in_nfc() -> None:
    """The quick check says "no" for a letter with oxia and "maybe" for a combining accent."""
    _, certain = CASES["doc_open", "not-in-nfc"]
    (finding,) = of_check(certain, "SRC-NFC")
    assert (finding["severity"], finding["evidence"]) == (
        "note",
        {"result": "no", "character": "U+1F79"},
    )
    assert finding["message"] == (
        "The text is not in Unicode NFC. The first fault is the character U+1F79 at the byte 26."
    )
    assert "para" not in finding
    _, possible = CASES["doc_open", "possibly-not-in-nfc"]
    (finding,) = of_check(possible, "SRC-NFC")
    assert finding["evidence"] == {"result": "maybe", "character": "U+0301"}
    assert finding["message"] == (
        "The text is possibly not in Unicode NFC. The character U+0301 at the byte 8 can "
        "combine with the character before it."
    )
    # The word with the combining accent is one word of five characters.
    assert possible["records"]["p01.words"]["words"][1]["form"] == "cafe\u0301"
    assert oracle.nfc_fault("A text in NFC: caf\u00e9.") is None
    # The accent is before the dot below: the two are not in canonical order.
    assert oracle.nfc_fault("a\u0301\u0323") == ("no", 3, "\u0323")


def test_oracle_aligns_the_blocks_of_two_versions() -> None:
    """A block that stays or changes keeps its id; a new block gets the next id."""
    _, second = CASES["doc_revise", "second-version"]
    assert second["doc"] == oracle.REVISED_HANDLE.replace("@v001", "@v002")
    assert [(para["id"], para["status"]) for para in second["paras"]] == [
        ("p03", "unchanged"),
        ("p01", "unchanged"),
        ("p05", "new"),
        ("p04", "changed"),
    ]
    assert second["removed"] == ["p02"]
    record = second["records"]["blocks"]
    assert record["last_id"] == "p05"
    assert [block["id"] for block in record["blocks"]] == ["p03", "p01", "p05", "p04"]
    assert sorted(second["records"]) == [
        "blocks",
        "p01.words",
        "p03.words",
        "p04.words",
        "p05.words",
    ]
    assert second["text"].splitlines()[:7] == [
        f"Revised {oracle.REVISED_HANDLE} to {second['doc']}: 4 paragraphs, 51 words.",
        "Paragraphs: 2 unchanged, 1 changed, 1 new, 1 removed.",
        "p03: 14 words",
        "p01: 13 words",
        "p05 (new): 13 words",
        "p04 (changed): 11 words",
        "Removed: p02.",
    ]
    # The third version does not use the id of the removed paragraph again.
    _, third = CASES["doc_revise", "third-version"]
    assert third["doc"].endswith("@v003")
    assert [(para["id"], para["status"]) for para in third["paras"]] == [
        ("p01", "unchanged"),
        ("p06", "new"),
        ("p04", "unchanged"),
    ]
    assert third["removed"] == ["p03", "p05"]
    assert third["records"]["blocks"]["last_id"] == "p06"


def test_oracle_keeps_the_log_in_the_next_version() -> None:
    """A finding of the two versions keeps its id; the decision `fixed` does not stay."""
    _, second = CASES["doc_revise", "second-version"]
    assert [(item["id"], item["para"], item["quote"]) for item in second["findings"]] == [
        ("F-0002", "p03", "robust"),
        ("F-0001", "p01", "delve"),
    ]
    assert second["append"] == []
    _, decided = CASES["doc_revise", "decisions-of-the-version-before"]
    assert [(item["id"], item["status"]) for item in decided["findings"]] == [
        ("F-0002", "waived"),
        ("F-0001", "open"),
    ]
    assert decided["append"] == [
        {
            "finding": "F-0001",
            "status": "open",
            "blame": "open",
            "reason": "The next version of the text still has the finding.",
        }
    ]
    assert "Open again, because the text still has the fault: F-0001." in decided["text"]
    assert oracle.likeness(["a", "b", "c"], ["a", "b", "x"]) == Fraction(1, 2)
    assert oracle.likeness(["results"], ["the", "results"]) == Fraction(1, 2)
    assert oracle.likeness([], ["a"]) == 0


def test_oracle_gives_the_status_of_a_version() -> None:
    """The status has the state of each layer, the findings of the tier and the next call."""
    _, status = CASES["doc_status", "open-findings"]
    assert [(para["id"], para["layers"]) for para in status["paras"]] == [
        ("p01", {"words": "current", "syntax": {}, "reading": {}}),
        ("p02", {"words": "current", "syntax": {}, "reading": {}}),
    ]
    assert status["tiers"] == [{"tier": "T0", "findings": 5, "open": 4}]
    assert status["next"] == "report"
    assert status["text"].splitlines()[:6] == [
        "Status of doc-56f3@v001: 2 paragraphs, 7 words.",
        "Layer words: current for each paragraph.",
        "Layer syntax: no annotation.",
        "Layer reading: no reading.",
        "Intent sheet: none.",
        "Tier T0: 5 findings, 4 open.",
    ]
    assert status["intent_sheet"] == {"state": "absent"}
    _, quiet = CASES["doc_status", "no-finding"]
    assert quiet["tiers"] == [{"tier": "T0", "findings": 0, "open": 0}]
    assert "next" not in quiet
    assert quiet["text"].splitlines()[5:] == [
        "Tier T0: 0 findings.",
        "Next: no call. No finding is open, and this build has no check of a later tier.",
    ]
    _, decided = CASES["doc_status", "each-finding-has-a-decision"]
    assert decided["tiers"] == [{"tier": "T0", "findings": 1, "open": 0}]
    assert "next" not in decided
    _, annotated = CASES["doc_status", "annotations-of-two-readers"]
    assert [para["layers"]["syntax"] for para in annotated["paras"]] == [
        {"parser": "absent", "s1": "current"},
        {"parser": "current", "s1": "stale"},
    ]
    assert annotated["next"] == "syntax_put"
    _, complete = CASES["doc_status", "current-annotations"]
    assert complete["next"] == "report"
    assert complete["text"].splitlines()[2] == (
        "Layer syntax of the reader s1: current for each paragraph."
    )
    _, damaged = CASES["doc_status", "stale-and-absent-records"]
    assert [para["layers"]["words"] for para in damaged["paras"]] == ["stale", "absent"]
    assert damaged["next"] == "doc_revise"
    assert damaged["text"].splitlines()[1] == "Layer words: stale for p01; absent for p02."
    _, bare = CASES["doc_status", "no-records"]
    assert bare["text"].splitlines()[1] == "Layer words: absent for p01, p02."


def test_oracle_gives_the_merged_lexicon() -> None:
    """The classes have no dropped member, and a later document gives the register of a word."""
    _, merged = CASES["lexicon", "get"]
    assert merged["classes"] == {"stock": ["follow", "na\u00efve"]}
    assert merged["register"] == {"caf\u00e9": "plain"}
    assert merged["drops"] == [
        {"cls": "stock", "member": "caf\u00e9"},
        {"cls": "stock", "member": ["it", "does"]},
    ]
    assert merged["text"].splitlines() == [
        "The lexicon has 1 class, 1 register and 2 drops.",
        "stock: 2 members",
        "Registers: caf\u00e9 (plain).",
        "Drops: caf\u00e9 from stock, it does from stock.",
    ]
    _, one = CASES["lexicon", "get-one-class"]
    assert list(one["classes"]) == ["stock"]
    assert one["text"].splitlines() == [
        "Class stock: 3 members.",
        "it does n't, leverage/VERB, na\u00efve",
    ]


def test_oracle_lists_the_words_that_nobody_classified() -> None:
    """The audit gives each word that is not common and has no register, at its first place."""
    _, audit = CASES["lexicon", "audit"]
    assert audit["undecided"] == [
        {"word": "hume", "count": 2, "para": "p01", "span": [0, 1]},
        {"word": "zeno", "count": 1, "para": "p01", "span": [6, 7]},
        {"word": "non-book", "count": 1, "para": "p02", "span": [8, 9]},
        {"word": "anselm", "count": 1, "para": "p02", "span": [12, 13]},
    ]
    assert (audit["verbs"], audit["nouns"], audit["in_force"]) == ([], [], [])
    assert audit["text"].splitlines() == [
        (
            f"Audit of {oracle.AUDITED_HANDLE}: 4 words are not in the list of common words "
            "and have no register."
        ),
        "hume: 2 places, first in p01 [0, 1)",
        "zeno: 1 place, first in p01 [6, 7)",
        "non-book: 1 place, first in p02 [8, 9)",
        "anselm: 1 place, first in p02 [12, 13)",
        "Each of them needs a register in the local lexicon: technical, proper, rare or plain.",
        (
            "The audit of the verbs and of the nouns needs the layer syntax: no paragraph has an "
            "annotation in force."
        ),
    ]
    _, quiet = CASES["lexicon", "audit-with-each-word-decided"]
    assert quiet["undecided"] == []
    assert quiet["text"].splitlines()[0] == (
        "Audit of doc-56f3@v001: each word is in the list of common words or has a register."
    )
    assert oracle.is_decided("well-known", oracle.NO_CLASS, ["well", "known"])
    assert not oracle.is_decided("well-formed", oracle.NO_CLASS, ["well", "known"])


def test_oracle_audits_lemmas_verbs_and_nouns() -> None:
    """With an annotation, the audit reads lemmas and lists the verbs and the nouns to decide."""
    _, audit = CASES["lexicon", "audit-with-lemmas"]

    def words(name: str) -> list[tuple[str, str, int]]:
        return [(word["word"], word["para"], word["span"][0]) for word in audit[name]]

    # `delved` has the lemma `delve`, a member of a class. The second paragraph has no
    # annotation, so its word is in the list under its form.
    assert words("undecided") == [
        ("zeno", "p01", 0),
        ("payment", "p01", 6),
        ("superveniences", "p02", 3),
    ]
    # `delve` is in a class, and `leverage/VERB` is a member with the part of speech.
    assert words("verbs") == [("read", "p01", 1)]
    # The noun `leverage` has no entry, and `government` has a register.
    assert words("nouns") == [("payment", "p01", 6), ("leverage", "p01", 9)]
    assert audit["in_force"] == [{"para": "p01", "reader": "s1"}]
    assert audit["text"].splitlines()[-2:] == [
        "Syntax in force: s1 for p01.",
        (
            "The audit did not read the verbs and the nouns of p02: no syntax annotation is in "
            "force there."
        ),
    ]
    _, forms = CASES["lexicon", "audit-of-forms"]
    assert [word["word"] for word in forms["undecided"]] == [
        "zenos",
        "delved",
        "payments",
        "superveniences",
    ]
    assert (forms["verbs"], forms["nouns"]) == ([], [])


@pytest.mark.parametrize(
    ("word", "expected"),
    [
        ("payment", True),
        ("payments", True),
        ("analysis", True),
        ("removal", True),
        ("thing", False),
        ("city", False),
        ("business", False),
        ("book", False),
    ],
)
def test_oracle_finds_the_nouns_that_look_like_nominalisations(
    word: str, *, expected: bool
) -> None:
    """A noun looks like a nominalisation if it has one of the endings after three characters."""
    assert oracle.looks_nominal(word) is expected


def test_oracle_records_the_decisions_of_a_reader() -> None:
    """The new local document has each decision and the reader; its other fields stay."""
    _, put = CASES["lexicon", "put"]
    assert put["local"] == {
        "schema": "baroco/0.1",
        "cls": {"stock": ["caf\u00e9"]},
        "register": {"caf\u00e9": "rare", "supervenience": "technical"},
        "decided": {"caf\u00e9": "b1", "supervenience": "b1"},
        "drop": {"stock": ["caf\u00e9", ["it", "does"]]},
    }
    assert put["decisions"] == [
        {"word": "caf\u00e9", "register": "rare", "reader": "b1", "before": "plain"},
        {"word": "supervenience", "register": "technical", "reader": "b1"},
    ]
    assert put["text"].splitlines() == [
        "Recorded 2 decisions of the reader b1 in the local lexicon.",
        "caf\u00e9: rare (before: plain)",
        "supervenience: technical",
    ]
    _, members = CASES["lexicon", "put-members"]
    # The class `stock` has `follow` in the base document: the local document does not change
    # for it. A member that the request names two times is one decision.
    assert members["local"]["cls"] == {"stock": ["caf\u00e9"], "animate": ["argue", "lead/VERB"]}
    assert members["local"]["added"] == {"animate": {"argue": "b1", "lead/VERB": "b1"}}
    assert members["decisions"] == [
        {"cls": "animate", "member": "argue", "reader": "b1"},
        {"cls": "animate", "member": "lead/VERB", "reader": "b1"},
        {"cls": "stock", "member": "follow", "reader": "b1", "before": True},
    ]
    assert "decided" not in members["local"]
    _, first = CASES["lexicon", "put-the-first-decision"]
    assert first["local"] == {
        "schema": "baroco/0.1",
        "cls": {},
        "register": {"o'brien": "proper"},
        "decided": {"o'brien": "owner"},
    }


def test_oracle_names_the_registers_of_the_words_of_a_document() -> None:
    """The report has each word with a register, and the reader who decided it."""
    _, report = CASES["report", "registers-json"]
    assert report["report"]["registers"] == [
        {"word": "follow", "register": "plain", "reader": "b1"},
        {"word": "na\u00efve", "register": "technical", "reader": "owner"},
        {"word": "caf\u00e9", "register": "plain"},
    ]
    _, text = CASES["report", "registers"]
    registers = text["text"].split("## Registers")[1].split("## Lexicon audit")[0]
    assert registers.splitlines() == [
        "",
        "",
        "- follow: plain, decided by b1",
        "- na\u00efve: technical, decided by owner",
        "- caf\u00e9: plain, in a lexicon file",
        "",
    ]
    _, plain = CASES["report", "no-findings"]
    assert "## Registers\n\nNone.\n\n## Lexicon audit\n" in plain["text"]


def test_oracle_reports_the_syntax_layer_and_the_audit() -> None:
    """The report names the annotations with their states, and the words that need a decision."""
    _, report = CASES["report", "stale-annotation-and-two-readers-json"]
    content = report["report"]
    # The reader `parser` is first in the order of the names: its annotation is in force for
    # the second paragraph. The annotation of the reader `s1` for that paragraph is stale.
    assert content["in_force"] == [
        {"para": "p01", "reader": "s1"},
        {"para": "p02", "reader": "parser"},
    ]
    assert [(item["reader"], item["para"], item["state"]) for item in content["syntax"]] == [
        ("parser", "p02", "current"),
        ("s1", "p01", "current"),
        ("s1", "p02", "stale"),
        ("s2", "p01", "current"),
    ]
    assert content["added"] == [
        {"cls": "animate", "member": "argue", "reader": "b1"},
        {"cls": "animate", "member": "lead/VERB", "reader": "owner"},
    ]
    assert [word["word"] for word in content["audit"]["verbs"]] == ["follow"]
    assert (content["audit"]["nouns"], content["certified"]) == ([], [])
    _, text = CASES["report", "stale-annotation-and-two-readers"]
    lines = text["text"].splitlines()
    start = lines.index("- Syntax in force: parser for p02; s1 for p01.")
    assert lines[start + 1 : start + 3] == [
        "- Current syntax annotations that are not in force: s2 for p01.",
        "- Stale syntax annotations: s1 for p02. No check reads a stale annotation.",
    ]
    _, certified = CASES["report", "certified-pack-json"]
    assert certified["report"]["certified"] == ["clarity"]
    assert certified["report"]["audit"] == {"verbs": [], "nouns": []}


def test_oracle_names_a_reader_only_where_a_finding_needs_the_annotation() -> None:
    """A finding that the rules give without the annotations keeps its id and names no reader."""
    _, same = CASES["style_check", "syntax-layer"]
    assert same["in_force"] == [
        {"para": "p01", "reader": "s1"},
        {"para": "p02", "reader": "parser"},
    ]
    assert [(item["id"], item["readers"]) for item in same["findings"]] == [
        ("F-0001", []),
        ("F-0002", []),
        ("F-0003", []),
    ]
    assert same["append"] == []
    _, joined = CASES["style_check", "sentences-of-an-annotation"]
    assert [(item["check"], item["span"], item["readers"]) for item in joined["findings"]] == [
        ("STY-P01", [0, 6], ["s1"]),
        ("STY-W02", [1, 2], []),
        ("SYN-FEAT", [1, 2], ["s1"]),
        ("STY-P01", [0, 5], []),
    ]
    assert [item["id"] for item in joined["append"]] == ["F-0004", "F-0005"]


def test_oracle_matches_a_member_by_the_lemma_of_an_annotation() -> None:
    """With an annotation in force, a member matches by the lemma, and by the lemma and the tag."""
    _, bare = CASES["style_check", "members-with-no-annotation"]
    assert [item["quote"] for item in of_check(bare, STOCK)] == ["follow"]
    assert bare["inactive_entries"] == 1
    _, layered = CASES["style_check", "members-by-lemma"]
    assert [(item["quote"], item["readers"]) for item in of_check(layered, STOCK)] == [
        ("follows", ["s1"]),
        ("does", ["parser"]),
        ("follow", []),
    ]
    assert layered["inactive_entries"] == 0
    _, partly = CASES["style_check", "members-by-lemma-in-one-paragraph"]
    assert [item["quote"] for item in of_check(partly, STOCK)] == ["follows", "follow"]
    assert partly["inactive_entries"] == 1
    assert partly["text"].splitlines()[-1] == (
        "1 lexicon entry with a part of speech did not apply in p02: it needs the layer syntax."
    )
