import Baroco.Logic.Parse

/-!
# Tests for `Baroco.Logic.Parse`
-/

namespace BarocoTest.Logic.Parse

open Baroco.Logic

/-- The signature of the tests: the predicates of the worked example of the specification, a
predicate with no argument, and two constants. -/
def sig : Signature :=
  { preds := [⟨"Event", 1, "{0} is an event"⟩, ⟨"Causes", 2, "{0} caused {1}"⟩,
              ⟨"Before", 2, "{0} existed before {1}"⟩, ⟨"Rain", 0, "it rains"⟩,
              ⟨"Wet", 0, "the street is wet"⟩]
    consts := [⟨"socrates", "Socrates"⟩, ⟨"plato", "Plato"⟩]
    modals := [⟨"K", .s5, "the reader knows that {0}", "for all that the reader knows, {0}"⟩,
               ⟨"B", .kd45, "the reader believes that {0}",
                "the reader does not believe that it is not so that {0}"⟩] }

/-- The form of a text, if the text is a form. -/
def formOf (text : String) : Option Form := (parse sig text).toOption

/-- The fault of a text that is no form: its place and its message. -/
def faultOf (text : String) : Option (Nat × String) :=
  match parse sig text with
  | .ok _ => none
  | .error fault => some (fault.place, fault.message)

/-- A predicate with no argument, by its number in the signature. -/
def letter (p : Nat) : Form := .atom p []

/-! ## Tokens -/

/-- The tokens of a text with their places, if each character is a part of a form. -/
def tokens (text : String) : Option (List (Tok × Nat)) :=
  (lex text).toOption.map (·.map fun token => (token.tok, token.place))

/-- The fault of a text with a character that is no part of a form. -/
def badChar (text : String) : Option (Nat × String) :=
  match lex text with
  | .ok _ => none
  | .error fault => some (fault.place, fault.message)

-- A name is a letter and then letters, digits and `_`. A word of the language is no name.
#guard (tokens "all x1. Event(x_1)").map (·.map (·.1)) =
  some [.word "all", .name "x1", .mark ".", .name "Event", .mark "(", .name "x_1", .mark ")"]
-- A mark of more than one character is one token, and each token has its place.
#guard tokens "a<->b -> c != d" =
  some [(.name "a", 0), (.mark "<->", 1), (.name "b", 4), (.mark "->", 6), (.name "c", 9),
        (.mark "!=", 11), (.name "d", 14)]
#guard (tokens " ~(p|q)&r,\ts=t[K] ").map (·.map (·.1)) =
  some [.mark "~", .mark "(", .name "p", .mark "|", .name "q", .mark ")", .mark "&", .name "r",
        .mark ",", .name "s", .mark "=", .name "t", .mark "[", .name "K", .mark "]"]
#guard tokens "" = some [] && tokens "  \n " = some []
-- A name at the end of a text has its place.
#guard tokens "p & exists" = some [(.name "p", 0), (.mark "&", 2), (.name "exists", 4)]
-- A character that is no part of a form is a fault at its place. A digit starts no name.
#guard badChar "Event(x) # y" = some (9, "The character \"#\" is no part of a form.")
#guard badChar "p - q" = some (2, "The character \"-\" is no part of a form.")
#guard badChar "1x" = some (0, "The character \"1\" is no part of a form.")
#guard badChar "é" = some (0, "The character \"é\" is no part of a form.")
#guard badChar "all x. Event(x)" = none

-- A name of the language: a symbol of a signature is such a name.
#guard isName "Causes" && isName "x_1" && isName "a"
#guard !isName "" && !isName "1x" && !isName "_x" && !isName "a-b" && !isName "é"
#guard keywords.all (!isName ·)

/-! ## The forms of the worked example -/

-- `P1`: each event has some cause.
#guard formOf "all e. Event(e) -> ex c. Causes(c, e)" =
  some (.all (.imp (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 1]))))
-- The other reading of `P1`, and `C1`: one thing caused each event.
#guard formOf "ex c. all e. Event(e) -> Causes(c, e)" =
  some (.ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0]))))
-- `P2`: what caused each event existed before each other thing.
#guard formOf "all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)" =
  some (.all (.imp (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))
    (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0])))))
-- `C2`: one thing existed before each other thing.
#guard formOf "ex x. all y. y != x -> Before(x, y)" =
  some (.ex (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0]))))
-- The form of a text is closed, and it fits the signature.
#guard ["all e. Event(e) -> ex c. Causes(c, e)", "Rain -> Wet", "socrates = plato",
        "all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)"].all
  fun text => (formOf text).any fun form => form.isClosed && form.fits sig

/-! ## The grammar -/

-- `&` binds more than `|`, `|` more than `->`, and `->` more than `<->`.
#guard formOf "Rain & Wet | Rain" = some (.or (.and (letter 3) (letter 4)) (letter 3))
#guard formOf "Rain | Wet & Rain" = some (.or (letter 3) (.and (letter 4) (letter 3)))
#guard formOf "Rain | Wet -> Rain & Wet" =
  some (.imp (.or (letter 3) (letter 4)) (.and (letter 3) (letter 4)))
#guard formOf "Rain -> Wet <-> Wet | Rain" =
  some (.iff (.imp (letter 3) (letter 4)) (.or (letter 4) (letter 3)))
-- `&` and `|` join to the left, and `->` to the right.
#guard formOf "Rain & Wet & Rain" = some (.and (.and (letter 3) (letter 4)) (letter 3))
#guard formOf "Rain | Wet | Rain" = some (.or (.or (letter 3) (letter 4)) (letter 3))
#guard formOf "Rain -> Wet -> Rain" = some (.imp (letter 3) (.imp (letter 4) (letter 3)))
-- `~` binds most, and brackets group.
#guard formOf "~Rain & Wet" = some (.and (.not (letter 3)) (letter 4))
#guard formOf "~~(Rain & Wet)" = some (.not (.not (.and (letter 3) (letter 4))))
#guard formOf "(Rain -> Wet) -> Rain" = some (.imp (.imp (letter 3) (letter 4)) (letter 3))
#guard formOf "true -> false" = some (.imp Form.tru .fls)
-- The body of a quantifier goes as far to the right as it can.
#guard formOf "Rain & all x. Event(x) -> Wet" =
  some (.and (letter 3) (.all (.imp (.atom 0 [.var 0]) (letter 4))))
#guard formOf "(all x. Event(x)) -> Wet" = some (.imp (.all (.atom 0 [.var 0])) (letter 4))
#guard formOf "~ex x. Event(x) & Rain" = some (.not (.ex (.and (.atom 0 [.var 0]) (letter 3))))
-- A quantifier can bind some variables: the first one has the outermost quantifier.
#guard formOf "all x, y. Causes(x, y)" = some (.all (.all (.atom 1 [.var 1, .var 0])))
#guard formOf "all x. all y. Causes(x, y)" = formOf "all x, y. Causes(x, y)"
#guard formOf "ex x, y, z. Causes(x, z) & Before(y, x)" =
  some (.ex (.ex (.ex (.and (.atom 1 [.var 2, .var 0]) (.atom 2 [.var 1, .var 2])))))
-- A variable of an inner quantifier hides the variable with the same name around it.
#guard formOf "all x. Event(x) & ex x. Causes(x, x)" =
  some (.all (.and (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 0]))))
-- The name of a variable does not change the form.
#guard formOf "all a. ex b. Causes(b, a)" = formOf "all e. ex c. Causes(c, e)"

/-! ## Terms -/

-- A name that no quantifier binds is a constant of the signature.
#guard formOf "Event(socrates) & socrates != plato" =
  some (.and (.atom 0 [.const 0]) (Form.ne (.const 0) (.const 1)))
#guard formOf "all x. x = plato -> Causes(x, socrates)" =
  some (.all (.imp (.eq (.var 0) (.const 1)) (.atom 1 [.var 0, .const 0])))
-- A variable hides a constant with the same name.
#guard formOf "all plato. Event(plato)" = some (.all (.atom 0 [.var 0]))

/-! ## Modal operators -/

-- The parser reads the modal operators. A name is the name of a modality of the signature,
-- and an operator with no name has the first modality.
#guard formOf "box Rain -> dia Wet" = some (.imp (.box 0 (letter 3)) (.dia 0 (letter 4)))
#guard formOf "box[K] ~dia[B] Rain" = some (.box 0 (.not (.dia 1 (letter 3))))
#guard formOf "box[B] box[K] Rain" = some (.box 1 (.box 0 (letter 3)))
#guard (formOf "all x. box Event(x)").any (·.isModal)
#guard (formOf "box[B] dia Rain").map (·.modalities) = some [1, 0]
#guard faultOf "box[O] Rain" = some (4, "The signature has no modality \"O\".")
-- A signature with no modality has no modal form.
#guard (parse { sig with modals := [] } "Rain & dia Wet").toOption = none
#guard (match parse { sig with modals := [] } "Rain & dia Wet" with
  | .error fault => fault.place == 7 && fault.message == "The signature has no modality."
  | .ok _ => false)
#guard faultOf "box[ Rain" = some (9, "The form ends where a closing square bracket must come.")
#guard faultOf "box[] Rain" = some (4, "The form has \"]\" where the name of a modality must come.")

/-! ## Faults -/

-- A name of a term is a variable of a quantifier around it, or a constant.
#guard faultOf "all e. Causes(c, e)" =
  some (14, "The name \"c\" is no variable of a quantifier around it and no constant of the " ++
    "signature.")
#guard faultOf "(all x. Event(x)) & Event(x)" =
  some (26, "The name \"x\" is no variable of a quantifier around it and no constant of the " ++
    "signature.")
#guard (faultOf "x = socrates").map (·.1) = some 0
-- A predicate has the number of arguments of the signature.
#guard faultOf "Causes(socrates)" =
  some (0, "The predicate \"Causes\" has 2 arguments in the signature, and 1 here.")
#guard faultOf "all x. Event(x, x)" =
  some (7, "The predicate \"Event\" has 1 argument in the signature, and 2 here.")
#guard faultOf "Rain(plato)" =
  some (0, "The predicate \"Rain\" has 0 arguments in the signature, and 1 here.")
#guard faultOf "Event & Rain" =
  some (0, "The predicate \"Event\" has 1 argument in the signature, and 0 here.")
#guard faultOf "Snow -> Wet" = some (0, "The signature has no predicate \"Snow\".")
#guard faultOf "all x. socrates(x)" = some (7, "The signature has no predicate \"socrates\".")
-- A part of the grammar is absent.
#guard faultOf "" = some (0, "The form ends where a form must come.")
#guard faultOf "Rain ->" = some (7, "The form ends where a form must come.")
#guard faultOf "Rain & | Wet" = some (7, "The form has \"|\" where a form must come.")
#guard faultOf "(Rain & Wet" = some (11, "The form ends where a closing bracket must come.")
#guard faultOf "all . Rain" = some (4, "The form has \".\" where the name of a variable must come.")
#guard faultOf "all x Rain" = some (6, "The form has \"Rain\" where a comma or a full stop must come.")
#guard faultOf "all x, . Rain" =
  some (7, "The form has \".\" where the name of a variable must come.")
#guard faultOf "Causes(socrates plato)" =
  some (16, "The form has \"plato\" where a comma or a closing bracket must come.")
#guard faultOf "Causes(socrates," = some (16, "The form ends where the name of a term must come.")
#guard faultOf "Event()" = some (6, "The form has \")\" where the name of a term must come.")
#guard faultOf "socrates = " = some (11, "The form ends where the name of a term must come.")
#guard faultOf "all x. x != (x)" = some (12, "The form has \"(\" where the name of a term must come.")
#guard faultOf "all all. Rain" = some (4, "The form has \"all\" where the name of a variable must come.")
-- A quantifier binds a variable one time.
#guard faultOf "Rain & all x, y, x. Causes(x, y)" =
  some (7, "The quantifier binds one variable two times.")
-- The text has more characters after the form. The operator `<->` joins two forms only.
#guard faultOf "Rain Wet" =
  some (5, "The form ends before this place, and the text has more characters.")
#guard faultOf "Rain) & Wet" =
  some (4, "The form ends before this place, and the text has more characters.")
#guard faultOf "Rain <-> Wet <-> Rain" =
  some (13, "The form ends before this place, and the text has more characters.")
#guard faultOf "Rain $ Wet" = some (5, "The character \"$\" is no part of a form.")
-- A character that is no part of a form comes before each other fault.
#guard faultOf "Snow(x) # y" = some (8, "The character \"#\" is no part of a form.")

/-! ## Long forms -/

/-- A text with `count` conjuncts. -/
def conjunction (count : Nat) : String := " & ".intercalate (List.replicate count "Rain")

/-- A text with `count` brackets around a letter, and `count` signs of negation before it. -/
def nested (count : Nat) : String :=
  String.ofList (List.replicate count '~' ++ List.replicate count '(') ++ "Rain" ++
    String.ofList (List.replicate count ')')

-- The parser has enough steps for a long form and for a deep form.
#guard ((formOf (conjunction 200)).map (·.size)) = some 399
#guard ((formOf (nested 120)).map (·.size)) = some 121
#guard ((formOf ("all x. " ++ " -> ".intercalate (List.replicate 150 "Event(x)"))).map (·.size)) =
  some 300

/-! ## The kernel evaluates the parser -/

example : formOf "ex x. all y. y != x -> Before(x, y)" =
    some (.ex (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0])))) := by
  decide +kernel
example : faultOf "Snow -> Wet" = some (0, "The signature has no predicate \"Snow\".") := by
  decide +kernel

end BarocoTest.Logic.Parse
