/-!
# Document ids and handles

A document id is a name and the first four characters of the SHA-256 of the
first version of the source, such as `essay-3f9a`. A handle names one version
of a document, such as `essay-3f9a@v002`. The server mints handles, and a
client passes them back as ordinary arguments.

An id has only lower-case ASCII letters, digits and single hyphens, so it is
safe as the name of a directory.
-/

namespace Baroco.Wire

/-- The longest name that a document id takes from a title. -/
def nameLimit : Nat := 40

/-- Is `c` a character that a name keeps: a lower-case ASCII letter or a digit? -/
private def isNameChar (c : Char) : Bool := c.isLower || c.isDigit

/-- The words of a title: its runs of ASCII letters and digits, in lower case. `open` holds
the current word, last character first. -/
private def nameWords («open» : List Char) : List Char → List (List Char)
  | [] => if «open».isEmpty then [] else [«open».reverse]
  | c :: rest =>
    if isNameChar c.toLower then nameWords (c.toLower :: «open») rest
    else if «open».isEmpty then nameWords [] rest
    else «open».reverse :: nameWords [] rest

/-- The name for a title: its words with hyphens between them, cut to `nameLimit`
characters, or `doc` if the title has no word. -/
def docName (title : Option String) : String :=
  let joined := (nameWords [] ((title.getD "").toList)).intersperse ['-'] |>.flatten
  let cut := (joined.take nameLimit).reverse.dropWhile (· == '-') |>.reverse
  if cut.isEmpty then "doc" else String.ofList cut

/-- The id of a document with the title `title`, where `sha` is the SHA-256 of the first
version of its source. -/
def docId (title : Option String) (sha : String) : String :=
  s!"{docName title}-{String.ofList (sha.toList.take 4)}"

/-- A handle: one version of a document. -/
structure Handle where
  /-- The id of the document. -/
  doc : String
  /-- The number of the version. The first version has the number 1. -/
  version : Nat
  deriving DecidableEq, Repr

/-- The digits of a version number, three at least. -/
private def versionDigits (version : Nat) : String :=
  let digits := toString version
  String.ofList (List.replicate (3 - digits.length) '0') ++ digits

/-- The text of a handle: the document id, `@v` and the version. -/
def Handle.toString (handle : Handle) : String :=
  s!"{handle.doc}@v{versionDigits handle.version}"

instance : ToString Handle := ⟨Handle.toString⟩

/-- Is `text` a document id: words of lower-case ASCII letters and digits with single
hyphens between them, where the last word is four hexadecimal digits? -/
private def isDocId (text : String) : Bool :=
  match (text.splitOn "-").reverse with
  | hex :: name :: more =>
    hex.length == 4 && hex.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
    (name :: more).all fun word => !word.isEmpty && word.all isNameChar
  | _ => false

/-- The handle with the text `text`, if `text` is the text of a handle. -/
def Handle.parse (text : String) : Option Handle :=
  match text.splitOn "@v" with
  | [doc, digits] =>
    match digits.toNat? with
    | some version =>
      let handle : Handle := { doc, version }
      if isDocId doc && version > 0 && handle.toString == text then some handle else none
    | none => none
  | _ => none

end Baroco.Wire
