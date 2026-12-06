/-!
# Document ids and handles

A document id is a name followed by the first four characters of the SHA-256 of the
document's first source version, such as `essay-3f9a`. A handle names one version of a
document, such as `essay-3f9a@v002`. The server mints handles, and a client passes them back
as ordinary arguments.

An id contains only lower-case ASCII letters, digits and single hyphens, so it is safe to use
as a directory name.
-/

namespace Baroco.Wire

/-- Maximum length of the name that a document id takes from a title. -/
def nameLimit : Nat := 40

/-- Whether a name keeps the character `c`: a lower-case ASCII letter or a digit. -/
private def isNameChar (c : Char) : Bool := c.isLower || c.isDigit

/-- Splits a title into words: its runs of ASCII letters and digits, lower-cased. `open` holds
the current word, last character first. -/
private def nameWords («open» : List Char) : List Char → List (List Char)
  | [] => if «open».isEmpty then [] else [«open».reverse]
  | c :: rest =>
    if isNameChar c.toLower then nameWords (c.toLower :: «open») rest
    else if «open».isEmpty then nameWords [] rest
    else «open».reverse :: nameWords [] rest

/-- The name derived from a title: its words joined by hyphens and cut to `nameLimit`
characters, with no trailing hyphen, or `doc` if the title has no words. -/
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
  /-- The document id. -/
  doc : String
  /-- The version number, counting from 1. -/
  version : Nat
  deriving DecidableEq, Repr

/-- The digits of a version number, padded with zeros to at least three. -/
private def versionDigits (version : Nat) : String :=
  let digits := toString version
  String.ofList (List.replicate (3 - digits.length) '0') ++ digits

/-- Renders a handle as the document id, `@v` and the version number. -/
def Handle.toString (handle : Handle) : String :=
  s!"{handle.doc}@v{versionDigits handle.version}"

instance : ToString Handle := ⟨Handle.toString⟩

/-- Whether `text` is a document id: words of lower-case ASCII letters and digits joined by
single hyphens, where the last word is four hexadecimal digits. -/
private def isDocId (text : String) : Bool :=
  match (text.splitOn "-").reverse with
  | hex :: name :: more =>
    hex.length == 4 && hex.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
    (name :: more).all fun word => !word.isEmpty && word.all isNameChar
  | _ => false

/-- Parses the text of a handle. Only the canonical text that `Handle.toString` produces is
accepted. -/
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
