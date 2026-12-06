/-!
# Version

The version of `baroco` lives in `lakefile.toml`. This module reads it from
the text of that file.
-/

namespace Baroco

/-- Whether `part` is a number with no sign and no leading zero. -/
private def isVersionPart (part : String) : Bool :=
  !part.isEmpty && part.all Char.isDigit && (part == "0" || !part.startsWith "0")

/-- Whether `text` is three numbers separated by full stops, such as `0.1.0`. -/
def isVersion (text : String) : Bool :=
  match text.splitOn "." with
  | [major, minor, patch] => [major, minor, patch].all isVersionPart
  | _ => false

/-- The version on one line of a Lake configuration, if the line is `version = "<version>"`. -/
private def versionOfLine (line : String) : Option String :=
  match line.trimAscii.toString.splitOn "\"" with
  | ["version = ", version, ""] => if isVersion version then some version else none
  | _ => none

/--
The package version in the text of a Lake configuration file.

Only lines before the first table header count, because a table can have a
`version` key of its own.
-/
def versionOf (config : String) : Option String :=
  (config.splitOn "\n").takeWhile (fun line => !line.startsWith "[")
    |>.findSome? versionOfLine

end Baroco
