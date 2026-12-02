/-!
# Version

`lakefile.toml` holds the version of `baroco`. This module reads the version
from the text of that file.
-/

namespace Baroco

/-- Is `part` a number with no sign and no leading zero? -/
private def isVersionPart (part : String) : Bool :=
  !part.isEmpty && part.all Char.isDigit && (part == "0" || !part.startsWith "0")

/-- Is `text` three numbers with a full stop between them, such as `0.1.0`? -/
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

Only the lines before the first table header count, because a table can have
a `version` key of its own.
-/
def versionOf (config : String) : Option String :=
  (config.splitOn "\n").takeWhile (fun line => !line.startsWith "[")
    |>.findSome? versionOfLine

end Baroco
