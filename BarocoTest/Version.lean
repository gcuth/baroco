import Baroco.Version

/-!
# Tests for `Baroco.Version`
-/

namespace BarocoTest.Version

open Baroco

-- `versionOf` reads the package version of a Lake configuration.
#guard versionOf "name = \"x\"\nversion = \"1.2.3\"\n" = some "1.2.3"
#guard versionOf "version = \"0.10.0\"" = some "0.10.0"
#guard versionOf "version = \"0.1.0\"\r\n" = some "0.1.0"

-- A text with no version line has no version.
#guard versionOf "" = none
#guard versionOf "name = \"x\"\n" = none

-- A version line inside a table is not the package version.
#guard versionOf "name = \"x\"\n[[require]]\nversion = \"1.2.3\"\n" = none

-- A value that is not three plain numbers is not a version.
#guard versionOf "version = \"1.2\"" = none
#guard versionOf "version = \"1.2.x\"" = none
#guard versionOf "version = \"01.2.3\"" = none
#guard versionOf "version = \"1.2.3-rc1\"" = none
#guard versionOf "version = \"1..3\"" = none

end BarocoTest.Version
