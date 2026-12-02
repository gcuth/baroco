import Baroco.Command
import Baroco.Command.DocOpen
import Baroco.Command.FindingSet
import Baroco.Command.Guide
import Baroco.Command.Report
import Baroco.Command.StyleCheck
import Baroco.Command.Words
import Baroco.Lexicon.Lex
import Baroco.Report.Finding
import Baroco.Report.Render
import Baroco.Report.Source
import Baroco.Report.Waiver
import Baroco.Sort
import Baroco.Source.Align
import Baroco.Source.Block
import Baroco.Source.Bytes
import Baroco.Source.Cover
import Baroco.Source.Inline
import Baroco.Source.Line
import Baroco.Source.Nfc
import Baroco.Source.NfcData
import Baroco.Source.Runs
import Baroco.Source.Sentence
import Baroco.Source.Token
import Baroco.Style.Citation
import Baroco.Style.Duplicate
import Baroco.Style.Estimative
import Baroco.Style.Lexical
import Baroco.Style.Markup
import Baroco.Style.Pack
import Baroco.Style.Pack.Estimative
import Baroco.Style.Pack.Format
import Baroco.Style.Pack.Scholarly
import Baroco.Style.Pack.Tropes
import Baroco.Style.Pattern
import Baroco.Style.Rule
import Baroco.Style.Sentences
import Baroco.Version
import Baroco.Wire.Blocks
import Baroco.Wire.Cli
import Baroco.Wire.Decode
import Baroco.Wire.Document
import Baroco.Wire.Envelope
import Baroco.Wire.Finding
import Baroco.Wire.Handle
import Baroco.Wire.Lexicon
import Baroco.Wire.Log
import Baroco.Wire.Report
import Baroco.Wire.Sha256
import Baroco.Wire.Style
import Baroco.Wire.Words

/-!
# Baroco

A checker for argumentative prose. This module is the root of the library.
-/
