import Shanten.Experimental.SnapshotJson

def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprintln "hand snapshot shanten calculation takes no arguments"
    return 1
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input >>=
      Shanten.Experimental.SnapshotJson.evaluate "cached-suit-contract" with
  | .ok result =>
      IO.println result.compress
      return 0
  | .error error =>
      IO.eprintln s!"hand snapshot shanten calculation failed: {error}"
      return 1
