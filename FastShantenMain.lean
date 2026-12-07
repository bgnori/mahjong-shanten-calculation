import Shanten.Experimental.SnapshotJson

def main (args : List String) : IO UInt32 := do
  let algorithm := match args with
    | [value] => value
    | _ => ""
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input >>= Shanten.Experimental.SnapshotJson.evaluate algorithm with
  | .ok result =>
      IO.println result.compress
      return 0
  | .error error =>
      IO.eprintln s!"fast shanten experiment failed: {error}"
      return 1
