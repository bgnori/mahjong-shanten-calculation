import Shanten.Experimental.SnapshotJson

def evaluate (input : String) : Except String Lean.Json :=
  Lean.Json.parse input >>=
    Shanten.Experimental.SnapshotJson.evaluate "cached-suit-contract"

def main (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  if args == ["--jsonl"] then
    let stdout ← IO.getStdout
    repeat
      let input ← stdin.getLine
      if input.isEmpty then break
      match evaluate input with
      | .ok result =>
          stdout.putStrLn result.compress
          stdout.flush
      | .error error =>
          IO.eprintln s!"hand snapshot shanten calculation failed: {error}"
          return 1
    return 0
  else if args.isEmpty then
    match evaluate (← stdin.readToEnd) with
    | .ok result =>
        IO.println result.compress
        return 0
    | .error error =>
        IO.eprintln s!"hand snapshot shanten calculation failed: {error}"
        return 1
  else
    IO.eprintln "hand snapshot shanten calculation accepts only --jsonl"
    return 1
