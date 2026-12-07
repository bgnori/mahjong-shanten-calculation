module

public import Lean
public import Shanten.Experimental.IncrementalSuitDP
public import Shanten.Experimental.CachedSuitDP
public import Shanten.Capacity.SevenPairsAndThirteenOrphans
public import MahjongDomain.Tile37

@[expose] public section

namespace Shanten.Experimental.SnapshotJson

open Lean MahjongDomain Shanten Shanten.Capacity

def parseTile (code : Nat) : Except String Tile :=
  if h : code < 37 then .ok (Tile37.ofIndex ⟨code, h⟩).normalized
  else .error s!"tile code {code} outside 0..36"

def parseMeld (value : Json) : Except String FixedMeld := do
  let kind ← value.getObjValAs? String "call_kind"
  let codes ← value.getObjValAs? (Array Nat) "tile37_codes"
  let tiles ← codes.toList.mapM parseTile
  let some first := tiles.head?
    | throw "empty meld"
  let first := tiles.foldl
    (fun lowest tile => if tile.index.val < lowest.index.val then tile else lowest) first
  let meld ← match kind with
    | "chi" =>
        match first with
        | .suited suit rank =>
            if h : rank.val < 7 then
              pure (.meld (.shuntsu ⟨suit, ⟨rank.val, h⟩⟩))
            else throw "invalid chi start"
        | .honor _ => throw "chi starts with honor"
    | "pon" => pure (.meld (.koutsu first))
    | "closed_kan" | "open_kan" | "added_kan" => pure (.kan first)
    | _ => throw s!"unsupported meld kind {kind}"
  if decide (Multiset.ofList tiles = meld.tiles) then pure meld
  else throw "invalid meld composition"

def parseRequest (value : Json) : Except String (List FixedMeld × Shanten.Hand) := do
  let codes ← value.getObjValAs? (Array Nat) "standing_tile37_codes"
  let melds ← value.getObjValAs? (Array Json) "fixed_melds"
  let meldCodes ← melds.mapM fun meld => meld.getObjValAs? (Array Nat) "tile37_codes"
  let mut counts := Array.replicate 37 0
  for code in codes ++ meldCodes.flatten do
    let _ ← parseTile code
    let next := counts[code]! + 1
    let capacity := if code == 0 || code == 10 || code == 20 then 1
      else if code == 5 || code == 15 || code == 25 then 3 else 4
    if next > capacity then throw s!"tile37 code {code} exceeds physical capacity"
    counts := counts.set! code next
  let standing ← codes.toList.mapM parseTile
  let fixed ← melds.toList.mapM parseMeld
  let hand : Shanten.Hand := { counts := TileCounts.ofList standing, fixedMelds := fixed.length }
  if fixed.length > 4 || !(standing.length + 3 * fixed.length == 13 ||
      standing.length + 3 * fixed.length == 14) then
    throw "invalid hand size"
  if !(Tile.all.all fun tile => hand.counts tile + (fixedTiles fixed).count tile <= 4) then
    throw "invalid tile capacity"
  return (fixed, hand)

def resultJson (mentsuResult : Option Int) (hand : Shanten.Hand) : Except String Json := do
  let some mentsu := mentsuResult
    | throw "no capacity-valid mentsu target"
  let seven := sevenPairsSearch hand
  let orphans := thirteenOrphansSearch hand
  return Json.mkObj [
    ("mentsu_hand_shanten", toJson mentsu),
    ("seven_pairs_applicable", toJson seven.isSome),
    ("seven_pairs_shanten", match seven with | some n => toJson n | none => Json.null),
    ("thirteen_orphans_applicable", toJson orphans.isSome),
    ("thirteen_orphans_shanten", match orphans with | some n => toJson n | none => Json.null)
  ]

def evaluate (algorithm : String) (value : Json) : Except String Json := do
  if algorithm != "incremental" && algorithm != "suit" && algorithm != "cached-suit" &&
      algorithm != "cached-suit-contract" then
    throw s!"unknown algorithm: {algorithm}"
  let snapshots ← value.getObjValAs? (Array Json) "snapshots"
  let mut results := #[]
  let mut cache : Shanten.Experimental.CachedSuitDP.Cache := {}
  for request in snapshots do
    let (fixed, hand) ← parseRequest request
    let mentsuResult ← if algorithm == "cached-suit" || algorithm == "cached-suit-contract" then do
      let (nextCache, result) := Shanten.Experimental.CachedSuitDP.minimumSearch cache fixed hand
      cache := nextCache
      pure result
    else if algorithm == "suit" then
      pure (Shanten.Experimental.SuitDP.minimumSearch fixed hand)
    else
      pure (Shanten.Experimental.IncrementalSuitDP.minimumSearch fixed hand)
    results := results.push (← resultJson mentsuResult hand)
  if algorithm == "cached-suit" then
    return Json.mkObj [
      ("snapshots", Json.arr results),
      ("cache", Json.mkObj [
        ("hits", toJson cache.hits),
        ("misses", toJson cache.misses),
        ("entries", toJson cache.entries.size)
      ])
    ]
  if algorithm == "cached-suit-contract" then
    return Json.mkObj [
      ("contract_version", toJson ("aka37-shanten/v2" : String)),
      ("snapshots", Json.arr results)
    ]
  return Json.mkObj [("snapshots", Json.arr results)]

end Shanten.Experimental.SnapshotJson
