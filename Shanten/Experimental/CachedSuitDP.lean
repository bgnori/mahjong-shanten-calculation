module

public import Shanten.Experimental.SuitDP

@[expose] public section

/-! Experimental per-batch memoization of complete suit-local results. -/

namespace Shanten.Experimental.CachedSuitDP

open MahjongDomain Shanten.Capacity Shanten.Experimental.SuitDP

structure Key where
  held : List Nat
  occupied : List Nat
  sequences : Bool
  maxMelds : Nat
  deriving BEq, Hashable

structure Cache where
  entries : Std.HashMap Key (Array (Option Nat)) := {}
  hits : Nat := 0
  misses : Nat := 0

def localCostsCached (cache : Cache) (hand : Hand) (occupied : Multiset Tile)
    (tiles : List Tile) (sequences : Bool) (maxMelds : Nat) :
    Cache × Array (Option Nat) := Id.run do
  let key : Key :=
    ⟨tiles.map hand.counts, tiles.map occupied.count, sequences, maxMelds⟩
  if let some costs := cache.entries[key]? then
    return ({ cache with hits := cache.hits + 1 }, costs)
  let costs := localCosts hand occupied tiles sequences maxMelds
  return ({ cache with entries := cache.entries.insert key costs,
                       misses := cache.misses + 1 }, costs)

/-- Experimental: requires valid input and has no specification-equivalence proof yet. -/
def minimumSearch (cache : Cache) (fixed : List FixedMeld) (hand : Hand) :
    Cache × Option Int := Id.run do
  let maxMelds := 4 - hand.fixedMelds
  let occupied := fixedTiles fixed
  let mut cache := cache
  let mut total : Array (Option Nat) := Array.replicate 10 none
  total := total.set! 0 (some 0)
  for suit in Suit.all do
    let tiles := List.ofFn fun rank : Rank => Tile.suited suit rank
    let (nextCache, costs) := localCostsCached cache hand occupied tiles true maxMelds
    cache := nextCache
    total := combine total costs maxMelds
  let honors := List.ofFn fun rank : Honor => Tile.honor rank
  let (nextCache, costs) := localCostsCached cache hand occupied honors false maxMelds
  total := combine total costs maxMelds
  return (nextCache, (total[maxMelds * 2 + 1]!).map fun missing => (missing : Int) - 1)

end Shanten.Experimental.CachedSuitDP
