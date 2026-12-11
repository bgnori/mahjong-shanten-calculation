module

public import Shanten.Experimental.CachedSuitDP
public import Shanten.Capacity.SevenPairsAndThirteenOrphans

@[expose] public section

namespace Shanten.SnapshotSearch

open Shanten.Capacity

/-- A missing value means that the corresponding shape has no result. -/
structure Values where
  mentsu : Option Int
  sevenPairs : Option Int
  thirteenOrphans : Option Int

def Values.ofMentsu (mentsu : Option Int) (hand : Hand) : Values :=
  ⟨mentsu, sevenPairsSearch hand, thirteenOrphansSearch hand⟩

abbrev Cache := Experimental.CachedSuitDP.Cache

/-- Evaluate a validated snapshot in-process. Start with an empty cache for each match;
    reuse only the cache returned by earlier calls in that match. -/
def evaluate (cache : Cache) (fixed : List FixedMeld) (hand : Hand) : Cache × Values :=
  let (next, mentsu) := Experimental.CachedSuitDP.minimumSearch cache fixed hand
  (next, Values.ofMentsu mentsu hand)

end Shanten.SnapshotSearch
