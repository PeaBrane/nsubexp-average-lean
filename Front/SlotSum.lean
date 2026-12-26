import Front.SlotEval

namespace Front
open Cslib.Circuits SumsOfProducts

/-- The sum for a row and fixed surplus, in terms of actual machine outputs.
This is a pointwise identity. It does not prescribe a loop over all pairs
of points and terms, which would exceed the time budget. -/
theorem slot_sum {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1)
    (off : ℕ) (w : List Bool) (r : RowIndex C) (u : Extra p) (x : Words p) :
    chunkValue h C (unpack C off w) r u x =
      ∑ j : ChunkTerm (blockCount p), ∏ i : Fin (blockCount p),
        (signedInt (evaluateSlot (tableInput C off w) (factorSlot h C r u j i x)) :
          ZMod (modulus C (blockCount p))) := by
  rw [chunkFactor_eq]
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  exact (evaluateReply_eq h C r off w u j i x).symm

end Front
