import Front.ChunkSchedule
import Front.ReadProduct

namespace Front
open Cslib.Circuits SumsOfProducts

variable {p : ℕ} (tree : ChunkSchedule p) (h : Fits p)
    (C : Circuit Boolean.signature p 1) (r : RowIndex C)

/-- Locations and masks are determined before reading any witness table bits. -/
def chunkReads (u : Extra p) : tree.network.Key → ReadProduct FactorSlot :=
  tree.requests (factorSlot h C r u)

theorem chunkReads_length (u : Extra p) (k : tree.network.Key) :
    (chunkReads tree h C r u k).slots.length ≤ blockCount p :=
  (tree.requests_match (factorSlot h C r u) (fun _ => (0 : ℤ)) k).1

/-- Actual number of four-query records for one row, counting repetitions. -/
def rowRequests : ℕ :=
  letI := tree.network.finite
  ∑ u, ∑ k, (chunkReads tree h C r u k).slots.length

theorem rowRequests_le : rowRequests tree h C r ≤ blockCount p ^ 4 * 2 ^ shaved p := by
  letI := tree.network.finite
  calc
    _ ≤ ∑ _ : Extra p, ∑ _ : tree.network.Key, blockCount p :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => chunkReads_length tree h C r u k
    _ = Fintype.card (Extra p) * tree.inputs * blockCount p := by
      rw [← tree.network_size]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, Network.size]
    _ ≤ blockCount p ^ 3 * 2 ^ shaved p * blockCount p :=
      Nat.mul_le_mul_right _ (schedule_inputs tree h)
    _ = _ := by ring

variable (off : ℕ) (w : List Bool)

def rebuildChunk (u : Extra p) : Words p → ZMod (modulus C (blockCount p)) :=
  tree.network.restore (fun k => (chunkReads tree h C r u k).eval
    (fun s => (signedInt (evaluateSlot (tableInput C off w) s) : ZMod (modulus C (blockCount p)))))

theorem rebuildChunk_eq (u : Extra p) :
    rebuildChunk tree h C r off w u = chunkValue h C (unpack C off w) r u := by
  unfold rebuildChunk chunkReads
  rw [Schedule.restore_requests]
  exact schedule_correct tree h C off w r u

theorem readSum_eq :
    ∑ t, ∑ u, ∑ x, rebuildChunk tree h C t off w u x =
      ∑ t, ∑ u, ∑ x, chunkValue h C (unpack C off w) t u x := by
  simp only [rebuildChunk_eq]

end Front
