import Front.SquareFactor
import Front.FullTree

/-! Explicit factors for the contribution at a fixed row and surplus assignment. -/
namespace Front
open Cslib.Circuits SumsOfProducts

variable {p m : ℕ} (h : Fits p) (C : Circuit Boolean.signature p m)
  (T : WireTables C (layoutAt p)) (r : RowIndex C) (u : Extra p)

def chunkFactor (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p))
    (w : Words p) : ZMod (modulus C (blockCount p)) :=
  slicedFactor h C T r j i ((wordEquiv h.words).symm (w,u))

theorem chunkFactor_eq (w : Words p) :
    chunkValue h C T r u w = ∑ j, ∏ i, chunkFactor h C T r u j i w := by
  rw [chunkValue, ← slicedFactor_eq h C T r, Int.cast_sum]
  simp only [chunkFactor, Int.cast_prod]

theorem chunkFactor_omits (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p)) :
    Omits i Finset.univ (chunkFactor h C T r u j i) := by
  intro x y same
  have away : ∀ k, k ≠ i → x k = y k :=
    fun k ne => funext fun t => same k t (.inl ne)
  have raw := word_agree h.words u i x y away
  apply congrArg (fun a : ℤ => (a : ZMod (modulus C (blockCount p))))
  exact (squareFactor_ignores h C T r j.2 i)
    (split_agree (L := wordLen p) h.fit j.1 i _ _ raw)

theorem chunk_presented :
    Presented (ChunkTerm (blockCount p)) (wordLen p) (chunkValue h C T r u) := by
  refine ⟨chunkFactor h C T r u, ?_, chunkFactor_eq h C T r u⟩
  exact fun j => ⟨Finset.univ, by simp, chunkFactor_omits h C T r u j⟩

theorem chunk_tree_explicit : Tree (Nat.log 2 p / 64) (chunkValue h C T r u) := by
  have room : 2^14 * blockCount p ^ 11 * termWidth (blockCount p) ≤ wordLen p :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (2 : ℕ)^14 ≤ 2^16))
      (termWidth_bound h.large)).trans h.room
  exact Presented.tree _ (chunk_presented h C T r u) (Fintype.card_fin _) (chunkTerm_size _)
    (by unfold termWidth; omega) room

end Front
