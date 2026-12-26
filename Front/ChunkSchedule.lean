import Front.BuildSchedule
import Front.ScheduleSize
import Front.SlotSum

namespace Front
open Cslib.Circuits SumsOfProducts

abbrev ChunkSchedule (p : ℕ) :=
  Schedule (Nat.log 2 p / 64) (Fin (blockCount p)) (Fin (wordLen p))
    (ChunkTerm (blockCount p)) (fun _ => Finset.univ)

variable {p : ℕ}

/-- The same schedule is available for every circuit and tape of a given width. -/
theorem chunkSchedule_exists (h : Fits p) : Nonempty (ChunkSchedule p) := by
  have room : 2^14 * blockCount p ^ 11 * termWidth (blockCount p) ≤ wordLen p :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (2 : ℕ)^14 ≤ 2^16))
      (termWidth_bound h.large)).trans h.room
  exact schedule_exists _ _ (Fintype.card_fin _) (chunkTerm_size _)
    (by unfold termWidth; omega) (fun _ => by simp) room

def fromSlots (h : Fits p) (C : Circuit Boolean.signature p 1) (off : ℕ)
    (w : List Bool) (r : RowIndex C) (u : Extra p) :
    Factors (Fin (blockCount p)) (Fin (wordLen p)) (ChunkTerm (blockCount p))
      (ZMod (modulus C (blockCount p))) :=
  fun j i x => signedInt (evaluateSlot (tableInput C off w) (factorSlot h C r u j i x))

theorem schedule_correct (tree : ChunkSchedule p) (h : Fits p)
    (C : Circuit Boolean.signature p 1) (off : ℕ) (w : List Bool) (r : RowIndex C) (u : Extra p) :
    tree.run (fromSlots h C off w r u) = chunkValue h C (unpack C off w) r u := by
  have raw : fromSlots h C off w r u = chunkFactor h C (unpack C off w) r u :=
    funext fun j => funext fun i => funext fun x => evaluateReply_eq h C r off w u j i x
  rw [raw, tree.run_eq _ (chunkFactor_omits h C (unpack C off w) r u)]
  exact funext fun x => (chunkFactor_eq h C (unpack C off w) r u x).symm

theorem schedule_inputs (tree : ChunkSchedule p) (h : Fits p) :
    Fintype.card (Extra p) * tree.inputs ≤ blockCount p ^ 3 * 2 ^ shaved p := by
  have bound := tree.inputs_le
  rw [tree.entries_eq _ le_rfl] at bound
  rw [Nat.card_eq_fintype_card] at bound
  have lim := (tree_cost (Nat.log 2 p / 64))
  refine (Nat.mul_le_mul_left (Fintype.card (Extra p)) bound).trans ?_
  have eq : Fintype.card (Fin (shaved p) → 𝔽₂) = 2 ^ shaved p := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← (chunk_volume h).trans eq]
  change Fintype.card (Extra p) * (5 ^ _ * Fintype.card (Words p)) ≤ _
  rw [mul_left_comm]
  exact Nat.mul_le_mul_right _ lim

end Front
