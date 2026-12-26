import Front.RecordSize
import Front.SmallCore

namespace Front
open Cslib.Circuits SumsOfProducts

abbrev CoreSchedule (p : ℕ) :=
  Schedule (Nat.log 2 p / 64) (Fin (blockCount p)) (Fin (coreLen p))
    (ChunkTerm (blockCount p)) (fun _ => Finset.univ)

abbrev Fixing (p : ℕ) := Extra p × RestWords p

variable {p : ℕ} (tree : CoreSchedule p) (h : Fits p)

theorem coreSchedule_exists (h : Fits p) : Nonempty (CoreSchedule p) := by
  have room : 2^14 * blockCount p ^ 11 * termWidth (blockCount p) ≤ coreLen p :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (2 : ℕ)^14 ≤ 2^16))
      (termWidth_bound h.large)
  exact schedule_exists _ _ (Fintype.card_fin _) (chunkTerm_size _)
    (by unfold termWidth; omega) (fun _ => by simp) room

theorem core_inputs (tree : CoreSchedule p) (h : Fits p) :
    Fintype.card (Fixing p) * tree.inputs ≤ blockCount p ^ 3 * 2 ^ shaved p := by
  have bound := tree.inputs_le
  rw [tree.entries_eq _ le_rfl, Nat.card_eq_fintype_card] at bound
  refine (Nat.mul_le_mul_left (Fintype.card (Fixing p)) bound).trans ?_
  rw [← core_volume h]
  change Fintype.card (Fixing p) * (5 ^ _ * Fintype.card (CoreWords p)) ≤ _
  rw [mul_left_comm]
  exact Nat.mul_le_mul_right _ (tree_cost (Nat.log 2 p / 64))

variable (C : Circuit Boolean.signature p 1) (r : RowIndex C) (u : Fixing p)

def coreSlot (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p)) (x : CoreWords p) :=
  factorSlot h C r u.1 j i ((coreSplit h).symm (x,u.2))

def coreReads : tree.network.Key → ReadProduct FactorSlot :=
  tree.requests (coreSlot h C r u)

theorem coreReads_length (k : tree.network.Key) :
    (coreReads tree h C r u k).slots.length ≤ blockCount p :=
  (tree.requests_match (coreSlot h C r u) (fun _ => (0 : ℤ)) k).1

theorem coreReads_width (off : ℕ) (w : List Bool) (k : tree.network.Key) :
    ∀ s ∈ (coreReads tree h C r u k).slots,
      (encSlot s).length ≤ 32 * (tableWidth (tableInput C off w) + 2) :=
  tree.requests_all (coreSlot h C r u) _ (fun j i z =>
    factorSlot_width h C off w r u.1 j i ((coreSplit h).symm (z,u.2))) k

variable (off : ℕ) (w : List Bool)

def coreValue : CoreWords p → ZMod (modulus C (blockCount p)) :=
  fun x => chunkValue h C (unpack C off w) r u.1 ((coreSplit h).symm (x,u.2))

def rebuildCore : CoreWords p → ZMod (modulus C (blockCount p)) :=
  tree.network.restore fun k => (coreReads tree h C r u k).eval
    (fun s => (signedInt (evaluateSlot (tableInput C off w) s) : ZMod (modulus C (blockCount p))))

theorem rebuildCore_eq :
    rebuildCore tree h C r u off w = coreValue h C r u off w := by
  unfold rebuildCore coreReads
  rw [Schedule.restore_requests]
  let g := fun (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p)) (x : CoreWords p) =>
    chunkFactor h C (unpack C off w) r u.1 j i ((coreSplit h).symm (x,u.2))
  have eq : (fun j i x =>
      (signedInt (evaluateSlot (tableInput C off w) (coreSlot h C r u j i x)) :
        ZMod (modulus C (blockCount p)))) = g :=
    funext fun j => funext fun i => funext fun x =>
      evaluateReply_eq h C r off w u.1 j i ((coreSplit h).symm (x,u.2))
  have hidden : ∀ j i, Omits i Finset.univ (g j i) := by
    intro j i x y same
    apply chunkFactor_omits h C (unpack C off w) r u.1 j i
    intro k t ht
    have ne : k ≠ i := ht.resolve_right (by simp)
    have hk : x k = y k := funext fun a => same k a (.inl ne)
    change Sum.elim (x k) (u.2 k) _ = Sum.elim (y k) (u.2 k) _
    rw [hk]
  rw [eq, tree.run_eq g hidden]
  exact funext fun x => (chunkFactor_eq h C (unpack C off w) r u.1
    ((coreSplit h).symm (x,u.2))).symm

theorem core_sum :
    ∑ t, ∑ v, ∑ x, coreValue h C t v off w x =
      ∑ t, ∑ a, ∑ x, chunkValue h C (unpack C off w) t a x := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have reindex := (coreSplit h).symm.sum_comp (chunkValue h C (unpack C off w) t a)
  rw [Fintype.sum_prod_type] at reindex
  rw [Finset.sum_comm]
  exact reindex

end Front
