import Jet.Trace
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Jet

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

def tagBits (S : Front.Source) (h : ℕ) : ℕ :=
  (3 * S.c + 4) * Nat.log 2 (h + 2)

def width (S : Front.Source) (h : ℕ) : ℕ :=
  (h + S.c * Nat.log 2 (h + 2)) + tagBits S h

theorem width_eq (S : Front.Source) (h : ℕ) :
    width S h = h + (4 * S.c + 4) * Nat.log 2 (h + 2) := by
  unfold width tagBits
  ring

theorem width_le (S : Front.Source) (h : ℕ) :
    width S h ≤ h + (4 * S.c + 4) * Nat.log 2 (h + 2) :=
  (width_eq S h).le

theorem tags_fit (S : Front.Source) (x : List Bool) :
    S.q x + (S.D x).size < 2 ^ tagBits S x.length := by
  let c := S.c
  let h := x.length
  let l := Nat.log 2 (h + 2)
  let v := 2 ^ ((l + 1) * (c + 1))
  have hl : 1 ≤ l := Nat.le_log_of_pow_le one_lt_two (show 2 ^ 1 ≤ h + 2 by omega)
  have hc : c ≤ c * l := Nat.le_mul_of_pos_right c hl
  have hexp : c + (l + 1) * (c + 1) + 2 ≤ (3 * c + 4) * l := by
    nlinarith
  have hh : h + 1 ≤ 2 ^ (l + 1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self one_lt_two (h + 2)).le
  have hbase : 2 ^ (l + 1) ≤ v :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hv : h ≤ v := (Nat.le_succ _).trans (hh.trans hbase)
  have hlv : l ≤ v :=
    (Nat.le_succ _).trans (Nat.lt_two_pow_self.le.trans hbase)
  have hpv : (h + 1) ^ c ≤ v := by
    unfold v
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hh c).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ _))
  have hcv : c < 2 ^ c * v :=
    Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hh' : h ≤ 2 ^ c * v := hv.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hl' : c * l ≤ 2 ^ c * v := Nat.mul_le_mul Nat.lt_two_pow_self.le hlv
  have hp' : c * (h + 1) ^ c ≤ 2 ^ c * v := Nat.mul_le_mul Nat.lt_two_pow_self.le hpv
  have hq : S.q x ≤ h + c * l := S.qbound x
  have hs : (S.D x).size ≤ c * (h + 1) ^ c + c := S.size x
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
  rw [pow_add, pow_add]
  change S.q x + (S.D x).size < 2 ^ c * v * 4
  omega

/-- Tag zero names the assignment. Subsequent tags enumerate decoder inputs,
then gates, in program order. The padded address precedes the tag. -/
def packedAt (S : Front.Source) (x : List Bool) (w : (Fin (S.r x) → Bool) → Bool)
    (y : Fin (S.width x) → Bool) : ℕ → Bool
  | 0 => w (y ∘ Fin.castLE (S.rbound x))
  | j + 1 =>
    let trace := (S.D x).program.trace interpretation (y ∘ Fin.castLE (S.qbound x))
    if hi : j < S.q x then trace (.input ⟨j, hi⟩)
    else if hg : j - S.q x < (S.D x).size then trace (.gate ⟨j - S.q x, hg⟩)
    else false

def pack (S : Front.Source) (x : List Bool) (w : (Fin (S.r x) → Bool) → Bool)
    (z : Fin (width S x.length) → Bool) : Bool :=
  packedAt S x w (z ∘ Fin.castAdd (tagBits S x.length))
    (BitString.equivFin (tagBits S x.length) (z ∘ Fin.natAdd (S.width x))).val

private theorem slice_easy (S : Front.Source) (x : List Bool)
    (w : (Fin (S.r x) → Bool) → Bool) {d n : ℕ} (hp : Easy (pack S x w) d)
    (hn : n ≤ S.width x) (t : ℕ) (ht : t < 2 ^ tagBits S x.length)
    (g : (Fin n → Bool) → Bool)
    (hg : ∀ y, packedAt S x w y t = g (y ∘ Fin.castLE hn)) :
    Easy g (d + 1) := by
  let k := tagBits S x.length
  let tag := (BitString.equivFin k).symm ⟨t, ht⟩
  let addr : Fin (S.width x) → Fin n ⊕ Bool := fun j =>
    if hj : j.val < n then .inl ⟨j.val, hj⟩ else .inr false
  let ρ : Fin (width S x.length) → Fin n ⊕ Bool :=
    Fin.append addr (fun i => Sum.inr (tag i))
  obtain ⟨C, hC, he⟩ := hp
  refine ⟨C.comp (substituteCircuit ρ),
    (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hC (depth_substituteCircuit_le ρ)), ?_⟩
  intro z
  have htag : substitute ρ z ∘ Fin.natAdd (S.width x) = tag := by
    funext i
    change substitute (Fin.append addr (fun j => Sum.inr (tag j))) z (Fin.natAdd (S.width x) i) = _
    simp only [substitute, Fin.append_right, Sum.elim_inr, id_eq]
  have haddr : (substitute ρ z ∘ Fin.castAdd k) ∘ Fin.castLE hn = z := by
    funext i
    change substitute (Fin.append addr (fun j => Sum.inr (tag j))) z (Fin.castAdd k (Fin.castLE hn i)) = _
    simp only [substitute, Fin.append_left, addr,
      Fin.val_castLE, dif_pos i.isLt, Sum.elim_inl, Fin.eta]
  rw [Circuit.eval_comp, eval_substituteCircuit ρ z, he, pack, htag]
  change packedAt S x w (substitute ρ z ∘ Fin.castAdd k)
    ((BitString.equivFin k) ((BitString.equivFin k).symm ⟨t, ht⟩)).val = g z
  rw [Equiv.apply_symm_apply]
  exact (hg _).trans (congrArg g haddr)

theorem unpack_easy (S : Front.Source) (x : List Bool)
    (w : (Fin (S.r x) → Bool) → Bool) {d : ℕ} (hp : Easy (pack S x w) d) :
    Easy w (d + 1) ∧ TraceDepth (S.D x) (d + 1) := by
  have fits := tags_fit S x
  refine ⟨slice_easy S x w hp (S.rbound x) 0 (Nat.two_pow_pos _) w (fun _ => rfl), ?_⟩
  intro wire
  cases wire with
  | input i =>
    refine slice_easy S x w hp (S.qbound x) (i.val + 1) (by omega) _ ?_
    intro y
    simp only [packedAt, dif_pos i.isLt, Fin.eta]
  | gate i =>
    refine slice_easy S x w hp (S.qbound x) (S.q x + i.val + 1) (by omega) _ ?_
    intro y
    simp only [packedAt, dif_neg (show ¬ S.q x + i.val < S.q x by omega),
      Nat.add_sub_cancel_left, dif_pos i.isLt, Fin.eta]

end Jet
