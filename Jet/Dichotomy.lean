import Jet.Protocol
import Jet.Failure
import Jet.EvenValue
import Jet.OddValue

/-! Either all addresses have shallow evaluations or a single suffix
establishes hardness. Only the proof makes this choice. -/
namespace Jet.Chain
open Cslib MCSP Cslib.Complexity.DepthPreservingBFNW.Internal
open Cslib.Complexity

private theorem div_scale {K : ℕ} (hk : 1000000 ≤ K) (n : ℕ) : 1000000 * (n/K) ≤ n :=
  (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le n K)

theorem dichotomy {L : _root_.Complexity.Lang} {W : Tester} {r : List Bool → PrenexCNF}
    {h a b d D K w s : ℕ} {T : List Bool} {hw : w ≠ 0}
    {sites : Fin (s+1) ↪ BinaryField w}
    (spec : TableSpec r b s w T) (hk : 1000000 ≤ K)
    (scale : GoodScale W h b d D w s) (hard : W.hard h D)
    (branches : Slices L W r h a b d K hw sites) :
    ∃ n, h ≤ n ∧ (AtBudget L n a b K ∨ AtBudget L n b d K) := by
  classical
  obtain ⟨len,lower,entries⟩ := spec
  obtain ⟨field,room,lastOK,margin,budget,large⟩ := scale
  have big : 8 * s ^ 2 ≤ Fintype.card (BinaryField w) :=
    field.trans_eq (BinaryField.card hw).symm
  by_cases all : ∀ z : List Bool, z.length = 3*(b+1) →
      let q := r (paddedAddress b z)
      Fits hw (last q) (stages q) (stages q).length d
  · obtain ⟨pad,hn,size,eq⟩ := branches.1
    have computed := even_value (sites := sites) (hw := hw) (d := d) (r := r) (b := b)
      hard len big (fun z hz => by
        obtain ⟨short,bounded,ok⟩ := entries z hz
        exact ⟨bounded,short,margin _ short,all z hz,ok⟩) (b/K) pad
    refine ⟨_,hn,Or.inl ⟨size,?_⟩⟩
    rw [slice_eq (fun x => (eq x).trans (computed x))]
    exact even_low_correlation lower (even_room large (div_scale hk b)) pad
  obtain ⟨z,bad⟩ := not_forall.mp all
  obtain ⟨hz,fail⟩ := not_imp.mp bad
  let q := r (paddedAddress b z)
  obtain ⟨short,bounded,_⟩ := entries z hz
  obtain ⟨m,hm,fit,low⟩ := first_failure bounded (last_local hw q short lastOK) fail room
    (div_scale hk d) (budget _ ((arity_le q).trans short)) (index q)
  obtain ⟨pad,hn,size,eq⟩ := branches.2 z hz m hm
  have short' := hm.le.trans short
  have computed := odd_value (sites := sites) hard bounded hm.le short' big
    (margin _ short') fit (index q) (d/K) pad
  refine ⟨_,hn,Or.inr ⟨size,?_⟩⟩
  rw [slice_eq (fun x => (eq x).trans (computed x))]
  exact low pad

end Jet.Chain
