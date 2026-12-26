import Jet.VerifierTypes
import CslibFrontier.Computability.MCSP.NP

/-! Pack the even branch's evidence in truth-table order and retrieve it by binary address. -/

namespace Jet.Chain

open Cslib Cslib.MCSP Turing.MultiTapeTM ComputableInPolyTime

/-- Choose one small witness for each word, keeping leading zeros in the common width. -/
theorem packEvidence {k p : ℕ} {P : List Bool → Evidence → Prop} (hp : 2 ^ k ≤ p)
    (h : ∀ z : List Bool, z.length = k → ∃ A, P z A ∧ smallEvidence p A) :
    ∃ As : List Evidence, As.length ≤ p ∧ (∀ A ∈ As, smallEvidence p A) ∧
      ∀ z : List Bool, z.length = k → P z (As.getD (addr z) ([], [])) := by
  let word (i : Fin (2 ^ k)) := List.ofFn ((BitString.equivFin k).symm i)
  choose A good small using fun i ↦ h (word i) List.length_ofFn
  refine ⟨List.ofFn A, by rwa [List.length_ofFn], ?_, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact small i
  intro z hz
  have hlt : addr z < 2 ^ k := hz ▸ addr_lt z
  rw [List.getD_ofFn_of_lt A hlt ([], [])]
  have roundtrip : word ⟨addr z, hlt⟩ = z := by
    subst k
    simp only [word, addr, Fin.eta, Equiv.symm_apply_apply, List.ofFn_get]
  have ok := good ⟨addr z, hlt⟩
  rw [roundtrip] at ok
  exact ok

variable {α : Type} {enc : α ↪ List Bool} {As : α → List Evidence} {T z : α → List Bool}

theorem poly_evidenceAt (hAs : ComputableInPolyTime As enc (encList encEvidence))
    (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime (fun i ↦ (As i).getD (addr (z i)) ([], [])) enc encEvidence :=
  listGetD_binary (encA := encEvidence) ([], []) hAs (addr_time.comp hz)

theorem poly_tableValue (hT : ComputableInPolyTime T enc encBits)
    (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime (fun i ↦ tableValue (T i) (z i)) enc encBool :=
  computableInPolyTime_tableValue.comp (hT.prod hz)

end Jet.Chain
