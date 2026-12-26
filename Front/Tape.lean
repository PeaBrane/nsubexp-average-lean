import Front.TapeBudget
import Front.CompilerTime

/-! A concrete acceptance predicate on two bit strings. There is no
existential quantifier over circuits or tables inside this test. -/
namespace Front.Source
open Cslib Cslib.Circuits Boolean Boolean.SuccinctVerifier Filter

variable (S : Source) (s : Polynomial ℕ)

def tapeCheck (u : Input) : Prop :=
  valid (S.compiled s u.1 u.2) (layoutAt (S.width u.1))
    (unpack _ (S.headLen s u.1) u.2)

theorem tape_sound (x w : List Bool) (h : S.tapeCheck s (x,w)) : S.hasData s x := by
  unfold tapeCheck at h
  dsimp only at h
  cases dec : decodeCertificate (S.r x) (s.eval x.length) (tapePrefix (S.headLen s) (x,w)) with
  | none => exact (S.compiled_reject s dec (((valid_iff _ _ _).mp h).2)).elim
  | some W =>
    rw [S.compiled_of_decoded s dec] at h
    exact ⟨W, size_le_of_decodeCertificate_eq_some dec, _, h⟩

theorem tape_complete :
    ∀ᶠ n : ℕ in atTop, ∀ x : List Bool, x.length = n → S.hasData s x →
      ∃ w : List Bool, w.length = certBits n ∧ S.tapeCheck s (x,w) := by
  filter_upwards [S.tape_budget s] with n budget
  rintro x rfl ⟨W, small, T, validT⟩
  let head := certificate (S.r x) (s.eval x.length) W.code.1 (W.outputs 0).toNat
  have len : head.length = S.headLen s x := length_certificate_code W small
  have fit := budget x rfl W small
  rw [← len] at fit
  obtain ⟨w, hw, pre, recover⟩ := unpack_exists _ T head _ fit
  have pref : tapePrefix (S.headLen s) (x,w) = head := by
    change (List.range (S.headLen s x)).map (fun i => w.getD i false) = head
    rw [← len, prefix_getD w _ (by omega), pre]
  have dec : decodeCertificate (S.r x) (s.eval x.length) (tapePrefix (S.headLen s) (x,w)) =
      some W := by
    rw [pref]
    simpa only [List.append_nil] using decodeCertificate_certificate_append W small []
  refine ⟨w, hw, ?_⟩
  unfold tapeCheck
  dsimp only
  rw [S.compiled_of_decoded s dec, ← len, recover]
  exact validT

theorem tape_iff :
    ∀ᶠ n : ℕ in atTop, ∀ x : List Bool, x.length = n →
      ((∃ w : List Bool, w.length = certBits n ∧ S.tapeCheck s (x,w)) ↔ S.hasData s x) := by
  filter_upwards [S.tape_complete s] with n complete
  exact fun x hx => ⟨fun ⟨w, _, yes⟩ => S.tape_sound s x w yes, complete x hx⟩

theorem transfer_of_tape
    (read : ∀ s : Polynomial ℕ, ∃ f, Readable f ∧ ∃ N : ℕ, ∀ x : List Bool, N ≤ x.length →
      ∀ w : List Bool, w.length = certBits x.length →
        (f (x,w) = true ↔ S.tapeCheck s (x,w))) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply S.transfer_of_fast
  intro s
  obtain ⟨f, fast, N, test⟩ := read s
  obtain ⟨M, equiv⟩ := eventually_atTop.mp (S.tape_iff s)
  refine ⟨f, fast, max M N, fun x large => ?_⟩
  obtain ⟨m, n⟩ := max_le_iff.mp large
  rw [← equiv _ m x rfl]
  exact exists_congr fun w => and_congr_right (test x n w)

end Front.Source
