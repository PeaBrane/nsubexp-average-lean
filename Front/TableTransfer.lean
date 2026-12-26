import Front.TableInput

namespace Front
open Cslib Cslib.Circuits SumsOfProducts Turing.MultiTapeTM Filter

/-- The only performance requirement on a table evaluator. It includes
the cost on all encodable arguments, even those with ill-formed raw codes. -/
def TableTime (f : TableInput → Bool) :=
  Fast tableWidth tableVolume encTableInput encBool f

/-- Correctness is needed on well-typed circuits with room for the
decomposition. The suffix bits can specify arbitrary wire values. -/
def DecidesTables (f : TableInput → Bool) : Prop :=
  ∀ {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1) (offset : ℕ) (w : List Bool),
    let T := unpack C offset w
    f (tableInput C offset w) = true ↔ ∑ r, ∑ u, ∑ v, chunkValue h C T r u v = 0

theorem transfer_of_tables {f : TableInput → Bool} (time : TableTime f)
    (correct : DecidesTables f) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  obtain ⟨S⟩ := source_exists
  apply S.transfer_of_tape
  intro s
  obtain ⟨run, width, volume⟩ := S.feed_time s
  obtain ⟨N, fits⟩ := eventually_atTop.mp eventually_fits
  refine ⟨_, run.then_fast time width volume, N, fun x large w _ => ?_⟩
  have h := fits (S.width x) (large.trans (S.length_le x))
  let C := S.compiled s x w
  let off := S.headLen s x
  exact (correct h C off w).trans (chunk_valid h C (unpack C off w)).symm

end Front
