import Jet.ClosedHard

/-! Per-address checks with a fixed tuple of claims and lines.
No short representation of the tuple or sampler is assumed. -/

namespace Jet.Chain
open Filter Polynomial Cslib.Complexity Cslib.MCSP Turing.MultiTapeTM Cslib.Encoding

variable {K : Type} [Field K]

def reports (q : PrenexCNF) (claim : ℕ → Fn (Coord q) K) (bit : Bool) : Prop :=
  bit = true ↔ gate q = true ∧ claim (stages q).length (embed (fun _ => false)) = 1

/-- The honest tuple passes every challenge. A fixed tuple reporting the
wrong bit passes at most one eighth of all uniform challenge sequences. -/
def EntryCheck (q : PrenexCNF) (K : Type) [Field K] [Fintype K] (s : ℕ) (bit : Bool) : Prop :=
  let m := (stages q).length
  let x : Point (Coord q) K := embed (fun _ => false)
  let degree := fun R : ℕ → Point (Coord q) K → K[X] =>
    ∀ j < m, ∀ y, (R j y).natDegree ≤ s
  (∃ (claim : ℕ → Fn (Coord q) K) (R : ℕ → Point (Coord q) K → K[X]),
    reports q claim bit ∧ degree R ∧ ∀ u, (test (last q) (stages q) claim R).accepts m x u) ∧
  (∀ (claim : ℕ → Fn (Coord q) K) (R : ℕ → Point (Coord q) K → K[X]),
    ¬ reports q claim bit → degree R →
      8 * (test (last q) (stages q) claim R).count m x ≤ Fintype.card K ^ m)

theorem entry_check [Fintype K] {q : PrenexCNF} {s : ℕ} {bit : Bool}
    (len : (stages q).length + 1 ≤ s) (fieldSize : 8 * s ^ 2 ≤ Fintype.card K)
    (bounded : Bounded (last q : Fn (Coord q) K) s (stages q))
    (spec : bit = true ↔ gate q = true ∧
      run (last q : Fn (Coord q) K) (stages q) (embed (fun _ => false)) = 1) :
    EntryCheck q K s bit := by
  have many : s < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    have pos : 0 < s := by omega
    nlinarith
  constructor
  · obtain ⟨P,hp,he,_⟩ := truth_lines bounded
    refine ⟨truth (last q) (stages q),P,?_,fun j _ => hp j,?_⟩
    · simpa only [reports,truth_full] using spec
    · exact suffix_honest bounded P le_rfl Finset.univ many (fun j _ => hp j)
        (fun j _ y a _ => he j y a) _
  · intro claim R wrong degree
    apply test_soundness bounded claim R (by omega) fieldSize degree
    intro eq
    apply wrong
    unfold reports
    rw [eq]
    exact spec

theorem hard_table_checks :
    ∃ (r : List Bool → PrenexCNF) (c : ℕ), 0 < c ∧
      ComputableInPolyTime r encBits encPrenexCNF ∧
      ComputableInPolyTime (fun x => gate (r x)) encBits encBool ∧
      ∀ᶠ b : ℕ in atTop, ∃ T : List Bool,
        T.length = 2 ^ (3 * (b + 1)) ∧ ¬Easy (tableFunction (3 * (b + 1)) T) b ∧
        ∀ z : List Bool, z.length = 3 * (b + 1) →
          let q := r (paddedAddress b z)
          let s := 2 ^ (c * b)
          (stages q).length + 1 ≤ s ∧
          ∀ (K : Type) [Field K] [CharP K 2] [Fintype K],
            8 * s ^ 2 ≤ Fintype.card K → EntryCheck q K s (tableValue T z) := by
  obtain ⟨r,c,pos,poly,valid,hard⟩ := hard_table_chains
  refine ⟨r,c,pos,poly,valid,?_⟩
  filter_upwards [hard] with b hb
  obtain ⟨T,len,low,table⟩ := hb
  refine ⟨T,len,low,?_⟩
  intro z hz
  obtain ⟨short,root⟩ := table z hz
  refine ⟨short,?_⟩
  intro K _ _ _ large
  exact entry_check short large (root K).1 (root K).2

end Jet.Chain
