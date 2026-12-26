import Jet.Closed
import Jet.HardAddress

/-! One family of closed polynomial chains for a hard truth table.
The same reduction and the same size bound work in all characteristic-two fields. -/
namespace Jet.Chain
open Filter Cslib.Complexity Cslib.MCSP Turing.MultiTapeTM Cslib.Encoding

def budget (q : PrenexCNF) := (dim q + 4) ^ 2

theorem budget_time : ComputableInPolyTime budget encPrenexCNF encUnary := by
  unfold budget dim
  fun_prop

theorem budget_covers (q : PrenexCNF) :
    (stages q).length + 1 ≤ budget q ∧ max 4 (2 * dim q) + dim q ≤ budget q := by
  rw [stages_length]
  have h : 2 * q.rounds.length + q.matrix.length ≤ dim q := by unfold dim; omega
  unfold budget
  constructor
  · have mul := Nat.mul_le_mul_right (dim q + 1) h
    nlinarith
  · have le : max 4 (2 * dim q) ≤ 4 + 2 * dim q := by omega
    nlinarith

private theorem uniform_bound (r : List Bool → PrenexCNF)
    (poly : ComputableInPolyTime r encBits encPrenexCNF) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ z : List Bool, z.length = 3 * (b + 1) →
      budget (r (paddedAddress b z)) ≤ 2 ^ (c * b) := by
  obtain ⟨u,d,hu⟩ := (budget_time.comp poly).polyBounded.exists_le
  refine ⟨d+1,Nat.succ_pos _,?_⟩
  filter_upwards [eventually_ge_atTop (max u 5)] with b hb
  have h := address_fits b ((le_max_right _ _).trans hb)
  intro z hz
  have len : (encBits (paddedAddress b z)).length + 1 = 2 ^ b := by
    change (paddedAddress b z).length + 1 = 2 ^ b
    rw [paddedAddress,List.length_append,List.length_replicate]
    omega
  refine (hu (paddedAddress b z)).trans ?_
  rw [len,Nat.add_mul,one_mul,pow_add,mul_comm d b,pow_mul,mul_comm ((2 ^ b) ^ d)]
  exact Nat.mul_le_mul_right _ (show u ≤ 2 ^ b by omega)

/-- A single PSPACE reduction gives a family of closed instances indexed
by addresses. Every stage has a degree bound on arbitrary affine lines.
The conclusion gives worst-case hardness, prior to amplification. -/
theorem hard_table_chains :
    ∃ (r : List Bool → PrenexCNF) (c : ℕ), 0 < c ∧
      ComputableInPolyTime r encBits encPrenexCNF ∧
      ComputableInPolyTime (fun x => gate (r x)) encBits encBool ∧
      ∀ᶠ b : ℕ in atTop, ∃ T : List Bool,
        T.length = 2 ^ (3 * (b + 1)) ∧ ¬Easy (tableFunction (3 * (b + 1)) T) b ∧
        ∀ z : List Bool, z.length = 3 * (b + 1) →
          let q := r (paddedAddress b z)
          (stages q).length + 1 ≤ 2 ^ (c * b) ∧
          ∀ (K : Type) [Field K] [CharP K 2],
            Bounded (last q : Fn (Coord q) K) (2 ^ (c * b)) (stages q) ∧
            (tableValue T z = true ↔ gate q = true ∧
              run (last q : Fn (Coord q) K) (stages q) (embed (fun _ => false)) = 1) := by
  obtain ⟨r,poly,ok⟩ := TQBFThreeCNF_pspaceHard _ _ (Kannan.language_mem_PSPACE 0)
  obtain ⟨c,pos,small⟩ := uniform_bound r poly
  refine ⟨r,c,pos,poly,gate_time.comp poly,?_⟩
  filter_upwards [hard_addresses,small] with b hard fit
  obtain ⟨T,len,low,table⟩ := hard
  refine ⟨T,len,low,?_⟩
  intro z hz
  let q := r (paddedAddress b z)
  obtain ⟨steps,deg⟩ := budget_covers q
  refine ⟨steps.trans (fit z hz),?_⟩
  intro K _ _
  exact ⟨stages_bounded q (deg.trans (fit z hz)),
    (table z hz).trans ((ok _).trans (mem_iff_root K q))⟩

end Jet.Chain
