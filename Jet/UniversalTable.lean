import Jet.Protocol

/-! Fix the uniform reduction and the starting point of the construction
before choosing a witness relation or a schedule. -/
namespace Jet.Chain
open Filter Cslib Cslib.Complexity Turing.MultiTapeTM Cslib.Encoding

def Reduces (r : List Bool → PrenexCNF) (c N : ℕ) : Prop :=
  0 < c ∧ ComputableInPolyTime r encBits encPrenexCNF ∧
  ComputableInPolyTime (fun x => gate (r x)) encBits encBool ∧
    ∀ b, N ≤ b → ∃ T, ∀ w, TableSpec r b (2^(c*b)) w T

theorem reduces : ∃ r c N, Reduces r c N := by
  obtain ⟨r,c,pos,poly,hgate,tables⟩ := hard_table_chains
  obtain ⟨N,hN⟩ := eventually_atTop.mp tables
  refine ⟨r,c,N,pos,poly,hgate,?_⟩
  intro b hb
  obtain ⟨T,len,hard,spec⟩ := hN b hb
  refine ⟨T,fun w => ⟨len,hard,?_⟩⟩
  intro z hz
  obtain ⟨short,ok⟩ := spec z hz
  exact ⟨(Nat.le_succ _).trans short,ok (BinaryField w)⟩

def fieldWidth (c b : ℕ) := 2 * (c*b) + 4

theorem fieldWidth_ne (c b : ℕ) : fieldWidth c b ≠ 0 := by unfold fieldWidth; omega

theorem sites_fit (c b : ℕ) : 2^(c*b) + 1 ≤ 2^fieldWidth c b := by
  have one : 1 ≤ 2 ^ (c*b) := Nat.one_le_pow _ _ (by decide)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show c*b + 1 ≤ fieldWidth c b by
    unfold fieldWidth; omega)
  rw [pow_succ] at le
  omega

/-- The first s + 1 field elements in bit order. -/
noncomputable def nodes (c b : ℕ) :
    Fin (2^(c*b)+1) ↪ BinaryField (fieldWidth c b) :=
  (Fin.castLEEmb (sites_fit c b)).trans
    (((BitString.equivFin (fieldWidth c b)).symm.trans
      (BinaryField.equivBits (fieldWidth_ne c b)).toEquiv.symm).toEmbedding)

end Jet.Chain
