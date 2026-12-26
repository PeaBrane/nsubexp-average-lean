import Front.RowRank
import Front.Data
import Front.Modulus
import Front.Encode

namespace Front
open Cslib Cslib.Circuits SumsOfProducts Filter

variable {p m K : ℕ} (C : Circuit Boolean.signature p m) (B : Fin K → Set (Fin p))

abbrev WireTables := Wire p C.size → Table B (2 ^ (K ^ 2))

def values (T : WireTables C B) (z : Fin p → 𝔽₂) (w : Wire p C.size) : ℤ :=
  readTable (T w) z

def modulus (C : Circuit Boolean.signature p m) (K : ℕ) :=
  2 ^ (2*p + C.size + m + 4 * K^2 + 4)

def valid (T : WireTables C B) : Prop :=
  ((∑ z, ∑ i, rowError C (toBool z) (values C B T z) i ^ 2 : ℤ) : ZMod (modulus C K)) = 0

theorem valid_iff (T : WireTables C B) :
    valid C B T ↔
      (∀ z, values C B T z = bitInt ∘ C.program.trace Boolean.interpretation (toBool z)) ∧
      (∀ x o, C.eval Boolean.interpretation x o = false) := by
  unfold valid
  have hv (z : Fin p → 𝔽₂) : Tiny (2 ^ (K ^ 2)) (values C B T z) :=
    fun w => table_bound (T w) z
  refine (residue_iff C toBool (values C B T) Nat.one_le_two_pow hv
    (modulus_room (K := K) C)).trans ?_
  constructor
  · intro h
    refine ⟨fun z => (h z).1, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := onto_bool x
    exact (h z).2
  · exact fun h z => ⟨h.1 z, h.2 _⟩

theorem valid_row_rank (T : WireTables C B) (hK : 2 ≤ K) (hB : DisjointBlocks B)
    (i : RowIndex C) :
    Few B (2 ^ (5 * K ^ 2)) (fun z => rowError C (toBool z) (values C B T z) i ^ 2) :=
  row_square_rank C _ hK hB (fun w => table_few (T w)) i

/-- The collapse hypothesis is used only in the direction producing small tables.
The reverse implication holds on arbitrary integer traces by the local equations. -/
theorem data_equivalence (h : Collapse) (s : ℕ → ℕ) (hs : PolynomiallyBounded s) :
    ∀ᶠ p : ℕ in atTop, ∀ {m : ℕ} (C : Circuit Boolean.signature p m), C.size ≤ s p →
      ∀ B : Fin (blockCount p) → Set (Fin p), DisjointBlocks B →
        ((∃ T : WireTables C B, valid C B T) ↔ ∀ x o, C.eval Boolean.interpretation x o = false) := by
  filter_upwards [table_complete h s hs] with p hp
  intro m C small B disj
  constructor
  · rintro ⟨T, ht⟩
    exact ((valid_iff C B T).mp ht).2
  · intro hout
    have pos : 0 < blockCount p := by unfold blockCount; positivity
    choose T ht using hp C small B disj pos
    exact ⟨T, (valid_iff C B T).mpr ⟨fun z => funext fun w => ht w z, hout⟩⟩

end Front
