import Front.LeafAssembly
import Front.Implements
import Front.LeafTableTime
import Front.LeafProgramTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem buildLeaf_time : ComputableInPolyTime buildLeaf encLeafData encRowCode :=
  leafProgram_time.comp tabulateLeaf_time

variable {X I J : Type} [Fintype X] [DecidableEq X] [Fintype J]
  (U : J → Finset X) {l k : ℕ} (c : X ≃ Fin l) (xs : List X) (j : J ≃ Fin k) (N : ℕ)

/-- A single list program generates the sparse leaf circuit from a coordinate
ordering, labeled omission sets and the common list of short-table indices.
It also generates the key labels in the circuit's input order. -/
theorem buildLeaf_spec (len : xs.length = l) (cover : ∀ i, i ∈ xs) (big : 2 ^ l ≤ N)
    (a : ℕ) (terms : Nat.card J = 2 ^ a) (room : ∀ r, a ≤ (U r).card)
    (i : I) (unique : ∀ r, r = i) :
    let data := leafData U c xs j N
    let cs := buildLeaf data
    ∃ (n : ℕ) (e : LeafIndex U ≃ Fin n) (out : Points I X ≃ Fin (2 ^ l)),
      0 < n ∧ n ≤ 2 ^ l ∧
      (tabulateLeaf data).1.1 =
        serial e (labelTerm U (fun x => (c x).val) xs (fun r => (j r).val)) ∧
      (∀ x, (tabulateLeaf data).1.2[(out x).val]? =
        some (labelSet (fun y => (c y).val) xs (readSubset i x))) ∧
      cs.length = 3 * l + 1 ∧ RowWidth (2 ^ l) cs ∧
      (Network.base i xs U).Implements cs e out := by
  classical
  letI : Unique I := ⟨⟨i⟩, unique⟩
  obtain ⟨n,e,f,eq⟩ := leafData_order U c xs j N len cover big
  obtain ⟨hn,upper⟩ := leafData_count U c a terms room e
  let out := (Equiv.ofBijective _ (leafOutputEquiv (X := X) i)).trans f
  have hc : Function.Injective (fun x => (c x).val) := fun _ _ h => c.injective (Fin.ext h)
  have hj : Function.Injective (fun r => (j r).val) := fun _ _ h => j.injective (Fin.ext h)
  dsimp only
  refine ⟨n,e,out,hn,upper,?_,?_,?_⟩
  · rw [eq]; rfl
  · intro x
    rw [eq]
    change (serial f (labelSet (fun x => (c x).val) xs))[(f (readSubset i x)).val]? = _
    have h : (f (readSubset i x)).val <
        (serial f (labelSet (fun x => (c x).val) xs)).length := by
      rw [serial_length]
      exact (f _).isLt
    rw [List.getElem?_eq_getElem h]
    simp [serial, List.getElem_ofFn]
  · rw [buildLeaf, eq, leafProgram_eq _ _ _ _ _ _ _ hc cover hj hn]
    refine ⟨?_, leafRows_width _ _ _ _ _ _ _ upper le_rfl, ?_⟩
    · rw [leafRows_length, len]
      omega
    · exact Network.base_implements U i xs e f out (fun _ => rfl) _ _ _
        (serial_nodup e id Function.injective_id) (serial_onto e)
        ((serial_length e id).le.trans upper)

end Front
