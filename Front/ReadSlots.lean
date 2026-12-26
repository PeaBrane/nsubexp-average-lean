import Front.TableAccess

namespace Front
open Cslib Cslib.Circuits Turing.MultiTapeTM SumsOfProducts

theorem readRequests_get {p : ℕ} (C : Circuit Boolean.signature p 1)
    (offset : ℕ) (w : List Bool) (xs : List Request) (k : ℕ)
    (wire : Wire p C.size) (j : Fin (2 ^ (blockCount p ^ 2)))
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂)
    (h : xs[k]? = some (request wire j i z)) :
    (readRequests (tableInput C offset w) xs)[k]? =
      some (unpack C offset w wire j i (restrictTo (layoutAt p i) z)) := by
  rw [readRequests, List.getElem?_map, List.getElem?_map, h]
  exact congrArg some (request_correct C offset w wire j i z)

/-- Enumerate the actual row positions with the input-dependent width. -/
def positions (u : TableInput) := List.range (2 ^ shaved u.1.1.1)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem positions_time :
    FromTable (encList encNat) positions ∧
    Narrow tableWidth (fun u => listMax (fun i => (encNat i).length) (positions u)) := by
  have size : ComputableInPolyTime (fun t : Metadata => 2 ^ shaved t.1.1) encMeta encNat := by
    have p := (show ComputableInPolyTime (fun t : Metadata => t) encMeta encMeta by fun_prop).fst'.fst'
    exact binary_two_pow.comp (unary_sub' p ((unary_pow 2).comp (block_time.comp p)))
  have h := meta_fast.poly meta_narrow size
  have total : Bounded tableWidth tableVolume (fun u => 2 ^ shaved u.1.1.1) := by
    refine ⟨0, fun u => ?_⟩
    simp only [pow_zero, mul_one, tableVolume]
    exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  refine ⟨h.1.range total h.2, h.2.mono fun u => ?_⟩
  apply listMax_le
  intro i hi
  simp only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  exact (List.mem_range.mp hi).trans (Nat.lt_size_self _)

/-- Each output requests a wire bit determined by a short-record computation. -/
theorem read_positions (f : Metadata × ℕ → Request)
    (hf : ComputableInPolyTime f (encProd encMeta encNat) encRequest) :
    FromTable (encList encBool) (fun u =>
      readRequests u ((positions u).map fun i => f (u.1, i))) := by
  obtain ⟨run, width⟩ := positions_time
  exact readRequests_time (meta_fast.mapWith run (table_list_bound run) meta_narrow width f hf)
    (stream_narrow meta_narrow width f hf)

end Front
