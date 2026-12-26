import Front.TableAddress

/-! Reading actual cells on the multitape machine. Queries may repeat or
point outside the supplied string, and need not arrive in sorted order. -/
namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM

abbrev FromTable {A : Type} (a : A ↪ List Bool) (f : TableInput → A) :=
  Fast tableWidth tableVolume encTableInput a f

theorem meta_narrow :
    Narrow tableWidth (fun u => (encMeta u.1).length) := by
  refine ⟨1, fun u => ?_⟩
  simp only [tableWidth, pow_one]
  omega

theorem table_bound_input : Bounded tableWidth tableVolume
    (fun u => (encTableInput u).length) := by
  have ht : Bounded tableWidth tableVolume (fun u => u.2.length) := by
    refine ⟨0, fun u => ?_⟩
    simp only [tableVolume, pow_zero, mul_one]
    exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have sizes := ((Narrow.two tableWidth).mul meta_narrow).add (Narrow.one tableWidth)
  refine ((sizes.bounded tableVolume).add (ht.mul (Narrow.const _ 3))).mono fun u => ?_
  rw [encTableInput, Cslib.Encoding.length_encProd]
  exact Nat.add_le_add le_rfl (length_encList_le encBool u.2 (b := 1)
    (fun b _ => by cases b <;> decide))

theorem meta_fast : FromTable encMeta Prod.fst :=
  ⟨_, _, (ComputableInDegree.fst encMeta (encList encBool)).inO_one, table_bound_input⟩

theorem tape_fast : FromTable (encList encBool) Prod.snd :=
  ⟨_, _, (ComputableInDegree.snd encMeta (encList encBool)).inO_one, table_bound_input⟩

theorem table_list_bound {A : Type} {a : A ↪ List Bool} {xs : TableInput → List A}
    (run : FromTable (encList a) xs) :
    Bounded tableWidth tableVolume (fun u => (xs u).length) := by
  refine run.length.mono fun u => ?_
  rw [Cslib.Encoding.length_encList]
  omega

theorem tableWidth_ge (u : TableInput) : u.1.1.1 ≤ tableWidth u := by
  simp only [tableWidth, encMeta, Cslib.Encoding.length_encProd,
    Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  omega

theorem Bounded.table_size {f : TableInput → ℕ} (h : Bounded tableWidth tableVolume f) :
    Narrow tableWidth (fun u => Nat.size (f u)) := by
  have vol (u : TableInput) : tableVolume u + 1 ≤ 2 ^ (tableWidth u + 1) := by
    have a : u.2.length < 2 ^ tableWidth u :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    have b : 2 ^ shaved u.1.1.1 ≤ 2 ^ tableWidth u :=
      Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (tableWidth_ge u))
    rw [tableVolume, Nat.pow_add_one]
    omega
  obtain ⟨d, hd⟩ := h
  have base : Narrow tableWidth (fun u => tableWidth u + 2) := ⟨1, fun _ => by rw [pow_one]⟩
  have one : Narrow tableWidth (fun u => tableWidth u + 1) := base.mono fun _ => Nat.le_succ _
  refine (one.add (base.pow d)).mono fun u => ?_
  apply Nat.size_le.mpr
  rw [Nat.pow_add]
  exact (hd u).trans_lt ((Nat.mul_le_mul_right _ (vol u)).trans_lt
    (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos _)))

def readRequests (u : TableInput) (xs : List Request) :=
  (xs.map fun r => requestPos (u.1, r)).map fun i => u.2.getD i false

theorem readRequests_time {xs : TableInput → List Request}
    (run : FromTable (encList encRequest) xs)
    (narrow : Narrow tableWidth (fun u => listMax (fun r => (encRequest r).length) (xs u))) :
    FromTable (encList encBool) (fun u => readRequests u (xs u)) := by
  have query := meta_fast.mapWith run (table_list_bound run) meta_narrow narrow
    requestPos requestPos_time
  have qwidth := stream_narrow meta_narrow narrow requestPos requestPos_time
  have tlen := table_list_bound tape_fast
  have qlen := table_list_bound query
  have no : FromTable encBool (fun _ => false) :=
    (meta_fast.poly meta_narrow (ComputableInPolyTime.const false)).1
  refine no.gather tape_fast query tlen qlen (Narrow.const _ _) ?_ qwidth ?_
  · refine (Narrow.one tableWidth).mono fun u => ?_
    apply listMax_le
    intro b _
    cases b <;> decide
  · refine (tlen.add qlen).table_size.mono fun u => ?_
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_of_lt (Nat.lt_size_self _)))

end Front
