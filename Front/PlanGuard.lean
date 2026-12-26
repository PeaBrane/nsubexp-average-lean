import Front.PlanTime

/-! Guard the two resource bounds before the long expansion. This avoids
having to decode raw circuit descriptions in the timing proof. -/
namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM

def countLimit (m : Metadata) := (2 ^ shaved m.1.1 + 1) * ((encMeta m).length + 2)^5
def widthLimit (m : Metadata) := 128 * ((encMeta m).length + 2)^2

def guardRecipe (m : Metadata) (r : Recipe) : Recipe :=
  if widthLimit m < (encRecipe r).length then padRecipe else r

def guardPlan (m : Metadata) (a : Plan) : Plan :=
  (if countLimit m < a.1 then 0 else a.1, a.2.map (guardRecipe m))

def guarded (pre : Preprocessor) : Preprocessor := fun z => guardPlan z.1 (pre z)

theorem guardPlan_eq {p n : ℕ} {C : Circuit Boolean.signature p 1}
    {tree : CoreSchedule p} (h : Fits p) (off : ℕ) (ord : PatternPos tree C ≃ Fin n) :
    guardPlan ((p,off),C.code) (plan ord h) = plan ord h := by
  have count : (plan ord h).1 ≤ countLimit ((p,off),C.code) := by
    simpa only [Layout.stream, List.length_ofFn, tableVolume, tableInput, tableWidth,
      List.length_nil, Nat.size_zero, Nat.add_zero, Nat.zero_add, countLimit, plan] using
      (orderedLayout ord).stream_length h off []
  have shape : FitsPlan ((p,off),C.code) (plan ord h) := .ofOrder h off ord
  unfold guardPlan
  rw [if_neg (Nat.not_lt.mpr count)]
  refine Prod.ext rfl (List.map_congr_left (g := id) ?_ |>.trans (List.map_id _))
  intro r hr
  have width : (encRecipe r).length ≤ widthLimit ((p,off),C.code) := by
    simpa only [widthLimit, tableWidth, List.length_nil, Nat.size_zero, Nat.add_zero]
      using shape.short [] r hr
  exact if_neg (Nat.not_lt.mpr width)

theorem guardPlan_count (make : Metadata → Plan) :
    Bounded tableWidth tableVolume (fun v => (guardPlan v.1 (make v.1)).1) := by
  refine ⟨5, fun v => ?_⟩
  have lim : countLimit v.1 ≤ (tableVolume v + 1) * (tableWidth v + 2)^5 :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_add_left _ _) _)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right _ _) _) _)
  refine le_trans ?_ lim
  simp only [guardPlan]
  split <;> omega

theorem guardPlan_narrow (make : Metadata → Plan) :
    Narrow tableWidth (fun v =>
      listMax (fun r => (encRecipe r).length) (guardPlan v.1 (make v.1)).2) := by
  have base : Narrow tableWidth (fun v => tableWidth v + 2) := ⟨1, fun _ => by rw [pow_one]⟩
  refine ((Narrow.const tableWidth 128).mul (base.pow 2)).mono fun v => ?_
  apply listMax_le
  intro r hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  have lim : widthLimit v.1 ≤ 128 * (tableWidth v + 2)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right _ _) _) _)
  unfold guardRecipe
  split
  · have pad : (encRecipe padRecipe).length ≤ 128 := by decide
    exact pad.trans (Nat.le_mul_of_pos_right _ (by positivity))
  · omega

end Front
