import Front.ListLayer

namespace Front

theorem inj_idxOf {A C : Type} [DecidableEq A] [DecidableEq C] (u : A → C)
    (hu : Function.Injective u) (xs : List A) (a : A) :
    (xs.map u).idxOf (u a) = xs.idxOf a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : a = x
    · subst x
      simp
    · have ne : u a ≠ u x := fun eq ↦ h (hu eq)
      simp [List.idxOf_cons, ne, ne.symm, h, Ne.symm h, ih]

variable {A B C D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (u : A → C) (v : B → D) (f : A → B) (g : C → D)
    (hu : Function.Injective u) (hv : Function.Injective v) (comm : ∀ a, g (u a) = v (f a))
    (xs : List A)

include hv comm in
private theorem mapped_group (b : B) :
    (groupByKey g (xs.map u)).group (v b) = ((groupByKey f xs).group b).map u := by
  change (xs.map u).filter (fun c ↦ decide (g c = v b)) =
    (xs.filter (fun a ↦ decide (f a = b))).map u
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, comm]
    by_cases h : f a = b
    · simp [h, ih]
    · have ne : v (f a) ≠ v b := fun eq ↦ h (hv eq)
      simp [h, ne, ih]

include hu hv comm

theorem groupByKey_addAt (t : ℕ) (a : A) :
    (groupByKey g (xs.map u)).addAt t (u a) = mapGate u ((groupByKey f xs).addAt t a) := by
  let p := groupByKey f xs
  let q := groupByKey g (xs.map u)
  have members : q.group (q.key (u a)) = (p.group (p.key a)).map u := by
    change q.group (g (u a)) = (p.group (f a)).map u
    rw [comm]
    exact mapped_group u v f g hv comm xs (f a)
  have rank : q.rank (u a) = p.rank a := by
    change (q.group (q.key (u a))).idxOf (u a) = (p.group (p.key a)).idxOf a
    rw [members, inj_idxOf u hu]
  change q.addAt t (u a) = mapGate u (p.addAt t a)
  unfold GroupOrder.addAt
  rw [members, rank, List.getElem?_map]
  cases (p.group (p.key a))[p.rank a + 2 ^ t]? <;> rfl

theorem groupByKey_first (d : A) (b : B) :
    (groupByKey g (xs.map u)).first (u d) (v b) = mapGate u ((groupByKey f xs).first d b) := by
  unfold GroupOrder.first
  rw [mapped_group u v f g hv comm xs b, List.getElem?_map]
  cases ((groupByKey f xs).group b)[0]? <;> rfl

end Front
