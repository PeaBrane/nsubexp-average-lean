import Jet.LineStep

/-! A multilinearization sweep bounds the degree on arbitrary affine lines.
Fixing the next coordinate removes it from the support of the direction,
so the input function need not have a polynomial description. -/
namespace Jet.Chain

open Polynomial
variable {V K : Type} [Field K] [DecidableEq V]

theorem Degree.weaken {f : Fn V K} {d D : ℕ} (small : Degree f d) (le : d ≤ D) :
    Degree f D := by
  intro x y
  obtain ⟨p,deg,ev⟩ := small x y
  exact ⟨p, deg.trans le, ev⟩

theorem stage_degree {f : Fn V K} {d : ℕ} (h : Degree f d) (o : Op) (v : V) :
    Degree (applyStage (o,v) f) (if o = .lin then d + 1 else 2 * d) := by
  intro x y
  exact step_line o v f x y d (fun b => h _ _)

theorem linearize_supported (f : Fn V K) (ops : List (Stage V)) (xs : List V)
    (x y : Point V K) (support : ∀ i, i ∉ xs → y i = 0) :
    ∃ p : K[X], p.natDegree ≤ xs.length ∧
      ∀ a, p.eval a = run f (lins xs ++ ops) (line x y a) := by
  induction xs generalizing x y with
  | nil =>
    have eq (a : K) : line x y a = x := by
      funext i
      simp [line, support i (by simp)]
    refine ⟨C (run f ops x), ?_, ?_⟩
    · simp
    · intro a
      simp [eq, lins]
  | cons v vs ih =>
    have child (b : K) := ih (Function.update x v b) (Function.update y v 0)
      (by
        intro i hi
        by_cases same : i = v
        · subst i
          simp
        · rw [Function.update_of_ne same]
          exact support i (by simp [same, hi]))
    have recStep := step_line .lin v (run f (lins vs ++ ops)) x y vs.length child
    simpa only [lins, List.map_cons, List.cons_append, run, List.length_cons,
      ite_true, ↓reduceIte] using recStep

theorem linearize_degree (f : Fn V K) (ops : List (Stage V)) (xs : List V)
    (covers : ∀ i, i ∈ xs) :
    Degree (run f (lins xs ++ ops)) xs.length :=
  fun x y => linearize_supported f ops xs x y (fun i hi => (hi (covers i)).elim)

private theorem prepend_lins {f : Fn V K} {ops : List (Stage V)} {D d : ℕ}
    (xs : List V) (bh : Bounded f D ops) (start : Degree (run f ops) d)
    (room : d + xs.length ≤ D) :
    Bounded f D (lins xs ++ ops) ∧ Degree (run f (lins xs ++ ops)) (d + xs.length) := by
  induction xs with
  | nil => exact ⟨bh,start⟩
  | cons v vs ih =>
    rw [List.length_cons] at room
    obtain ⟨tail,low⟩ := ih (by omega)
    have head : Degree (run f (lins (v :: vs) ++ ops)) (d + (vs.length + 1)) := by
      simpa only [lins, List.map_cons, List.cons_append, run, Nat.add_assoc,
        ite_true, ↓reduceIte] using stage_degree low .lin v
    exact ⟨⟨head.weaken room,tail⟩,head⟩

/-- v variables need v stages for each sweep. Every intermediate degree
is at most v plus the larger of the initial degree and 2v. -/
theorem schedule_bounded {f : Fn V K} {d D : ℕ} (xs : List V)
    (covers : ∀ i, i ∈ xs) (base : Degree f d)
    (room : max d (2 * xs.length) + xs.length ≤ D) (ops : List (Stage V)) :
    Bounded f D (schedule xs ops) ∧ Degree (run f (schedule xs ops)) xs.length := by
  induction ops with
  | nil =>
    have bh : Bounded f D [] := base.weaken (by omega)
    have b := (prepend_lins (ops := []) (d := d) xs bh base (by omega)).1
    have p := linearize_degree f [] xs covers
    simpa only [List.append_nil, schedule] using And.intro b p
  | cons o os ih =>
    rcases o with ⟨o,v⟩
    have pos : 0 < xs.length := List.length_pos_of_mem (covers v)
    have low : Degree (run f ((o,v) :: schedule xs os)) (2 * xs.length) := by
      rw [run]
      refine (stage_degree ih.2 o v).weaken ?_
      split <;> omega
    have bh : Bounded f D ((o,v) :: schedule xs os) := ⟨low.weaken (by omega),ih.1⟩
    rw [schedule]
    exact ⟨(prepend_lins xs bh low (by omega)).1, linearize_degree f _ xs covers⟩

theorem schedule_length (xs : List V) (ops : List (Stage V)) :
    (schedule xs ops).length = xs.length + ops.length * (xs.length + 1) := by
  induction ops with
  | nil => simp [schedule,lins]
  | cons o os ih =>
    rw [schedule,List.length_append,List.length_cons,ih,List.length_cons,Nat.add_mul]
    simp only [lins,List.length_map,one_mul]
    omega

end Jet.Chain
