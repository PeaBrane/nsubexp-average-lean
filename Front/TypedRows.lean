import Front.RowTransfer

namespace Front

/-- A gate names two entries from the previous index set. -/
abbrev IndexedGate (A : Type) := SignedBit × A × A

def addressGate {A : Type} {n : ℕ} (e : A ≃ Fin n) (a : IndexedGate A) : LaneGate :=
  (a.1, (e a.2.1).val, (e a.2.2).val)

def indexLayer {A B : Type} {n m : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m)
    (g : B → IndexedGate A) : RowLayer :=
  (n, List.ofFn fun i => addressGate e (g (f.symm i)))

variable {A B R : Type} {n m k : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m)
    (g : B → IndexedGate A)

theorem indexLayer_length : (indexLayer e f g).2.length = m := List.length_ofFn

theorem indexLayer_valid (a : LaneGate) (ha : a ∈ (indexLayer e f g).2) :
    a.2.1 < n ∧ a.2.2 < n := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨(e _).isLt, (e _).isLt⟩

theorem Wired.prepend {cs : RowCode} (tail : Wired m cs k) :
    Wired n (indexLayer e f g :: cs) k := by
  refine Wired.cons (indexLayer_valid e f g) ?_
  rw [List.length_ofFn]
  exact tail

theorem Wired.append {xs ys : RowCode} (left : Wired n xs m) (right : Wired m ys k) :
    Wired n (xs ++ ys) k := by
  induction left with
  | nil => exact right
  | cons valid _ ih => exact Wired.cons valid (ih right)

def evalRow [CommRing R] (cs : RowCode) (z : ℕ → R) := (cs.map Prod.snd).foldl gateStep z

theorem evalRow_append [CommRing R] (xs ys : RowCode) (z : ℕ → R) :
    evalRow (xs ++ ys) z = evalRow ys (evalRow xs z) := by
  simp only [evalRow, List.map_append, List.foldl_append]

def evalIndexed [CommRing R] (x : A → R) (a : IndexedGate A) :=
  ringOp a.1 (x a.2.1) (x a.2.2)

theorem indexLayer_eval [CommRing R] (z : ℕ → R) (b : B) :
    gateStep z (indexLayer e f g).2 (f b).val =
      evalIndexed (fun a => z (e a).val) (g b) := by
  have bound : (f b).val < (indexLayer e f g).2.length := by
    rw [indexLayer_length]
    exact (f b).isLt
  have read : (indexLayer e f g).2[(f b).val] = addressGate e (g b) := by
    simp [indexLayer, List.getElem_ofFn]
  rw [gateStep, dite_eq_left bound, read]
  rfl

end Front
