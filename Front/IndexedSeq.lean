import Front.TypedRows

namespace Front

variable {A T R : Type} {n : ℕ} (e : A ≃ Fin n) (gs : T → A → IndexedGate A)

def indexCode (ts : List T) : RowCode := ts.map fun t => indexLayer e e (gs t)

theorem indexCode_length (ts : List T) : (indexCode e gs ts).length = ts.length :=
  List.length_map _

theorem indexCode_width (ts : List T) (l : RowLayer) (hl : l ∈ indexCode e gs ts) :
    l.1 = n ∧ l.2.length = n ∧ ∀ a ∈ l.2, a.2.1 < l.1 ∧ a.2.2 < l.1 := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨rfl, indexLayer_length e e _, indexLayer_valid e e _⟩

theorem indexCode_wired (ts : List T) : Wired n (indexCode e gs ts) n := by
  induction ts with
  | nil => exact Wired.nil n
  | cons t ts ih => exact Wired.prepend e e (gs t) ih

theorem indexCode_eval [CommRing R] (ts : List T) (z : ℕ → R) :
    (fun a => evalRow (indexCode e gs ts) z (e a).val) =
      ts.foldl (fun y t a => evalIndexed y (gs t a)) (fun a => z (e a).val) := by
  induction ts generalizing z with
  | nil => rfl
  | cons t ts ih =>
    have head : (fun a => gateStep z (indexLayer e e (gs t)).2 (e a).val) =
        fun a => evalIndexed (fun j => z (e j).val) (gs t a) :=
      funext (indexLayer_eval e e (gs t) z)
    exact (ih (gateStep z (indexLayer e e (gs t)).2)).trans
      (congrArg (fun y => ts.foldl (fun x s a => evalIndexed x (gs s a)) y) head)

end Front
