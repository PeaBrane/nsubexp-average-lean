import Front.JoinOrders
import Front.Beside

namespace Front

abbrev Operation (A B : Type) := ∀ {R : Type} [CommRing R], (A → R) → B → R

variable {A B C D : Type} {n m k t : ℕ} {cs ds : RowCode}
    {e : A ≃ Fin n} {f : B ≃ Fin m} {g : C ≃ Fin k} {h : D ≃ Fin t}

def Acts (cs : RowCode) (e : A ≃ Fin n) (f : B ≃ Fin m) (op : Operation A B) : Prop :=
  Wired n cs m ∧
    ∀ (R : Type) [CommRing R] (v : ℕ → R) (b : B),
      evalRow cs v (f b).val = op (fun a => v (e a).val) b

def splitOp (left : Operation A B) (right : Operation C D) : Operation (A ⊕ C) (B ⊕ D) :=
  fun v => Sum.elim (left (fun a => v (.inl a))) (right (fun c => v (.inr c)))

def blockOp (P : Type) (op : Operation A B) : Operation (P × A) (P × B) :=
  fun v p => op (fun a => v (p.1,a)) p.2

theorem Acts.split {u : Operation A B} {v : Operation C D}
    (left : Acts cs e f u) (right : Acts ds g h v) :
    Acts (beside m k cs ds) (joinedOrder e g) (joinedOrder f h) (splitOp u v) := by
  refine ⟨left.1.beside right.1, ?_⟩
  intro R _ z b
  have run := left.1.beside_eval right.1 z z (fun i => z (n+i)) (fun _ _ => rfl) (fun _ _ => rfl)
  cases b with
  | inl b => exact (run.1 _ (f b).isLt).trans (left.2 R z b)
  | inr d => exact (run.2 _ (h d).isLt).trans (right.2 R (fun i => z (n+i)) d)

theorem Acts.blocks {u : Operation A B} (hu : Acts cs e f u) {P : Type} {rows : ℕ}
    (p : P ≃ Fin rows) :
    Acts (repeatRows rows cs) (blockOrder p e) (blockOrder p f) (blockOp P u) := by
  refine ⟨hu.1.repeated rows, ?_⟩
  rintro R _ z ⟨r,b⟩
  rw [blockOrder_index, hu.1.repeated_eval (p r) z (f b), hu.2]
  simp only [blockOp, blockOrder_index]

end Front
