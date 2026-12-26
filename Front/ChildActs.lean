import Front.ChildLayout

namespace Front

variable {A B C D E P : Type} {m t k n b d : ℕ} {cs ds zs : RowCode}

def afterOp (first : Operation A B) (second : Operation B C) : Operation A C :=
  fun v => second (first v)

theorem Acts.thenRun {u : Operation A B} {v : Operation B C}
    {e : A ≃ Fin n} {f : B ≃ Fin m} {g : C ≃ Fin k}
    (first : Acts cs e f u) (second : Acts ds f g v) :
    Acts (cs ++ ds) e g (afterOp u v) := by
  refine ⟨first.1.append second.1, ?_⟩
  intro R _ z c
  rw [evalRow_append, second.2]
  have eq : (fun b => evalRow cs z (f b).val) = u (fun a => z (e a).val) :=
    funext (first.2 R z)
  rw [eq]
  rfl

def readOp (q : B → A) : Operation A B := fun v b => v (q b)

theorem copy_acts (e : A ≃ Fin n) (f : B ≃ Fin m) (q : B → A) :
    Acts [indexLayer e f (fun b => carry (q b))] e f (readOp q) := by
  refine ⟨Wired.prepend e f _ (Wired.nil _), ?_⟩
  intro R _ z b
  exact indexLayer_eval e f (fun c => carry (q c)) z b

def childOrder (f : A ≃ Fin m) (p : B ≃ Fin t) (l : C ≃ Fin n) (r : D ≃ Fin b) (s : E ≃ Fin d) :=
  branchOrder (blockOrder f l) (blockOrder f r) (blockOrder p s)

def branchOp (A B : Type) (l : Operation C P) (r : Operation D P) (s : Operation E P) :
    Operation (Branches (A × C) (A × D) (B × E)) (TableRows A B P) :=
  splitOp (splitOp (blockOp A l) (blockOp A r)) (blockOp B s)

theorem branch_acts (f : A ≃ Fin m) (p : B ≃ Fin t)
    {l : C ≃ Fin n} {r : D ≃ Fin b} {s : E ≃ Fin d} {x y z : P ≃ Fin k}
    {u : Operation C P} {v : Operation D P} {w : Operation E P}
    (hl : Acts cs l x u) (hr : Acts ds r y v) (hd : Acts zs s z w) :
    Acts (branchRows m t k b d cs ds zs) (childOrder f p l r s)
      (tableOrder f p x y z) (branchOp A B u v w) :=
  ((hl.blocks f).split (hr.blocks f)).split (hd.blocks p)

end Front
