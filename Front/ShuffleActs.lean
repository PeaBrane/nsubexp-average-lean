import Front.ShuffleLabels
import Front.ChildActs

namespace Front

variable {A B P X : Type} {m t k : ℕ}
  (S : Finset (Finset X)) (f : Finset X ≃ Fin m) (p : ↥S ≃ Fin t) (x y z : P ≃ Fin k)
  (u : Finset X → SubsetLabel) (v : P → SubsetLabel)

theorem readBranch_surjective :
    Function.Surjective (readBranch (A := A) (B := B) (P := P)) := by
  rintro ((⟨s,a⟩ | ⟨s,a⟩) | ⟨s,a⟩)
  · exact ⟨(a,.inl (.inl s)),rfl⟩
  · exact ⟨(a,.inl (.inr s)),rfl⟩
  · exact ⟨(a,.inr s),rfl⟩

theorem label_read (b : P × RankSource S) :
    branchLabel S u v (readBranch b) = (sourceLabel S u b.2, v b.1) := by
  rcases b with ⟨a,((s|s)|s)⟩ <;> rfl

theorem branchLabel_injective (hu : Function.Injective u) (hv : Function.Injective v) :
    Function.Injective (branchLabel S u v) := by
  classical
  intro a b eq
  obtain ⟨i,rfl⟩ := readBranch_surjective a
  obtain ⟨j,rfl⟩ := readBranch_surjective b
  rw [label_read, label_read] at eq
  exact congrArg readBranch (Prod.ext (hv (congrArg Prod.snd eq))
    (sourceLabel_injective S u hu (congrArg Prod.fst eq)))

theorem shuffleRows_eq (hu : Function.Injective u) (hv : Function.Injective v) :
    shuffleRows (tableData S f p x y z u v) =
      [indexLayer (tableOrder f p x y z) (blockOrder x (tripleOrder f p))
        (fun b => carry (readBranch b))] := by
  rw [shuffleRows, fromRows_eq, toRows_eq]
  apply congrArg (fun l : RowLayer => [l])
  refine numbered_eq _ _ _ _ (branchLabel_injective S u v hu hv) _ _ ?_
  intro b
  simp only [carry, mapGate, label_read]
  <;> rfl

theorem shuffleRows_acts (hu : Function.Injective u) (hv : Function.Injective v) :
    Acts (shuffleRows (tableData S f p x y z u v)) (tableOrder f p x y z)
      (blockOrder x (tripleOrder f p)) (readOp readBranch) := by
  rw [shuffleRows_eq S f p x y z u v hu hv]
  exact copy_acts _ _ _

end Front
