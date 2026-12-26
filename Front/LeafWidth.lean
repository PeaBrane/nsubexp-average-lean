import Front.LeafGates

namespace Front

def RowWidth (w : ℕ) (cs : RowCode) : Prop :=
  ∀ l ∈ cs, l.1 ≤ w ∧ l.2.length ≤ w ∧ ∀ a ∈ l.2, a.2.1 < l.1 ∧ a.2.2 < l.1

theorem RowWidth.append {w : ℕ} {cs ds : RowCode} (hc : RowWidth w cs) (hd : RowWidth w ds) :
    RowWidth w (cs ++ ds) :=
  fun l hl ↦ (List.mem_append.mp hl).elim (hc l) (hd l)

theorem indexCode_bound {A T : Type} {n w : ℕ} (e : A ≃ Fin n)
    (gs : T → A → IndexedGate A) (ts : List T) (h : n ≤ w) :
    RowWidth w (indexCode e gs ts) := by
  intro l hl
  obtain ⟨input, output, valid⟩ := indexCode_width e gs ts l hl
  exact ⟨input.le.trans h, output.le.trans h, valid⟩

namespace GroupOrder

variable {A B : Type} {n m : ℕ} (q : GroupOrder A B) (e : A ≃ Fin n) (f : B ≃ Fin m)
  (d : A) (t : ℕ)

theorem code_wired : Wired n (q.code e f d t) m :=
  (indexCode_wired e q.addAt (List.range t)).append
    (Wired.prepend e f (q.first d) (Wired.nil m))

theorem code_length : (q.code e f d t).length = t + 1 := by
  simp [code, indexCode_length]

theorem code_width {w : ℕ} (hn : n ≤ w) (hm : m ≤ w) : RowWidth w (q.code e f d t) := by
  unfold code
  refine (indexCode_bound e q.addAt (List.range t) hn).append ?_
  intro l hl
  rw [List.mem_singleton.mp hl]
  exact ⟨hn, (indexLayer_length e f (q.first d)).le.trans hm, indexLayer_valid e f (q.first d)⟩

end GroupOrder

variable {J X : Type} [Fintype X] [DecidableEq X] (U : J → Finset X) [DecidableEq J]
  {n m : ℕ} (e : LeafIndex U ≃ Fin n) (f : Finset X ≃ Fin m)
  (keys : List (LeafIndex U)) (d : LeafIndex U) (xs : List X) (t : ℕ)

theorem leafRows_wired : Wired n (leafRows U e f keys d xs t) m :=
  ((indexCode_wired e (visibleGate U) xs).append
    ((bySubset U keys).code_wired e f d t)).append (indexCode_wired f subsetGate xs.reverse)

theorem leafRows_length :
    (leafRows U e f keys d xs t).length = xs.length + (t + 1) + xs.length := by
  simp only [leafRows, List.length_append, indexCode_length, GroupOrder.code_length,
    List.length_reverse]

theorem leafRows_width {w : ℕ} (hn : n ≤ w) (hm : m ≤ w) :
    RowWidth w (leafRows U e f keys d xs t) :=
  ((indexCode_bound e (visibleGate U) xs hn).append
    ((bySubset U keys).code_width e f d t hn hm)).append
      (indexCode_bound f subsetGate xs.reverse hm)

end Front
