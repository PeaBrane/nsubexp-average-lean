import Front.RankFill
import Front.TripleOrder
import Front.RankCompiler

namespace Front

variable {X : Type} [DecidableEq X] (S : Finset (Finset X))
    {m t : ℕ} (f : Finset X ≃ Fin m) (p : ↥S ≃ Fin t)

def expandRank := indexLayer (tripleOrder f p) (bankOrder f) (fun k => carry (fillSource S k))
def selectRank := indexLayer f p (fun s => carry s.val)

theorem packRanks_eq (data : List ℕ × List ℕ) (u : Finset X → SubsetLabel)
    (hu : Function.Injective u) (tab : subsetTable data.1 data.2 = serial f u) :
    packRanks (data, serial p (fun s => u s.val)) =
      [expandRank S f p] ++ buildRanks data ++ [selectRank S f p] := by
  let v := fun k : RankSlot (Finset X) => (k.1, u k.2)
  have init := numbered_eq (tripleOrder f p) (bankOrder f) (sourceLabel S u) v
    (sourceLabel_injective S u hu) _ _ (fillGate_eq S u hu p)
  have out := numbered_eq f p u (fun s => u s.val) hu (fun s => carry s.val) carry (fun _ => rfl)
  simp only [packRanks, tab, rowInputs_serial S f p u, rankKeys_serial f u, out]
  rw [show numbered (serial (tripleOrder f p) (sourceLabel S u))
    (serial (bankOrder f) (fun k => (k.1, u k.2))) (fillGate (serial p (fun s => u s.val))) =
      expandRank S f p from init]
  rfl

private theorem oneLayer {A B : Type} {n k w : ℕ} (e : A ≃ Fin n) (g : B ≃ Fin k)
    (gate : B → IndexedGate A) (hin : n ≤ w) (hout : k ≤ w) :
    RowWidth w [indexLayer e g gate] := by
  intro l hl
  rw [List.mem_singleton.mp hl]
  exact ⟨hin, (indexLayer_length e g gate).le.trans hout, indexLayer_valid e g gate⟩

theorem packed_width {cs : RowCode} (h : RowWidth (6*m) cs) (small : t ≤ m) :
    RowWidth (6*m) ([expandRank S f p] ++ cs ++ [selectRank S f p]) :=
  ((oneLayer (tripleOrder f p) (bankOrder f) (fun k => carry (fillSource S k))
    (by omega) le_rfl).append h).append (oneLayer f p (fun s => carry s.val) (by omega) (by omega))

theorem packed_wired {cs : RowCode} (h : Wired (6*m) cs m) :
    Wired (m+m+t) ([expandRank S f p] ++ cs ++ [selectRank S f p]) t :=
  (Wired.prepend (tripleOrder f p) (bankOrder f) (fun k => carry (fillSource S k)) h).append
    (Wired.prepend f p (fun s => carry s.val) (Wired.nil t))

variable {R : Type} [CommRing R] (z : ℕ → R)

def tripleRead (k : RankSource S) := z (tripleOrder f p k).val

private theorem expand_read (b : Fin 6) (s : Finset X) :
    rankRead f (gateStep z (expandRank S f p).2) b s =
      tripleRead S f p z (fillSource S (b,s)) := by
  rw [rankRead, expandRank, indexLayer_eval]
  rfl

theorem packed_eval (xs : List X) (cs : RowCode) (s : ↥S)
    (eval : ∀ y : ℕ → R, evalRow cs y (f s.val).val =
      downRank xs (rankRead f y 0) (rankRead f y 1) s.val.card s.val - rankRead f y 2 s.val) :
    evalRow ([expandRank S f p] ++ cs ++ [selectRank S f p]) z (p s).val =
      downRank xs (fun a => tripleRead S f p z (.inl (.inl a)))
        (fun a => tripleRead S f p z (.inl (.inr a))) s.val.card s.val -
      tripleRead S f p z (.inr s) := by
  rw [evalRow_append, evalRow_append]
  let y := gateStep z (expandRank S f p).2
  change gateStep (evalRow cs y) (indexLayer f p (fun a => carry a.val)).2 (p s).val = _
  rw [indexLayer_eval]
  change evalRow cs y (f s.val).val = _
  rw [eval]
  have left : rankRead f y 0 = fun a => tripleRead S f p z (.inl (.inl a)) := by
    funext a
    exact expand_read S f p z 0 a
  have right : rankRead f y 1 = fun a => tripleRead S f p z (.inl (.inr a)) := by
    funext a
    exact expand_read S f p z 1 a
  have last : rankRead f y 2 s.val = tripleRead S f p z (.inr s) := by
    rw [show rankRead f y 2 s.val = _ from expand_read S f p z 2 s.val]
    simp [fillSource, s.property]
  rw [left, right, last]

end Front
