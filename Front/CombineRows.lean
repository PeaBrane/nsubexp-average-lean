import Front.JoinIndex
import Front.RankIOTime
import Front.RankPackSpec
import Front.RepeatRowsEval
import Front.RepeatRowsTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def combineRows (z : ℕ × RankData) := repeatRows z.1 (packRanks z.2)

theorem combineRows_time :
    ComputableInPolyTime combineRows (encProd encUnary encRankData) encRowCode := by
  open Turing.MultiTapeTM.ComputableInPolyTime in
    exact repeatRows_time.comp ((fst encUnary encRankData).prod
      (packRanks_time.comp (snd encUnary encRankData)))

variable {I X J R : Type} {d a l rows m t : ℕ} (r : Routing I X J d a l)
    (e : GroupIndex d a × Routing.ChildPoints d l ≃ Fin rows)
    (p : ↥r.sels ≃ Fin t) (f : Finset (Slots a) ≃ Fin m)

def Routing.combineRead (v : ℕ → R) (b : GroupIndex d a)
    (z : Routing.ChildPoints d l) (k : RankSource r.sels) :=
  v (blockOrder e (tripleOrder f p) ((b,z),k)).val

def Routing.mergeTables [CommRing R] (v : ℕ → R) :=
  r.combine
    (fun b s z => r.combineRead e p f v b z (.inl (.inl s)))
    (fun b s z => r.combineRead e p f v b z (.inl (.inr s)))
    (fun b s z => r.combineRead e p f v b z (.inr s))

theorem Routing.combine_eval [CommRing R] (cs : RowCode) (w : Wired (m+m+t) cs t)
    (eval : ∀ (v : ℕ → R) (s : ↥r.sels), evalRow cs v (p s).val =
      downRank r.order (fun a => tripleRead r.sels f p v (.inl (.inl a)))
        (fun a => tripleRead r.sels f p v (.inl (.inr a))) s.val.card s.val -
      tripleRead r.sels f p v (.inr s)) (v : ℕ → R) (x : Points I X) :
    evalRow (repeatRows rows cs) v (r.combineOrder e p x).val = r.mergeTables e p f v x := by
  obtain ⟨⟨⟨b,s⟩,z⟩,rfl⟩ := r.assemble.surjective x
  rw [r.combineOrder_index e p, w.repeated_eval (e (b,z)) v (p s), eval]
  simp only [Routing.mergeTables, Routing.combine, Equiv.symm_apply_apply,
    Routing.combineRead, blockOrder_index, tripleRead]

end Front
