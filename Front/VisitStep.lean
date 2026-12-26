import Front.VisitFinish
import Front.VisitTime
import Front.NodeTime

namespace Front.Traversal
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def encParam := encProd (encList encNat) encUnary

theorem step_time {A : Type} [Inhabited A] {t : Traversal A} {v : A ↪ List Bool}
    (h : t.Timed v) :
    ComputableInPolyTime (fun z : (List ℕ × ℕ) × Pending A => t.step v z.1.1 z.1.2 z.2)
      (encProd encParam (encPending v)) (encPending v) := by
  have args := fst encParam (encPending v)
  have st := snd encParam (encPending v)
  unfold encParam encPending at args st
  have cs := st.fst'
  have xs := st.snd'
  have cmd := listHeadDWithInput cs (const default)
  unfold encVisit at cmd
  have z := cmd.snd'
  have d := cmd.fst'.snd'
  have tail := (listTail encVisit).comp cs
  have drop := listTail v
  have rest := drop.comp (drop.comp (drop.comp xs))
  have joined := (finish_time h).comp ((args.fst'.prod (d.prod z)).prod xs)
  have finishStep := tail.prod ((pushIfFits_time v).comp ((args.snd'.prod joined).prod rest))
  have leaf := h.1.comp (nodeLeaf_time.comp (z.prod args.fst'))
  have leafStep := tail.prod ((pushIfFits_time v).comp ((args.snd'.prod leaf).prod xs))
  have more := enter_time.comp ((args.prod ((unary_sub' d (const 1)).prod z)).prod tail)
  have next := ComputableInPolyTime.ite (d.decide_eq' (const 0)) leafStep (more.prod xs)
  have someStep := ComputableInPolyTime.ite cmd.fst'.fst' finishStep next
  have result := ComputableInPolyTime.ite ((listIsEmpty' encVisit).comp cs) st someStep
  simpa only [step, Function.comp_def, decide_eq_true_eq, encParam, encPending] using result

end Front.Traversal
