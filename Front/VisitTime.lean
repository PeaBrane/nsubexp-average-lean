import Front.Traversal

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem pushIfFits_time {A : Type} (v : A ↪ List Bool) :
    ComputableInPolyTime (fun z : (ℕ × A) × List A ↦ pushIfFits v z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary v) (encList v)) (encList v) := by
  have item := fst (encProd encUnary v) (encList v)
  have stack := snd (encProd encUnary v) (encList v)
  have fits := unary_le' ((encoding_length v).comp item.snd') item.fst'
  have pushed := (ComputableInPolyTime.cons v).comp (item.snd'.prod stack)
  have run := ComputableInPolyTime.ite fits pushed stack
  simp only [Function.comp_def, decide_eq_true_eq] at run
  exact run

theorem Traversal.enter_time :
    ComputableInPolyTime (fun z : ((List ℕ × ℕ) × ℕ × NodeInput) × List Visit ↦
      Traversal.enter z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2)
      (encProd (encProd (encProd (encList encNat) encUnary) (encProd encUnary encNodeInput))
        (encList encVisit)) (encList encVisit) := by
  let arg := encProd (encProd (encList encNat) encUnary) (encProd encUnary encNodeInput)
  have cmd := fst arg (encList encVisit)
  have stack := snd arg (encList encVisit)
  have limit := cmd.fst'.snd'
  have node := cmd.snd'.snd'
  have fork := splitNode_time.comp (node.prod cmd.fst'.fst')
  unfold encForkOutput at fork
  have tag (b : Bool) := (const (encOut := encBool) b).prod cmd.snd'.fst'
  have push := pushIfFits_time encVisit
  have merge := push.comp ((limit.prod ((tag true).prod node)).prod stack)
  have diag := push.comp ((limit.prod ((tag false).prod fork.snd'.snd'.snd')).prod merge)
  have right := push.comp ((limit.prod ((tag false).prod fork.snd'.snd'.fst')).prod diag)
  exact push.comp ((limit.prod ((tag false).prod fork.snd'.fst')).prod right)

end Front
