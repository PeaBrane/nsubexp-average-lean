import Front.Traversal
import Front.RowTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace Front.Traversal
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem finish_time {A : Type} [Inhabited A] {t : Traversal A} {v : A ↪ List Bool}
    (h : t.Timed v) :
    ComputableInPolyTime (fun z : (List ℕ × ℕ × NodeInput) × List A =>
      t.finish z.1.1 z.1.2.1 z.1.2.2 z.2)
      (encProd (encProd (encList encNat) (encProd encUnary encNodeInput)) (encList v)) v := by
  let e := encProd (encList encNat) (encProd encUnary encNodeInput)
  have arg := fst e (encList v)
  have fork := splitNode_time.comp (arg.snd'.snd'.prod arg.fst')
  unfold encForkOutput at fork
  have xs := snd e (encList v)
  have ys := (listTail v).comp xs
  have zs := (listTail v).comp ys
  have left := listHeadDWithInput zs (const (default : A))
  have right := listHeadDWithInput ys (const (default : A))
  have diag := listHeadDWithInput xs (const (default : A))
  exact h.2.comp (arg.snd'.prod (fork.fst'.prod (left.prod (right.prod diag))))

theorem visitCount_time :
    ComputableInPolyTime (fun p : ℕ => 2 * (SumsOfProducts.blockCount p)^2) encUnary encUnary :=
  unary_mul' (const 2) ((unary_pow 2).comp block_time)

end Front.Traversal
