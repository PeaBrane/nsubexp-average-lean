import Front.SumTransfer
import Front.LaneSigned
import Front.LaneSetup
import Front.LaneProgram

namespace Front
open SumsOfProducts Cslib Cslib.Encoding Turing.MultiTapeTM

/-- A finite ring computation on the short table. Neither tape positions
nor the assignments of the free bits occur in this specification. -/
def GateAgreement (builder : TemplateBuilder) (g : GateBuilder) : Prop :=
  ∀ {p : ℕ} (h : Fits p), ∃ (tree : CoreSchedule p) (n : ℕ)
      (keys : tree.network.Key ≃ Fin n) (out : CoreWords p ≃ Fin (2 ^ coreBits p)),
    builder (p, List.range (2 ^ coreBits p)) = rowTemplate h keys ∧
    ∀ (rows : ℕ) (R : Type) [CommRing R] (z : ℕ → R) (r : Fin rows) (x : CoreWords p),
      (g (setupProducts (p,rows))).foldl gateStep z (r.val * 2 ^ coreBits p + (out x).val) =
        tree.network.restore (fun k => z (r.val * n + (keys k).val)) x

def runGates (g : GateBuilder) (v : ProductInput) :=
  (generateGates g v).foldl laneStep (startWords v)

variable {builder : TemplateBuilder} {g : GateBuilder}

theorem GateAgreement.restores (ok : GateAgreement builder g) : Restores builder (runGates g) := by
  intro p h
  obtain ⟨tree,n,keys,out,gen,correct⟩ := ok h
  refine ⟨tree,n,keys,out,gen,?_⟩
  intro rows ys _ r u x
  let v : ProductInput := ((p,rows),ys)
  let b := sumBits (p,rows)
  let z := fun j => ((startWords v).getD (j * 2 ^ freeBits p + u.val) 0 : ZMod (2 ^ b))
  refine (arrange_eval b (freeBits p) (g (setupProducts (p,rows))) (startWords v) u
    (r.val * 2 ^ coreBits p + (out x).val)).trans ?_
  refine (correct rows (ZMod (2 ^ b)) z r x).trans ?_
  apply congrArg (fun f : tree.network.Key → ZMod (2 ^ b) => tree.network.restore f x)
  funext k
  exact startWords_get v (productIndex p n r.val (keys k).val u.val)

theorem transfer_of_gates (build : ComputableInPolyTime builder encWidthSetup encTemplate)
    (poly : ComputableInPolyTime g encProductSetup encGateCode)
    (budget : LaneBudget (generateGates g)) (ok : GateAgreement builder g) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  have gen : FromProducts encLaneCode (generateGates g) := product_setup (prepareGates_time poly)
  exact transfer_of_restoration build (budget.execute gen startWords_time) ok.restores

end Front
