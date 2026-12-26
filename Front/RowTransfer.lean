import Front.GateBudget
import Front.RepeatTime
import Front.RepeatEval

namespace Front
open SumsOfProducts Cslib Cslib.Encoding Turing.MultiTapeTM

/-- Generate two finite lists for each width. The second list acts on just
one copy of the first list's signed products over an arbitrary ring. -/
def RowAgreement (builder : TemplateBuilder) (c : RowBuilder) : Prop :=
  ∀ {p : ℕ} (h : Fits p), ∃ (tree : CoreSchedule p) (n : ℕ)
      (keys : tree.network.Key ≃ Fin n) (out : CoreWords p ≃ Fin (2 ^ coreBits p)),
    let input := (p, List.range (2 ^ coreBits p))
    builder input = rowTemplate h keys ∧
    Wired n (c input) (2 ^ coreBits p) ∧
    ∀ (R : Type) [CommRing R] (z : ℕ → R) (x : CoreWords p),
      ((c input).map Prod.snd).foldl gateStep z (out x).val =
        tree.network.restore (fun k => z (keys k).val) x

variable {builder : TemplateBuilder} {c : RowBuilder}

theorem RowAgreement.gates (ok : RowAgreement builder c) :
    GateAgreement builder (repeatCode c) := by
  intro p h
  obtain ⟨tree,n,keys,out,gen,wired,correct⟩ := ok h
  refine ⟨tree,n,keys,out,gen,?_⟩
  intro rows R _ z r x
  let f := fun i => z (r.val * n + i)
  exact (wired.repeat_eval r z f (fun _ _ => rfl) (out x).val (out x).isLt).trans
    (correct R f x)

theorem transfer_of_rows (build : ComputableInPolyTime builder encWidthSetup encTemplate)
    (poly : ComputableInPolyTime c encWidthSetup encRowCode)
    (size : RowSize c) (ok : RowAgreement builder c) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 :=
  transfer_of_gates build (repeatCode_time poly) size.repeatCode_size.budget ok.gates

end Front
