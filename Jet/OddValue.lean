import Jet.Branches

/-! A shared suffix certificate determines the odd branch on every queried block. -/
namespace Jet.Chain

open Cslib Cslib.Circuits.Boolean

theorem odd_value {V : Type} [DecidableEq V] {w u s h d D m : ℕ}
    {W : Tester} {hw : w ≠ 0} {sites : Fin (s + 1) ↪ BinaryField w}
    {f : Fn V (BinaryField w)} {ops : List (Stage V)}
    (hard : W.hard h D) (bounded : Bounded f s ops) (suffix : m ≤ ops.length) (len : m ≤ s)
    (large : 8 * s ^ 2 ≤ Fintype.card (BinaryField w)) (room : SmallTest W h w s m d D)
    (fits : Fits hw f ops m d) (idx : Fin u ≃ V) (e pad : ℕ)
    (x : BitString (oddArity u w s e + pad)) :
    OddAccept W h d hw sites idx f ops m e pad x ↔
      oddOutput hw idx s e pad (truth f ops m) x = true := by
  have agree (P : Fn V (BinaryField w))
      (eq : ∀ i, P (query hw idx s e pad x i) = truth f ops m (query hw idx s e pad x i)) :
      oddOutput hw idx s e pad P x = oddOutput hw idx s e pad (truth f ops m) x := by
    unfold oddOutput padded Odd.amp xorPower
    refine congrArg (parity (Odd.reps w s (2 ^ e))) (funext fun i ↦ ?_)
    let block : BitString (u * w + w) := BitString.block (fun j ↦ x (Fin.castAdd pad j)) i
    exact congrArg (fun a : BinaryField w ↦
      BinaryField.equivBits hw a ⬝ᵥ fun j ↦ block (Fin.natAdd (u * w) j)) (eq i)
  constructor
  · rintro ⟨T, claim, ok, out⟩
    have terminal : LocalDepth hw f d := by
      intro n a y hy
      simpa only [truth_zero] using fits 0 (Nat.zero_le m) y hy
    have correct := agree (claim m) fun i ↦
      passes_sound hard bounded suffix len large terminal room (ok i)
    exact correct.symm.trans out
  · intro out
    obtain ⟨T, claim, ok⟩ := passes_complete (d := d) hw sites hard.1 bounded suffix fits
    refine ⟨T, claim, fun i ↦ (ok (query hw idx s e pad x i)).1, ?_⟩
    exact (agree (claim m) fun i ↦ (ok (query hw idx s e pad x i)).2).trans out

end Jet.Chain
