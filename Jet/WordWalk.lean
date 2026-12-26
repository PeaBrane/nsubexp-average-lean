import Jet.WordTypes
import Jet.PointWords
import Jet.LineWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! # A uniform suffix verifier over encoded points and fresh letters -/

namespace Jet.Chain

open Cslib Turing.MultiTapeTM

private abbrev WalkAcc := Bool × Words × Words
private abbrev encWalk := encProd encBool (encProd encWords encWords)

private def walkStep (ops : Instructions) (P : ℕ → Words → List Bool → Bool)
    (s : WalkAcc) (j : ℕ) : WalkAcc :=
  if s.2.1.isEmpty then (false, s.2)
  else
    let a := s.2.1.headD []
    (s.1 && P j s.2.2 a, s.2.1.tail, s.2.2.set (instruction ops j).2 a)

private def walkDone (Q : Words → Bool) (s : WalkAcc) : Bool :=
  (s.1 && s.2.1.isEmpty) && Q s.2.2

/-- Round indices decrease while the fresh letters are consumed from left to right. -/
def walkWords (ops : Instructions) (m : ℕ) (X letters : Words)
    (P : ℕ → Words → List Bool → Bool) (Q : Words → Bool) : Bool :=
  walkDone Q ((List.range m).reverse.foldl (walkStep ops P) (true, letters, X))

section Correctness

variable {V : Type} [DecidableEq V] {u w m : ℕ}
    (hw : w ≠ 0) (idx : Fin u ≃ V) {ops : List (Stage V)}
    {T : SuffixTest (BinaryField w) (Point V (BinaryField w))}
    {P : ℕ → Words → List Bool → Bool} {Q : Words → Bool}

private theorem walkStep_vec {j : ℕ} (hj : j < ops.length) (x : Point V (BinaryField w))
    (a : BinaryField w) (rest : Words) (ok : Bool) :
    walkStep (instructions idx ops) P (ok, fieldWord hw a :: rest, vec hw idx x) j =
      (ok && P j (vec hw idx x) (fieldWord hw a), rest, vec hw idx (step ops j x a)) := by
  change (ok && P j (vec hw idx x) (fieldWord hw a), rest,
    (vec hw idx x).set (instruction (instructions idx ops) j).2 (fieldWord hw a)) = _
  rw [instruction_eq idx hj, step, dif_pos hj]
  exact congrArg (fun X ↦ (ok && P j (vec hw idx x) (fieldWord hw a), rest, X))
    (vec_set hw idx x (stageAt ops j hj).2 a)

private theorem walk_fold_iff (hm : m ≤ ops.length) (hs : T.step = step ops)
    (hp : ∀ j < m, ∀ x a, P j (vec hw idx x) (fieldWord hw a) = true ↔ T.passes j x a)
    (hq : ∀ x, Q (vec hw idx x) = true ↔ T.terminal x)
    (x : Point V (BinaryField w)) (y : Fin m → BinaryField w) (ok : Bool) :
    walkDone Q ((List.range m).reverse.foldl (walkStep (instructions idx ops) P)
      (ok, List.ofFn (fun i ↦ fieldWord hw (y i)), vec hw idx x)) = true ↔
        ok = true ∧ T.accepts m x y := by
  induction m generalizing x ok with
  | zero =>
    simp [walkDone, SuffixTest.accepts, hq]
  | succ j ih =>
    have hj : j < ops.length := hm
    have hp' := fun i (hi : i < j) ↦ hp i (Nat.lt_succ_of_lt hi)
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, List.ofFn_succ, walkStep_vec hw idx hj]
    have tail := ih (Nat.le_of_lt hj) hp' (step ops j x (y 0)) (Fin.tail y)
      (ok && P j (vec hw idx x) (fieldWord hw (y 0)))
    rw [SuffixTest.accepts, hs]
    simpa only [Bool.and_eq_true, hp j (Nat.lt_succ_self j), and_assoc] using! tail

/-- On an encoded state and exactly m fresh letters, the interpreter runs the suffix test. -/
theorem walkWords_iff (hm : m ≤ ops.length) (hs : T.step = step ops)
    (hp : ∀ j < m, ∀ x a, P j (vec hw idx x) (fieldWord hw a) = true ↔ T.passes j x a)
    (hq : ∀ x, Q (vec hw idx x) = true ↔ T.terminal x)
    (x : Point V (BinaryField w)) (y : Fin m → BinaryField w) :
    walkWords (instructions idx ops) m (vec hw idx x) (List.ofFn fun i ↦ fieldWord hw (y i))
      P Q = true ↔ T.accepts m x y := by
  exact (walk_fold_iff hw idx hm hs hp hq x y true).trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

end Correctness

-- Consuming a framed letter frees at least as much space as replacing a point coordinate.
private theorem walkStep_size (ops : Instructions) (P : ℕ → Words → List Bool → Bool)
    (s : WalkAcc) (j : ℕ) : (encWalk (walkStep ops P s j)).length ≤ (encWalk s).length := by
  obtain ⟨ok, letters, X⟩ := s
  cases letters with
  | nil =>
    change (encWalk (false, [], X)).length ≤ _
    simp only [encWalk, length_encProd, encBool_apply, List.length_singleton, le_refl]
  | cons a rest =>
    change (encWalk (ok && P j X a, rest, X.set (instruction ops j).2 a)).length ≤ _
    have h := length_encList_set_le encBits X (instruction ops j).2 a
    simp only [encWalk, length_encProd, encBool_apply, List.length_singleton, encWords,
      Turing.MultiTapeTM.length_encList, List.map_cons, List.sum_cons] at h ⊢
    omega

section Time

open Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {ops : α → Instructions} {m : α → ℕ}
    {X letters : α → Words} {P : α → ℕ → Words → List Bool → Bool} {Q : α → Words → Bool}

private theorem poly_walkStep (ho : ComputableInPolyTime ops enc encInstructions)
    (hp : ComputableInPolyTime (fun p : α × ℕ × Words × List Bool ↦
      P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd enc (encProd encUnary (encProd encWords encBits))) encBool) :
    ComputableInPolyTime (fun p : (α × WalkAcc) × ℕ ↦ walkStep (ops p.1.1) (P p.1.1) p.1.2 p.2)
      (encProd (encProd enc encWalk) encUnary) encWalk := by
  have h := fst (encProd enc encWalk) encUnary
  have hj := snd (encProd enc encWalk) encUnary
  have hα := h.fst'
  have hs := h.snd'
  have hl := hs.snd'.fst'
  have hx := hs.snd'.snd'
  have ha := listHeadDWithInput hl (const [])
  have hi := (poly_instruction (ho.comp hα) hj).snd'
  have hpass := hp.comp (hα.prod (hj.prod (hx.prod ha)))
  have hnext := listSetWithInput encBits hx hi ha
  have hfalse : ComputableInPolyTime (fun _ ↦ false)
      (encProd (encProd enc encWalk) encUnary) encBool := const false
  exact ((listIsEmpty' encBits).comp hl).ite (hfalse.prod hs.snd')
    ((bool_and' hs.fst' hpass).prod (((listTail encBits).comp hl).prod hnext))

/-- Polynomial time on arbitrary encoded inputs, with the tests sharing the input parameter. -/
theorem poly_walkWords (ho : ComputableInPolyTime ops enc encInstructions)
    (hm : ComputableInPolyTime m enc encUnary)
    (hx : ComputableInPolyTime X enc encWords)
    (hl : ComputableInPolyTime letters enc encWords)
    (hp : ComputableInPolyTime (fun p : α × ℕ × Words × List Bool ↦
      P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd enc (encProd encUnary (encProd encWords encBits))) encBool)
    (hq : ComputableInPolyTime (fun p : α × Words ↦ Q p.1 p.2) (encProd enc encWords) encBool) :
    ComputableInPolyTime
      (fun x ↦ walkWords (ops x) (m x) (X x) (letters x) (P x) (Q x)) enc encBool := by
  have hinit : ComputableInPolyTime (fun x ↦ (true, letters x, X x)) enc encWalk :=
    (const true).prod (hl.prod hx)
  have hlist := (listReverse encUnary).comp (range.comp hm)
  have hid : ComputableInPolyTime id enc enc := id'
  have hfold := foldlWith_inv (encA := encUnary)
    (step := fun x ↦ walkStep (ops x) (P x)) hid hlist hinit (poly_walkStep (P := P) ho hp)
    (fun x s ↦ (encWalk s).length ≤ (encWalk (true, letters x, X x)).length)
    (fun _ ↦ le_rfl) (fun _ s j _ h ↦ (walkStep_size _ _ s j).trans h)
    hinit.polyBounded_length (fun _ _ h ↦ h)
  exact bool_and' (bool_and' hfold.fst' ((listIsEmpty' encBits).comp hfold.snd'.fst'))
    (hq.comp (hid.prod hfold.snd'.snd'))

end Time
end Jet.Chain
