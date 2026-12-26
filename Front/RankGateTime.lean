import Front.RankProgram

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {A : Type} {e : A ↪ List Bool} {x y : A → RankKey}

private theorem timeRankGate (tag : SignedBit) (hx : ComputableInPolyTime x e encRankKey)
    (hy : ComputableInPolyTime y e encRankKey) :
    ComputableInPolyTime (fun a ↦ (tag, x a, y a)) e (encIndexGate encRankKey) :=
  (const (encOut := encPairBit) tag).prod (hx.prod hy)

private theorem bankKey (i : Fin 6) {s : A → SubsetLabel}
    (hs : ComputableInPolyTime s e encSubsetLabel) :
    ComputableInPolyTime (fun a ↦ (i, s a)) e encRankKey :=
  (const (encOut := encBank) i).prod hs

private theorem bankTest (i : Fin 6) (hx : ComputableInPolyTime x e encRankKey) :
    ComputableInPolyTime (fun a ↦ decide ((x a).1 = i)) e encBool := by
  unfold encRankKey at hx
  exact hx.fst'.decide_eq' (const i)

private theorem rankTest {k : A → ℕ} (hx : ComputableInPolyTime x e encRankKey)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun a ↦ decide ((x a).2.length = k a)) e encBool := by
  unfold encRankKey at hx
  exact flagEq_time (length_list' hx.snd') hk

private theorem initBank (i : Fin 6) {k : A → ℕ} (hx : ComputableInPolyTime x e encRankKey)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun a ↦
      if (x a).2.length = k a then carry (i, (x a).2) else clearGate (x a))
      e (encIndexGate encRankKey) := by
  have parts := hx
  unfold encRankKey at parts
  have key := bankKey i parts.snd'
  have run := ComputableInPolyTime.ite (rankTest hx hk)
    (timeRankGate (false, false) key key) (timeRankGate (true, false) hx hx)
  simp only [decide_eq_true_eq] at run
  exact run

private theorem bothTests {p q : A → Bool} (hp : ComputableInPolyTime p e encBool)
    (hq : ComputableInPolyTime q e encBool) :
    ComputableInPolyTime (fun a ↦ p a && q a) e encBool := by
  have test : ComputableInPolyTime (fun t : Bool × Bool ↦ t.1 && t.2)
      (encProd encBool encBool) encBool := of_finite _
  exact test.comp (hp.prod hq)

theorem rankInit_time :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × RankKey ↦ rankInit List.length z.1.1 z.1.2 z.2)
      (encProd encRankPair encRankKey) (encIndexGate encRankKey) := by
  have p := fst encRankPair encRankKey
  unfold encRankPair at p
  have key := snd encRankPair encRankKey
  have run := ComputableInPolyTime.ite (bankTest 3 key) (initBank 0 key p.snd')
    (ComputableInPolyTime.ite (bankTest 4 key) (initBank 1 key (unary_sub' p.fst' p.snd'))
      (timeRankGate (false, false) key key))
  simp only [decide_eq_true_eq] at run
  exact run

theorem rankAccumulate_time :
    ComputableInPolyTime (fun z : ℕ × RankKey ↦ rankAccumulate List.length z.1 z.2)
      (encProd encUnary encRankKey) (encIndexGate encRankKey) := by
  have key := snd encUnary encRankKey
  have parts := key
  unfold encRankKey at parts
  have test := bothTests (bankTest 5 key) (rankTest key (fst encUnary encRankKey))
  have run := ComputableInPolyTime.ite test (timeRankGate (false, true) key (bankKey 3 parts.snd'))
    (timeRankGate (false, false) key key)
  simp only [← Bool.decide_and, decide_eq_true_eq] at run
  exact run

theorem rankMultiply_time :
    ComputableInPolyTime rankMultiply encRankKey (encIndexGate encRankKey) := by
  have key : ComputableInPolyTime id encRankKey encRankKey := id'
  have right := bankKey 4 (snd encBank encSubsetLabel)
  have run := ComputableInPolyTime.ite (bankTest 3 key) (timeRankGate (true, true) key right)
    (timeRankGate (false, false) key key)
  simp only [decide_eq_true_eq] at run
  exact run

theorem resetRank_time : ComputableInPolyTime resetRank encRankKey (encIndexGate encRankKey) := by
  have key : ComputableInPolyTime id encRankKey encRankKey := id'
  have run := ComputableInPolyTime.ite (bankTest 5 key) (timeRankGate (true, false) key key)
    (timeRankGate (false, false) key key)
  simp only [decide_eq_true_eq] at run
  exact run

theorem finishRank_time :
    ComputableInPolyTime finishRank encSubsetLabel (encIndexGate encRankKey) := by
  have s : ComputableInPolyTime id encSubsetLabel encSubsetLabel := id'
  exact timeRankGate (true, false) (bankKey 5 s) (bankKey 2 s)

theorem sweepKey_time (neg : Bool) :
    ComputableInPolyTime (fun z : ℕ × RankKey ↦ sweepKey neg z.1 z.2)
      (encProd encNat encRankKey) (encIndexGate encRankKey) := by
  have useBank : ComputableInPolyTime (fun b : Fin 6 ↦ b == 3 || (!neg && b == 4))
      encBank encBool := of_finite _
  have i := fst encNat encRankKey
  have key := snd encNat encRankKey
  have parts := key
  unfold encRankKey at parts
  have test := bothTests (decide_mem parts.snd' i) (useBank.comp parts.fst')
  have smaller := parts.fst'.prod (removeLabel_time.comp (i.prod parts.snd'))
  exact ComputableInPolyTime.ite test
    (timeRankGate (if neg then (true, false) else (false, true)) key smaller)
    (timeRankGate (false, false) key key)

end Front
