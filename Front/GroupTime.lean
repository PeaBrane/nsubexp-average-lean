import Front.TermTime
import Front.ListLayerTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {X : Type} {x : X ↪ List Bool} {keys : X → List TermLabel}

theorem addAt_time {step : X → ℕ} {item : X → TermLabel}
    (hk : ComputableInPolyTime keys x (encList encTermLabel))
    (hs : ComputableInPolyTime step x encUnary)
    (hi : ComputableInPolyTime item x encTermLabel) :
    ComputableInPolyTime (fun z => (groupByKey Prod.snd (keys z)).addAt (step z) (item z))
      x (encIndexGate encTermLabel) := by
  have parts := hi
  unfold encTermLabel at parts
  have group := memberTerms_time.comp (hk.prod parts.snd')
  have rank := unary_to_binary.comp ((idxOf encTermLabel).comp (group.prod hi))
  have next := binary_add' rank (binary_two_pow.comp hs)
  have test := binary_lt' next (unary_to_binary.comp (length_list' group))
  have read := listGetD_binary (encA := encTermLabel) (0,[]) group next
  have yes := (const (encOut := encPairBit) (false,true)).prod (hi.prod read)
  have no := (const (encOut := encPairBit) (false,false)).prod (hi.prod hi)
  have run := ComputableInPolyTime.ite test yes no
  simp only [Function.comp_def, decide_eq_true_eq] at run
  unfold encIndexGate
  convert run using 1
  funext z
  let q := groupByKey Prod.snd (keys z)
  let a := item z
  let l := q.group (q.key a)
  let j := q.rank a + 2 ^ step z
  change q.addAt (step z) a =
    if j < l.length then ((false,true),a,l.getD j (0,[])) else ((false,false),a,a)
  unfold GroupOrder.addAt
  by_cases h : j < l.length
  · rw [if_pos h, List.getElem?_eq_getElem h, ← List.getElem_eq_getD (h := h) (0,[])]
  · rw [if_neg h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem first_time {d : X → TermLabel} {s : X → SubsetLabel}
    (hk : ComputableInPolyTime keys x (encList encTermLabel))
    (hd : ComputableInPolyTime d x encTermLabel) (hs : ComputableInPolyTime s x encSubsetLabel) :
    ComputableInPolyTime (fun z => (groupByKey Prod.snd (keys z)).first (d z) (s z))
      x (encIndexGate encTermLabel) := by
  have group := memberTerms_time.comp (hk.prod hs)
  have test := binary_lt' (const 0) (unary_to_binary.comp (length_list' group))
  have read := listGetD_binary (encA := encTermLabel) (0,[]) group (const 0)
  have yes := (const (encOut := encPairBit) (false,false)).prod (read.prod read)
  have no := (const (encOut := encPairBit) (true,false)).prod (hd.prod hd)
  have run := ComputableInPolyTime.ite test yes no
  simp only [Function.comp_def, decide_eq_true_eq] at run
  unfold encIndexGate
  convert run using 1
  funext z
  unfold GroupOrder.first
  cases (groupByKey Prod.snd (keys z)).group (s z) <;> rfl

end Front
