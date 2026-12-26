import Front.ChildLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def different (x y : SubsetLabel) (j : ℕ) := decide (j ∈ x) != decide (j ∈ y)

def nearOn (x y s : SubsetLabel) :=
  decide ((s.filter (different x y)).length ≤ s.length / 4)

def clashes (sets : LabelList) (x y : SubsetLabel) := sets.any (nearOn x y)

def chooseViews (sets candidates : LabelList) := candidates.eraseDupsBy (clashes sets)

theorem different_time :
    ComputableInPolyTime (fun p : (SubsetLabel × SubsetLabel) × ℕ => different p.1.1 p.1.2 p.2)
      (encProd (encProd encSubsetLabel encSubsetLabel) encNat) encBool := by
  have xor : ComputableInPolyTime (fun t : Bool × Bool => t.1 != t.2)
      (encProd encBool encBool) encBool := of_finite _
  have views := fst (encProd encSubsetLabel encSubsetLabel) encNat
  have j := snd (encProd encSubsetLabel encSubsetLabel) encNat
  unfold encSubsetLabel at views
  exact xor.comp ((decide_mem views.fst' j).prod (decide_mem views.snd' j))

theorem nearOn_time :
    ComputableInPolyTime (fun p : (SubsetLabel × SubsetLabel) × SubsetLabel => nearOn p.1.1 p.1.2 p.2)
      (encProd (encProd encSubsetLabel encSubsetLabel) encSubsetLabel) encBool := by
  have pair := fst (encProd encSubsetLabel encSubsetLabel) encSubsetLabel
  have s := snd (encProd encSubsetLabel encSubsetLabel) encSubsetLabel
  unfold encSubsetLabel at s
  exact unary_le' (length_list' (filterWith different_time pair s)) ((unary_div_const 4).comp (length_list' s))

theorem chooseViews_time :
    ComputableInPolyTime (fun z : LabelList × LabelList => chooseViews z.1 z.2)
      (encProd encLabels encLabels) encLabels := by
  let e := encProd encLabels encLabels
  let a := encSubsetLabel
  let b := encProd (encProd e a) a
  have views := fst b a
  have test := nearOn_time.comp ((views.fst'.snd'.prod views.snd').prod (snd b a))
  have sets := (fst (encProd e a) a).fst'.fst'
  have run := anyWithInput (test := fun p : ((LabelList × LabelList) × SubsetLabel) × SubsetLabel =>
    nearOn p.1.2 p.2) sets test
  exact eraseDupsByWithInput (r := fun z : LabelList × LabelList => clashes z.1)
    (snd encLabels encLabels) run

end Front
