import Front.LeafProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem removeLabel_time :
    ComputableInPolyTime (fun z : ℕ × SubsetLabel ↦ removeLabel z.1 z.2)
      (encProd encNat encSubsetLabel) encSubsetLabel := by
  have test : ComputableInPolyTime (fun t : ℕ × ℕ ↦ decide (t.2 ≠ t.1))
      (encProd encNat encNat) encBool :=
    (snd encNat encNat).decide_ne (fst encNat encNat)
  exact filterWith test (fst encNat encSubsetLabel) (snd encNat encSubsetLabel)

theorem subTerm_time :
    ComputableInPolyTime (fun z : ℕ × TermLabel ↦ subTerm z.1 z.2)
      (encProd encNat encTermLabel) (encIndexGate encTermLabel) := by
  have i := fst encNat encTermLabel
  have term := snd encNat encTermLabel
  have parts := term
  unfold encTermLabel at parts
  have removed := removeLabel_time.comp (i.prod parts.snd')
  have run := ComputableInPolyTime.ite (decide_mem parts.snd' i)
    ((const (encOut := encPairBit) (true, false)).prod (term.prod (parts.fst'.prod removed)))
    ((const (encOut := encPairBit) (false, false)).prod (term.prod term))
  simp only [Function.comp_def, decide_eq_true_eq] at run
  exact run

theorem addSubset_time :
    ComputableInPolyTime (fun z : ℕ × SubsetLabel ↦ addSubset z.1 z.2)
      (encProd encNat encSubsetLabel) (encIndexGate encSubsetLabel) := by
  have i := fst encNat encSubsetLabel
  have s := snd encNat encSubsetLabel
  have run := ComputableInPolyTime.ite (decide_mem s i)
    ((const (encOut := encPairBit) (false, true)).prod (s.prod removeLabel_time))
    ((const (encOut := encPairBit) (false, false)).prod (s.prod s))
  simp only [Function.comp_def, decide_eq_true_eq] at run
  exact run

theorem memberTerms_time :
    ComputableInPolyTime (fun z : List TermLabel × SubsetLabel ↦ (groupByKey Prod.snd z.1).group z.2)
      (encProd (encList encTermLabel) encSubsetLabel) (encList encTermLabel) := by
  have term := snd encSubsetLabel encTermLabel
  unfold encTermLabel at term
  have test := term.snd'.decide_eq' (fst encSubsetLabel encTermLabel)
  exact filterWith test (snd (encList encTermLabel) encSubsetLabel)
    (fst (encList encTermLabel) encSubsetLabel)

end Front
