import Front.CoreTemplate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- Either a constant bit or a position in the outer fixing. -/
abbrev BitSource := Bool × Bool × ℕ
def encSource := encProd encBool (encProd encBool encUnary)

def takeSource (v : ℕ) (s : BitSource) : Bool :=
  if s.1 then v.testBit s.2.2 else s.2.1

abbrev Recipe := (ℕ × ℕ) × (NumberedKey × NumberedKey) × List BitSource × List Bool

def encRecipe : Recipe ↪ List Bool :=
  encProd (encProd encUnary encUnary)
    (encProd (encProd encKey encKey) (encProd (encList encSource) encBits))

def runRecipe (u : ℕ × Recipe) : FactorSlot :=
  (u.2.1, u.2.2.1, u.2.2.2.1.map (takeSource u.1), u.2.2.2.2)

def padRecipe : Recipe := ((0,0), ((0,0,0),(0,0,0)), [], [])

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem takeSource_time {α : Type} {a : α ↪ List Bool} {v : α → ℕ} {s : α → BitSource}
    (hv : ComputableInPolyTime v a encNat) (hs : ComputableInPolyTime s a encSource) :
    ComputableInPolyTime (fun x => takeSource (v x) (s x)) a encBool := by
  unfold encSource at hs
  exact ComputableInPolyTime.ite hs.fst'
    (binary_testBit_binary hv (unary_to_binary.comp hs.snd'.snd')) hs.snd'.fst'

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem runRecipe_time :
    ComputableInPolyTime runRecipe (encProd encNat encRecipe) encSlot := by
  let input := encProd encNat encRecipe
  have r := snd encNat encRecipe
  unfold encRecipe at r
  have word : ComputableInPolyTime
      (fun u : ℕ × Recipe => u.2.2.2.1.map (takeSource u.1)) input encBits :=
    mapToBitsWithInput (f := fun u => takeSource u.1) r.snd'.snd'.fst'
      (takeSource_time ((fst encNat encRecipe).comp (fst input encSource)) (snd input encSource))
  exact r.fst'.prod (r.snd'.fst'.prod (word.prod r.snd'.snd'.snd'))

end Front
