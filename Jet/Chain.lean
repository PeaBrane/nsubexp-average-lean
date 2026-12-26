import CslibFrontier.Logics.Propositional.QBF.Arithmetization
import Jet.ShortField

/-! Arithmetic stages in outermost-first order. A step reads the same
child twice, with one coordinate fixed to each Boolean endpoint. -/
namespace Jet.Chain

open Polynomial
abbrev Op := Cslib.Logic.PL.ArithQBF.Operator
abbrev Stage (V : Type) := Op × V
abbrev Point (V K : Type) := V → K
abbrev Fn (V K : Type) := Point V K → K

variable {V K : Type} [Field K]

def line (x y : Point V K) (a : K) : Point V K := fun i => x i + y i * a

def Degree (f : Fn V K) (d : ℕ) : Prop :=
  ∀ x y : Point V K, ∃ p : K[X], p.natDegree ≤ d ∧ ∀ a, p.eval a = f (line x y a)

def embed (σ : V → Bool) : Point V K := fun i => if σ i then 1 else 0

def lins (xs : List V) : List (Stage V) := xs.map fun v => (.lin,v)

def schedule (xs : List V) : List (Stage V) → List (Stage V)
  | [] => lins xs
  | op :: ops => lins xs ++ op :: schedule xs ops

variable [DecidableEq V]

def applyStage (o : Stage V) (f : Fn V K) : Fn V K :=
  fun z => o.1.apply (z o.2) (f (Function.update z o.2 0)) (f (Function.update z o.2 1))

def run (f : Fn V K) : List (Stage V) → Fn V K
  | [] => f
  | o :: os => applyStage o (run f os)

/-- The terminal has no rounds. A cons adds a test before all the child rounds. -/
def Bounded (f : Fn V K) (D : ℕ) : List (Stage V) → Prop
  | [] => Degree f D
  | o :: os => Degree (run f (o :: os)) D ∧ Bounded f D os

def bitRun (g : (V → Bool) → Bool) : List (Stage V) → (V → Bool) → Bool
  | [] => g
  | (o,v) :: ops => fun σ =>
    let b := bitRun g ops
    match o with
    | .lin => b σ
    | .ex => b (Function.update σ v false) || b (Function.update σ v true)
    | .all => b (Function.update σ v false) && b (Function.update σ v true)

end Jet.Chain
