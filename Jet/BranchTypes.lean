import Jet.VerifierTypes
import Jet.CodeBounds

namespace Jet.Chain
open Cslib Cslib.Complexity Turing.MultiTapeTM
open Cslib.Complexity.DepthPreservingBFNW.Internal

abbrev EvenInput := ℕ × ℕ × ℕ × List Bool × List Bool × List Evidence
abbrev encEvenInput := encProd encUnary (encProd encUnary (encProd encUnary
  (encProd encBits (encProd encBits (encList encEvidence)))))
abbrev OddInput := ℕ × ℕ × ℕ × PrenexCNF × ℕ × List Bool × Evidence
abbrev encOddInput := encProd encUnary (encProd encUnary (encProd encUnary
  (encProd encPrenexCNF (encProd encUnary (encProd encBits encEvidence)))))

structure EvenChecker (W : Tester) (r : List Bool → PrenexCNF) (c K : ℕ) where
  run : EvenInput → Bool
  poly : ComputableInPolyTime run encEvenInput encBool
  spec : ∀ {h t p : ℕ} (word : List Bool), Room W c h t p →
    (∀ z : List Bool, z.length = 3 * (sampleBits h t + 1) →
      (stages (r (paddedAddress (sampleBits h t) z))).length ≤ 2 ^ (c * sampleBits h t)) →
    bfnwNg (3 * (sampleBits h t + 1)) (2 ^ (sampleBits h t / K)) ≤ word.length →
    (∀ T As, run (h,t,p,word,T,As) = true → evenWord W r c K h t word) ∧
    (evenWord W r c K h t word → ∃ T As, run (h,t,p,word,T,As) = true ∧ T.length ≤ p ∧
      As.length ≤ p ∧ ∀ A ∈ As, smallEvidence p A)

structure OddChecker (W : Tester) (c K : ℕ) where
  run : OddInput → Bool
  poly : ComputableInPolyTime run encOddInput encBool
  spec : ∀ {h t p : ℕ} {q : PrenexCNF} {m : ℕ} (word : List Bool), Room W c h t p →
    (stages q).length ≤ 2 ^ (c * sampleBits h t) → m ≤ (stages q).length →
    oddArity (arity q) (fieldWidth c (sampleBits h t)) (2 ^ (c * sampleBits h t))
      (depthCap h t / K) ≤ word.length →
    (∀ A, run (h,t,p,q,m,word,A) = true → oddWord W c K h t q m word) ∧
    (oddWord W c K h t q m word → ∃ A, run (h,t,p,q,m,word,A) = true ∧ smallEvidence p A)

end Jet.Chain
