import Jet.Tuple
import Jet.BitCertificate
import Jet.Budget
import Jet.Compile
import Jet.ParamTime
import Jet.AddressList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-! Framed verifier inputs and the interface for one sampled suffix check. -/
namespace Jet.Chain
open Cslib Cslib.Complexity Turing.MultiTapeTM
open Cslib.Complexity.DepthPreservingBFNW.Internal

abbrev Evidence := List Bool × Bundles
abbrev encEvidence := encProd encBits encBundles
abbrev ProofData := ℕ × List Bool × ℕ × List Bool × List Evidence
abbrev encProofData := encProd encUnary
  (encProd encBits (encProd encUnary (encProd encBits (encList encEvidence))))
abbrev Input := List Bool × ℕ × ℕ × ProofData
abbrev encInput := encProd encBits (encProd encUnary (encProd encUnary encProofData))

def smallEvidence (p : ℕ) (A : Evidence) : Prop :=
  A.1.length ≤ p ∧ (encBundles A.2).length ≤ p

/-- All data needed for honest verification fit in the given padding.
The verifier will enforce the padding bound before relying on this fact. -/
structure Room (W : Tester) (c h t p : ℕ) : Prop where
  field : 2 ^ fieldWidth c (sampleBits h t) ≤ p
  depth : 2 ^ depthCap h t ≤ p
  stages : 2 ^ (c * sampleBits h t) ≤ p
  addresses : 2 ^ (3 * (sampleBits h t + 1)) ≤ p
  table : 2 ^ W.bits h ≤ p
  seeds : ∀ m ≤ 2 ^ (c * sampleBits h t),
    2 ^ bfnwSeed (W.bits h) (m * fieldWidth c (sampleBits h t)) ≤ p
  tag : 2 ^ codeBits c (sampleBits h t) ≤ p
  base : 2 ^ baseBits h t ≤ p
  sample : 2 ^ sampleBits h t ≤ p
  tuple : ∀ m ≤ 2 ^ (c * sampleBits h t), ∀ u ≤ 2 ^ (c * sampleBits h t),
    (m+1)*(2*(fieldWidth c (sampleBits h t)*
    (2*(u * fieldWidth c (sampleBits h t) + 2 ^ depthCap h t + 2)^3+1))+1) ≤ p

abbrev RunInput := ℕ × ℕ × ℕ × PrenexCNF × ℕ × Evidence × Words
abbrev encRunInput := encProd encUnary (encProd encUnary (encProd encUnary
  (encProd encPrenexCNF (encProd encUnary (encProd encEvidence encWords)))))

/-- Check the sample for one initial point, using a previously validated circuit tuple. -/
structure Runner (W : Tester) (c : ℕ) where
  run : RunInput → Bool
  poly : ComputableInPolyTime run encRunInput encBool
  spec : ∀ {h t p : ℕ} {q : PrenexCNF} {m : ℕ} {A : Evidence}
    {claim : ℕ → Fn (Coord q) (BinaryField (fieldWidth c (sampleBits h t)))},
    Room W c h t p → (stages q).length ≤ 2 ^ (c * sampleBits h t) →
    m ≤ (stages q).length →
    bitCodec.RepresentsTuple (fieldWidth_ne c (sampleBits h t)) (index q)
      claim (depthCap h t) m A.2 →
    ∀ x, run (h,t,p,q,m,A,vec (fieldWidth_ne c (sampleBits h t)) (index q) x) = true ↔
      Passes W h (fieldWidth_ne c (sampleBits h t)) (nodes c (sampleBits h t))
      (last q) (stages q) m (depthCap h t) A.1 claim x

end Jet.Chain
