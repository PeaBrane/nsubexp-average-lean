import Jet.LeafBound

/-! Independent chains per address. The same language handles all addresses.
Only the proof of existence of a hard length chooses a chain. -/
namespace Jet
open Complexity SumsOfProducts

/-- The first output at every address is the common diagonal. Its correctness
may require *all* chains to fit. Other outputs need only one local suffix. -/
structure AddressFamily (ι : Type) (L : Lang) (h t K : ℕ) where
  s : ι → ℕ
  n : ι → ℕ → ℕ
  F : ∀ x i, BoolFun (Fin (n x i))
  cost : ι → ℕ → ℕ
  loss : ι → ℕ
  terminal : ∀ x, cost x (s x) ≤ depthCap h t
  drop : ∀ x, ∀ i < s x, cost x i ≤ cost x (i+1) + loss x
  long : ∀ x, ∀ i ≤ s x, h ≤ n x i
  even : ∀ x, logSize (n x 0) ≤ K * baseBits h t
  odd : ∀ x, ∀ i < s x, logSize (n x (i+1)) ≤ K * sampleBits h t
  even_correct : (∀ x, suffixFits (cost x) (s x) (depthCap h t) 0) →
    ∀ x, slice L (n x 0) = F x 0
  odd_correct : ∀ x, ∀ i < s x, suffixFits (cost x) (s x) (depthCap h t) (i+1) →
    slice L (n x (i+1)) = F x (i+1)
  diagonal : ∀ x f, Easy f (sampleBits h t / K) →
    correlation (F x 0) (binaryPredictor f) ≤ 1 / (2:ℝ) ^ (sampleBits h t / K)
  reconstruct : ∀ x, ∀ i < s x, ∀ f, Easy f (depthCap h t / K) →
    1 / (2:ℝ) ^ (depthCap h t / K) < correlation (F x (i+1)) (binaryPredictor f) →
    cost x (i+1) + loss x ≤ depthCap h t

/-- Any chain containing a hard stage suffices. If none contains one,
joint correctness supplies the even output at an arbitrary address. -/
theorem AddressFamily.tower {ι : Type} [Nonempty ι] {L : Lang} {h t K : ℕ}
    (A : AddressFamily ι L h t K) : Nonempty (Tower L h t K) := by
  classical
  let fits x := suffixFits (A.cost x) (A.s x) (depthCap h t) 0
  have pick : ∃ x, fits x → ∀ y, fits y := by
    by_cases all : ∀ y, fits y
    · exact ⟨Classical.arbitrary ι, fun _ => all⟩
    obtain ⟨x,bad⟩ := not_forall.mp all
    exact ⟨x,fun ok => (bad ok).elim⟩
  obtain ⟨x,key⟩ := pick
  refine ⟨⟨A.s x,A.n x,A.F x,A.cost x,A.loss x,A.terminal x,A.drop x,A.long x,
    A.even x,A.odd x,?_,A.diagonal x,A.reconstruct x⟩⟩
  intro i bound ok
  cases i with
  | zero => exact A.even_correct (key ok) x
  | succ j => exact A.odd_correct x j bound ok

end Jet
