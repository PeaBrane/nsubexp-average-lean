# How the verifier finds a hard slice without advice

This note follows the [checked Lean argument](Jet/AverageCase.lean). Its conclusion is the fixed-exponent NSUBEXP consequence of [AI Complexity Notes, Paper 4](https://github.com/jet-complexity/ai-complexity-notes/tree/main/papers/04-nsubexp-not-in-nc1). The proof uses the [qualitative transfer from minimum witness depth](https://doi.org/10.5281/zenodo.25664129) and constructs the requisite hard witnesses using machinery from the [worst-case formalization](https://github.com/PeaBrane/nsubexp-nc1-lean), which builds on [Kintali’s argument](https://shivakintali.github.io/papers/NEXP.pdf).

**Theorem.** There is one language L in NSUBEXP and an infinite set I such that for each positive integer a, at every sufficiently large n in I, every binary formula with at most nᵃ input leaves has absolute sign correlation at most n⁻ᵃ with L on the uniform n-bit cube. The same bound holds for predictors of depth at most a log₂ n. In particular L is outside nonuniform NC¹.

At any given length, a formula that computes the language exactly has correlation one. The useful feature of the theorem is that even a formula chosen separately for that length has almost no advantage. To allow size n³ and demand correlation at most n⁻¹⁰, for example, use the theorem at a = 10.

## Why minimum depth matters

Suppose a machine guesses a truth table and uses it as a source of pseudorandomness for checking another claim. One hard table would let an honest prover succeed. A dishonest prover could choose an easy table and exploit predictable challenges. We need selected lengths where the verifier accepts at least one table **and every table it accepts is hard**.

[The source construction](Jet/Adversary.lean) selects one succinct satisfiability instance at each index h using a time hierarchy argument. [The table](Jet/Pack.lean) stores an assignment together with values of decoder wires. Its address width is h + O(log h). A shallow circuit for this table would supply shallow functions for the individual wires. For any fixed depth multiplier a corresponding [short reader](Jet/Machine.lean) can use such functions to verify an instance. The hierarchy rules out a reader of that speed being correct on every sufficiently large selected instance.

The reader is sound even if the functions it needs do not exist. Hence a late disagreement with the source is a positive instance that the reader misses. A shallow accepted table there would force the reader to accept. This gives [unbounded minimum normalized depth](Jet/Verifier.lean) for one fixed polynomial-time tester.

## Using a lower bound with no known rate

Write ℓ = ⌊log₂ h⌋ + 1. A record at level k means that some table is accepted and no accepted table has depth at most k⁴ℓ. The record predicate is decidable by finite search. Running it to completion at index h could cost too much.

[The schedule](Jet/SlowClock.lean) runs bounded simulations for **earlier** indices. It chooses the largest reported level t up to ⌊log₂ ⌊log₂ h⌋⌋, with zero as a fallback. A level k is eligible only at indices i with k ≤ i < h. Every fixed record at i ≥ k is eventually visible, so t tends to infinity. At the first record of level k with h ≥ k, the schedule cannot already have reported a larger level. An earlier report of that strength would itself qualify, contradicting minimality. Thus [arbitrarily late records](Jet/Records.lean) supply enough depth for the current schedule.

The formalization uses three scales A = 128tℓ, b = tA and d = tb. The reserve t⁴ℓ eventually covers d and all fixed multiples of b + ℓ.

## Checking a computation with short field elements

[A fixed reduction](Jet/ClosedHard.lean) encodes each entry of a worst-case hard Boolean table by a quantified formula. The table has 3(b + 1) address bits and [requires De Morgan depth greater than b](Jet/HardAddress.lean#L29-L32). For a fixed c, set s = 2^(cb). The resulting chain has at most s stages, line degrees at most s and a field of 2^(2cb + 4) elements.

Each stage uses the two Boolean endpoints of one coordinate. The verifier guesses circuits for the values of successive suffixes. It evaluates a child circuit at s + 1 distinct sites along that coordinate and interpolates a line polynomial. The two endpoints must yield the claimed parent value. The value at a fresh field element must agree with the next claim. At the end, the verifier evaluates the [terminal polynomial](Jet/Terminal.lean) directly.

If a false claim becomes true in one round, two distinct degree-at-most-s polynomials must agree at the fresh point. Summed over at most s rounds, the [soundness bound](Jet/ChainTest.lean) is at most 1/8. The verifier replaces uniform challenges by [enumerating a sample](Jet/EnumSeed.lean) generated from an accepted hard table. If a shallow test for a false claim passed the whole sample, reconstruction would contradict the minimum depth bound. [One tuple of circuits](Jet/Certificate.lean) is fixed across the sample. The verifier checks the tuple’s depth and the sampled challenges without deciding hardness of the current witness table.

## Two branches, one language

At a good record there are two possibilities.

1. **All suffixes fit.** At every table address all the necessary suffix functions have depth at most d. On an even length, a separate certificate at each address can therefore recover every entry. The language evaluates a [hardness amplification](Jet/Diagonal.lean) of this table. Excess correlation would give a forbidden circuit for the original table.
2. **Some suffix fails.** At one address, start at the easy terminal and extend the suffix until the first depth failure. Let m denote the preceding suffix length. That suffix still has short certificates. A predictor with excess correlation for its [amplified output](Jet/Odd.lean) would reconstruct a shallow circuit for the suffix. Applying one more stage would then contradict the [first failure](Jet/Failure.lean). The corresponding odd length encodes the address and m. One tuple serves every output query.

Only the proof selects which case supplies hardness. [The language](Jet/Tagged.lean) defines both cases at all permitted lengths. The parity and [length tags](Jet/TagDecode.lean) prevent a prover from changing the chosen parameters. The machine receives no list of good records, addresses or hard stages.

## The time bound and the common set

[The verifier](Jet/Recognizes.lean) is sound on arbitrary strings. On a member, the [framed evidence](Jet/Framing.lean) fits in 2^(h^61) bits. Including a unary prefix raises the convenient bound to 2^(h^62). The [decoder](Jet/StructuredProof.lean) tries each possible split and recomputes the schedule. The check takes polynomial time in the input and certificate length.

Every successful construction has n ≥ 2^A. Since t tends to infinity, for each fixed r a polynomial in n + 2^(h^62) fits into the root-time bound 2^⌊n^(1/r)⌋ up to a constant. The [time proof](Jet/Timing.lean) absorbs the finitely many exceptional lengths. L is fixed before r is chosen.

On even lengths the logarithm of the input length is O(A) and the available depth budget is proportional to b. On odd lengths these quantities are O(b) and proportional to d. Both ratios grow with t. [Taking the range of the selected lengths](Jet/Qualitative.lean#L71-L93) gives one infinite set I before choosing an exponent. Removing a finite initial image handles repetitions. [Balancing formulas](Jet/LeafBound.lean) preserves this same set.

## A note on the machine model

The Lean theorem uses [time-bounded accepting runs](Shared/Complexity/Definitions/Classes.lean#L39-L42). Here is the informal conversion to a machine that halts on all branches. For a desired r, use the verifier at 3r. Put T = 2^⌊n^(1/(3r))⌋ and let c be its fixed constant. Guess at most cT + c bits and simulate for at most cT + c steps. Accept exactly when the verifier has halted with output [true]. With fixed r, one can compute the integer root by testing successive powers in polynomial time in n and generate a unary budget by repeated doubling. Even quadratic overhead in T plus polynomial time in n fits in O(2^⌊n^(1/r)⌋). This conversion lies outside the Lean statement.

The schedule has no specified growth rate beyond divergence. This is why the argument gives the qualitative conclusion while leaving Paper 4’s explicit time–hardness tradeoff open here.
