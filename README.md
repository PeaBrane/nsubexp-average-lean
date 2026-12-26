# Average-case hardness for nonuniform NC¹ in Lean

[**Companion paper**](paper/average-case.pdf) · [LaTeX source](paper/average-case.tex) · [Zenodo v1](https://doi.org/10.5281/zenodo.25667315)

[**Main theorem**](Jet/AverageCase.lean#L48-L58) · [**Proof guide**](PROOF.md) · [**Axiom report**](audit/verification.txt) · [**Definitions**](Jet/Correlation.lean#L17-L39)

There is one language L in NSUBEXP and one infinite set I of input lengths with the following property. For each fixed positive integer a, at all sufficiently large n in I, **every Boolean formula with at most nᵃ input leaves has absolute uniform sign correlation at most n⁻ᵃ with L**. The same lengths work for arbitrary binary gates at depth at most a log₂ n. In particular, L lies outside nonuniform NC¹.

```lean
theorem nsubexp_average_case_not_nc_one :
    ∃ L ∈ Delay.NSUBEXP, L ∉ Complexity.NC 1 ∧
      ∃ I : Set ℕ, AverageCaseHardOn L I ∧ FormulaHardOn L I
```

Correlation is |2 Pr[agreement] − 1| on the uniform n-bit cube. The predictor may change at every length. The threshold may depend on a. Rounding up the larger of a desired size exponent and a desired error exponent gives both bounds at once. [FormulaHardOn](Jet/LeafBound.lean#L10-L14) counts input occurrences. Constants cost zero, so the bound also covers formulas with the same limit on total leaves.

This is the qualitative NSUBEXP consequence of [JetBrains Research, AI Complexity Notes, Paper 4](https://github.com/jet-complexity/ai-complexity-notes/tree/main/papers/04-nsubexp-not-in-nc1). We construct hard witnesses and apply the [qualitative witness-depth transfer](https://doi.org/10.5281/zenodo.25664129) using a delayed schedule and a polynomial verification protocol over short binary fields. The formal result leaves the paper’s explicit time–hardness tradeoff, growing exponents, advice variants and wide-gate results open here. The [earlier worst-case formalization](https://github.com/PeaBrane/nsubexp-nc1-lean) builds on [Shiva Kintali’s proof](https://shivakintali.github.io/papers/NEXP.pdf). The [earlier paper](paper/paper.pdf) covers the worst-case result.

## Time model

[NSUBEXP](Blocks/Delay.lean#L13-L15) fixes L before intersecting NTIME with bounds 2^⌊n^(1/r)⌋ over all positive integers r. [NTIME](Shared/Complexity/Definitions/Classes.lean#L39-L42) bounds the witness length and the accepting run of an ordinary verifier. [UniformVerifier](Jet/Qualitative.lean#L25-L36) supplies a single machine sound at every clock value. The language has no oracle or advice input. There is no separate Lean equivalence proof for a machine model that clocks every rejecting branch.

## How the proof fits together

1. [Growing witness hardness](Jet/Records.lean#L35) gives a tester. [A delayed schedule](Jet/SlowClock.lean#L26) supplies an unbounded polynomial-time clock. On selected indices, all accepted tables have high circuit depth.
2. [Hard tables](Jet/ClosedHard.lean) use CSLib Frontier’s Kannan language and a reduction to quantified formulas. Each address yields a sequence of low-degree field computations.
3. [The dichotomy](Jet/Dichotomy.lean) selects an even length when all the computations fit the depth budget. Otherwise an odd length identifies an address and a suffix. [Length decoding](Jet/TagDecode.lean) prevents a certificate from changing the selection.
4. [The sampled test](Jet/Certificate.lean) uses one accepted table and one tuple of claims across all challenges. [Even](Jet/Diagonal.lean) and [odd](Jet/Odd.lean) amplification turn a predictor with too much correlation into a shallow circuit for a hard function.
5. [The executable verifier](Jet/Runner.lean) checks a tuple of encoded circuits, reconstructs polynomial evaluations at each step and checks all sampled challenges. [The combined machine](Jet/Recognizes.lean) is sound on every input and has short proofs for every member.
6. [Structured proof decoding](Jet/StructuredProof.lean) recomputes the schedule from the certificate. [The final proof](Jet/AverageCase.lean) chooses one starting threshold large enough for both verification and hardness. It applies the [common-length argument](Jet/Qualitative.lean#L71-L93) and [formula balancing](Jet/LeafBound.lean) to the same language.

## Reproduce the average-case proof

Run from the repository root with Bash, Git, tar, awk and elan. The script fetches [CSLib Frontier at the pinned revision](https://github.com/cslib-community/cslib-frontier/tree/df1480dcbc971deebbb4a30042a34efba6b6e9e0) and uses its Lake manifest and Lean 4.38.0-rc2 toolchain. See [upstream sources and licenses](upstream/README.md).

```sh
LEAN_NUM_THREADS=12 ./scripts/check.sh --average-case
```

The five audits have [12](audit/accepting-tables.txt), [32](audit/average-case.txt), [33](audit/chains.txt), [77](audit/amplification.txt) and [64](audit/verification.txt) named reports with overlap. Both final declarations have no hypotheses. The axiom checks allow only `propext`, `Classical.choice` and `Quot.sound`.

# Worst-case NSUBEXP ⊄ nonuniform NC¹ in Lean

[**Read the paper**](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Checked proof revision](https://github.com/PeaBrane/nsubexp-nc1-lean/tree/bf0c051b9846a73c44347ded245cbba829d8864d)

The paper explains the delayed padding argument, the recursive subset convolution and the running time of the multitape verifier. Its file links point to the checked revision. To rebuild the PDF, run `latexmk -cd -pdf paper/paper.tex` from the repository root.

[**Theorem**](Front/Separation.lean). There exists one binary language L outside nonuniform NC¹ such that for every positive integer r, L belongs to NTIME(2^⌊n^(1/r)⌋).

```lean
theorem nsubexp_not_subset_nc1 :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1
```

The theorem has no hypotheses. The final [axiom report](audit/separation.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. This repository formalizes the worst-case separation in [Shiva Kintali’s manuscript](https://shivakintali.github.io/papers/NEXP.pdf). It makes no claim about who first proved or formalized the result.

## What the statement means

- [NSUBEXP](Blocks/Delay.lean) takes an intersection over r. The language is fixed before r is chosen. The [time class](Shared/Complexity/Definitions/Classes.lean) uses a deterministic multitape verifier with a binary witness. For T(n) = 2^⌊n^(1/r)⌋ a fixed constant c bounds both accepting time and witness length by cT(n) + c. The verifier and c may depend on r.
- [NC¹](Shared/Complexity/Definitions/CircuitClasses.lean) permits a different [circuit](Shared/Complexity/Definitions/Circuit.lean) at each length. For a fixed c the size is at most nᶜ and depth at most c⌊log₂ n⌋ for all sufficiently large n. Each gate computes an arbitrary Boolean function of at most two arguments. Nonmembership means that for every c the bound fails at arbitrarily large lengths.

## Proof map

1. [Delayed padding](Blocks/Transfer.lean) transfers hardness to one language in the entire intersection. The [reporter](Blocks/Delay.lean) and verifier supply the two sides of the padding argument.
2. The [table reduction](Front/TableTransfer.lean) reduces the machine construction to a timed modular zero test on a binary witness. The [recursive schedule](Front/Schedule.lean) describes which factors to read and how to recombine them.
3. A single [compiler](Front/RawBranch.lean) generates both a list of symbolic reads and an arithmetic circuit. [Local correctness](Front/ResultRules.lean) aligns them throughout the traversal. [The output proof](Front/OutputTemplate.lean) identifies the generated instructions with the template required by the verifier.
4. [The final proof](Front/Separation.lean) applies [the traversal theorem](Front/VisitRoot.lean) with these concrete functions and their time and size bounds.

## Reproduce the check

Run the following command from the repository root with Bash, Git, tar, awk and elan available. Use a machine with enough memory to build CSLib Frontier and mathlib.

```sh
LEAN_NUM_THREADS=12 ./scripts/check.sh
```

The first run fetches the pinned [CSLib Frontier source](https://github.com/cslib-community/cslib-frontier/tree/df1480dcbc971deebbb4a30042a34efba6b6e9e0) and uses its Lake manifest and Lean 4.38.0-rc2 toolchain under `.build/`. The script builds the modules imported by the audit, runs Lean on the audit, and checks every requested report against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The [full transcript](audit/separation.txt) contains 926 matching reports, including the final declaration. [Audit.lean](Audit.lean) also uses the theorem at its stated type without arguments. Earlier transcripts cover [traversal](audit/traversal.txt), [routing](audit/routing.txt), [recursive circuits](audit/joins.txt), [ranked transforms](audit/ranks.txt), [leaf generation](audit/leaves.txt), the [arithmetic verifier](audit/sums.txt), [signed products](audit/products.txt), [ordered template](audit/order.txt), [short words](audit/core.txt), [stream](audit/stream.txt), [schedule](audit/schedule.txt), [factor evaluation](audit/factors.txt), [binary tape](audit/tape.txt), [transforms](audit/transforms.txt) and [initial reduction](audit/tree.txt).

## The verifier specification

[TableTransfer.lean](Front/TableTransfer.lean) proves `transfer_of_tables`. It suffices to exhibit a single function f satisfying two explicit conditions.

1. **Correctness.** For any padded width p satisfying [Fits](Front/Shape.lean), one-output Boolean circuit C with p inputs, offset and tape w, f accepts exactly when the modular sum over all rows, surplus bits and words vanishes. There is no promise on the contents of w.
2. **Time.** One fixed deterministic multitape machine computes f on all encoded inputs, including malformed circuit descriptions. Writing K = 2^⌊log₂(p)/64⌋, the bound is (|w| + 2^(p−K²) + 1) times a fixed polynomial in the encoded metadata length plus the bit length of |w| plus two. The [metadata](Front/TableInput.lean) contain p and the offset in unary and the raw circuit code.

[ChunkReads.lean](Front/ChunkReads.lean) proves that a shared schedule gives the correct sum and bounds the number of four-query records per row. Given a uniform generator for a template and a matching arithmetic circuit, the verifier generates the requests, evaluates the signed products, runs the circuit on every row and fixing, and checks the sum within the clock. [Reader.lean](Front/Reader.lean) also retains the more general `Source.transfer_of_fast`, which allows additional guessed evidence.

## Binary certificate

[CertificateCode.lean](Front/CertificateCode.lean) reads CSLib Frontier’s fixed-length circuit certificate at the start of the guess. The decoder respects the gate budget. A malformed circuit produces a constant-true checker and fails the zero-output test. [CompilerTime.lean](Front/CompilerTime.lean) verifies the uniform timed construction of the actual padded checker, including the shift of gate indices.

[CellNumber.lean](Front/CellNumber.lean) orders the remaining bits by wire, summand, block and visible assignment. The assignment skips the omitted block and uses the least significant bit first. [WireReader.lean](Front/WireReader.lean) proves that arbitrary tables can be written and recovered without changing the prefix. [TapeBudget.lean](Front/TapeBudget.lean) bounds their combined length. [Tape.lean](Front/Tape.lean) proves soundness on every bit string and completeness at all sufficiently large input lengths with the exact prescribed guess length.

## Verified reductions

[Front/Exact.lean](Front/Exact.lean) defines a typed certificate consisting of a polynomial-size circuit and binary tables, one per checker wire. Soundness holds for all data. Assuming the circuit collapse, there is a single polynomial size limit giving completeness at every sufficiently long input. The language H comes from the [CSLib Frontier binary hierarchy](https://github.com/cslib-community/cslib-frontier/tree/df1480dcbc971deebbb4a30042a34efba6b6e9e0), with a uniform quasilinear succinct decoder. [Blocks/Transfer.lean](Blocks/Transfer.lean) moves the contradiction to one language outside nonuniform NC¹ and inside every root-time class. The definition of Delay.NSUBEXP is in [Blocks/Delay.lean](Blocks/Delay.lean).

[Front/TestData.lean](Front/TestData.lean) checks all integer wire equations and the designated outputs with one sum of squares modulo a power of two big enough to prevent spurious zeros. Each true or false certificate has a rank bound for each residual square.

Let p be the padded address width, K = 2^⌊log₂(p)/64⌋ and L = ⌊p/(2K)⌋. [Slice.lean](Front/Slice.lean) splits off the final K² bits, moving them into the index of the sum of products. [Shape.lean](Front/Shape.lean) partitions the remaining bits into K words of length L and surplus bits. For each row and each fixing of the surplus bits, the modular contribution is a sum of 2^(6K²) products of K functions, each omitting its designated word. These statements include the exact total sum over all fixings and all rows. The index width b = 6K² satisfies L ≥ 2¹⁶ K¹¹ b eventually. The number of output entries per row, including all fixings, is exactly 2^(p−K²). Even polynomially many such tables fit the clock.

These are the input dimensions in [Shiva Kintali's Lemma 5.1](https://shivakintali.github.io/papers/NEXP.pdf#page=20). The following sections describe the construction and time bounds for the two machines.

## Explicit factors

[Atoms.lean](Front/Atoms.lean) writes every input, gate and output residual as a sum of four signed monomials. Each monomial contains two atoms. Constants and zero terms fill unused positions. For instance, a gate with output y and inputs a and b computing OR gives the residual y − a − b + ab. [AtomFactor.lean](Front/AtomFactor.lean) assigns each input bit to a block that can see it. Wire atoms use the supplied table bits, even when the supplied wire values violate the gate equation.

[TermIndex.lean](Front/TermIndex.lean) counts the indices in the squared residual after slicing. Two choices among four monomials use four bits, four table indices use 4K² bits and the sliced suffix uses K² bits. Thus the direct expansion has 2^(4 + 5K²) terms. [ChunkFactor.lean](Front/ChunkFactor.lean) proves the exact sum of products, the omission property for each factor and the recursive tree statement with this smaller index width. This construction fits the 6K² bound used above.

[FactorReads.lean](Front/FactorReads.lean) proves that four requests to the original tape suffice to recover one specified factor at any point. Constants and input coordinates ignore the returned bits. [RawAccess.lean](Front/RawAccess.lean) and [RawTime.lean](Front/RawTime.lean) connect numbered gates, arguments and outputs to the circuit code and prove polynomial-time access to those fields. [RawTerm.lean](Front/RawTerm.lean) and [RawQueries.lean](Front/RawQueries.lean) prove that the row number, circuit code, term indices, block number and point bits determine the four requests. The point bits are the prefix followed by the sliced suffix. [SlotTime.lean](Front/SlotTime.lean) proves polynomial-time request generation from a short record and verifies the four replies against the specified factor. The [gate](Front/CodeTime.lean), [row](Front/RowCodeTime.lean) and [request](Front/QueryTime.lean) computations operate on raw codes. [ReplyValue.lean](Front/ReplyValue.lean) represents each factor by two flags giving the nonzero status and sign. [SlotEval.lean](Front/SlotEval.lean) proves that a stream of these records can be converted into signed factors within the same class of time bounds. [SlotSum.lean](Front/SlotSum.lean) recovers the required sum of products pointwise from these computed values.

The sum of products identity by itself gives no fast enumeration. Evaluating every term at every point would introduce a factor of 2^(4 + 5K²) into the clock.

## Recursive step

[Node.lean](Front/Node.lean) defines a sum of products with a shared set of omitted positions per term. [Decrease.lean](Front/Decrease.lean) proves a single step of [Kintali's recursive argument](https://shivakintali.github.io/papers/NEXP.pdf#page=21) for these data. Pairing two words creates a new word containing both suffixes. A selector determines which copy of each coordinate is used for each suffix. The masks force the same inner index on both sides of the ranked subset convolution. The mixed-selector terms form a third table that must be subtracted. [Common.lean](Front/Common.lean) and [SelectViews.lean](Front/SelectViews.lean) show that the third table retains enough omitted positions. The choice of orientations precedes the choice of outer prefixes.

[Tree.lean](Front/Tree.lean) iterates that argument by induction on the logarithm of the word count. [FullTree.lean](Front/FullTree.lean) applies it to the actual terms of [Shape.lean](Front/Shape.lean), including for an arbitrary purported certificate. Every leaf has just one word and at least as many omitted positions per term as index bits. [NodeCost.lean](Front/NodeCost.lean) proves the numerical factor of five for the proposed child output counts and the inequality 5ᵈ ≤ (2ᵈ)³. [Source.level_fit](Front/FullTree.lean) allows for this factor at all levels in the output budget.

## A shared schedule and its reads

[Schedule.lean](Front/Schedule.lean) stores three children at each split. All groups of prefixes and all target masks reuse those children. [FixedViews.lean](Front/FixedViews.lean) gives omission sets independent of the group. [BranchData.lean](Front/BranchData.lean) keeps rejected terms in place with zero factors, so changing the mask preserves the indexing. [GroupPrefix.lean](Front/GroupPrefix.lean) uses one distinguished prefix to label the selector and proves a bijection between the grouped points and the original inputs.

[BuildSchedule.lean](Front/BuildSchedule.lean) proves existence by induction. [ChunkSchedule.lean](Front/ChunkSchedule.lean) applies one schedule at each admissible width to **all** circuits and tapes of that width. The choices depend on the width and the omission sets. The existence proof uses finite choices and gives no machine time bound for finding them.

For d = log₂ K, [ScheduleSize.lean](Front/ScheduleSize.lean) counts 3ᵈ branch paths. Each level j ≤ d contains exactly 5ʲ times as many output entries as the root when all groups and targets are counted. [SparseLeaf.lean](Front/SparseLeaf.lean) restricts the initial data at each leaf to assignments on visible coordinates. [Network.lean](Front/Network.lean) collects these positions into a single finite index type and proves that their values determine every output.

Each position either contributes zero or needs a product of replies. The left and right branches use one factor each, and a correction branch can multiply two. [ReadProduct.lean](Front/ReadProduct.lean) proves that a position therefore requires at most K factor records. Applying this construction to actual witness tapes gives the following guarantees.

- Across all surplus assignments for one row there are at most K³ · 2^(p−K²) positions by `schedule_inputs` in [ChunkSchedule.lean](Front/ChunkSchedule.lean).
- Counting repeated requests, [`rowRequests_le`](Front/ChunkReads.lean) bounds the number of four-query records per row by K⁴ · 2^(p−K²).
- [`readSum_eq`](Front/ChunkReads.lean) recovers exactly the modular sum in `DecidesTables`, including for incorrect witness tables.

These counts bound the finite index sets. The reconstruction uses one schedule across all rows and fixings. The compiler constructs it using the deterministic routing and stack traversal described below.

## Computing the finite transforms

[Butterfly.lean](Front/Butterfly.lean) defines one update at coordinate i. For a set U containing i it adds c times the old value at U ∖ {i} to the value at U. The inverse applies the updates in reverse order with coefficient −c. [RankPass.lean](Front/RankPass.lean) uses the updates with coefficients 1 and −1 to recover the ranked convolution and subtract the correction term at an internal node.

At a one-word leaf, each of 2ᵃ summands ignores at least a coordinates. For a list visiting each coordinate exactly once, [LeafSupport.lean](Front/LeafSupport.lean) proves that the difference transform vanishes on every set containing an ignored coordinate. It also checks a counterexample for a repeated coordinate. [Leaf.lean](Front/Leaf.lean) proves that one inverse transform recovers the complete sum from the remaining entries. The total number of these entries over all summands is at most 2ⁿ for an n-bit word.

## Shortening the recursive inputs

[SmallCore.lean](Front/SmallCore.lean) keeps the original witness layout. For each word it puts only the first 2¹⁶ K¹¹ · 6K² coordinates into the recursion, the length already guaranteed by `Fits`. It fixes the remaining coordinates alongside the surplus bits. Across all K words the recursion uses D = 6 · 2¹⁶ K¹⁴ bits.

This matters for work done once per width. The lemma `core_power` proves that for each fixed d, (2ᴰ)ᵈ ≤ 2^(p−K²) for all sufficiently large p. Thus preprocessing polynomial in the size of the smaller table can fit the budget when shared across all fixings. This argument would not cover paying the same preprocessing cost for every fixing.

[CoreReads.lean](Front/CoreReads.lean) proves that the same schedule can serve all those fixings, with the same overall bound on input positions. Changing just one short word changes only its containing word, so the omission property survives. Reindexing all assignments recovers the original sum. The stream below uses this shorter schedule.

[CoreTime.lean](Front/CoreTime.lean) constructs the list of indices from 0 to 2ᴰ − 1 and proves the machine-time bound for any polynomial-time procedure on that list and the metadata. [SetupTime.lean](Front/SetupTime.lean) instantiates this bound for both the record generator and the reply processor.

## From records to replies

[SlotStream.lean](Front/SlotStream.lean) pads each product to K records and accepts any bijection from a finite interval to the resulting positions. Let W be the metadata length plus the bit length of the tape length and V = |w| + 2^(p−K²). The entire list over all rows, including padding, has length at most (V + 1)(W + 2)⁵. Each record takes at most 32(W + 2) bits by [RecordSize.lean](Front/RecordSize.lean) and the padding bound.

[StreamSum.lean](Front/StreamSum.lean) locates replies using the inverse bijection, discards the padding and recovers the full modular sum. [StreamTime.lean](Front/StreamTime.lean) proves that a machine generating a list of this form in the time bound can be followed by the existing batched reader and signed evaluation without leaving that time bound.

The conditional theorem [`transfer_of_stream`](Front/StreamTransfer.lean) separates the work into two programs.

1. **Generate the records.** Produce the list in a specified order within the table time bound. On malformed inputs it is permissible to return an empty list.
2. **Combine the replies.** Given only metadata and the signed replies, test whether the reconstructed sum vanishes. The order must agree with the generator, and the test must work for every list of the prescribed length.

Both programs must respect their clocks on all encoded inputs. The layout is a mathematical description used to prove correctness. Neither machine receives it as advice.

## Generating ordered records

[CoreTemplate.lean](Front/CoreTemplate.lean) extracts a table of products from the recursive schedule. Its entries describe which term, block and short word to use. The table with padding has at most 2ᴰ K⁴ positions. The circuit, row, outer fixing and witness tape play no part in that table.

[BitPlacement.lean](Front/BitPlacement.lean) determines each bit of the original point from either a constant or a bit of the fixing index. [RowTemplate.lean](Front/RowTemplate.lean) adds the row number to each real instruction and leaves padding alone. The rows follow the order of inputs, gates and the output. Within a row, the schedule key comes first, followed by the slot within the product, then the fixing. The fixing varies fastest. [PatternOrder.lean](Front/PatternOrder.lean) proves that expanding this list produces exactly the required stream, in order.

[TemplateTime.lean](Front/TemplateTime.lean) proves the cost of preparing all rows from the template. [PlanTime.lean](Front/PlanTime.lean) proves the cost of expanding the full stream. A shift of the position gives the instruction index for a batched lookup. The low bits give the fixing used by [Recipe.lean](Front/Recipe.lean). [PlanGuard.lean](Front/PlanGuard.lean) and [GuardTime.lean](Front/GuardTime.lean) check the stream size and encoded record widths before expansion. These checks leave every valid plan unchanged and bound expansion even on malformed descriptions.

The intermediate theorem [`transfer_of_template`](Front/TemplateTransfer.lean) requires a single polynomial-time builder on the unary width p and the binary index list from 0 to 2ᴰ − 1, a reply processor satisfying `ReplyTime`, and agreement on one schedule and key order for each valid p. The [existence proof](Front/BuildSchedule.lean) alone gives no running time for choosing the schedule. The next reduction evaluates all products before the reconstruction begins.

## From signed replies to products

[RealProduct.lean](Front/RealProduct.lean) proves that active products are nonempty. [DetectPadding.lean](Front/DetectPadding.lean) recognizes an active slot by its nonempty suffix. The transformation in [MaskSlots.lean](Front/MaskSlots.lean) assigns a padded first slot the value zero and every other padded slot the value one. Thus a masked product vanishes and a genuine product keeps its value.

Write F = 2^freeBits for the number of fixings and n for the number of network keys. For a row r, key k, slot i and fixing u, the original offset is ((rn + k)K + i)F + u. [Stride.lean](Front/Stride.lean) starts with the signed value at each position. The first pass multiplies positions spaced F apart. The next pass uses spacing 2F, and so on. After log₂ K passes, each first slot holds the entire product. [StrideWindow.lean](Front/StrideWindow.lean) proves this for every complete window. [ProductIndex.lean](Front/ProductIndex.lean) selects just those first slots and stores their values at (rn + k)F + u.

[ParallelRead.lean](Front/ParallelRead.lean) and [ParallelPass.lean](Front/ParallelPass.lean) implement the indexed reads, local operations and iteration. [StrideWidth.lean](Front/StrideWidth.lean) proves that each pass preserves the encoded state length. [ProductTime.lean](Front/ProductTime.lean) charges masking, multiplication and compaction to the original clock, including on malformed inputs.

[ProductValue.lean](Front/ProductValue.lean) identifies each compacted entry with the required input to the recursive network. [ProductSum.lean](Front/ProductSum.lean) proves that reconstruction from these entries gives exactly the original sum. The last program receives just p, the row count and a list of signed pairs. It uses modulus 2^(p + rows + 4K² + 4). [ProductSetup.lean](Front/ProductSetup.lean) supplies its preprocessing bound.

[`transfer_of_products`](Front/ProductTransfer.lean) takes a template builder and a timed reconstruction program that agrees with the same key ordering. The program must work on every signed list of length rows · n · F and meet its time bound on all inputs.

## From arithmetic circuits to a timed verifier

[RowTransfer.lean](Front/RowTransfer.lean) gives a sufficient condition that only refers to one row. Given p in unary and the list of 2ᴰ short-table indices, two polynomial-time programs must produce the following lists.

1. A template for all the signed products, in some ordering of the inputs of a valid shared schedule.
2. A layered arithmetic circuit with the same input order. Each gate copies, adds, subtracts or multiplies entries of the previous layer. Over any commutative ring the circuit must produce the schedule’s reconstructed values in a fixed output order.

[RowSize](Front/GateShape.lean) bounds the depth by (p + 2)ᵈ and each layer’s input and output counts by 2ᴰ · (p + 2)ᵈ, for one constant d. Every input index must be in range. [Wired](Front/GateShape.lean) also checks that successive widths match on valid p. [CompilerTransfer.lean](Front/CompilerTransfer.lean) lets one program generate both lists. It checks the width conditions in [ValidWidth.lean](Front/ValidWidth.lean) before using the circuit, so the circuit size and correctness proofs are needed only on valid widths.

[RepeatEval.lean](Front/RepeatEval.lean) proves that offsetting addresses replicates the circuit across rows. [LaneSemantics.lean](Front/LaneSemantics.lean) proves that keeping the free bits in the low positions of every address runs each copy independently. [LaneProgram.lean](Front/LaneProgram.lean) proves the time bound across all layers. [GateBudget.lean](Front/GateBudget.lean) derives the required bounds from circuit sizes, including the finitely many exceptional widths.

[SumWindow.lean](Front/SumWindow.lean) proves that after t addition passes each register holds the sum of a window of 2ᵗ entries, with zero outside the list. The algorithm handles zero rows and arbitrary row counts without explicitly padding to a power of two. [WordUpdate.lean](Front/WordUpdate.lean) preserves encoded register lengths, even for malformed inputs. [SumTransfer.lean](Front/SumTransfer.lean) combines the modular zero test with the signed product reduction.

## Generating a leaf circuit

[LeafCompiler.lean](Front/LeafCompiler.lean) proves `buildLeaf_time` and `buildLeaf_spec`. The input lists name the coordinates, the summands and their omitted coordinates, and the short-table indices. For a leaf with ℓ coordinates, list each coordinate once and use indices 0 through N − 1 in order, where N ≥ 2^ℓ. If there are 2ᵃ summands and each omits at least a of the ℓ coordinates, the generated circuit has **depth 3ℓ + 1 and width at most 2^ℓ**. It computes the network’s reconstruction for arbitrary values at the input gates over any commutative ring.

1. [Tabulate the keys](Front/LeafTable.lean). Keep a summand and a subset together only when the subset avoids its omissions. The generator records the order of the keys and the order of the output subsets.
2. [Compute differences](Front/VisibleGate.lean). A subtraction reads a subset and the same subset with one coordinate removed. Both inputs remain visible. This uses ℓ layers.
3. [Collect matching subsets](Front/FiberSum.lean). Group the keys by subset. Within each group the distance between the two inputs doubles at each of ℓ layers. One further layer selects the first value of each group, or produces zero for an empty group.
4. [Invert the transform](Front/LeafCorrect.lean) in ℓ addition layers. The result at the address of a given word is the value prescribed by `leafFinish`.

[LeafAssembly.lean](Front/LeafAssembly.lean) identifies the two index orders used by the list algorithm. [LeafProgramTime.lean](Front/LeafProgramTime.lean) and [LeafTableTime.lean](Front/LeafTableTime.lean) establish polynomial running time in the lengths of the encoded lists. This bound includes the short-table indices as input. It is used during preprocessing.

## Combining three child tables

[CombineSpec.lean](Front/CombineSpec.lean) proves `Routing.combine_spec`. Fix a routing and the order of the selectors. Let M be the number of parent points and q the number of selector coordinates. The generated circuit reads **5M values**, writes **M values** and uses at most **12M wires per layer**. Its depth is at most (q + 1)²(2q + 3) + 4. These bounds cover one combining operation, excluding the child circuits.

For each outer group and child point, the input lists two complete tables indexed by subsets and one correction table indexed by selectors. The [first layer](Front/RankIO.lean) expands the tables to six arrays. Three hold the data, two hold intermediate values, and one holds a running total.

For each k from 0 to q and each i from 0 to k, [RankPair.lean](Front/RankPair.lean) restricts the two tables to subsets of sizes i and k − i. It applies the subset sums, multiplies entries and inverts the subset sums. [RankTotal.lean](Front/RankTotal.lean) adds the result to the running total only at subsets of size k. The last two layers subtract the correction and return the selected entries. [RepeatRowsEval.lean](Front/RepeatRowsEval.lean) verifies that a single sequence of layers can do this for all groups and child points in parallel.

[CombineRows.lean](Front/CombineRows.lean) proves polynomial time in the supplied data. These include the number of copies in unary, coordinate and selector labels, and a list of indices large enough to enumerate all 2^q subsets. The proof uses a specified order for the three input tables. The permutation below places the child outputs in that order.

## Connecting the recursion tree

[JoinSpec.lean](Front/JoinSpec.lean) proves that the generated program implements the joined network over every commutative ring. The three child programs can have different depths and output orders. The compiler needs a common injective label for each child point.

1. [Beside.lean](Front/Beside.lean) runs each child while copying the other inputs and finished outputs. The copy addresses account for the change in width of the active block. Copies of a given child run in parallel for all its masks or selectors.
2. [ShuffleActs.lean](Front/ShuffleActs.lean) places the entries for each point together using its label, the branch and the subset. Each input address is found by searching the generated list of labels.
3. [GroupSpec.lean](Front/GroupSpec.lean) runs the ranked circuit on the reordered entries. All outer groups use copies of this same program. [JoinTime.lean](Front/JoinTime.lean) proves polynomial time for generating the join given its local data and child programs.

[TreeRows.lean](Front/TreeRows.lean) proves `Schedule.hasRows` by induction. With d levels and M output points, the width of a complete circuit is at most 12 · 5ᵈ · M. [TreeBudget.lean](Front/TreeBudget.lean) gives the depth bound. Each step charges the three child depths and the added layers for permutation and combination. [TreePoly.lean](Front/TreePoly.lean) bounds both depth and the width multiplier by a fixed polynomial in the padded width.

[FiniteCompiler.lean](Front/FiniteCompiler.lean) first proves that each individual width admits suitable lists. Its `transfer_of_compiles` requires one polynomial-time generator across all widths. The next steps construct that generator, including the orders of both lists.

## Computing the routing choices

[RouteProgram.lean](Front/RouteProgram.lean) takes a unary exponent a for the term count, a list of short-table indices, a unary suffix length ℓ and one list of omitted suffix coordinates for each term. [RouteSpec.lean](Front/RouteSpec.lean) proves that the following deterministic choices work when the index list covers the required tables and the omission bound holds.

1. Scan binary words of length 64(a + 1) in index order. Retain a word if it differs from each retained word in more than a quarter of the coordinates. [MaskSpec.lean](Front/MaskSpec.lean) converts the first 2^a retained words to masks by picking one of two copies of each coordinate. Each directed mask difference has at least 16(a + 1) entries.
2. Write q = 128(a + 1) − 1. Filter the subsets of the q + 1 mask coordinates, keeping those that meet every directed difference. [SelectorSpec.lean](Front/SelectorSpec.lean) shows that at least 2^q pass. The first 2^q, in order, supply both the rank table and the q-bit prefix numbers.
3. Scan ℓ-bit words again, testing distance separately on each term’s omitted suffix coordinates. [GreedyCover.lean](Front/GreedyCover.lean) proves the count by covering all candidate words with the rejected neighborhoods around the retained words. [OrientationSpec.lean](Front/OrientationSpec.lean) assigns one retained word to each selector. The distance guarantees enough omitted coordinates in the joint child.

[RouteTime.lean](Front/RouteTime.lean) proves a polynomial bound in the encoded input length, including the index list. The same bound applies on malformed inputs. [TakeBinary.lean](Front/TakeBinary.lean) caps each requested prefix at the available length before constructing its unary count. [ForkSpec.lean](Front/ForkSpec.lean) propagates omission lists to each child in term order. The two side children keep opposite copies of the suffix coordinates. The third child keeps the intersection for a pair of distinct selectors and all coordinates for equal selectors, whose contributions always vanish.

## Traversing the recursion tree

[Traversal.lean](Front/Traversal.lean) implements a stack of pending commands and a stack of completed results. A split pushes three visits followed by a merge. After the three visits, the merge reads the completed results in their original order. It can recompute the routing tables from the parent input. [VisitRun.lean](Front/VisitRun.lean) proves that the traversal takes at most 2 · K² transitions for K initial words. The machine idles after the command stack empties.

[VisitSize.lean](Front/VisitSize.lean) bounds both stacks even on malformed inputs by discarding pushes whose encoded size exceeds a supplied limit. [VisitClock.lean](Front/VisitClock.lean) proves polynomial time for a unary limit computed in polynomial time and for any pair of polynomial-time leaf and merge operations. [VisitInduction.lean](Front/VisitInduction.lean) proves that no necessary push is discarded on valid inputs if every local result satisfies the bound.

[ResultLimit.lean](Front/ResultLimit.lean) supplies the bound for both parts of a result. [PointLabel.lean](Front/PointLabel.lean) identifies a point by its 1-bit positions. [DecodedSpec.lean](Front/DecodedSpec.lean) reconstructs the points in parent output order. [ChildSpec.lean](Front/ChildSpec.lean) keeps the permutation of input masks explicit when joining the three child circuits.

[BranchStepSpec.lean](Front/BranchStepSpec.lean) decodes the child term number, checks the mask and replaces a read by one or two parent reads, or by a masked product. [RawFork.lean](Front/RawFork.lean) proves that the resulting list follows the same input order as the joined circuit. [OutputKeys.lean](Front/OutputKeys.lean) recovers both row keys and the extra bits from the root term number. [OutputSources.lean](Front/OutputSources.lean) recovers the locations of all fixed and free bits. The resulting [template](Front/OutputTemplate.lean) agrees entry by entry with the shared schedule.

## Native machine operations

[Fast.lean](Front/Fast.lean), [Scan.lean](Front/Scan.lean), [Gather.lean](Front/Gather.lean), [Zip.lean](Front/Zip.lean) and [MapPoly.lean](Front/MapPoly.lean) prove closure for fixed compositions of timed scans, batched indexed reads, pairing, interval generation and polynomial processing of short records. [ReadBits.lean](Front/ReadBits.lean) connects these to the actual witness tape and the polynomial-time decoder description. [RowTime.lean](Front/RowTime.lean) computes the row length from x and bounds it in the verifier budget, including small input lengths. [BatchRead.lean](Front/BatchRead.lean) uses the actual row length to read one witness bit per position. This requires a polynomial-time address function on a short shared context and the position. Missing bits default to false. [TableAddress.lean](Front/TableAddress.lean) computes the actual address of an individual factor bit from its indices and the assignment. [ReadSlots.lean](Front/ReadSlots.lean) verifies batched access given a polynomial-time request generator. [BatchApply.lean](Front/BatchApply.lean) combines four reads per record with the original record and a postprocessing step. Its time bound requires polynomial-time request generation and postprocessing on short records. For a stream of factor records, `responses_time` supplies the request generation and reads, and `evaluateSlot_time` includes the arithmetic on their replies. Both require a time bound for producing the stream and a polynomial bound on the width of its records.

Map and zip still require verified local functions and bounds on record widths. [Passes.lean](Front/Passes.lean) proves that a polynomial number of such passes preserves the time bound. The proof uses CSLib Frontier’s multitape fold compiler and charges the intermediate state and unprocessed suffix at each step. It requires bounds on all states reached by the computation and on the sizes of the inputs to each pass. For the arithmetic circuit, [LaneState.lean](Front/LaneState.lean) and [LaneArgs.lean](Front/LaneArgs.lean) establish these bounds for arbitrary lists.

## Attribution

The separation target and the recursive table technique are described in [Shiva Kintali’s manuscript](https://shivakintali.github.io/papers/NEXP.pdf). Related work on many-player protocols includes [JetBrains Research Paper 3](https://github.com/jet-complexity/ai-complexity-notes/blob/8467578c10cf03b44f0bcf8422ac368e9c5c219c/papers/03-nof-polynomially-many-players/main.tex#L1508-L1518). The formalization uses CSLib Frontier and portions of Anthropic’s public Lean notes. [Source revisions and notices](upstream/README.md) document those dependencies.
