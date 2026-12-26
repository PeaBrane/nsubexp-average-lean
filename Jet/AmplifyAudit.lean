import Jet.Diagonal
import Jet.Odd
import Jet.SampledCheck
import Jet.EvalAmp
import Jet.Check
import Jet.Certificate
import Jet.TerminalCost
import Jet.EvalSample
import Jet.Reindex
import Jet.LogCost
import Jet.Tagged
import Jet.Dichotomy
import Jet.GoodScale
import Jet.Active
import Jet.EnumSeed
import Jet.TaggedHard
import Jet.SizeCap

/-! Finite amplification and sampling audit. -/

#check Jet.hard_diagonal
#check Jet.Odd.reconstruct
#check Jet.Chain.sampled_entry
#check Jet.Chain.dichotomy
#check Jet.Chain.selection
#check Jet.Chain.tagged_hard

#print axioms Jet.recon_le
#print axioms Jet.odd_recon_le
#print axioms Jet.bfnwNg_le
#print axioms Jet.bfnwSeed_le
#print axioms Jet.eventually_bfnwSeed_le
#print axioms Jet.agreement_of_correlation
#print axioms Jet.pad_correlation
#print axioms Jet.agreement_padded
#print axioms Jet.even_recover
#print axioms Jet.sample_recover
#print axioms Jet.exists_evalAmp
#print axioms Jet.exists_evalAmp_unary
#print axioms Jet.even_low_correlation
#print axioms Jet.even_room
#print axioms Jet.hard_diagonal
#print axioms Jet.many_satisfying
#print axioms Jet.Tester.sample_count
#print axioms Jet.Chain.sampled_entry
#print axioms Jet.Odd.directions
#print axioms Jet.Odd.recover
#print axioms Jet.Odd.decode
#print axioms Jet.Odd.reconstruct
#print axioms Jet.any_circuit
#print axioms Jet.parity_circuit
#print axioms Jet.constant_circuit
#print axioms Jet.Easy.subst
#print axioms Jet.exists_evalSample
#print axioms Jet.exists_evalSample_unary
#print axioms Jet.Chain.Bits.unary
#print axioms Jet.Chain.Bits.binary
#print axioms Jet.Chain.Bits.ternary
#print axioms Jet.Chain.Bits.sum
#print axioms Jet.Chain.Bits.eq
#print axioms Jet.Chain.Checks.all
#print axioms Jet.Chain.Checks.and
#print axioms Jet.Chain.apply_local
#print axioms Jet.Chain.step_bits
#print axioms Jet.Chain.terminal_local
#print axioms Jet.Chain.parity_le
#print axioms Jet.Chain.all_le
#print axioms Jet.Chain.odd_room
#print axioms Jet.Chain.pull_degree
#print axioms Jet.Chain.local_of_shallow
#print axioms Jet.Chain.shallow_of_local
#print axioms Jet.Chain.walk_checks
#print axioms Jet.Chain.atSites_degree
#print axioms Jet.Chain.atSites_eval
#print axioms Jet.Chain.honest_sites
#print axioms Jet.Chain.site_bits
#print axioms Jet.Chain.pass_checks
#print axioms Jet.Chain.test_checks
#print axioms Jet.Chain.passes_sound
#print axioms Jet.Chain.passes_complete
#print axioms Jet.Chain.degree_drop
#print axioms Jet.Chain.last_local
#print axioms Jet.Chain.first_failure
#print axioms Jet.Chain.even_value
#print axioms Jet.Chain.odd_value
#print axioms Jet.Chain.dichotomy
#print axioms Jet.Chain.good_scale
#print axioms Jet.Chain.reduces
#print axioms Jet.Chain.even_fits
#print axioms Jet.Chain.odd_fits
#print axioms Jet.Chain.oddTag_lt
#print axioms Jet.Chain.evenLength_inj
#print axioms Jet.Chain.oddLength_inj
#print axioms Jet.Chain.exists_enumSample_table
#print axioms Jet.Chain.exists_checkSamples
#print axioms Jet.Chain.addr_inj
#print axioms Jet.Chain.mem_even
#print axioms Jet.Chain.mem_odd
#print axioms Jet.Chain.even_code
#print axioms Jet.Chain.odd_code
#print axioms Jet.Chain.tagged_slices
#print axioms Jet.Chain.selection
#print axioms Jet.Chain.tagged_hard
#print axioms Jet.Chain.size_cap
