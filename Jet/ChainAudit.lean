import Jet.EntryCheck
import Jet.Address
import Jet.PolyCheck

/-! Hard table and polynomial chain audit. The final transfer still needs a tower construction. -/

#check Jet.Chain.hard_table_checks
#check Jet.Chain.EntryCheck
#check Jet.Chain.suffix_soundness
#check Jet.Chain.pspace_roots
#check Jet.formulas_of_towers

#print axioms Jet.Chain.step_line
#print axioms Jet.Chain.linearize_supported
#print axioms Jet.Chain.schedule_bounded
#print axioms Jet.Chain.schedule_length
#print axioms Jet.Chain.terminal_degree
#print axioms Jet.Chain.terminal_all_iff
#print axioms Jet.Chain.terminal_bit
#print axioms Jet.Chain.schedule_boolean
#print axioms Jet.Chain.selector_all
#print axioms Jet.Chain.clause_chain
#print axioms Jet.Chain.truth_lines
#print axioms Jet.Chain.suffix_soundness
#print axioms Jet.Chain.suffix_honest
#print axioms Jet.Chain.test_soundness
#print axioms Jet.Chain.dense_eval
#print axioms Jet.Chain.pad_eval
#print axioms Jet.Chain.rounds_empty
#print axioms Jet.Chain.gate_time
#print axioms Jet.Chain.stages_length
#print axioms Jet.Chain.stages_bounded
#print axioms Jet.Chain.mem_iff_root
#print axioms Jet.Chain.pspace_roots
#print axioms Jet.Chain.hard_addresses
#print axioms Jet.Chain.budget_time
#print axioms Jet.Chain.budget_covers
#print axioms Jet.Chain.hard_table_chains
#print axioms Jet.Chain.entry_check
#print axioms Jet.Chain.hard_table_checks
#print axioms Jet.AddressFamily.tower
#print axioms Jet.Tester.pdec
#print axioms Jet.pdec_of_boolean
#print axioms Jet.verifier_of_frontier
#print axioms Jet.formulas_of_towers
