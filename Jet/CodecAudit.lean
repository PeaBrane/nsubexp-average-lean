import Jet.AddressList
import Jet.BitCertificate
import Jet.PolynomialCheck
import Jet.AverageCase

/-! Audit the verification primitives and the two end-to-end statements. -/

#check Jet.nsubexp_average_case
#check Jet.nsubexp_average_case_not_nc_one
#print Jet.AverageCaseHardOn
#print Jet.FormulaHardOn
#print Delay.NSUBEXP

#print axioms Jet.Chain.addressList_time
#print axioms Jet.Chain.addressList_getD
#print axioms Jet.Chain.addressAt_eq
#print axioms Jet.Chain.addressGate_time
#print axioms Jet.Chain.exists_checkAddresses
#print axioms Jet.Chain.localDepth_iff_shallow
#print axioms Jet.Chain.CircuitCodec.okBundlePoly
#print axioms Jet.Chain.CircuitCodec.evalBundlePoly
#print axioms Jet.Chain.CircuitCodec.soundBundle
#print axioms Jet.Chain.CircuitCodec.completeBundle
#print axioms Jet.Chain.CircuitCodec.localDepth_iff_bundle
#print axioms Jet.Chain.CircuitCodec.exists_of_checked
#print axioms Jet.Chain.BitCertificate.ok_time
#print axioms Jet.Chain.BitCertificate.eval_time
#print axioms Jet.Chain.BitCertificate.sound
#print axioms Jet.Chain.BitCertificate.complete
#print axioms Jet.Chain.bitCodec
#print axioms Jet.Chain.poly_polynomialCheck
#print axioms Jet.Chain.poly_siteWords
#print axioms Jet.Chain.polynomialCheck_atSites
#print axioms Jet.Chain.verification_budget
#print axioms Jet.Chain.arity_time
#print axioms Jet.Chain.instructions_time
#print axioms Jet.Chain.poly_wordOp
#print axioms Jet.Chain.wordOp_eq
#print axioms Jet.Chain.chunks_ofFn
#print axioms Jet.Chain.chunks_poly
#print axioms Jet.Chain.CircuitCodec.Represents.eval_vec
#print axioms Jet.Chain.CircuitCodec.okTuplePoly
#print axioms Jet.Chain.CircuitCodec.exists_of_okTuple
#print axioms Jet.Chain.CircuitCodec.completeTuple
#print axioms Jet.Chain.poly_depthCap
#print axioms Jet.Chain.poly_clippedPow
#print axioms Jet.Chain.poly_roundWord
#print axioms Jet.Chain.roundWord_eq
#print axioms Jet.Chain.poly_walkWords
#print axioms Jet.Chain.walkWords_iff
#print axioms Jet.Chain.poly_lastWord
#print axioms Jet.Chain.lastWord_eq
#print axioms Jet.Chain.poly_oddEval
#print axioms Jet.Chain.oddEval_eq
#print axioms Jet.Chain.oddVecs_forall
#print axioms Jet.Chain.poly_oddVecs
#print axioms Jet.Chain.room_for_large
#print axioms Jet.Chain.proofData_small
#print axioms Jet.Chain.packEvidence
#print axioms Jet.Chain.even_amp
#print axioms Jet.Chain.rootTest_spec
#print axioms Jet.Chain.poly_challenge
#print axioms Jet.Chain.challenge_eq
#print axioms Jet.Chain.runner
#print axioms Jet.Chain.even_checker
#print axioms Jet.Chain.odd_checker
#print axioms Jet.Chain.poly_header
#print axioms Jet.Chain.poly_evenGuard
#print axioms Jet.Chain.poly_oddGuard
#print axioms Jet.Chain.combined_time
#print axioms Jet.Chain.combined_sound
#print axioms Jet.Chain.combined_complete
#print axioms Jet.Chain.verified_input
#print axioms Jet.Chain.tagged_verifier
#print axioms Jet.Chain.verified_tagged_hard

#print axioms Jet.nsubexp_average_case
#print axioms Jet.nsubexp_average_case_not_nc_one
