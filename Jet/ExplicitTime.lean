import Jet.Explicit
import Front.TableInput

/-! Polynomial-time checking of the packed assignment and all decoder wires.
The logarithmic caps keep both loops polynomial even on malformed tables. -/

namespace Jet

open Cslib Cslib.Circuits Cslib.Circuits.Boolean MCSP SuccinctVerifier
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem packed_width_time (S : Front.Source) :
    ComputableInPolyTime (fun x : List Bool => width S x.length) encBits encUnary := by
  simp only [width_eq]
  exact unary_add' length_bits (unary_mul' (const (4 * S.c + 4))
    (unary_log_two.comp (unary_add' length_bits (const 2))))

private theorem expected_time (S : Front.Source) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => expected S p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encBits) encBool := by
  have pair := fst (encProd encBits encBits) encBits
  have x := pair.fst'
  have table := pair.snd'
  have z := snd (encProd encBits encBits) encBits
  have tag := bitsBoundedBinaryValueWithInput (length_bits_comp table)
    (bitsReverse.comp (bitsDropWithInput z (S.width_time.comp x)))
  have r := S.rtime.comp x
  have pad := (bitsReplicate false).comp (unary_sub' ((packed_width_time S).comp x) r)
  have value := computableInPolyTime_tableValue.comp
    (table.prod (bitsAppend (bitsTakeWithInput z r) pad))
  have q := S.qtime.comp x
  have gates := (S.dtime.comp x).fst'
  have index := unary_sub' tag (const 1)
  have valid := unary_lt' index (unary_add' q (length_list' gates))
  have wire := Boolean.computableInPolyTime_evalOutput (bitsTakeWithInput z q)
    gates (unary_to_binary.comp index)
  have run := ComputableInPolyTime.ite (tag.decide_eq' (const 0)) value
    (ComputableInPolyTime.ite valid wire (const false))
  simp only [Function.comp_def, decide_eq_true_eq] at run
  exact run

private theorem testEntries_time (S : Front.Source) :
    ComputableInPolyTime (fun p : List Bool × List Bool => testEntries S p.1 p.2)
      (encProd encBits encBits) encBool := by
  have cap := unary_add' (unary_log_two.comp (length_bits_comp (snd encBits encBits))) (const 2)
  have count : ComputableInPolyTime (fun p : List Bool × List Bool =>
      min (width S p.1.length) (Nat.log 2 p.2.length + 2)) (encProd encBits encBits) encUnary :=
    unary_min.comp (((packed_width_time S).comp (fst encBits encBits)).prod cap)
  unfold testEntries
  refine allWithInput (bitsEnumList_of_polyBounded count
    (PolyBounded.of_forall_le 4 1 fun p => ?_)) ?_
  · have hlen : p.2.length ≤ (encProd encBits encBits p).length :=
      length_le_encProd_right encBits encBits p
    have hlog := (Nat.pow_le_pow_right two_pos (Nat.log_mono_right
      (Nat.le_succ p.2.length))).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
    have hmin := (Nat.pow_le_pow_right two_pos
      (min_le_right (width S p.1.length) (Nat.log 2 p.2.length + 2))).trans_eq (pow_add 2 _ 2)
    simp only [pow_one]
    omega
  · have table := (fst (encProd encBits encBits) encBits).snd'
    have z := snd (encProd encBits encBits) encBits
    exact (computableInPolyTime_tableValue.comp (table.prod z)).beq (expected_time S)

private theorem testClauses_time (S : Front.Source) :
    ComputableInPolyTime (fun p : List Bool × List Bool => testClauses S p.1 p.2)
      (encProd encBits encBits) encBool := by
  unfold testClauses
  exact computableInPolyTime_all_clauseSatPad
    (x := fun p => p.1) (q := S.q) (r := S.r) (D := S.D)
    (m := fun x => width S x.length) (fst encBits encBits)
    S.qtime S.rtime (packed_width_time S) S.dtime

/-- The explicit checker is polynomial-time in the encoded pair, with no promise
on the length or contents of the table. -/
theorem check_time (S : Front.Source) :
    ComputableInPolyTime (fun p : List Bool × List Bool => check S p.1 p.2)
      (encProd encBits encBits) encBool := by
  unfold check
  exact bool_and' (testEntries_time S) (testClauses_time S)

end Jet
