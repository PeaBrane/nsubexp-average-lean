import Blocks.GuardTime

namespace Delay

open Complexity

/-- The two comparisons can stop at the proposed value, even for a very large power. -/
private theorem pow_eq_pdec {ι : Type} {e : ι → Tree} {m k n : ι → ℕ}
    (hm : PTime e m) (hk : PTime e k) (hn : PTime e n) :
    PDec e (fun u ↦ m u ^ k u = n u) :=
  ((pow_le_pdec hm hk hn).and (PDec.le_pow hn hm hk)).congr fun _ ↦ le_antisymm_iff

set_option maxHeartbeats 800000 in
/-- The three bounded searches and the clocked simulation take polynomial time
in the encoded pair of input and witness. -/
theorem check_pdec (M A : TuringMachine) (a c : ℕ) :
    PDec enc (fun y : List Bool × List Bool ↦ checkWord M A a c y.1 y.2) := by
  unfold checkWord pack
  apply PDec.bexLT
  · ptime
  apply PDec.and
  · ptime
  apply PDec.and
  · apply guard_pdec M <;> ptime
  apply PDec.bexLT
  · ptime
  apply PDec.and
  · apply pow_eq_pdec
    · exact .const 2
    · exact PTime.powConst (by ptime) a
    · exact .var
  apply PDec.bexLT
  · ptime
  apply PDec.and
  · ptime
  exact A.pdec_outputs (PTime.encode (by ptime)) (.const [true]) (by ptime)

end Delay
