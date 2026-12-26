import Front.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev FromPair {A : Type} (a : A ↪ List Bool) (f : Input → A) :=
  Fast widthIn volumeIn (encProd encBits encBits) a f

theorem pair_bound : Bounded widthIn volumeIn
    (fun u : Input => (encProd encBits encBits u).length) := by
  refine ⟨2, fun u => ?_⟩
  dsimp only
  rw [Cslib.Encoding.length_encProd, Turing.MultiTapeTM.encBits_apply,
    Turing.MultiTapeTM.encBits_apply]
  have h : u.1.length ≤ widthIn u := Nat.le_add_right _ _
  have k : u.2.length ≤ volumeIn u := Nat.le_add_right _ _
  nlinarith [Nat.mul_le_mul_left (volumeIn u) (show 1 ≤ (widthIn u + 2)^2 by exact Nat.one_le_pow _ _ (by omega))]

theorem input_fast : FromPair encBits Prod.fst :=
  ⟨_, _, (ComputableInDegree.fst encBits encBits).inO_one, pair_bound⟩

theorem guess_fast : FromPair encBits Prod.snd :=
  ⟨_, _, (ComputableInDegree.snd encBits encBits).inO_one, pair_bound⟩

theorem input_narrow : Narrow widthIn (fun u : Input => (encBits u.1).length) := by
  refine ⟨1, fun u => ?_⟩
  dsimp only
  rw [Turing.MultiTapeTM.encBits_apply, pow_one]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right (widthIn u) 2)

theorem guess_bits : FromPair (encList encBool) Prod.snd :=
  guess_fast.after ComputableInDegree.bitsToList.inO_one guess_fast.length

end Front
