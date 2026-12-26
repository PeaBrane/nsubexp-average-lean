import Front.CoreTime
import Front.StreamTransfer

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {A : Type} {a : A ↪ List Bool} {f : Metadata × List ℕ → A}

theorem table_setup (poly : ComputableInPolyTime f encSetup a) :
    FromTable a (fun v => f (coreSetup v.1)) := by
  refine core_preprocess meta_fast meta_narrow ?_ poly
  refine ⟨0, fun v => ?_⟩
  simp only [tableVolume, pow_zero, mul_one]
  omega

def replyWidth (v : ReplyInput) := (encMeta v.1).length + Nat.size v.2.length
def replyVolume (v : ReplyInput) := v.2.length + 2 ^ shaved v.1.1.1
def encReplies := encProd encMeta (encList encPairBit)

abbrev FromReplies {B : Type} (b : B ↪ List Bool) (g : ReplyInput → B) :=
  Fast replyWidth replyVolume encReplies b g

theorem reply_meta_narrow :
    Narrow replyWidth (fun v => (encMeta v.1).length) := by
  refine ⟨1, fun v => ?_⟩
  simp only [replyWidth, pow_one]
  omega

theorem reply_meta_fast : FromReplies encMeta Prod.fst := by
  refine ⟨_, _, (ComputableInDegree.fst encMeta (encList encPairBit)).inO_one, ?_⟩
  have vol : Bounded replyWidth replyVolume (fun v => v.2.length) := by
    refine ⟨0, fun v => ?_⟩
    simp only [replyVolume, pow_zero, mul_one]
    exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have head := ((Narrow.two replyWidth).mul reply_meta_narrow).add (Narrow.one replyWidth)
  refine ((head.bounded replyVolume).add (vol.mul (Narrow.const _ 9))).mono fun v => ?_
  rw [Cslib.Encoding.length_encProd]
  exact Nat.add_le_add le_rfl (length_encList_le encPairBit v.2 (b := 4)
    (fun ⟨x,y⟩ _ => by cases x <;> cases y <;> decide))

theorem reply_setup (poly : ComputableInPolyTime f encSetup a) :
    FromReplies a (fun v => f (coreSetup v.1)) := by
  refine core_preprocess reply_meta_fast reply_meta_narrow ?_ poly
  refine ⟨0, fun v => ?_⟩
  simp only [replyVolume, pow_zero, mul_one]
  omega

end Front
