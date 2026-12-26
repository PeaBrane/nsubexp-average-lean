import Front.BranchLookup

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem maskPart_time {A : Type} {v : A ↪ List Bool} {side : A → Bool}
    {mask xs : A → SubsetLabel} (hs : ComputableInPolyTime side v encBool)
    (hm : ComputableInPolyTime mask v encSubsetLabel)
    (hx : ComputableInPolyTime xs v encSubsetLabel) :
    ComputableInPolyTime (fun z ↦ maskPart (side z) (mask z) (xs z)) v encSubsetLabel := by
  let param := encProd encBool (encList encNat)
  have arg := fst param encNat
  have hit := decide_mem arg.snd' (snd param encNat)
  have xor : ComputableInPolyTime (fun b : Bool × Bool ↦ b.1 != b.2)
      (encProd encBool encBool) encBool := of_finite _
  exact filterWith (xor.comp (hit.prod arg.fst')) (hs.prod hm) hx

theorem sideAccept_time : ComputableInPolyTime
    (fun z : (Bool × SubsetLabel) × SubsetLabel × SubsetLabel ↦
      sideAccept z.1.1 z.1.2 z.2.1 z.2.2)
    (encProd (encProd encBool encSubsetLabel) (encProd encSubsetLabel encSubsetLabel)) encBool := by
  let param := encProd encBool encSubsetLabel
  let labels := encProd encSubsetLabel encSubsetLabel
  have arg := fst param labels
  have sets := snd param labels
  exact (maskPart_time arg.fst' arg.snd' sets.fst').decide_eq' sets.snd'

theorem jointAccept_time : ComputableInPolyTime
    (fun z : (SubsetLabel × SubsetLabel) × SubsetLabel × SubsetLabel ↦
      jointAccept z.1.1 z.1.2 z.2.1 z.2.2)
    (encProd (encProd encSubsetLabel encSubsetLabel) (encProd encSubsetLabel encSubsetLabel))
      encBool := by
  let labels := encProd encSubsetLabel encSubsetLabel
  have first := fst labels labels
  have last := snd labels labels
  have inside := (maskPart_time (const false) first.fst' first.snd').decide_eq'
    (maskPart_time (const false) first.fst' last.snd')
  have outside := (maskPart_time (const true) first.fst' last.fst').decide_eq'
    (maskPart_time (const true) first.fst' last.snd')
  have distinct := first.snd'.decide_ne last.fst'
  have both : ComputableInPolyTime (fun b : Bool × Bool ↦ b.1 && b.2)
      (encProd encBool encBool) encBool := of_finite _
  exact both.comp ((both.comp (inside.prod outside)).prod distinct)

end Front
