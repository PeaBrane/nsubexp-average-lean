import Front.ReadBits

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- A polynomial-time map preserves the width bound on individual entries. -/
theorem stream_narrow {X σ α β : Type} {widthIn : X → ℕ} {s : X → σ} {xs : X → List α}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (hs : Narrow widthIn (fun x ↦ (encS (s x)).length))
    (hx : Narrow widthIn (fun x ↦ listMax (fun a ↦ (encA a).length) (xs x)))
    (f : σ × α → β) (hf : ComputableInPolyTime f (encProd encS encA) encB) :
    Narrow widthIn (fun x ↦
      listMax (fun b ↦ (encB b).length) ((xs x).map fun a ↦ f (s x, a))) := by
  obtain ⟨T, _, hT, _, run⟩ := hf.exists_computableInO
  obtain ⟨c, d, hcd⟩ := hT.exists_le
  obtain ⟨k, hk⟩ := run.length_le_time
  have pair := (((Narrow.two widthIn).mul hs).add (Narrow.one widthIn)).add hx
  have time := (Narrow.const widthIn c).mul ((pair.add (Narrow.one widthIn)).pow d)
  refine ((Narrow.const widthIn k).mul (time.add (Narrow.one widthIn))).mono fun x ↦ ?_
  apply listMax_le
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  refine (hk (s x, a)).trans (Nat.mul_le_mul_left k (Nat.succ_le_succ ?_))
  refine (hcd (s x, a)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d))
  rw [Cslib.Encoding.length_encProd]
  have bound := le_listMax (f := fun a ↦ (encA a).length) ha
  exact Nat.add_le_add (Nat.add_le_add le_rfl bound) le_rfl

end Front
