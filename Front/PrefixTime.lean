import Front.ReadBits

/-! A polynomially bounded prefix of the second tape, padded with zeros. -/
namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def tapePrefix (f : List Bool → ℕ) (u : Input) : List Bool :=
  (List.range (f u.1)).map fun i => u.2.getD i false

@[simp] theorem tapePrefix_length (f : List Bool → ℕ) (u : Input) :
    (tapePrefix f u).length = f u.1 := by
  rw [tapePrefix, List.length_map, List.length_range]

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem prefix_time {f : List Bool → ℕ} (hf : ComputableInPolyTime f encBits encUnary) :
    FromPair encBits (tapePrefix f) ∧
    Narrow widthIn (fun u => (encBits (tapePrefix f u)).length) := by
  have h := (input_fast.poly input_narrow hf).2
  simp only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] at h
  have run := (input_fast.poly input_narrow (unary_to_binary.comp hf)).1
  obtain ⟨indices, width⟩ := interval run (h.bounded volumeIn)
  have read := bits_at indices width
  refine ⟨read.after ComputableInDegree.listToBits.inO_one read.length, ?_⟩
  simpa only [Turing.MultiTapeTM.encBits_apply, tapePrefix_length] using h

end Front
