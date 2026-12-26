import Front.RowTime

/-! One indexed witness read per output entry, including all surplus-bit
fixings. The short shared context may itself depend on the two tapes. -/
namespace Front.Source
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable (S : Source)

def batch {σ : Type} (s : Input → σ) (q : σ × ℕ → ℕ) (u : Input) : List Bool :=
  ((List.range (S.entries u.1)).map fun i => q (s u, i)).map fun i => u.2.getD i false

theorem batch_with {σ : Type} {encS : σ ↪ List Bool} {s : Input → σ}
    (hs : FromPair encS s) (hw : Narrow widthIn (fun u => (encS (s u)).length))
    (q : σ × ℕ → ℕ) (hq : ComputableInPolyTime q (encProd encS encNat) encNat) :
    FromPair (encList encBool) (S.batch s q) := by
  have hf := (input_fast.poly input_narrow S.entries_time).1
  obtain ⟨run, narrow⟩ := interval hf S.entries_bound
  exact bits_at (hs.mapWith run (bounded_list run) hw narrow q hq)
    (stream_narrow hw narrow q hq)

theorem batch_time (q : List Bool × ℕ → ℕ)
    (hq : ComputableInPolyTime q (encProd encBits encNat) encNat) :
    FromPair (encList encBool) (S.batch Prod.fst q) :=
  S.batch_with input_fast input_narrow q hq

theorem batch_length {σ : Type} (s : Input → σ) (q : σ × ℕ → ℕ) (u : Input)
    (h : Fits (S.width u.1)) :
    (S.batch s q u).length =
      Fintype.card (Extra (S.width u.1)) * Fintype.card (Words (S.width u.1)) := by
  simpa only [batch, List.length_map, List.length_range] using S.entries_count h

theorem batch_get {σ : Type} (s : Input → σ) (q : σ × ℕ → ℕ) (u : Input)
    (i : ℕ) (hi : i < S.entries u.1) :
    (S.batch s q u)[i]? = some (u.2.getD (q (s u, i)) false) := by
  simp [batch, List.getElem?_range, hi]

end Front.Source
