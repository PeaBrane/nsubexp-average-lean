import Jet.Branches

/-! Exact value of the even branch from the full-chain checks at every address. -/

namespace Jet.Chain

open Cslib MCSP Cslib.Complexity Cslib.Complexity.DepthPreservingBFNW.Internal

/-- Every certified table agrees with the intended one on all input bits of the amplifier.
Conversely, the intended table has a certificate at every address. -/
theorem even_value {s w h d D b : ℕ} {W : Tester} {hw : w ≠ 0}
    {sites : Fin (s + 1) ↪ BinaryField w} {r : List Bool → PrenexCNF} {T : List Bool}
    (hard : W.hard h D) (len : T.length = 2 ^ (3 * (b + 1)))
    (large : 8 * s ^ 2 ≤ Fintype.card (BinaryField w))
    (atAddr : ∀ z : List Bool, z.length = 3 * (b + 1) →
      let q := r (paddedAddress b z)
      Bounded (last q : Fn (Coord q) (BinaryField w)) s (stages q) ∧
        (stages q).length ≤ s ∧ SmallTest W h w s (stages q).length d D ∧
        Fits hw (last q) (stages q) (stages q).length d ∧
        (tableValue T z = true ↔ gate q = true ∧
          run (last q : Fn (Coord q) (BinaryField w)) (stages q) (embed (fun _ ↦ false)) = 1))
    (e pad : ℕ) (x : BitString (bfnwNg (3 * (b + 1)) (2 ^ e) + pad)) :
    EvenAccept W h d hw sites r b e pad x ↔
      amplified e pad (tableFunction (3 * (b + 1)) T) x = true := by
  have correct (z : List Bool) (hz : z.length = 3 * (b + 1)) (bit : Bool) :
      RootBit W h d hw sites (r (paddedAddress b z)) bit ↔ bit = tableValue T z := by
    obtain ⟨bounded, short, room, fits, spec⟩ := atAddr z hz
    constructor
    · rintro ⟨U, claim, ok, reported⟩
      have terminal : LocalDepth hw (last (r (paddedAddress b z))) d := by
        intro n a y hy
        simpa only [truth_zero] using fits 0 (Nat.zero_le _) y hy
      have eq := passes_sound hard bounded le_rfl short large terminal room ok
      unfold reports at reported
      rw [eq, truth_full] at reported
      exact Bool.eq_iff_iff.mpr (reported.trans spec.symm)
    · intro hbit
      obtain ⟨U, claim, pass⟩ := passes_complete hw sites hard.1 bounded le_rfl fits
      obtain ⟨ok, eq⟩ := pass (embed (fun _ ↦ false))
      refine ⟨U, claim, ok, ?_⟩
      unfold reports
      rw [hbit, eq, truth_full]
      exact spec
  constructor
  · rintro ⟨U, _, roots, output⟩
    have same : tableFunction (3 * (b + 1)) U = tableFunction (3 * (b + 1)) T := by
      funext y
      have hy : (List.ofFn y).length = 3 * (b + 1) := List.length_ofFn
      exact (correct (List.ofFn y) hy _).mp (roots _ hy)
    rwa [same] at output
  · intro output
    exact ⟨T, len, fun z hz ↦ (correct z hz _).mpr rfl, output⟩

end Jet.Chain
