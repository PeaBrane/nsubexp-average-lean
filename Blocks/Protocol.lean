import Blocks.Main

/-! The public-answer protocol version. Extra players may remain silent. -/
namespace SumsOfProducts

open Filter

theorem reassign {P Q : Type} {U : P → Type} {W : Q → Type}
    (a : P → Q) (get : ∀ i, W (a i) → U i) (π : Protocol U) :
    ∃ ρ : Protocol W, ρ.cost = π.cost ∧
      ∀ w : ∀ i, W i, ρ.run w = π.run (fun i ↦ get i (w (a i))) := by
  induction π with
  | answer b => exact ⟨.answer b, rfl, fun _ ↦ rfl⟩
  | announce i bit next ih =>
    choose branch cost run using ih
    refine ⟨.announce (a i) (bit ∘ get i) branch, ?_, ?_⟩
    · simp only [Protocol.cost, cost]
    · intro w
      simp only [Protocol.run, Function.comp_apply, run]

/-- The input substitution can hardwire arbitrary coordinates. It need only preserve
agreement on the complement of each block. -/
theorem protocol_at_scale (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : BoolFun (Fin n), HasDepth f (d * Real.logb 2 n) →
    ∀ t : ℕ, blockCount n ≤ t → ∀ B : Fin t → Set (Fin n), DisjointBlocks B →
    ∀ R : (Fin n → 𝔽₂) → (Fin n → 𝔽₂),
    (∀ i, ∀ x y, (∀ j ∈ (B i)ᶜ, x j = y j) → ∀ j ∈ (B i)ᶜ, R x j = R y j) →
    HasProtocol (fun i ↦ foreheadView (B i)) (Nat.sqrt n) (f ∘ R) := by
  classical
  obtain ⟨r, A, scale⟩ := block_scale d
  obtain ⟨e, he, protocol⟩ := exists_protocol r A
  filter_upwards [scale, tendsto_blockCount.eventually protocol,
      tendsto_blockCount.eventually (eventually_ge_atTop (2 ^ e)),
      eventually_ge_atTop 1] with n hs hn hk pos
  obtain ⟨lo, hi, hr, hd⟩ := hs
  obtain ⟨σ, V, hσ, works⟩ := hn (2 * n) lo hi
  have small := view_small he hk hσ
  intro f hf t ht B disj R adapt
  let a := Fin.castLE ht
  have pair : DisjointBlocks (B ∘ a) := by
    intro i j ne
    exact disj (fun eq ↦ ne (Fin.ext (congrArg (@Fin.val t) eq)))
  obtain ⟨E, D, left, misses⟩ := encode_blocks V (by omega) _ pair
  have layered : IsLayered r ((blockCount n) ^ A) (blockCount n) f :=
    layers_of_depth hf hr hd
  obtain ⟨π, cost, correct, _⟩ := works 0 (Nat.zero_le _) _ (layered.prelinear D)
  let fill (i : Fin t) (w : ↥(B i)ᶜ → 𝔽₂) : Fin n → 𝔽₂ :=
    fun j ↦ if h : j ∈ (B i)ᶜ then w ⟨j, h⟩ else 0
  let get (i : Fin (blockCount n)) (w : ↥(B (a i))ᶜ → 𝔽₂) :=
    Sum.elim (V i (E (R (fill (a i) w)))) (0 : Fin 0 → 𝔽₂)
  obtain ⟨ρ, cost', run⟩ := reassign (W := fun i ↦ ↥(B i)ᶜ → 𝔽₂) a get π
  refine ⟨ρ, ?_, ?_⟩
  · have limit : blockCount n ^ 2 ≤ Nat.sqrt n := by
      apply Nat.le_sqrt.mpr
      rw [← pow_two, blockCount, ← pow_mul, ← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
        (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    exact_mod_cast cost'.le.trans (cost.trans limit)
  · intro x
    rw [run]
    have eq (i : Fin (blockCount n)) :
        get i (foreheadView (B (a i)) x) =
        Sum.elim (V i (E (R x))) (0 : Fin 0 → 𝔽₂) := by
      unfold get
      apply congrArg (fun y ↦ Sum.elim y (0 : Fin 0 → 𝔽₂))
      apply misses i
      apply adapt
      intro j hj
      unfold fill
      rw [dif_pos hj]
      rfl
    simp only [eq, correct, Function.comp_apply]
    exact congrArg f (left _)

end SumsOfProducts
