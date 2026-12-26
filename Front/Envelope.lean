import Front.Lookup

/-! Pointwise time and space bounds for a fixed number of passes over a long table. -/

namespace Front

variable {X : Type*}

/-- Linear in the table length, up to a polynomial in the input size. -/
def Bounded (n len T : X → ℕ) : Prop :=
  ∃ d : ℕ, ∀ x, T x ≤ (len x + 1) * (n x + 2) ^ d

/-- Polynomial in the input size alone. -/
def Narrow (n f : X → ℕ) : Prop :=
  ∃ a : ℕ, ∀ x, f x ≤ (n x + 2) ^ a

private theorem add_powers_le (n a b : ℕ) :
    (n + 2) ^ a + (n + 2) ^ b ≤ (n + 2) ^ (max a b + 1) := by
  have hp : 0 < n + 2 := by omega
  calc
    _ ≤ (n + 2) ^ max a b + (n + 2) ^ max a b :=
      Nat.add_le_add (Nat.pow_le_pow_right hp (le_max_left a b))
        (Nat.pow_le_pow_right hp (le_max_right a b))
    _ = (n + 2) ^ max a b * 2 := (mul_two _).symm
    _ ≤ (n + 2) ^ max a b * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ _ _).symm

variable {n len T U f g k w : X → ℕ} {a : ℕ}

theorem Bounded.mono (hT : Bounded n len T) (h : ∀ x, U x ≤ T x) : Bounded n len U := by
  obtain ⟨d, hd⟩ := hT
  exact ⟨d, fun x ↦ (h x).trans (hd x)⟩

theorem Bounded.add (hT : Bounded n len T) (hU : Bounded n len U) :
    Bounded n len (fun x ↦ T x + U x) := by
  obtain ⟨d, hd⟩ := hT
  obtain ⟨e, he⟩ := hU
  refine ⟨max d e + 1, fun x ↦ (Nat.add_le_add (hd x) (he x)).trans ?_⟩
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (add_powers_le (n x) d e)

theorem Bounded.mul_poly (hT : Bounded n len T) (hf : ∀ x, f x ≤ (n x + 2) ^ a) :
    Bounded n len (fun x ↦ T x * f x) := by
  obtain ⟨d, hd⟩ := hT
  refine ⟨d + a, fun x ↦ ?_⟩
  rw [pow_add, ← mul_assoc]
  exact Nat.mul_le_mul (hd x) (hf x)

theorem Bounded.mul (hT : Bounded n len T) (hf : Narrow n f) :
    Bounded n len (fun x ↦ T x * f x) := by
  obtain ⟨_, ha⟩ := hf
  exact hT.mul_poly ha

theorem Narrow.mono (hf : Narrow n f) (h : ∀ x, g x ≤ f x) : Narrow n g := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, fun x ↦ (h x).trans (hd x)⟩

theorem Narrow.add (hf : Narrow n f) (hg : Narrow n g) : Narrow n (fun x ↦ f x + g x) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  exact ⟨max d e + 1, fun x ↦ (Nat.add_le_add (hd x) (he x)).trans (add_powers_le (n x) d e)⟩

theorem Narrow.mul_poly (hf : Narrow n f) (hg : ∀ x, g x ≤ (n x + 2) ^ a) :
    Narrow n (fun x ↦ f x * g x) := by
  obtain ⟨d, hd⟩ := hf
  refine ⟨d + a, fun x ↦ ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (hd x) (hg x)

theorem Narrow.mul (hf : Narrow n f) (hg : Narrow n g) : Narrow n (fun x ↦ f x * g x) := by
  obtain ⟨_, ha⟩ := hg
  exact hf.mul_poly ha

theorem Narrow.pow (hf : Narrow n f) (d : ℕ) : Narrow n (fun x ↦ f x ^ d) := by
  obtain ⟨e, he⟩ := hf
  refine ⟨e * d, fun x ↦ ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (he x) d

theorem Narrow.one (n : X → ℕ) : Narrow n (fun _ ↦ 1) :=
  ⟨0, fun _ ↦ by simp⟩

theorem Narrow.two (n : X → ℕ) : Narrow n (fun _ ↦ 2) :=
  (Narrow.one n).add (Narrow.one n)

theorem Narrow.bounded (hf : Narrow n f) (len : X → ℕ) : Bounded n len f := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, fun x ↦ (hd x).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (len x)))⟩

theorem Bounded.passCost (hk : Bounded n len k) (hw : Narrow n w) (d : ℕ) :
    Bounded n len (fun x ↦ Front.passCost (k x) (w x) d) := by
  have hlen := hk.add ((Narrow.one n).bounded len)
  have hwidth := (hw.add (Narrow.one n)).pow (d + 1)
  refine ((hlen.mul (Narrow.two n)).mul hwidth).mono fun x ↦ ?_
  exact le_of_eq (congrArg (fun t ↦ t * (w x + 1) ^ (d + 1)) (Nat.mul_comm 2 (k x + 1)))

end Front
