import Jet.Parameters
import Mathlib.Data.Nat.Pairing

/-! # Encoding the certificate branch and its parameters in the input length -/

namespace Jet.Chain

/-- The leading bit marks the width of the tag, including any leading zeros. -/
def encodeLength (B tag : ℕ) := 2 ^ B + tag

def decodeLength (n : ℕ) := n - 2 ^ Nat.log 2 n

theorem log_encodeLength (B tag : ℕ) (ht : tag < 2 ^ B) :
    Nat.log 2 (encodeLength B tag) = B := by
  unfold encodeLength
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

theorem logSize_encodeLength (B tag : ℕ) (ht : tag < 2 ^ B) :
    logSize (encodeLength B tag) = B + 1 := by
  rw [logSize, log_encodeLength B tag ht]

theorem decode_encodeLength (B tag : ℕ) (ht : tag < 2 ^ B) :
    decodeLength (encodeLength B tag) = tag := by
  rw [decodeLength, log_encodeLength B tag ht, encodeLength]
  omega

def oddTag (h z m : ℕ) := Nat.pair h (Nat.pair z m)

theorem oddTag_inj {h z m h' z' m' : ℕ} :
    oddTag h z m = oddTag h' z' m' ↔ h = h' ∧ z = z' ∧ m = m' := by
  simp only [oddTag, Nat.pair_eq_pair]

private theorem pair_lt_pow {x y t : ℕ} (hx : x < 2 ^ t) (hy : y < 2 ^ t) :
    Nat.pair x y < 2 ^ (t * 2) := by
  rw [pow_mul]
  exact (Nat.pair_lt_max_add_one_sq x y).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_of_lt (max_lt hx hy)) 2)

/-- Two pairing steps at most quadruple a common bit bound. -/
theorem oddTag_lt {h z m b c : ℕ} (hb : 0 < b) (hh : h ≤ 2 ^ b)
    (hz : z < 2 ^ (3 * (b + 1))) (hm : m ≤ 2 ^ (c * b)) :
    oddTag h z m < 2 ^ (100 * (c + 1) * b) := by
  let t := 6 * b + c * b
  have hz' : z < 2 ^ t := hz.trans_le (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
  have hm' : m < 2 ^ t := hm.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold t; omega))
  have hh' : h < 2 ^ (t * 2) :=
    hh.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold t; omega))
  refine (pair_lt_pow hh' (pair_lt_pow hz' hm')).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  unfold t
  rw [mul_assoc 100, add_mul c 1 b, one_mul]
  omega

def evenLength (B h : ℕ) := 2 * encodeLength B h

def oddLength (B h z m : ℕ) := 2 * encodeLength B (oddTag h z m) + 1

/-- Remove the branch bit and the leading bit. -/
def lengthTag (n : ℕ) := decodeLength (n / 2)

@[simp] theorem evenLength_mod (B h : ℕ) : evenLength B h % 2 = 0 := by
  unfold evenLength
  omega

@[simp] theorem oddLength_mod (B h z m : ℕ) : oddLength B h z m % 2 = 1 := by
  unfold oddLength
  omega

theorem lengthTag_evenLength (B h : ℕ) (ht : h < 2 ^ B) :
    lengthTag (evenLength B h) = h := by
  unfold lengthTag evenLength
  rw [show 2 * encodeLength B h / 2 = encodeLength B h by omega]
  exact decode_encodeLength B h ht

theorem lengthTag_oddLength (B h z m : ℕ) (ht : oddTag h z m < 2 ^ B) :
    lengthTag (oddLength B h z m) = oddTag h z m := by
  unfold lengthTag oddLength
  rw [show (2 * encodeLength B (oddTag h z m) + 1) / 2 = encodeLength B (oddTag h z m) by omega]
  exact decode_encodeLength B _ ht

def decodeOddLength (n : ℕ) : ℕ × ℕ × ℕ :=
  let p := Nat.unpair (lengthTag n)
  (p.1, Nat.unpair p.2)

theorem decodeOddLength_oddLength (B h z m : ℕ) (ht : oddTag h z m < 2 ^ B) :
    decodeOddLength (oddLength B h z m) = (h, z, m) := by
  simp only [decodeOddLength, lengthTag_oddLength B h z m ht, oddTag, Nat.unpair_pair]

private theorem logSize_branch (B tag bit : ℕ) (ht : tag < 2 ^ B) (hb : bit < 2) :
    logSize (2 * encodeLength B tag + bit) = B + 2 := by
  have eq : 2 * encodeLength B tag + bit = encodeLength (B + 1) (2 * tag + bit) := by
    unfold encodeLength
    rw [pow_succ]
    omega
  rw [eq]
  exact logSize_encodeLength _ _ (by rw [pow_succ]; omega)

theorem logSize_evenLength (B h : ℕ) (ht : h < 2 ^ B) :
    logSize (evenLength B h) = B + 2 :=
  logSize_branch B h 0 ht (by decide)

theorem logSize_oddLength (B h z m : ℕ) (ht : oddTag h z m < 2 ^ B) :
    logSize (oddLength B h z m) = B + 2 :=
  logSize_branch B _ 1 ht (by decide)

theorem evenLength_inj {B h B' h' : ℕ} (ht : h < 2 ^ B) (ht' : h' < 2 ^ B') :
    evenLength B h = evenLength B' h' ↔ B = B' ∧ h = h' := by
  constructor
  · intro e
    have e₁ := congrArg logSize e
    have e₂ := congrArg lengthTag e
    rw [logSize_evenLength _ _ ht, logSize_evenLength _ _ ht'] at e₁
    rw [lengthTag_evenLength _ _ ht, lengthTag_evenLength _ _ ht'] at e₂
    exact ⟨by omega, e₂⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem oddLength_inj {B h z m B' h' z' m' : ℕ}
    (ht : oddTag h z m < 2 ^ B) (ht' : oddTag h' z' m' < 2 ^ B') :
    oddLength B h z m = oddLength B' h' z' m' ↔ B = B' ∧ h = h' ∧ z = z' ∧ m = m' := by
  constructor
  · intro e
    have e₁ := congrArg logSize e
    have e₂ := congrArg lengthTag e
    rw [logSize_oddLength _ _ _ _ ht, logSize_oddLength _ _ _ _ ht'] at e₁
    rw [lengthTag_oddLength _ _ _ _ ht, lengthTag_oddLength _ _ _ _ ht'] at e₂
    exact ⟨by omega, oddTag_inj.mp e₂⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

end Jet.Chain
