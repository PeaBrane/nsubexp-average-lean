import Front.Data

namespace Front

open SumsOfProducts

/-- Interpret a list of bits with its least significant bit first. -/
def littleBits (l : List Bool) : ℕ :=
  l.foldr (fun b n ↦ (if b then 1 else 0) + 2 * n) 0

private theorem littleBits_cons (b : Bool) (l : List Bool) :
    littleBits (b :: l) = (if b then 1 else 0) + 2 * littleBits l := rfl

theorem littleBits_lt (l : List Bool) : littleBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [littleBits]
  | cons b l ih =>
    rw [littleBits_cons, List.length_cons, pow_succ]
    split <;> omega

theorem littleBits_inj {l r : List Bool} (hlen : l.length = r.length)
    (he : littleBits l = littleBits r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons b l ih =>
    cases r with
    | nil => simp at hlen
    | cons c r =>
      have len : l.length = r.length := Nat.succ.inj hlen
      rw [littleBits_cons, littleBits_cons] at he
      have head : b = c := by
        cases b <;> cases c <;> simp at he ⊢ <;> omega
      subst c
      exact congrArg (List.cons b) (ih (r := r) len (by omega))

def bitNumber {n : ℕ} (f : Fin n → 𝔽₂) : Fin (2 ^ n) :=
  ⟨littleBits (List.ofFn fun i ↦ decide (f i = 1)), by
    simpa only [List.length_ofFn] using littleBits_lt (List.ofFn fun i ↦ decide (f i = 1))⟩

theorem bitNumber_injective (n : ℕ) : Function.Injective (bitNumber (n := n)) := by
  intro f g he
  have lists : List.ofFn (fun i ↦ decide (f i = 1)) = List.ofFn (fun i ↦ decide (g i = 1)) :=
    littleBits_inj (by simp) (congrArg Fin.val he)
  funext i
  have hi : decide (f i = 1) = decide (g i = 1) := congrFun (List.ofFn_injective lists) i
  rcases bit_cases (f i) with hf | hf <;> rcases bit_cases (g i) with hg | hg <;>
    simp [hf, hg] at hi ⊢

end Front
