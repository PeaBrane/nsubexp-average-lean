import Front.Pairs
import SumsOfProducts.Definitions

/-! Mathematical form of a recursive table instance in Kintali's Lemma 5.1. -/
namespace Front
open SumsOfProducts Finset

abbrev Points (I X : Type) := I → X → 𝔽₂

variable {I X J P R : Type}

def Omits (i : I) (U : Finset X) (f : Points I X → R) : Prop :=
  ∀ x y : Points I X, (∀ j e, j ≠ i ∨ e ∉ U → x j e = y j e) → f x = f y

def Presented (J : Type) [Fintype I] [Fintype J] [CommRing R] (s : ℕ)
    (f : Points I X → R) : Prop :=
  ∃ g : J → I → Points I X → R,
    (∀ j, ∃ U : Finset X, s ≤ U.card ∧ ∀ i, Omits i U (g j i)) ∧
    ∀ z, f z = ∑ j, ∏ i, g j i z

/-- Decode one fixed choice of prefixes and one orientation of each pair of suffixes. -/
def decodePair (u : X → Bool) (p : Points (I × Bool) P)
    (z : Points I (X × Bool)) : Points (I × Bool) (P ⊕ X) :=
  fun i => Sum.elim (p i) (fun e => z i.1 (e, if i.2 then !(u e) else u e))

theorem Omits.const (i : I) (U : Finset X) (c : R) :
    Omits i U (fun _ => c) := fun _ _ _ => rfl

theorem Omits.mul [Mul R] {i : I} {U : Finset X} {f g : Points I X → R}
    (hf : Omits i U f) (hg : Omits i U g) :
    Omits i U (fun z => f z * g z) :=
  fun x y hx => congrArg₂ (· * ·) (hf x y hx) (hg x y hx)

theorem Omits.decode {i : I} {b : Bool} {U : Finset (P ⊕ X)}
    {f : Points (I × Bool) (P ⊕ X) → R} (hf : Omits (i,b) U f)
    (u : X → Bool) (p : Points (I × Bool) P) {V : Finset (X × Bool)}
    (incl : ∀ t ∈ V, Sum.inr t.1 ∈ U ∧ t.2 = if b then !(u t.1) else u t.1) :
    Omits i V (fun z => f (decodePair u p z)) := by
  intro x y h
  apply hf
  rintro ⟨j,c⟩ (e | e) hdiff
  · rfl
  · apply h
    by_cases eq : j = i
    · right
      intro ht
      obtain ⟨eU, hb⟩ := incl _ ht
      have ec : c = b := by
        change (if c then !(u e) else u e) = (if b then !(u e) else u e) at hb
        cases c <;> cases b <;> cases he : u e <;> simp [he] at hb ⊢
      exact hdiff.elim (fun hn => hn (Prod.ext eq ec)) (fun hn => hn eU)
    · exact Or.inl eq

end Front
