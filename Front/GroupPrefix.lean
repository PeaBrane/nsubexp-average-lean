import Front.MergePoint
import Front.ChangePoint
import Front.MaskCount

/-! One designated word encodes the selector. All other prefixes give
the outer group. Each group shares both ranked transforms. -/
namespace Front
open SumsOfProducts

variable {I P T : Type} [DecidableEq I]

def groupPrefix (k : I) (labels : T ≃ (P → 𝔽₂)) :
    Points {i : I // i ≠ k} P × T ≃ Points I P where
  toFun x i := if h : i = k then labels x.2 else x.1 ⟨i,h⟩
  invFun y := (fun i => y i.val, labels.symm (y k))
  left_inv x := by
    apply Prod.ext
    · funext i
      simp only [dif_neg i.property]
    · simp
  right_inv y := by
    funext i
    by_cases h : i = k
    · subst i
      simp
    · simp only [dif_neg h]

abbrev PairWords (d : ℕ) := Fin (2 ^ d) × Bool
abbrev Prefix (a : ℕ) := Fin (prefixWidth a)
abbrev Suffix (l : ℕ) := Fin l × Bool
def pivot (d : ℕ) : PairWords d := (⟨0, Nat.two_pow_pos _⟩, false)
abbrev GroupIndex (d a : ℕ) := Points {i : PairWords d // i ≠ pivot d} (Prefix a)

/-- The labels and orientations apply simultaneously to all outer groups. -/
structure Routing (I X J : Type) (d a l : ℕ) where
  pair : I ≃ PairWords d
  cut : X ≃ Prefix a ⊕ Fin l
  masks : J → Finset (Slots a)
  sels : Finset (Finset (Slots a))
  admissible : ∀ C ∈ sels, SelectorAdmissible masks C
  labels : ↥sels ≃ (Prefix a → 𝔽₂)
  orient : Finset (Slots a) → Fin l → Bool
  order : List (Slots a)
  once : order.Nodup
  cover : ∀ t, t ∈ order

namespace Routing
variable {I X J : Type} {d a l : ℕ} (r : Routing I X J d a l)

def assemble :
    (GroupIndex d a × ↥r.sels) × Points (Fin (2^d)) (Suffix l) ≃ Points I X :=
  (groupedDecode r.sels (groupPrefix (pivot d) r.labels) r.orient).trans
    (changePoint r.pair r.cut)

def prefixes (b : GroupIndex d a) (C : Finset (Slots a)) :
    Points (PairWords d) (Prefix a) :=
  if h : C ∈ r.sels then groupPrefix (pivot d) r.labels (b, ⟨C,h⟩)
  else fun _ _ => 0

theorem assemble_eq (b : GroupIndex d a) (C : ↥r.sels) (z : Points (Fin (2^d)) (Suffix l)) :
    r.assemble ((b,C),z) =
      changePoint r.pair r.cut (decodePair (r.orient C.val) (r.prefixes b C.val) z) := by
  simp only [prefixes, dif_pos C.property]
  rfl

end Routing
end Front
