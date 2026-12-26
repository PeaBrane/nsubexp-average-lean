import Front.WireReader
import Front.RowTime

/-! Compute a cell address from the wire, summand, block and visible
assignment numbers. Wire and summand numbers are binary. -/
namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM SumsOfProducts

def address (p start wire j i y : ℕ) : ℕ :=
  let M := 2 ^ (p - wordLen p)
  start + (y + M * i + blockCount p * M * j + cellCount p * wire)

theorem slot_address {p g : ℕ} (start : ℕ) (wire : Wire p g)
    (j : Fin (2 ^ (blockCount p ^ 2))) (i : Fin (blockCount p)) (v : Visible (layoutAt p i)) :
    start + (slot (p := p) (g := g) (wire, j, ⟨i,v⟩)).val =
      address p start (wireSerial wire).val j.val i.val
        (bitNumber (v ∘ skipBlock (layout_room p) i)).val := rfl

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem wordLen_time : ComputableInPolyTime wordLen encUnary encUnary :=
  unary_div' (show ComputableInPolyTime (fun x : ℕ => x) encUnary encUnary by fun_prop) (unary_mul' (const 2) block_time)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem address_time {A : Type} {a : A ↪ List Bool} {p start wire j i y : A → ℕ}
    (hp : ComputableInPolyTime p a encUnary)
    (hs : ComputableInPolyTime start a encUnary)
    (hw : ComputableInPolyTime wire a encNat)
    (hj : ComputableInPolyTime j a encNat)
    (hi : ComputableInPolyTime i a encUnary)
    (hy : ComputableInPolyTime y a encNat) :
    ComputableInPolyTime
      (fun t => address (p t) (start t) (wire t) (j t) (i t) (y t)) a encNat := by
  have K := block_time.comp hp
  have M := binary_two_pow.comp (unary_sub' hp (wordLen_time.comp hp))
  have stride := binary_mul' (unary_to_binary.comp K) M
  have total := binary_mul' (binary_two_pow.comp ((unary_pow 2).comp K)) stride
  exact binary_add' (unary_to_binary.comp hs) (binary_add'
    (binary_add' (binary_add' hy (binary_mul' M (unary_to_binary.comp hi)))
      (binary_mul' stride hj)) (binary_mul' total hw))

end Front
