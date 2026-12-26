import Front.TemplateTransfer

namespace Front
open Cslib.Circuits SumsOfProducts

section

variable {X Y : Type} {m n : ℕ} (a : X ≃ Fin m) (b : Y ≃ Fin n)

theorem productOrder_index (x : X) (y : Y) :
    ((productOrder a b).symm (x,y)).val = (a x).val * n + (b y).val := by
  change (b y).val + n * (a x).val = _
  rw [Nat.add_comm, Nat.mul_comm]

end

variable {p n : ℕ} {tree : CoreSchedule p} {C : Circuit Boolean.signature p 1}
    (keys : tree.network.Key ≃ Fin n) (h : Fits p)

def replyOffset (p n row key slot fixing : ℕ) : ℕ :=
  ((row * n + key) * blockCount p + slot) * 2 ^ freeBits p + fixing

theorem rowOrder_index (r : RowIndex C) (k : tree.network.Key) (i : Fin (blockCount p)) :
    (rowOrder (tree := tree) C keys (r,k,i)).val =
      ((rowSerial C r).val * n + (keys k).val) * blockCount p + i.val := by
  unfold rowOrder
  rw [productOrder_index, productOrder_index]
  change (rowSerial C r).val * (n * blockCount p) + ((keys k).val * blockCount p + i.val) = _
  ring

theorem fetch_replyOffset (ys : List SignedBit) (r : RowIndex C) (u : Fixing p)
    (k : tree.network.Key) (i : Fin (blockCount p)) :
    (orderedLayout (rowOrder (tree := tree) C keys)).fetch ys (r,u,k,i) =
      ys.getD (replyOffset p n (rowSerial C r).val (keys k).val i.val
        (freeNumber p u).val) (false,false) := by
  change ys.getD ((productOrder (rowOrder (tree := tree) C keys) (freeNumber p)).symm
    ((r,k,i),u)).val (false,false) = _
  rw [productOrder_index, rowOrder_index]
  rfl

theorem rowTemplate_get (k : tree.network.Key) (i : Fin (blockCount p)) (d : Instruction) :
    (rowTemplate h keys).getD ((keys k).val * blockCount p + i.val) d =
      instruction h tree (k,i) := by
  let b := Equiv.refl (Fin (blockCount p))
  have idx : ((productOrder keys b).symm (k,i)).val =
      (keys k).val * blockCount p + i.val := productOrder_index _ _ _ _
  rw [← idx]
  simp [rowTemplate, b]

end Front
