import Front.ProductValue

namespace Front
open SumsOfProducts Cslib.Circuits

variable {p n : ℕ} {tree : CoreSchedule p} (keys : tree.network.Key ≃ Fin n)

/-- The last stage acts on independent rows and fixings of the same network.
Only the row count and the modulus depend on the checker. -/
def productTotal (rows M : ℕ) (ys : List SignedBit) : ZMod M :=
  ∑ r : Fin rows, ∑ u : Fin (2 ^ freeBits p), ∑ x : CoreWords p,
    tree.network.restore (fun k =>
      (signedInt (ys.getD (productIndex p n r.val (keys k).val u.val) (false,false)) : ZMod M)) x

variable (h : Fits p) (C : Circuit Boolean.signature p 1) (off : ℕ) (w : List Bool)

theorem productTotal_eq :
    productTotal keys (p + C.size + 1) (modulus C (blockCount p))
      (productReplies (tableInput C off w) ((rowLayout keys C).stream h)) =
      ∑ r, ∑ u, ∑ x, chunkValue h C (unpack C off w) r u x := by
  rw [← core_sum h C off w]
  unfold productTotal
  let rows := Equiv.ofBijective _ (rowSerial_bijective C)
  rw [← rows.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← (freeNumber p).sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← rebuildCore_eq tree h C r u off w]
  unfold rebuildCore
  refine Finset.sum_congr rfl fun x _ => ?_
  apply congrFun
  apply congrArg tree.network.restore
  funext k
  exact product_value keys h C r u k off w

end Front
