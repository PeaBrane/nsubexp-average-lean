import Front.CombineSpec

namespace Front

variable {A B C D : Type} {m n : ℕ} (e : A ≃ Fin m) (g : B ≃ Fin n) (u : A → C) (v : B → D)

def joinedOrder : A ⊕ B ≃ Fin (m + n) := (Equiv.sumCongr e g).trans finSumFinEquiv

theorem serial_joined {E : Type} (w : A ⊕ B → E) :
    serial (joinedOrder e g) w =
      serial e (fun a ↦ w (.inl a)) ++ serial g (fun b ↦ w (.inr b)) :=
  serialSum e g w

theorem serial_block :
    serial (blockOrder e g) (fun a ↦ (u a.1, v a.2)) =
      (serial e u).flatMap (fun x ↦ (serial g v).map (x, ·)) := by
  symm
  unfold serial
  rw [List.flatMap_def, List.ofFn_mul]
  apply congrArg List.flatten
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change (List.ofFn fun j ↦ v (g.symm j)).map (fun y ↦ (u (e.symm i), y)) = _
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  let k : Fin (m * n) := ⟨i.val * n + j.val, by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    omega⟩
  have idx : (blockOrder e g).symm k = (e.symm i, g.symm j) := by
    apply (blockOrder e g).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [blockOrder_index, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (u (e.symm i), v (g.symm j)) =
    (u ((blockOrder e g).symm k).1, v ((blockOrder e g).symm k).2)
  rw [idx]

end Front
