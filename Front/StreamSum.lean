import Front.SlotStream

namespace Front
open Cslib.Circuits SumsOfProducts

namespace ReadProduct
variable {K : ℕ} {R : Type} [CommRing R]

/-- Use the logical product length, ignoring any padded replies. -/
def finish (a : ReadProduct FactorSlot) (reply : Fin K → R) : R :=
  match a with
  | .masked => 0
  | .reads xs =>
    (List.ofFn fun i : Fin xs.length => if h : i.val < K then reply ⟨i.val,h⟩ else 0).prod

theorem finish_eq (a : ReadProduct FactorSlot) (bound : a.slots.length ≤ K)
    (v : FactorSlot → R) :
    a.finish (fun i : Fin K => v (a.slots.getD i.val Layout.pad)) = a.eval v := by
  cases a with
  | masked => rfl
  | reads xs =>
    change xs.length ≤ K at bound
    simp only [finish, eval, slots]
    apply congrArg List.prod
    refine List.ext_getElem (by simp) fun i hi hj => ?_
    have hx : i < xs.length := by simpa using hj
    simp only [List.getElem_ofFn, dif_pos (hx.trans_le bound), List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]

end ReadProduct

namespace Layout

variable {p : ℕ} {tree : ChunkSchedule p} {C : Circuit Boolean.signature p 1}
    (e : Layout tree C) (h : Fits p)

def fetch (ys : List SignedBit) (a : SlotAddress tree C) : SignedBit :=
  ys.getD (e.order.symm a).val (false,false)

theorem fetch_stream (v : FactorSlot → SignedBit) (a : SlotAddress tree C) :
    e.fetch ((e.stream h).map v) a = v (entry h a) := by
  simp [fetch, stream, List.map_ofFn]

def fromReplies (ys : List SignedBit) (r : RowIndex C) (u : Extra p) :
    Words p → ZMod (modulus C (blockCount p)) :=
  tree.network.restore fun k =>
    (chunkReads tree h C r u k).finish (fun i : Fin (blockCount p) =>
      (signedInt (e.fetch ys (r,u,k,i)) : ZMod (modulus C (blockCount p))))

variable (off : ℕ) (w : List Bool)

theorem fromReplies_eq (r : RowIndex C) (u : Extra p) :
    e.fromReplies h ((e.stream h).map (evaluateSlot (tableInput C off w))) r u =
      chunkValue h C (unpack C off w) r u := by
  rw [← rebuildChunk_eq tree h C r off w u]
  unfold fromReplies rebuildChunk
  apply congrArg tree.network.restore
  funext k
  simp only [fetch_stream]
  exact ReadProduct.finish_eq (chunkReads tree h C r u k) (chunkReads_length tree h C r u k)
    (fun s => (signedInt (evaluateSlot (tableInput C off w) s) : ZMod (modulus C (blockCount p))))

def total (ys : List SignedBit) : ZMod (modulus C (blockCount p)) :=
  ∑ r, ∑ u, ∑ x, e.fromReplies h ys r u x

theorem total_eq :
    e.total h ((e.stream h).map (evaluateSlot (tableInput C off w))) =
      ∑ r, ∑ u, ∑ x, chunkValue h C (unpack C off w) r u x := by
  simp only [total, fromReplies_eq]

end Layout
end Front
