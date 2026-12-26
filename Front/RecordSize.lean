import Front.ChunkReads

namespace Front
open Cslib Cslib.Circuits Cslib.Encoding SumsOfProducts Turing.MultiTapeTM

variable {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1)
    (off : ℕ) (w : List Bool)

theorem rowWidth : p + C.size ≤ tableWidth (tableInput C off w) := by
  have sz := Circuit.length_code_fst C
  simp only [tableWidth, tableInput, encMeta, Boolean.encCode, Circuit.encCode,
    Cslib.Encoding.length_encProd, Turing.MultiTapeTM.encUnary_apply, List.length_replicate,
    Cslib.Encoding.length_encList]
  omega

theorem keyWidth (j : RowKey p) :
    (encKey (numberKey j)).length ≤ 6 + 3 * blockCount p ^ 2 := by
  have a := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow j.2.1.isLt
  have b := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow j.2.2.isLt
  simp only [encKey, numberKey, Cslib.Encoding.length_encProd, Cslib.Encoding.length_encFin,
    show Nat.clog 2 4 = 2 by decide]
  omega

theorem factorSlot_width (r : RowIndex C) (u : Extra p) (j : ChunkTerm (blockCount p))
    (i : Fin (blockCount p)) (x : Words p) :
    (encSlot (factorSlot h C r u j i x)).length ≤ 32 * (tableWidth (tableInput C off w) + 2) := by
  have ri := (rowSerial C r).isLt
  have rwid := rowWidth C off w
  have hi := i.isLt
  have fit := h.fit
  have small : blockCount p ≤ blockCount p ^ 2 := by
    have := h.large
    nlinarith
  have ha := keyWidth (p := p) j.2.1
  have hb := keyWidth (p := p) j.2.2
  simp only [encSlot, factorSlot, Cslib.Encoding.length_encProd,
    Turing.MultiTapeTM.encUnary_apply, List.length_replicate,
    Turing.MultiTapeTM.encBits_apply, length_boolsOf, shaved]
  omega

private theorem all_mul {κ : Type} (P : κ → Prop) {a b : ReadProduct κ}
    (ha : ∀ x ∈ a.slots, P x) (hb : ∀ x ∈ b.slots, P x) : ∀ x ∈ (a*b).slots, P x := by
  cases a <;> cases b
  · exact fun x h => by cases h
  · exact fun x h => by cases h
  · exact fun x h => by cases h
  · intro x hx
    exact (List.mem_append.mp hx).elim (ha x) (hb x)

theorem Schedule.requests_all {d : ℕ} {I X J κ : Type} {U : J → Finset X}
    (tree : Schedule d I X J U) [Fintype X] [DecidableEq X] [Fintype J]
    (request : Factors I X J κ) (P : κ → Prop)
    (good : ∀ j i z, P (request j i z)) (k : tree.network.Key) :
    ∀ x ∈ (tree.requests request k).slots, P x := by
  refine tree.load_rel (fun _ (a : ReadProduct κ) (_ : ℕ) => ∀ x ∈ a.slots, P x)
    (fun _ x h => by cases h) (fun h => h) (fun hx hy => all_mul P hx hy) 1
    (fun j i z => ReadProduct.reads [request j i z]) (fun _ _ _ => 0) ?_ k
  intro j i z x hx
  rw [List.mem_singleton.mp hx]
  exact good _ _ _

theorem chunkReads_width (tree : ChunkSchedule p) (r : RowIndex C) (u : Extra p)
    (k : tree.network.Key) :
    ∀ s ∈ (chunkReads tree h C r u k).slots,
      (encSlot s).length ≤ 32 * (tableWidth (tableInput C off w) + 2) :=
  tree.requests_all (factorSlot h C r u) _ (factorSlot_width h C off w r u) k

end Front
