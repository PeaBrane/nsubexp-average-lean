import Front.ReplyBits

namespace Front
open Cslib.Circuits SumsOfProducts

def rowReply (p : ℕ) (c : Raw) (r : ℕ) (k : NumberedKey) (i : ℕ)
    (z : List Bool) (b : Bool × Bool) : SignedBit :=
  let t := rowCode p c r k.1
  let sign := if i = 0 then t.1 else (true, false)
  let left := replyBit p t.2.1 k.2.1 i z b.1
  let right := replyBit p t.2.2 k.2.2 i z b.2
  signedMul (signedMul sign (left, false)) (right, false)

def evaluateReply (x : Metadata × FactorSlot × Replies) : SignedBit :=
  let s := x.2.1
  let run := fun k b => rowReply x.1.1.1 x.1.2 s.1.1 k s.1.2 (s.2.2.1 ++ s.2.2.2) b
  signedMul (run s.2.1.1 x.2.2.1) (run s.2.1.2 x.2.2.2)

def evaluateSlot (v : TableInput) (s : FactorSlot) :=
  evaluateReply (v.1, s, responses v s)

variable {p g : ℕ}

theorem gateSign (w : Wire p g) (op : Boolean.Op)
    (a : Fin (Boolean.signature.Arity op) → Wire p g) (k : Fin 4) :
    signedInt (termCode (gateTerms w op a k)).1 = (gateTerms w op a k).sign := by
  cases op <;> fin_cases k <;> rfl

variable (h : Fits p) (C : Circuit Boolean.signature p 1) (r : RowIndex C)

theorem rowSign (k : Fin 4) :
    signedInt (termCode (rowTerms C r k)).1 = (rowTerms C r k).sign := by
  rcases r with i | (j | o)
  · fin_cases k <;> rfl
  · exact gateSign _ _ _ _
  · fin_cases k <;> rfl

theorem rowReply_eq (k : RowKey p) (i : Fin (blockCount p)) (z : Fin p → 𝔽₂)
    (b : Bool × Bool) :
    signedInt (rowReply p C.code (rowSerial C r).val (numberKey k) i.val (boolsOf z) b) =
      rowResult h C r k i z b := by
  have s : signedInt (if i.val = 0 then (termCode (rowTerms C r k.1)).1 else (true, false)) =
      pointWeight (⟨0, by have := h.large; omega⟩ : Fin (blockCount p)) i
        (rowTerms C r k.1).sign := by
    unfold pointWeight
    split_ifs with h1 h2 h3
    · exact rowSign C r k.1
    · exact False.elim (h2 (Fin.ext h1))
    · exact False.elim (h1 (congrArg Fin.val h3))
    · rfl
  simp only [rowReply, numberKey, rowCode_eq, signedMul_eq, signedBit_eq, s]
  simp only [termCode, replyBit_eq h C, rowResult]

theorem evaluateReply_eq (off : ℕ) (w : List Bool) (u : Extra p)
    (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p)) (x : Words p) :
    (signedInt (evaluateSlot (tableInput C off w) (factorSlot h C r u j i x)) :
      ZMod (modulus C (blockCount p))) =
      chunkFactor h C (unpack C off w) r u j i x := by
  rw [← factorSlot_correct h C off w r u j i x]
  let b := responses (tableInput C off w) (factorSlot h C r u j i x)
  let z := boolsOf ((wordEquiv h.words).symm (x,u)) ++ boolsOf j.1
  have eq : z = boolsOf (factorPoint h u j x) :=
    (boolsOf_split h.fit ((wordEquiv h.words).symm (x,u)) j.1).symm
  apply congrArg (fun a : ℤ => (a : ZMod (modulus C (blockCount p))))
  change signedInt (signedMul
    (rowReply p C.code (rowSerial C r).val (numberKey j.2.1) i.val z b.1)
    (rowReply p C.code (rowSerial C r).val (numberKey j.2.2) i.val z b.2)) = _
  rw [signedMul_eq, eq, rowReply_eq h C, rowReply_eq h C]

end Front
