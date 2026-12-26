import Front.BranchLookup
import Front.MergeFacts

namespace Front

theorem serial_getD {A B : Type} {n : ℕ} (e : A ≃ Fin n) (v : A → B) (a : A) (d : B) :
    (serial e v).getD (e a).val d = v a := by
  simp [serial,List.getD_eq_getElem?_getD,List.getElem?_ofFn]

theorem unpackOrder {A B : Type} {n q : ℕ} (e : A ≃ Fin n) (p : B ≃ Fin (2^q)) (t : A × B) :
    ((blockOrder e p t).val >>> q) = (e t.1).val ∧
      (blockOrder e p t).val % 2^q = (p t.2).val := by
  rcases t with ⟨j,s⟩
  rw [blockOrder_index, Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.add_comm,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos q), Nat.div_eq_of_lt (p s).isLt,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (p s).isLt, Nat.zero_add]
  exact ⟨rfl,rfl⟩

variable {I X J : Type} [Fintype J] {d a n l D : ℕ} {r : Routing I X J d a l}
    {e : J ≃ Fin (2^a)} {p : ↥r.sels ≃ Fin (2^prefixWidth a)} {h : MergeMeta}

structure StepValid (i : I ≃ Fin (2^(d+1))) (c : X ≃ Fin n) (e : J ≃ Fin (2^a))
    (r : Routing I X J d a l) (p : ↥r.sels ≃ Fin (2^prefixWidth a)) (h : MergeMeta) : Prop where
  dims : metaDims h = ((2^(d+1),n),prefixWidth a)
  dim : n = prefixWidth a + l
  pair : r.pair = pairAt i
  left : ∀ j, (c (r.cut.symm (.inl j))).val = j.val
  right : ∀ j, (c (r.cut.symm (.inr j))).val = prefixWidth a + j.val
  numbers : ∀ s, bitNumber (r.labels s) = p s
  mask : ∀ j k, (slotIndex a k).val ∈ maskAt h (e j).val ↔ k ∈ r.masks j
  sel : ∀ s, selectorAt h (p s).val = selectorLabel a s.val
  view : ∀ s, viewAt h (p s).val = viewLabel Fin.val (List.finRange l) (r.orient s.val)

variable {i : I ≃ Fin (2^(d+1))} {c : X ≃ Fin n}

theorem stepValid_of_generated [DecidableEq X] (U : J → Finset X) {tables : RouteTables}
    (small : 2^(d+1) * n ≤ D) (dim : n = prefixWidth a + l)
    (pair : r.pair = pairAt i)
    (left : ∀ j, (c (r.cut.symm (.inl j))).val = j.val)
    (right : ∀ j, (c (r.cut.symm (.inr j))).val = prefixWidth a + j.val)
    (gen : r.Generated e p (2^D) tables) :
    StepValid i c e r p ((d,nodeInput e c U),tables) := by
  obtain ⟨_,players,_,selectors⟩ := mergeFacts c e U r p tables small dim gen
  obtain ⟨ms,masks,mem⟩ := gen.masks
  refine ⟨?_,dim,pair,left,right,gen.numbers,?_,?_,?_⟩
  · rw [metaDims,players]
    rfl
  · intro j k
    change _ ∈ tables.2.1.getD (e j).val [] ↔ _
    rw [masks,serial_getD]
    exact mem j k
  · intro s
    change tables.1.2 = _ at selectors
    change tables.1.2.getD (p s).val [] = _
    rw [selectors,serial_getD]
  · intro s
    change tables.2.2.getD (p s).val [] = _
    rw [gen.views,serial_getD]

def parentRead (i : I ≃ Fin (2^(d+1))) (c : X ≃ Fin n) (e : J ≃ Fin (2^a)) :
    Factors I X J (ReadProduct RawSlot) :=
  fun j u z => .reads [rawRequest i c e j u z]

theorem liftSlot_eq (ok : StepValid i c e r p h)
    (g : GroupIndex d a) (tag : Bool × Bool) (target : SubsetLabel)
    (t : ℕ) (v : Fin (2^d)) (x : Routing.ChildPoints d l) (b : Bool) (j : J) (s : ↥r.sels) :
    ReadProduct.reads [liftSlot ((h,(groupOrder d a g).val),tag,target)
      (t,v.val,pointLabel (Equiv.refl _) (childIndex l) x) b (e j).val (p s).val] =
      splitTerm (mapFactors r.pair r.cut (parentRead i c e)) r.orient (r.prefixes g)
        b j s.val v x := by
  have decode := decode_label (r := r) i c p ok.pair ok.left ok.right ok.numbers g s x
  rw [r.assemble_eq] at decode
  have player : (i (r.pair.symm (v,b))).val = copyIndex v.val b := by
    rw [ok.pair]
    exact pairAt_val i (v,b)
  have len : n - prefixWidth a = l := by rw [ok.dim]; omega
  simp only [liftSlot, ok.dims, len, ok.view, splitTerm, mapFactors, parentRead, rawRequest, player]
  unfold decodeArgs at decode
  rw [decode]

end Front
