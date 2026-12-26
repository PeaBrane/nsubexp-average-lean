import Front.SideEntry

namespace Front
open Finset

variable {A B C : Type} {m n : ℕ}

theorem serial_cast (e : A ≃ Fin n) (h : n = m) (v : A → B) :
    serial (e.trans (finCongr h)) v = serial e v := by
  subst m
  rfl

theorem serial_map (e : A ≃ Fin n) (v : A → B) (f : B → C) :
    (serial e v).map f = serial e (fun a => f (v a)) := by
  simp only [serial, List.map_ofFn, Function.comp_def]

def orderedSets {J X : Type} [DecidableEq X] (e : J ≃ Fin n) (c : X ≃ Fin m) (U : J → Finset X) :=
  serial e (fun j => orderedLabel c (U j))

variable {I X J : Type} {a d l N : ℕ} {r : Routing I X J d a l}
  {e : J ≃ Fin (2 ^ a)} {p : ↥r.sels ≃ Fin (2 ^ prefixWidth a)} {out : RouteTables}

theorem suffixTable_spec [DecidableEq X] (e : J ≃ Fin (2 ^ a))
    (c : X ≃ Fin (prefixWidth a + l)) (cut : X ≃ Prefix a ⊕ Fin l)
    (right : ∀ i, (c (cut.symm (.inr i))).val = prefixWidth a + i.val) (U : J → Finset X) :
    suffixTable (prefixWidth a) l (orderedSets e c U) = suffixLabels e (mapOmissions cut U) := by
  rw [suffixTable, orderedSets, serial_map, suffixLabels, viewSets, serial_map]
  simp only [suffixEntry_spec c cut right, mapOmissions, id_eq]

theorem suffixLabels_eq (e : J ≃ Fin (2 ^ a)) (U : J → Finset (Prefix a ⊕ Fin l)) :
    suffixLabels e U = serial e (fun j => suffixLabel (U j)) := by
  rw [suffixLabels, viewSets, serial_map]
  rfl

theorem Routing.Generated.side (ok : r.Generated e p N out) (U : J → Finset X) (b : Bool) :
    sideTable l b (suffixLabels e (mapOmissions r.cut U)) out.2.2 =
      orderedSets (blockOrder e p) (childIndex l) (r.sideSets U b) := by
  rw [sideTable, ok.views, suffixLabels_eq, pairs, ← serial_block, serial_map]
  unfold orderedSets
  apply congrArg (serial _)
  funext t
  exact sideEntry_full b (mapOmissions r.cut U t.1) (r.orient t.2.val)

theorem Routing.Generated.joint (ok : r.Generated e p N out) (U : J → Finset X) :
    jointTable l (suffixLabels e (mapOmissions r.cut U)) out.2.2 =
      orderedSets (blockOrder e (blockOrder p p)) (childIndex l) (r.jointSets U) := by
  unfold jointTable
  rw [ok.views, suffixLabels_eq, taggedViews_serial]
  dsimp only [pairs]
  rw [← serial_block p p, ← serial_block, serial_map]
  unfold orderedSets
  apply congrArg (serial _)
  funext t
  have eq : (p t.2.1).val = (p t.2.2).val ↔ t.2.1.val = t.2.2.val :=
    (Fin.ext_iff.symm.trans p.injective.eq_iff).trans Subtype.ext_iff
  have step := jointEntry_spec (mapOmissions r.cut U t.1) (r.orient t.2.1.val)
    (r.orient t.2.2.val) (p t.2.1).val (p t.2.2).val
  simp only [eq] at step
  exact step

end Front
