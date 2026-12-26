import Front.Acts

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev Branches (A B C : Type) := (A ⊕ B) ⊕ C
abbrev TableRows (A B P : Type) := Branches (A × P) (A × P) (B × P)

variable {A B C P : Type} {m t k : ℕ}

def branchOrder (e : A ≃ Fin m) (f : B ≃ Fin t) (g : C ≃ Fin k) :=
  joinedOrder (joinedOrder e f) g

def tableOrder (f : A ≃ Fin m) (p : B ≃ Fin t) (x y z : P ≃ Fin k) :=
  branchOrder (blockOrder f x) (blockOrder f y) (blockOrder p z)

def readBranch : P × Triple A B → TableRows A B P
  | (z,.inl (.inl s)) => .inl (.inl (s,z))
  | (z,.inl (.inr s)) => .inl (.inr (s,z))
  | (z,.inr s) => .inr (s,z)

def branchRows (m t k b d : ℕ) (left right diag : RowCode) :=
  beside (m*k + m*k) (t*d)
    (beside (m*k) (m*b) (repeatRows m left) (repeatRows m right)) (repeatRows t diag)

abbrev LabelList := List SubsetLabel
abbrev LabelTables := (LabelList × LabelList) × LabelList × LabelList × LabelList
def encLabels := encList encSubsetLabel
def encLabelTables :=
  encProd (encProd encLabels encLabels) (encProd encLabels (encProd encLabels encLabels))
abbrev TableLabel := RankKey × SubsetLabel
def encTableLabel := encProd encRankKey encSubsetLabel

def pairs {A B : Type} (as : List A) (bs : List B) :=
  as.flatMap fun a => bs.map (a, ·)

def tagRows (b : Fin 6) (keys pts : LabelList) : List TableLabel :=
  pairs (keys.map (b, ·)) pts

def fromRows (w : LabelTables) :=
  tagRows 0 w.1.1 w.2.1 ++ tagRows 1 w.1.1 w.2.2.1 ++ tagRows 2 w.1.2 w.2.2.2

def toRows (w : LabelTables) := pairs w.2.1 (rowInputs w.1.1 w.1.2)

def shuffleRows (w : LabelTables) : RowCode :=
  [numbered (fromRows w) (toRows w) (fun b => carry b.swap)]

end Front
