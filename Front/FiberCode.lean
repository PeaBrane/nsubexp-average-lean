import Front.IndexedSeq

namespace Front

/-- Lists of input keys sharing an output address. A layer on these
lists can use doubling strides without sorting intermediate values. -/
structure GroupOrder (A B : Type) where
  key : A → B
  group : B → List A
  rank : A → ℕ

namespace GroupOrder
variable {A B : Type} (q : GroupOrder A B)

def Valid : Prop :=
  ∀ b (i : ℕ) (h : i < (q.group b).length),
    q.key (q.group b)[i] = b ∧ q.rank (q.group b)[i] = i

def addAt (t : ℕ) (a : A) : IndexedGate A :=
  match (q.group (q.key a))[q.rank a + 2 ^ t]? with
  | some c => ((false,true), a, c)
  | none => ((false,false), a, a)

/-- Empty lists give zero by subtracting an existing input from itself. -/
def first (d : A) (b : B) : IndexedGate A :=
  match (q.group b)[0]? with
  | some a => ((false,false), a, a)
  | none => ((true,false), d, d)

variable {n m : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m) (d : A)

def code (t : ℕ) : RowCode :=
  indexCode e q.addAt (List.range t) ++ [indexLayer e f (q.first d)]

def small (t : ℕ) := ∀ b, (q.group b).length ≤ 2 ^ t

end GroupOrder
end Front
