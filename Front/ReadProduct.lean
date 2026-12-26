import Front.LoadRel

namespace Front

/-- A masked entry, or the product of the replies to a list of requests. -/
inductive ReadProduct (κ : Type) where
  | masked
  | reads (xs : List κ)

namespace ReadProduct

variable {κ R : Type}

instance : Zero (ReadProduct κ) := ⟨.masked⟩
instance : Mul (ReadProduct κ) where
  mul
    | .reads xs, .reads ys => .reads (xs ++ ys)
    | _, _ => .masked

def slots : ReadProduct κ → List κ
  | .masked => []
  | .reads xs => xs

variable [CommRing R] (v : κ → R)

def eval : ReadProduct κ → R
  | .masked => 0
  | .reads xs => (xs.map v).prod

def Matches (n : ℕ) (a : ReadProduct κ) (r : R) :=
  a.slots.length ≤ n ∧ a.eval v = r

theorem matches_zero (n : ℕ) : Matches v n 0 0 := ⟨Nat.zero_le _, rfl⟩

theorem matches_keep {n : ℕ} {a : ReadProduct κ} {r : R} (h : Matches v n a r) :
    Matches v (n*2) a r := ⟨h.1.trans (by omega), h.2⟩

theorem matches_mul {n : ℕ} {a b : ReadProduct κ} {r s : R}
    (h : Matches v n a r) (k : Matches v n b s) : Matches v (n*2) (a*b) (r*s) := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨k, rfl⟩ := k
  cases a <;> cases b
  · exact ⟨Nat.zero_le _, (zero_mul _).symm⟩
  · exact ⟨Nat.zero_le _, (zero_mul _).symm⟩
  · exact ⟨Nat.zero_le _, (mul_zero _).symm⟩
  · rename_i xs ys
    change Matches v (n*2) (.reads (xs ++ ys)) _
    simp only [Matches, slots, eval, List.length_append, List.map_append,
      List.prod_append, and_true]
    rw [mul_two]
    exact Nat.add_le_add h k

theorem singleton (x : κ) : Matches v 1 (.reads [x]) (v x) := by
  simp [Matches, slots, eval]

end ReadProduct

namespace Schedule

variable {d : ℕ} {I X J κ R : Type} {U : J → Finset X} (tree : Schedule d I X J U)
    [Fintype X] [DecidableEq X] [Fintype J] (request : Factors I X J κ)

def requests : tree.network.Key → ReadProduct κ :=
  tree.network.load (fun j i z => ReadProduct.reads [request j i z])

theorem requests_match [CommRing R] (v : κ → R) (k : tree.network.Key) :
    ReadProduct.Matches v (2^d) (tree.requests request k)
      (tree.network.load (fun j i z => v (request j i z)) k) := by
  have h := tree.load_rel (ReadProduct.Matches v) (ReadProduct.matches_zero v)
    (ReadProduct.matches_keep v) (ReadProduct.matches_mul v) 1
    (fun j i z => ReadProduct.reads [request j i z]) (fun j i z => v (request j i z))
    (fun j i z => ReadProduct.singleton v (request j i z)) k
  rw [one_mul] at h
  exact h

theorem restore_requests [CommRing R] (v : κ → R) :
    tree.network.restore (fun k => (tree.requests request k).eval v) =
      tree.run (fun j i z => v (request j i z)) := by
  rw [← restore_load]
  exact congrArg tree.network.restore (funext fun k => (tree.requests_match request v k).2)

end Schedule
end Front
