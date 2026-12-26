import Front.LaneTransfer

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def gateLimit (d p rows : ℕ) := 2 ^ coreBits p * (p + rows + 2) ^ d

def GateSize (g : GateBuilder) : Prop :=
  ∃ d : ℕ, ∀ p rows : ℕ,
    let cs := g (setupProducts (p,rows))
    cs.length ≤ (p + rows + 2) ^ d ∧
    ∀ gs ∈ cs, gs.length ≤ gateLimit d p rows ∧
      ∀ a ∈ gs, a.2.1 ≤ gateLimit d p rows ∧ a.2.2 ≤ gateLimit d p rows

/-- A layer records the input row length to use as the stride. -/
abbrev RowLayer := ℕ × List LaneGate
abbrev RowCode := List RowLayer
abbrev RowBuilder := ℕ × List ℕ → RowCode

def encRowLayer := encProd encNat (encList encLaneGate)
def encRowCode := encList encRowLayer

def moveGate (offset : ℕ) (a : LaneGate) : LaneGate :=
  (a.1, offset + a.2.1, offset + a.2.2)

def repeatLayer (rows : ℕ) (l : RowLayer) :=
  (List.range rows).flatMap fun r => l.2.map (moveGate (r * l.1))

def repeatCode (c : RowBuilder) : GateBuilder :=
  fun z => (c (z.1.1,z.2)).map (repeatLayer z.1.2)

def RowSize (c : RowBuilder) : Prop :=
  ∃ d : ℕ, ∀ p : ℕ,
    let cs := c (p, List.range (2 ^ coreBits p))
    cs.length ≤ (p + 2) ^ d ∧
    ∀ l ∈ cs, l.1 ≤ gateLimit d p 0 ∧ l.2.length ≤ gateLimit d p 0 ∧
      ∀ a ∈ l.2, a.2.1 < l.1 ∧ a.2.2 < l.1

inductive Wired : ℕ → RowCode → ℕ → Prop where
  | nil (n : ℕ) : Wired n [] n
  | cons {n m : ℕ} {gs : List LaneGate} {cs : RowCode}
      (valid : ∀ a ∈ gs, a.2.1 < n ∧ a.2.2 < n)
      (next : Wired gs.length cs m) : Wired n ((n,gs) :: cs) m

end Front
