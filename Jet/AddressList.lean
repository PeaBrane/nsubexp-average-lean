import Jet.Tagged
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Uniform reduction at all addresses

Truncate the two exponential loops independently on short padding. With sufficient padding,
the list has one formula per address in exactly the order used by the truth table.
-/

namespace Jet.Chain

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem clippedPower_time {n : ℕ × ℕ → ℕ}
    (hn : ComputableInPolyTime n (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 ^ min (n p) (Nat.log 2 p.2))
      (encProd encUnary encUnary) encUnary := by
  have hpad := snd encUnary encUnary
  have hclip := unary_min.comp (hn.prod (unary_log_two.comp hpad))
  exact binary_to_unary_bounded (binary_two_pow.comp hclip) (unary_add' hpad (const 1))
    fun p ↦ (Nat.pow_le_pow_right Nat.two_pos (min_le_right (n p) (Nat.log 2 p.2))).trans
      (Nat.pow_log_le_add_one 2 p.2)

private def addresses (p : ℕ × ℕ) : List (List Bool) :=
  BitString.enumList (min (3 * (p.1 + 1)) (Nat.log 2 p.2))

private theorem addresses_time :
    ComputableInPolyTime addresses (encProd encUnary encUnary) (encList encBits) := by
  have hn := unary_mul' (const 3) (unary_add' (fst encUnary encUnary) (const 1))
  have hclip := unary_min.comp (hn.prod (unary_log_two.comp (snd encUnary encUnary)))
  exact bitsEnumList_of_polyBounded hclip (clippedPower_time hn).polyBounded

private theorem address_log {b pad : ℕ} (hp : 2 ^ (3 * (b + 1)) ≤ pad) :
    3 * (b + 1) ≤ Nat.log 2 pad := by
  have h := Nat.log_mono_right (b := 2) hp
  rwa [Nat.log_pow Nat.one_lt_two] at h

private theorem addresses_eq {b pad : ℕ} (hp : 2 ^ (3 * (b + 1)) ≤ pad) :
    addresses (b, pad) = BitString.enumList (3 * (b + 1)) := by
  simp only [addresses, Nat.min_eq_left (address_log hp)]

private theorem reducedAddress_time {r : List Bool → PrenexCNF}
    (hr : ComputableInPolyTime r encBits encPrenexCNF) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ r (paddedAddress (min p.1.1 (Nat.log 2 p.1.2)) p.2))
      (encProd (encProd encUnary encUnary) encBits) encPrenexCNF := by
  have hp := fst (encProd encUnary encUnary) encBits
  have hz := snd (encProd encUnary encUnary) encBits
  have hpow := (clippedPower_time (fst encUnary encUnary)).comp hp
  have hlen := unary_sub' (unary_sub' hpow (const 1)) (length_bits_comp hz)
  exact hr.comp (bitsAppend hz ((bitsReplicate false).comp hlen))

/-- A padded list of all reductions. Only the arity parameter and the budget are inputs. -/
def addressList (r : List Bool → PrenexCNF) (p : ℕ × ℕ) : List PrenexCNF :=
  (addresses p).map fun z ↦ r (paddedAddress (min p.1 (Nat.log 2 p.2)) z)

theorem addressList_time {r : List Bool → PrenexCNF}
    (hr : ComputableInPolyTime r encBits encPrenexCNF) :
    ComputableInPolyTime (addressList r) (encProd encUnary encUnary) (encList encPrenexCNF) :=
  mapWithInput (f := fun (p : ℕ × ℕ) z ↦ r (paddedAddress (min p.1 (Nat.log 2 p.2)) z))
    addresses_time (reducedAddress_time hr)

theorem addressList_eq (r : List Bool → PrenexCNF) {b pad : ℕ}
    (hp : 2 ^ (3 * (b + 1)) ≤ pad) :
    addressList r (b, pad) = List.ofFn (fun i ↦
      r (paddedAddress b (List.ofFn ((BitString.equivFin (3 * (b + 1))).symm i)))) := by
  have hb : b ≤ Nat.log 2 pad := (show b ≤ 3 * (b + 1) by omega).trans (address_log hp)
  simp only [addressList, addresses_eq hp, Nat.min_eq_left hb, BitString.enumList_eq_ofFn,
    List.map_ofFn, Function.comp_def]

theorem exists_addressList {r : List Bool → PrenexCNF}
    (hr : ComputableInPolyTime r encBits encPrenexCNF) :
    ∃ G : ℕ × ℕ → List PrenexCNF,
      ComputableInPolyTime G (encProd encUnary encUnary) (encList encPrenexCNF) ∧
      ∀ b pad : ℕ, 2 ^ (3 * (b + 1)) ≤ pad →
        G (b, pad) = List.ofFn (fun i ↦
          r (paddedAddress b (List.ofFn ((BitString.equivFin (3 * (b + 1))).symm i)))) :=
  ⟨addressList r, addressList_time hr, fun _ _ hp ↦ addressList_eq r hp⟩

theorem addressList_length (r : List Bool → PrenexCNF) {b pad : ℕ}
    (hp : 2 ^ (3 * (b + 1)) ≤ pad) :
    (addressList r (b, pad)).length = 2 ^ (3 * (b + 1)) := by
  rw [addressList_eq r hp, List.length_ofFn]

private theorem address_roundtrip {n : ℕ} {z : List Bool} (hz : z.length = n)
    (hlt : addr z < 2 ^ n) :
    List.ofFn ((BitString.equivFin n).symm ⟨addr z, hlt⟩) = z := by
  subst n
  simp only [addr, Fin.eta, Equiv.symm_apply_apply, List.ofFn_get]

/-- A valid address recovers its own formula regardless of the default. -/
theorem addressList_getD (r : List Bool → PrenexCNF) {b pad : ℕ}
    (hp : 2 ^ (3 * (b + 1)) ≤ pad) {z : List Bool} (hz : z.length = 3 * (b + 1))
    (fallback : PrenexCNF) :
    (addressList r (b, pad)).getD (addr z) fallback = r (paddedAddress b z) := by
  have hlt : addr z < 2 ^ (3 * (b + 1)) := hz ▸ addr_lt z
  rw [addressList_eq r hp, List.getD_ofFn_of_lt _ hlt fallback, address_roundtrip hz hlt]

theorem addr_time : ComputableInPolyTime addr encBits encNat := by
  refine bitsToNat.of_enc_eq fun z ↦ ?_
  rw [addr, ← ofBits_ofFn, List.ofFn_get]

/-- Index the generated list directly with the little-endian address word. -/
def addressAt (r : List Bool → PrenexCNF) (p : (ℕ × ℕ) × List Bool) : PrenexCNF :=
  (addressList r p.1).getD (addr p.2) (r [])

theorem addressAt_time {r : List Bool → PrenexCNF}
    (hr : ComputableInPolyTime r encBits encPrenexCNF) :
    ComputableInPolyTime (addressAt r) (encProd (encProd encUnary encUnary) encBits)
      encPrenexCNF :=
  listGetD_binary (encA := encPrenexCNF) (r [])
    ((addressList_time hr).comp (fst (encProd encUnary encUnary) encBits))
    (addr_time.comp (snd (encProd encUnary encUnary) encBits))

theorem addressAt_eq (r : List Bool → PrenexCNF) {b pad : ℕ}
    (hp : 2 ^ (3 * (b + 1)) ≤ pad) {z : List Bool} (hz : z.length = 3 * (b + 1)) :
    addressAt r ((b, pad), z) = r (paddedAddress b z) :=
  addressList_getD r hp hz (r [])

theorem addressGate_time {r : List Bool → PrenexCNF}
    (hr : ComputableInPolyTime r encBits encPrenexCNF) :
    ComputableInPolyTime (fun p ↦ gate (addressAt r p))
      (encProd (encProd encUnary encUnary) encBits) encBool :=
  gate_time.comp (addressAt_time hr)

/-- Check every address against its reduction with a common parameter, such as a table and
its certificates. This form passes the address along even when two formulas coincide. -/
theorem exists_checkAddresses {α : Type} {e : α ↪ List Bool}
    {r : List Bool → PrenexCNF} (hr : ComputableInPolyTime r encBits encPrenexCNF)
    {args : α → ℕ × ℕ} (ha : ComputableInPolyTime args e (encProd encUnary encUnary))
    {test : α → List Bool → PrenexCNF → Bool}
    (ht : ComputableInPolyTime (fun p : α × List Bool × PrenexCNF ↦ test p.1 p.2.1 p.2.2)
      (encProd e (encProd encBits encPrenexCNF)) encBool) :
    ∃ check : α → Bool, ComputableInPolyTime check e encBool ∧
      ∀ (a : α) (b pad : ℕ), args a = (b, pad) → 2 ^ (3 * (b + 1)) ≤ pad →
        (check a = true ↔ ∀ z : List Bool, z.length = 3 * (b + 1) →
          test a z (r (paddedAddress b z)) = true) := by
  let one (a : α) (z : List Bool) :=
    test a z (r (paddedAddress (min (args a).1 (Nat.log 2 (args a).2)) z))
  have hx := fst e encBits
  have hz := snd e encBits
  have hq := (reducedAddress_time hr).comp ((ha.comp hx).prod hz)
  have hc := allWithInput (test := one) (addresses_time.comp ha) (ht.comp (hx.prod (hz.prod hq)))
  refine ⟨fun a ↦ (addresses (args a)).all (one a), hc, ?_⟩
  intro a b pad h hp
  have hb : b ≤ Nat.log 2 pad := (show b ≤ 3 * (b + 1) by omega).trans (address_log hp)
  simp only [h, addresses_eq hp, List.all_eq_true, BitString.mem_enumList, one, Nat.min_eq_left hb]

end Jet.Chain
