import Front.SlotStream

namespace Front
open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM

/-- A list in any order prescribed by a layout. The empty list is allowed
to handle invalid inputs. Correctness on valid inputs is a separate condition. -/
inductive IsStream : TableInput → List FactorSlot → Prop where
  | empty (v : TableInput) : IsStream v []
  | ofLayout {p : ℕ} (h : Fits p) {tree : ChunkSchedule p} {C : Circuit Boolean.signature p 1}
      (e : Layout tree C) (off : ℕ) (w : List Bool) :
      IsStream (tableInput C off w) (e.stream h)

variable {xs : TableInput → List FactorSlot}

theorem stream_bound (shape : ∀ v, IsStream v (xs v)) :
    Bounded tableWidth tableVolume (fun v => (xs v).length) := by
  refine ⟨5, fun v => ?_⟩
  dsimp only
  have h := shape v
  generalize xs v = l at h ⊢
  cases h with
  | empty => exact Nat.zero_le _
  | ofLayout h e off w => exact e.stream_length h off w

theorem stream_width_bound (shape : ∀ v, IsStream v (xs v)) :
    Narrow tableWidth (fun v => listMax (fun s => (encSlot s).length) (xs v)) := by
  have b : Narrow tableWidth (fun v => tableWidth v + 2) := ⟨1, fun _ => by rw [pow_one]⟩
  refine ((Narrow.const tableWidth 32).mul b).mono fun v => ?_
  apply listMax_le
  intro s hs
  have h := shape v
  generalize xs v = l at h hs
  cases h with
  | empty => simp at hs
  | ofLayout h e off w => exact e.stream_width h off w s hs

/-- Generating the slots in time suffices to obtain every signed reply.
The narrowness condition of the batch compiler follows from the layout. -/
theorem stream_eval_time (run : FromTable (encList encSlot) xs)
    (shape : ∀ v, IsStream v (xs v)) :
    Batch encPairBit (fun v => (xs v).map (evaluateSlot v)) :=
  evaluateSlot_time ⟨run, stream_width_bound shape⟩

end Front
