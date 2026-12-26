import Front.StreamTime
import Front.StreamSum
import Front.TableTransfer

/-! Split the remaining uniform computation into a generator and a reducer.
The reducer receives metadata and signed replies, with no access to the tape. -/
namespace Front
open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM

abbrev ReplyInput := Metadata × List SignedBit

def ReplyTime (f : ReplyInput → Bool) :=
  Fast (fun v : ReplyInput => (encMeta v.1).length + Nat.size v.2.length)
    (fun v : ReplyInput => v.2.length + 2 ^ shaved v.1.1.1)
    (encProd encMeta (encList encPairBit)) encBool f

variable {xs : TableInput → List FactorSlot} {f : ReplyInput → Bool}

theorem batch_pipeline (generate : Batch encSlot xs) (reduce : ReplyTime f) :
    TableTime (fun v => f (v.1, (xs v).map (evaluateSlot v))) := by
  have batch := (evaluateSlot_time generate).1
  have count := table_list_bound batch
  have vol : Bounded tableWidth tableVolume (fun v => 2 ^ shaved v.1.1.1) := by
    refine ⟨0, fun v => ?_⟩
    simp only [tableVolume, pow_zero, mul_one]
    omega
  exact (meta_fast.prod batch).then_fast reduce (meta_narrow.add count.table_size) (count.add vol)

theorem stream_pipeline (generate : FromTable (encList encSlot) xs)
    (shape : ∀ v, IsStream v (xs v)) (reduce : ReplyTime f) :
    TableTime (fun v => f (v.1, (xs v).map (evaluateSlot v))) := by
  exact batch_pipeline ⟨generate, stream_width_bound shape⟩ reduce

/-- The two algorithms must agree on the order of the padded products.
Both time bounds are uniform, even for malformed inputs. -/
def AgreesOnLayouts (xs : TableInput → List FactorSlot) (f : ReplyInput → Bool) : Prop :=
  ∀ {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1) (off : ℕ) (w : List Bool),
    ∃ (tree : CoreSchedule p) (e : Layout tree C),
      xs (tableInput C off w) = e.stream h ∧
      ∀ ys : List SignedBit, ys.length = e.count →
        (f ((tableInput C off w).1, ys) = true ↔ e.total h ys = 0)

theorem transfer_of_stream (generate : FromTable (encList encSlot) xs)
    (shape : ∀ v, IsStream v (xs v)) (reduce : ReplyTime f)
    (correct : AgreesOnLayouts xs f) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply transfer_of_tables (stream_pipeline generate shape reduce)
  intro p h C off w
  obtain ⟨tree, e, gen, check⟩ := correct h C off w
  dsimp only
  rw [gen, check ((e.stream h).map (evaluateSlot (tableInput C off w)))
    (by simp [Layout.stream]), Layout.total_eq]

end Front
