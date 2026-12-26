import Front.SumHeader
import Front.SumBounds
import Front.ProductBatch

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem sumStep_time :
    Fast (passWidth encSumReg encNat) (passVolume encSumReg encNat)
      (encProd (encList encSumReg) encNat) (encList encSumReg)
      (fun v => sumStep v.1 v.2) := by
  have read : ComputableInPolyTime (fun z : ℕ × SumReg => z.2.1 + z.1)
      (encProd encNat encSumReg) encNat :=
    binary_add' (snd encNat encSumReg).fst' (fst encNat encSumReg)
  have op : ComputableInPolyTime (fun z : SumReg × SumReg => addReg z.1 z.2)
      (encProd encSumReg encSumReg) encSumReg := by
    have x := fst encSumReg encSumReg
    have y := snd encSumReg encSumReg
    unfold encSumReg at x y
    exact x.fst'.prod (x.snd'.fst'.prod (updateWord_time x.snd'.fst' (const (false,true))
      x.snd'.snd' y.snd'.snd'))
  exact oneReadPass encSumReg encNat emptyReg read op

theorem init_sum_time {ys : ProductInput → List ℕ} (hy : ProductBatch encNat ys) :
    ProductBatch encSumReg (fun v => makeRegisters (sumBits v.1) (sumCount v.1) (ys v)) := by
  obtain ⟨count, wc⟩ := header_fast.poly header_narrow sumCount_time
  have indices := product_interval count sumCount_bound
  have wb : Narrow prodWidth (fun v => sumBits v.1) := by
    simpa only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using
      (header_fast.poly header_narrow sumBits_time).2
  let ab := encProd encNat encUnary
  have pair : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => (z.2, sumBits z.1))
      (encProd encHeader encNat) ab :=
    (snd encHeader encNat).prod (sumBits_time.comp (fst encHeader encNat))
  have fields := indices.withHeader pair
  have read : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ × ℕ => z.2.1)
      (encProd encHeader ab) encNat := (snd encHeader ab).fst'
  have op : ComputableInPolyTime
      (fun z : (ℕ × ℕ) × ℕ => (z.1.1,z.1.2,residueWord z.1.2 z.2))
      (encProd ab encNat) encSumReg := by
    have x := fst ab encNat
    exact x.fst'.prod (x.snd'.prod (residueWord_time x.snd' (snd ab encNat)))
  have len := fields.1.itemCount
  have run := header_fast.oneRead fields.1 hy.1 header_narrow fields.2 hy.2
    (hy.1.itemCount.prod_log len) (len.prod_log len) 0 read op
  simp only [List.map_map, Function.comp_def] at run
  have w1 := ((Narrow.two prodWidth).mul wc).add (Narrow.one prodWidth)
  have w2 := (((Narrow.two prodWidth).mul wb).add (Narrow.one prodWidth)).add
    (wb.add (Narrow.one prodWidth))
  exact ⟨run, (w1.add w2).mono fun v => makeRegisters_width _ _ _⟩

theorem sum_passes {xs : ProductInput → List SumReg} (hx : ProductBatch encSumReg xs) :
    ProductBatch encSumReg (fun v => (sumStrides v.1).foldl sumStep (xs v)) := by
  obtain ⟨run, small⟩ := header_fast.poly header_narrow sumStrides_time
  have count : Narrow prodWidth (fun v => (sumStrides v.1).length) := by
    refine small.mono fun v => ?_
    rw [Cslib.Encoding.length_encList]
    omega
  have widths : Narrow prodWidth (fun v =>
      listMax (fun i => (encNat i).length) (sumStrides v.1)) := by
    refine small.mono fun v => ?_
    apply listMax_le
    intro i hi
    refine le_trans ?_ (length_encList_sublist encNat (List.singleton_sublist.2 hi))
    simp [Cslib.Encoding.length_encList] <;> omega
  have m := hx.1.itemCount
  exact ⟨passes_preserving_size encSumReg encNat (step := sumStep) hx.1 run hx.2 widths
    count (m.prod_log m) sumStep_time (fun ts ys => (sumSteps_size ts ys).le)
    sumSteps_length sumSteps_cellMax, hx.2.mono (fun _ => sumSteps_cellMax _ _)⟩

theorem sumRegs_time {ys : ProductInput → List ℕ} (hy : ProductBatch encNat ys) :
    ProductBatch encSumReg
      (fun v => sumRegs (sumBits v.1) (sumCount v.1) (sumDepth v.1) (ys v)) :=
  sum_passes (init_sum_time hy)

end Front
