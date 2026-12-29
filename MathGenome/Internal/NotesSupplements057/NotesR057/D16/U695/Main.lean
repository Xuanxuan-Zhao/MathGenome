import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U695.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U695.Distance

/-! R057-D16-695. Noncompactness of the Schur operator for every finite exponent. -/
open MeasureTheory ExpandedFA.PartV.SchurLp
open scoped ENNReal
namespace NotesR057.D16.U695

theorem noncompact_convolution_finite : MainSpec := by
  intro K _ p hp ht
  letI : Fact (1 ≤ p) := ⟨hp⟩
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let E := Lp K p (volume : Measure ℝ)
  have hb := triangle_result.2 K
  obtain ⟨F⟩ := schur_boundedness volume volume (box K) hb.1 1 1 hb.2.1
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro hall
    refine ⟨F.op p, ?_, fun f => ⟨F.integral_exists p f, F.represents p f⟩,
      (hall (F.op p) (F.represents p)).1⟩
    simpa [schurConstant] using F.norm_le p
  intro T hT
  obtain ⟨h, hd⟩ := distance_result K p hp ht
  let u : ℕ → E := fun j => (input_memLp K p j).toLp _
  have hu (j : ℕ) : (u j : ℝ → K) =ᵐ[volume] input K j :=
    (input_memLp K p j).coeFn_toLp
  have him (j : ℕ) : T (u j) = (h j).toLp _ := by
    apply Lp.ext
    refine (hT (u j)).trans (Filter.EventuallyEq.trans ?_ (h j).coeFn_toLp.symm)
    rw [kernelValue_congr volume (box K) (hu j)]
    exact Filter.Eventually.of_forall fun x => (box_image K j x).2
  let d := (2 : ℝ) ^ (1 / p.toReal) * ‖(h 0).toLp _‖
  have sep (j m : ℕ) (hne : j ≠ m) : dist (T (u j)) (T (u m)) = d ∧ 0 < d := by
    rw [him, him]
    exact hd j m hne
  refine ⟨?_, u, h, fun j => ⟨hu j, input_norm K p hp ht j, him j⟩, sep⟩
  intro hc
  have hc' : IsCompactOperator T.toLinearMap := hc
  have hmem (j : ℕ) : T (u j) ∈ closure (T.toLinearMap '' Metric.closedBall 0 1) := by
    apply subset_closure
    refine ⟨u j, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (input_norm K p hp ht j).le
  obtain ⟨a, _, φ, hφ, hlim⟩ :=
    (hc'.isCompact_closure_image_closedBall 1).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq d (sep 0 1 Nat.zero_ne_one).2
  exact (sep _ _ (hφ (Nat.lt_succ_self N)).ne).1.not_lt
    (hN N le_rfl (N+1) (Nat.le_succ N))

end NotesR057.D16.U695
