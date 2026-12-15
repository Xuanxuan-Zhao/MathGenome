import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.IntrinsicMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ArcLength

/-! Finite-distance components are length spaces in the intrinsic metric. -/

open Set
open scoped ENNReal

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

private theorem exists_component_arclength_curve {o : X} (x : IntrinsicComponent o)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsCurve γ a b) (hfin : Rectifiable γ a b)
    (hx : γ a = x.val.point) :
    let L := arcLengthParam γ a b
    ∃ η : ℝ → IntrinsicComponent o,
      η 0 = x ∧ (η L).val.point = γ b ∧
      LipschitzOnWith 1 η (Icc 0 L) ∧
      curveLength η 0 L = curveLength γ a b := by
  classical
  dsimp only
  let L := arcLengthParam γ a b
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have htotal : ENNReal.ofReal L = curveLength γ a b :=
    ofReal_arcLengthParam hfin (right_mem_Icc.mpr hγ.1)
  obtain ⟨δ, hfactor, hlip, hlength⟩ := exists_arclength_reparametrization hγ hfin
  have hzero : arcLengthParam γ a a = 0 := by simp [arcLengthParam]
  have hstart : δ 0 = x.val.point := by
    simpa only [Function.comp_apply, hzero, hx] using
      (hfactor (left_mem_Icc.mpr hγ.1)).symm
  have hend : δ L = γ b := (hfactor (right_mem_Icc.mpr hγ.1)).symm
  have hordered {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      intrinsicDist (δ s) (δ t) ≤ ENNReal.ofReal (t - s) := by
    rw [← hlength hs.1 hst ht.2]
    exact intrinsicDist_le_curveLength
      ⟨hst, hlip.continuousOn.mono (Icc_subset_Icc hs.1 ht.2)⟩
  have hmem (t : ℝ) (ht : t ∈ Icc 0 L) : δ t ∈ finiteDistanceComponent o := by
    have hfirst : intrinsicDist o (δ 0) < ⊤ := hstart.symm ▸ x.property
    have hsecond : intrinsicDist (δ 0) (δ t) < ⊤ :=
      (hordered (left_mem_Icc.mpr hL) ht ht.1).trans_lt ENNReal.ofReal_lt_top
    exact (intrinsicDist_triangle o (δ 0) (δ t)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hfirst, hsecond⟩)
  let η (t : ℝ) : IntrinsicComponent o :=
    if ht : t ∈ Icc 0 L then ⟨⟨δ t⟩, hmem t ht⟩ else x
  have hpoint {t : ℝ} (ht : t ∈ Icc 0 L) : (η t).val.point = δ t := by
    dsimp only [η]
    rw [dite_eq_left ht]
  have hlift : LipschitzOnWith 1 η (Icc 0 L) := by
    have hle {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
        edist (η s) (η t) ≤ edist s t := by
      rw [edist_intrinsicComponent, hpoint hs, hpoint ht, edist_dist, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      exact hordered hs ht hst
    intro s hs t ht
    simp only [ENNReal.coe_one, one_mul]
    rcases le_total s t with hst | hts
    · exact hle hs ht hst
    · simpa only [edist_comm (η t) (η s), edist_comm t s] using hle ht hs hts
  refine ⟨η, ?_, (hpoint (right_mem_Icc.mpr hL)).trans hend, hlift, ?_⟩
  · apply Subtype.ext
    exact congrArg Specs.Geo05.IntrinsicMetric.Copy.mk
      ((hpoint (left_mem_Icc.mpr hL)).trans hstart)
  · apply le_antisymm
    · simpa only [ENNReal.coe_one, one_mul, sub_zero, htotal] using
        curveLength_le_of_lipschitzOnWith hlift
    · let π (p : IntrinsicComponent o) : X := p.val.point
      have hproject : curveLength (π ∘ η) 0 L ≤ curveLength η 0 L := by
        simpa only [curveLength, ENNReal.coe_one, one_mul] using
          (lipschitzWith_intrinsicComponent_point o).lipschitzOnWith.comp_eVariationOn_le
            (g := η) (mapsTo_univ η (Icc 0 L))
      calc
        curveLength γ a b = curveLength δ 0 L := by
          rw [hlength le_rfl hL le_rfl, sub_zero, htotal]
        _ = curveLength (π ∘ η) 0 L :=
          curveLength_congr (fun _ ht => (hpoint ht).symm)
        _ ≤ curveLength η 0 L := hproject

/-- Taking intrinsic distance again on a finite-distance component gives its metric. -/
theorem intrinsicComponent_lengthSpace (o : X) : LengthSpace (IntrinsicComponent o) := by
  intro x y
  apply le_antisymm _ (edist_le_intrinsicDist x y)
  apply le_of_not_gt
  intro h
  rw [edist_intrinsicComponent] at h
  obtain ⟨a, b, γ, hγ, hx, hy, hshort⟩ := exists_curveLength_lt_of_intrinsicDist_lt h
  have hfin : Rectifiable γ a b := hshort.trans_le le_top
  obtain ⟨η, hstart, hend, hlip, hlength⟩ := exists_component_arclength_curve x hγ hfin hx
  let L := arcLengthParam γ a b
  have hy' : η L = y := by
    apply Subtype.ext
    exact congrArg Specs.Geo05.IntrinsicMetric.Copy.mk (hend.trans hy)
  have hle := intrinsicDist_le_curveLength
    (γ := η) (a := 0) (b := L) ⟨ENNReal.toReal_nonneg, hlip.continuousOn⟩
  rw [hstart, hy', hlength] at hle
  exact hshort.not_ge hle

theorem exists_intrinsicComponentLengthSpace (o : X) :
    ∃ m : MetricSpace (IntrinsicComponent o),
      (∀ x y : IntrinsicComponent o,
        m.toEDist.edist x y = intrinsicDist x.val.point y.val.point) ∧
      @LengthSpace (IntrinsicComponent o) m :=
  ⟨intrinsicComponentMetricSpace o, edist_intrinsicComponent, intrinsicComponent_lengthSpace o⟩

end Geo05
