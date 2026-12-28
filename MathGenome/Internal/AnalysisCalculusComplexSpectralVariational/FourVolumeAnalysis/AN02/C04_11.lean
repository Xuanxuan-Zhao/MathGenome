import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_11
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.SheetCount

open D04 MeasureTheory
open scoped ENNReal
namespace FourVolumeAnalysis.AN02

theorem borel_sheets {n : ℕ} {V : Set (E n)} {U S : ℕ → Set (E n)} {φ : ℕ → E n → E n} :
    IsOpen V → (∀ j, IsOpen (U j)) → (∀ j, Set.MapsTo (φ j) (U j) V) →
    (∀ j, Set.InjOn (φ j) (U j)) → (∀ j, ContDiffOn ℝ 1 (φ j) (U j)) →
    (∀ j, ∀ x ∈ U j, (fderiv ℝ (φ j) x).det ≠ 0) →
    (∀ j, S j ⊆ U j) → (∀ j, MeasurableSet (S j)) →
    let N := fun y => ∑' j, (φ j '' S j).indicator (fun _ => (1 : ℝ≥0∞)) y
    (∀ j, MeasurableSet (φ j '' S j)) ∧ Measurable N ∧
    (∀ h : E n → ℝ≥0∞, Measurable (fun y : V => h y) →
      (∑' j, ∫⁻ x in S j, h (φ j x) * ENNReal.ofReal (absJacobian (φ j) x)) =
        ∫⁻ y in V, h y * N y) ∧
    (Pairwise (fun i j => Disjoint (S i) (S j)) →
      ∀ f : E n → E n, (∀ j, Set.EqOn (φ j) f (S j)) → ∀ y,
      let P := {x // x ∈ (⋃ j, S j) ∧ f x = y}
      (∃ e : P ≃ {j // y ∈ φ j '' S j}, ∀ x, x.val ∈ S (e x).val) ∧
      N y = (ENat.card P : ℝ≥0∞)) ∧
    (∀ h : E n → ℝ, Measurable (fun y : V => h y) →
      (∫⁻ y in V, ENNReal.ofReal |h y| * N y) < ∞ →
      let F := fun j x => h (φ j x) * absJacobian (φ j) x
      let G := fun y => h y * (N y).toReal
      volume {y ∈ V | N y = ∞ ∧ h y ≠ 0} = 0 ∧
      (∀ y, N y = ∞ → G y = 0) ∧
      (∀ j, IntegrableOn (F j) (S j)) ∧ IntegrableOn G V ∧
      Summable (fun j => ∫ x in S j, |F j x|) ∧
      Summable (fun j => |∫ x in S j, F j x|) ∧
      (∑' j, ∫ x in S j, F j x) = ∫ y in V, G y) := by
  intro hV hU hm hi hc hd hs hb N
  obtain ⟨images, mN, count, fibers⟩ := sheet_count hV hU hm hi hc hd hs hb
  refine ⟨images, mN, count, fibers, ?_⟩
  intro h mh fin F G
  have mhV : AEMeasurable h (volume.restrict V) :=
    aemeasurable_restrict_of_measurable_subtype hV.measurableSet mh
  have good : ∀ᵐ y ∂volume.restrict V, N y = ∞ → h y = 0 := by
    filter_upwards [ae_lt_top' ((continuous_abs.measurable.comp_aemeasurable mhV).ennreal_ofReal.mul mN.aemeasurable) fin.ne]
      with y hy htop
    by_contra hn
    change ENNReal.ofReal |h y| * N y < ∞ at hy
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (abs_pos.mpr hn)).ne'] at hy
    exact lt_irrefl _ hy
  have nullSet : volume {y ∈ V | N y = ∞ ∧ h y ≠ 0} = 0 := by
    rw [ae_iff, Measure.restrict_apply' hV.measurableSet] at good
    refine measure_mono_null ?_ good
    intro y hy
    exact ⟨fun he => hy.2.2 (he hy.2.1), hy.1⟩
  have mF (j) : AEStronglyMeasurable (F j) (volume.restrict (S j)) := by
    have sub : φ j '' U j ⊆ V := Set.image_subset_iff.mpr (hm j)
    have res := (completed_lebesgue_jacobian (hU j) (hi j) (hc j) (hd j)).2.2.2.2 h
      (mhV.mono_measure (Measure.restrict_mono_set _ sub))
    exact (res.2.1.mono_measure (Measure.restrict_mono_set _ (hs j))).aestronglyMeasurable
  -- Transfer each nonnegative part to a finite real series.
  have part (k : ℝ → ℝ) (mk : Measurable k)
      (scale : ∀ a b : ℝ, 0 ≤ b → k (a * b) = k a * b)
      (bound : ∀ a, k a ≤ |a|) :
      let A := fun j => ∫⁻ x in S j, ENNReal.ofReal (k (F j x))
      let B := ∫⁻ y in V, ENNReal.ofReal (k (G y))
      (∀ j, A j < ∞) ∧ B < ∞ ∧ HasSum (fun j => (A j).toReal) B.toReal := by
    intro A B
    have eB : B = ∫⁻ y in V, ENNReal.ofReal (k (h y)) * N y := by
      apply lintegral_congr_ae
      filter_upwards [good] with y hy
      dsimp only [G]
      rw [scale _ _ ENNReal.toReal_nonneg, ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
      by_cases ht : N y = ∞
      · have kz : k 0 ≤ 0 := by simpa using bound 0
        rw [hy ht, ENNReal.ofReal_of_nonpos kz, zero_mul, zero_mul]
      · rw [ENNReal.ofReal_toReal ht]
    have bfin : B < ∞ := by
      rw [eB]
      exact lt_of_le_of_lt (lintegral_mono fun y =>
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (bound (h y))) bot_le) fin
    have eq : ∑' j, A j = B := by
      rw [eB, ← count (fun y => ENNReal.ofReal (k (h y))) (mk.comp mh).ennreal_ofReal]
      apply tsum_congr
      intro j
      apply lintegral_congr
      intro x
      have hj : 0 ≤ absJacobian (φ j) x := abs_nonneg _
      dsimp only [F]
      rw [scale _ _ hj, ENNReal.ofReal_mul' hj]
    have finA : ∑' j, A j ≠ ∞ := eq.symm ▸ bfin.ne
    refine ⟨ENNReal.lt_top_of_tsum_ne_top finA, bfin, ?_⟩
    rw [← eq, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top finA)]
    exact ENNReal.hasSum_toReal finA
  obtain ⟨aF, aG, asum⟩ := part abs continuous_abs.measurable
    (fun a b hb => by rw [abs_mul, abs_of_nonneg hb]) (fun _ => le_rfl)
  have iF (j) : IntegrableOn (F j) (S j) := by
    refine ⟨mF j, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using aF j
  have iG : IntegrableOn G V := by
    refine ⟨(mhV.mul mN.ennreal_toReal.aemeasurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using aG
  have pos := (part id measurable_id (fun _ _ _ => rfl) le_abs_self).2.2
  have neg := (part (fun a => -a) measurable_id.neg
    (fun a b _ => (neg_mul a b).symm) neg_le_abs).2.2
  have signed : HasSum (fun j => ∫ x in S j, F j x) (∫ y in V, G y) := by
    simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (iF _),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part iG]
    exact pos.sub neg
  refine ⟨nullSet, fun y hy => by simp [G, hy], iF, iG, ?_,
    signed.summable.abs, signed.tsum_eq⟩
  have intAbs (j) : (∫ x in S j, |F j x|) =
      (∫⁻ x in S j, ENNReal.ofReal |F j x|).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (iF j).abs.aestronglyMeasurable
  simp_rw [intAbs]
  exact asum.summable

end FourVolumeAnalysis.AN02
