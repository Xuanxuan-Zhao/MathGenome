import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLinearQC
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcIntegration
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.RtLinearQC

open DiskSpec CoefficientSpec QcSpec QcPassSpec QcIntegrationSpec QcweakSpec
  TransitionSpec RtLinearQCSpec

open private finite_sphericalArea finiteEmbedding ae_sphericalArea_of_ae_finite
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak
open private sphere_uniform_limit_chart sphere_chart_quasiMeasurePreserving
  sphereCoefficientIn_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass
open private restricted_coefficient_chart_ae from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Transition
open private smooth_hasW12Derivatives from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Smooth
open private equation_congr from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private holomorphic_homeomorph_eq_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcIntegration

private theorem constant_ae (t : ℂ) :
    (constantCoefficient t : DiskSpec.S → ℂ) =ᵐ[DiskSpec.sphericalArea] fun _ => t := by
  exact (AEEqFun.coeFn_const DiskSpec.S (μ := DiskSpec.sphericalArea.restrict univ) t).filter_mono
    (le_of_eq (congrArg ae Measure.restrict_univ).symm)

private theorem markedTriple_injective {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (markedTriple c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [markedTriple, D12Complex.sphereFinite, D12Complex.sphereInfty]

private def linearMap (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a +
    (ContinuousLinearMap.mul ℝ ℂ b).comp Complex.conjCLE.toContinuousLinearMap

private theorem linearMap_apply (a b z : ℂ) : linearMap a b z = realLinearFormula a b z := rfl

private theorem linear_injective {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    Function.Injective (linearMap a b) := by
  intro z w he
  have hz : linearMap a b (z - w) = 0 := by rw [map_sub, he, sub_self]
  rw [linearMap_apply, realLinearFormula, add_eq_zero_iff_eq_neg] at hz
  by_contra hne
  have heq := congrArg norm hz
  simp only [norm_mul, norm_neg, norm_star] at heq
  exact (ne_of_lt (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))) heq.symm

private def linearSphere (a b : ℂ) (h : ‖b‖ < ‖a‖) : DiskSpec.S ≃ₜ DiskSpec.S :=
  let E := (LinearEquiv.ofInjectiveEndo (linearMap a b).toLinearMap
    (linear_injective h)).toContinuousLinearEquiv
  E.toHomeomorph.onePointCongr

private theorem linear_weak {a b : ℂ} (ha : a ≠ 0) {U : Set ℂ} (hU : IsOpen U) :
    QcSpec.PlaneWeakBeltrami U (fun _ => b / a) (realLinearFormula a b) := by
  have hg : ContDiff ℝ ∞ (realLinearFormula a b) := (linearMap a b).contDiff
  refine ⟨QcSpec.planePartial 1 (realLinearFormula a b), QcSpec.planePartial Complex.I (realLinearFormula a b),
    smooth_hasW12Derivatives hU hg.contDiffOn, Eventually.of_forall fun z => ?_⟩
  have hd : fderiv ℝ (realLinearFormula a b) z = linearMap a b :=
    (linearMap a b).hasFDerivAt.fderiv
  simp only [QcSpec.planePartial, hd, linearMap_apply, realLinearFormula, star_one, mul_one,
    Complex.star_def, Complex.conj_I, mul_neg, QcSpec.wirtingerZ, QcSpec.wirtingerBar]
  field_simp
  linear_combination (a ^ 2 - b ^ 2) * Complex.I_sq

private def invChart : OpenPartialHomeomorph ℂ ℂ where
  toFun := Inv.inv
  invFun := Inv.inv
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' := fun _ hz => inv_ne_zero hz
  map_target' := fun _ hz => inv_ne_zero hz
  left_inv' := fun _ _ => inv_inv _
  right_inv' := fun _ _ => inv_inv _
  open_source := isClosed_singleton.isOpen_compl
  open_target := isClosed_singleton.isOpen_compl
  continuousOn_toFun := continuousOn_id.inv₀ fun _ h => h
  continuousOn_invFun := continuousOn_id.inv₀ fun _ h => h

private theorem invChart_conformal : ConformalPlaneCoordinate invChart := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) ({0}ᶜ : Set ℂ) :=
    fun z hz => (hasDerivAt_inv (show z ≠ 0 from hz)).differentiableAt.differentiableWithinAt
  exact ⟨hd, hd⟩

private theorem finite_chart_weak {a b : ℂ} (ha : a ≠ 0) :
    QcSpec.SpherePlaneWeakBeltrami ({DiskSpec.sphereInfty}ᶜ : Set DiskSpec.S)
      (restrictCoefficient (constantCoefficient (b / a)) {DiskSpec.sphereInfty}ᶜ)
      (realLinearFormula a b ∘ DiskSpec.finiteChart) := by
  let U : Set DiskSpec.S := {DiskSpec.sphereInfty}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  refine ⟨hU, fun c => ?_⟩
  have hae (V : Set ℂ) (hV : IsOpen V) (hsub : V ⊆ QcSpec.sourceCoordinateDomain U c) :
      CoefficientSpec.sphereCoefficientIn c (restrictCoefficient (constantCoefficient (b / a)) U)
        =ᵐ[DiskSpec.planeArea.restrict V] CoefficientSpec.sphereCoefficientIn c (fun _ => b / a) := by
    refine (restricted_coefficient_chart_ae _ hU c hV hsub).trans ?_
    filter_upwards [((sphere_chart_quasiMeasurePreserving c).ae (constant_ae (b / a))).filter_mono
      ae_restrict_le] with z hz
    simp only [sphereCoefficientIn_eq, hz]
  have transfer {V : Set ℂ} {β g : ℂ → ℂ} (hV : IsOpen V)
      (hsub : V ⊆ QcSpec.sourceCoordinateDomain U c)
      (hg : EqOn ((realLinearFormula a b ∘ DiskSpec.finiteChart) ∘ (sphereCoordinate c).symm) g V)
      (hb : EqOn (CoefficientSpec.sphereCoefficientIn c (fun _ => b / a)) β V)
      (hw : QcSpec.PlaneWeakBeltrami V β g) :
      QcSpec.PlaneWeakBeltrami V (CoefficientSpec.sphereCoefficientIn c (restrictCoefficient (constantCoefficient (b / a)) U))
        ((realLinearFormula a b ∘ DiskSpec.finiteChart) ∘ (sphereCoordinate c).symm) := by
    obtain ⟨dx, dy, hd, he⟩ := equation_congr hg hb hw
    exact ⟨dx, dy, hd, he.mp ((hae V hV hsub).mono fun z hz hez => hz.symm ▸ hez)⟩
  cases c with
  | finite =>
    have hdom : QcSpec.sourceCoordinateDomain U .finite = univ := by
      ext z
      exact iff_of_true ⟨trivial, OnePoint.coe_ne_infty z⟩ trivial
    change QcSpec.PlaneWeakBeltrami (QcSpec.sourceCoordinateDomain U _) _ _
    rw [hdom]
    exact transfer isOpen_univ (by rw [hdom]) (fun _ _ => rfl) (fun _ _ => rfl)
      (linear_weak ha isOpen_univ)
  | reciprocal =>
    have hdom : QcSpec.sourceCoordinateDomain U .reciprocal = ({0}ᶜ : Set ℂ) := by
      ext z
      change (z ∈ univ ∧ (if z = 0 then DiskSpec.sphereInfty else DiskSpec.sphereFinite z⁻¹) ≠ DiskSpec.sphereInfty) ↔ z ≠ 0
      by_cases hz : z = 0 <;> simp [hz, DiskSpec.sphereFinite, DiskSpec.sphereInfty, D12Complex.sphereFinite,
        D12Complex.sphereInfty]
    change QcSpec.PlaneWeakBeltrami (QcSpec.sourceCoordinateDomain U _) _ _
    rw [hdom]
    have ho : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    apply transfer ho (by rw [hdom]) _ _
      ((YeChenII.Qcweak.conformal_source_equation invChart
        (β := fun _ => b / a) (g := realLinearFormula a b) invChart_conformal).mp (linear_weak ha ho))
    · intro z hz
      change realLinearFormula a b (DiskSpec.finiteChart (if z = 0 then DiskSpec.sphereInfty else DiskSpec.sphereFinite z⁻¹)) =
        realLinearFormula a b z⁻¹
      rw [ite_eq_right (show z ≠ 0 from hz)]
      rfl
    · intro z hz
      change CoefficientSpec.beltramiPullValue (-(z ^ 2)⁻¹) (b / a) =
        CoefficientSpec.beltramiPullValue (deriv (fun z : ℂ => z⁻¹) z) (b / a)
      rw [(hasDerivAt_inv (show z ≠ 0 from hz)).deriv]

theorem linear_solution : linear_solution_type := by
  intro a b c hab hc hmark
  have ha : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt hab)
  have ht : ‖b / a‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr ha)]; exact hab
  have hp := markedTriple_injective hc
  have hq := markedTriple_injective (one_ne_zero : (1 : ℂ) ≠ 0)
  have hbound : ∀ᵐ x ∂DiskSpec.sphericalArea, ‖constantCoefficient (b / a) x‖ ≤ ‖b / a‖ :=
    (constant_ae _).mono fun x hx => by rw [hx]
  obtain ⟨H, hH, huniq⟩ := YeChenII.normalized_beltrami _ _ _ _ ht hp hq hbound
  let L := linearSphere a b hab
  have hL (z : ℂ) : L (DiskSpec.sphereFinite z) = DiskSpec.sphereFinite (realLinearFormula a b z) := rfl
  have hLInfinity : L DiskSpec.sphereInfty = DiskSpec.sphereInfty := rfl
  have hLmark (i : Fin 3) : L (markedTriple c i) = markedTriple 1 i := by
    fin_cases i
    · change L (DiskSpec.sphereFinite 0) = DiskSpec.sphereFinite 0
      rw [hL]; simp [realLinearFormula]
    · exact (hL c).trans (congrArg DiskSpec.sphereFinite hmark)
    · exact hLInfinity
  let U : Set DiskSpec.S := {DiskSpec.sphereInfty}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hHInfinity : H DiskSpec.sphereInfty = DiskSpec.sphereInfty := hH.1.2.2 2
  have himg : H '' U = U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fun h => hy (H.injective (h.trans hHInfinity.symm))
    · intro hx
      refine ⟨H.symm x, fun h => hx ?_, H.apply_symm_apply x⟩
      rw [← H.apply_symm_apply x, h, hHInfinity]
      exact mem_singleton _
  have hcont : ContinuousOn (realLinearFormula a b ∘ DiskSpec.finiteChart) U :=
    (linearMap a b).continuous.comp_continuousOn D12Complex.continuousOn_finiteCoordinate
  have hh := YeChenII.normalized_beltrami_plane_transition _ _ _ _ H ht hbound hH U _
    hcont (finite_chart_weak ha)
  rw [himg] at hh
  let G := H.symm.trans L
  have hG : EqOn G (DiskSpec.sphereFinite ∘ (realLinearFormula a b ∘ DiskSpec.finiteChart) ∘ H.symm) U := by
    intro x hx
    have hy : H.symm x ∈ D12Complex.finiteChart.source := fun hy => hx (by
      rw [← H.apply_symm_apply x, show H.symm x = DiskSpec.sphereInfty from hy, hHInfinity]
      exact mem_singleton _)
    change L (H.symm x) = DiskSpec.sphereFinite (realLinearFormula a b (DiskSpec.finiteChart (H.symm x)))
    rw [← hL]
    exact congrArg L ((D12Complex.finiteChart.left_inv hy).symm)
  have hh' : DiskSpec.SphereHolomorphicOn U G := by
    refine ⟨hU, fun x hx => (hh.2 x hx).congr ?_⟩
    exact Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => (hG hy).symm
  have hwhole : DiskSpec.SphereHolomorphicOn univ G :=
    YeChenII.Germs.removable (M := .sphere) (N := .sphere) isOpen_univ (mem_univ DiskSpec.sphereInfty)
      (by
        change DiskSpec.SphereHolomorphicOn (_ \ _) G
        simpa only [U, Set.sdiff_eq, Set.univ_inter] using hh') G.continuous.continuousAt
  have hfix (i : Fin 3) : G (markedTriple 1 i) = markedTriple 1 i := by
    change L (H.symm (markedTriple 1 i)) = _
    rw [← hH.1.2.2 i, H.symm_apply_apply, hLmark, hH.1.2.2 i]
  have hId := holomorphic_homeomorph_eq_id G hwhole _ hq hfix
  have hHL (x : DiskSpec.S) : H x = L x := by
    simpa [G] using (congrFun hId (H x)).symm
  exact ⟨ht, H, ⟨hH, fun z => (hHL _).trans (hL z)⟩, fun J hJ => huniq J hJ.1⟩

private theorem linear_norm_bounds (a b z : ℂ) :
    (‖a‖ - ‖b‖) * ‖z‖ ≤ ‖realLinearFormula a b z‖ ∧
      ‖realLinearFormula a b z‖ ≤ (‖a‖ + ‖b‖) * ‖z‖ := by
  have hlow := norm_sub_norm_le (a * z) (-(b * star z))
  have hupp := norm_add_le (a * z) (b * star z)
  constructor
  · simpa only [realLinearFormula, sub_mul, norm_mul, norm_neg, norm_star, sub_neg_eq_add] using hlow
  · simpa only [realLinearFormula, add_mul, norm_mul, norm_star] using hupp

private theorem reciprocal_as_inverse (a b z : ℂ) :
    reciprocalFormula a b z = (realLinearFormula a b z⁻¹)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [reciprocalFormula, realLinearFormula]
  · have hz' : star z ≠ 0 := by simpa using hz
    have hmul : realLinearFormula a b z⁻¹ * (z * star z) = a * star z + b * z := by
      rw [realLinearFormula, star_inv₀]
      field_simp
    rw [reciprocalFormula, ← hmul, div_mul_eq_div_div_swap, div_self (mul_ne_zero hz hz'), one_div]

private theorem norm_inverse_difference {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z⁻¹ - w⁻¹‖ = ‖z - w‖ / (‖z‖ * ‖w‖) := by
  have h : z⁻¹ - w⁻¹ = (w - z) / (z * w) := by field_simp
  rw [h, norm_div, norm_mul, norm_sub_rev]

private theorem reciprocal_lipschitz {a b : ℂ} (hab : ‖b‖ < ‖a‖) :
    ∃ C : ℝ≥0, LipschitzWith C (reciprocalFormula a b) := by
  let m : ℝ := ‖a‖ - ‖b‖
  let M : ℝ := ‖a‖ + ‖b‖
  have hm : 0 < m := sub_pos.mpr hab
  have hmM : m ≤ M := by dsimp [m, M]; linarith [norm_nonneg b]
  have hM : 0 < M := hm.trans_le hmM
  let C : ℝ≥0 := ⟨M / m ^ 2, by positivity⟩
  refine ⟨C, lipschitzWith_iff_norm_sub_le.2 fun z w => ?_⟩
  have low (u : ℂ) : m / ‖u‖ ≤ ‖realLinearFormula a b u⁻¹‖ := by
    simpa only [norm_inv, div_eq_mul_inv] using (linear_norm_bounds a b u⁻¹).1
  have positive (u : ℂ) (hu : u ≠ 0) : 0 < ‖realLinearFormula a b u⁻¹‖ :=
    (div_pos hm (norm_pos_iff.mpr hu)).trans_le (low u)
  have origin (u : ℂ) : ‖reciprocalFormula a b u‖ ≤ (C : ℝ) * ‖u‖ := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [reciprocalFormula]
    rw [reciprocal_as_inverse, norm_inv]
    calc
      _ ≤ (m / ‖u‖)⁻¹ := inv_anti₀ (div_pos hm (norm_pos_iff.mpr hu)) (low u)
      _ = (m / m ^ 2) * ‖u‖ := by field_simp
      _ ≤ (C : ℝ) * ‖u‖ := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hmM (sq_nonneg m)) (norm_nonneg u)
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [reciprocalFormula, norm_neg] using origin w
  rcases eq_or_ne w 0 with rfl | hw
  · simpa [reciprocalFormula] using origin z
  have hpz := positive z hz
  have hpw := positive w hw
  have hnormz := norm_pos_iff.mpr hz
  have hnormw := norm_pos_iff.mpr hw
  have hlow : (m / ‖z‖) * (m / ‖w‖) ≤
      ‖realLinearFormula a b z⁻¹‖ * ‖realLinearFormula a b w⁻¹‖ :=
    mul_le_mul (low z) (low w) (by positivity) hpz.le
  have hupper : ‖realLinearFormula a b z⁻¹ - realLinearFormula a b w⁻¹‖ ≤
      M * (‖z - w‖ / (‖z‖ * ‖w‖)) := by
    rw [← linearMap_apply, ← linearMap_apply, ← map_sub, linearMap_apply,
      ← norm_inverse_difference hz hw]
    exact (linear_norm_bounds a b _).2
  rw [reciprocal_as_inverse, reciprocal_as_inverse,
    norm_inverse_difference (norm_pos_iff.mp hpz) (norm_pos_iff.mp hpw)]
  calc
    _ ≤ (M * (‖z - w‖ / (‖z‖ * ‖w‖))) / ((m / ‖z‖) * (m / ‖w‖)) :=
      (div_le_div_of_nonneg_right hupper (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hlow)
    _ = (C : ℝ) * ‖z - w‖ := by
      change _ = M / m ^ 2 * _
      field_simp

theorem reciprocal_chart : reciprocal_chart_type := by
  intro a b c hab hc hm
  refine ⟨reciprocal_lipschitz hab, ?_⟩
  obtain ⟨_, L, ⟨hL, hLfinite⟩, _⟩ := linear_solution a b c hab hc hm
  have hpole : L DiskSpec.sphereInfty = DiskSpec.sphereInfty := hL.1.2.2 2
  have hzero : L (DiskSpec.sphereFinite 0) = DiskSpec.sphereFinite 0 := hL.1.2.2 0
  have hdom : QcSpec.sphereMapCoordinateDomain univ L .reciprocal .reciprocal = univ := by
    ext z
    exact iff_of_true ⟨⟨trivial, trivial⟩, fun he =>
      ((sphereCoordinate .reciprocal).map_target (show z ∈ (sphereCoordinate .reciprocal).target
        from trivial)) (L.injective (he.trans hzero.symm))⟩ trivial
  have hformula : QcSpec.sphereMapIn L .reciprocal .reciprocal = reciprocalFormula a b := by
    funext z
    rw [reciprocal_as_inverse]
    change D12Complex.infinityCoordinate (L (if z = 0 then DiskSpec.sphereInfty
      else DiskSpec.sphereFinite z⁻¹)) = _
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hpole, hz]
      simp [D12Complex.infinityCoordinate, DiskSpec.sphereInfty, D12Complex.sphereInfty,
        realLinearFormula]
    · rw [ite_eq_right hz, hLfinite]
      rfl
  have hweak := hL.2.2.2.2 .reciprocal .reciprocal
  rw [hdom, hformula] at hweak
  obtain ⟨dx, dy, hxy, _⟩ := hweak
  exact ⟨dx, dy, hxy⟩

private def weightedArea : Measure ℂ :=
  DiskSpec.planeArea.withDensity fun z => ENNReal.ofReal (DiskSpec.sphericalDensity z ^ 2)

private theorem weightedArea_le : weightedArea ≤ DiskSpec.planeArea := by
  unfold weightedArea
  conv_rhs => rw [← withDensity_one (μ := DiskSpec.planeArea)]
  apply withDensity_mono
  filter_upwards with z
  have hp : 0 ≤ DiskSpec.sphericalDensity z := by unfold DiskSpec.sphericalDensity; positivity
  have hle : DiskSpec.sphericalDensity z ≤ 1 := by
    unfold DiskSpec.sphericalDensity
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  change ENNReal.ofReal (DiskSpec.sphericalDensity z ^ 2) ≤ 1
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (show DiskSpec.sphericalDensity z ^ 2 ≤ 1 by nlinarith)

private theorem weightedArea_finite : IsFiniteMeasure weightedArea := by
  let _ := finite_sphericalArea
  constructor
  have h : DiskSpec.sphericalArea univ = weightedArea univ := by
    change Measure.map DiskSpec.sphereFinite weightedArea univ = _
    rw [Measure.map_apply finiteEmbedding.measurable MeasurableSet.univ, preimage_univ]
  rw [← h]
  exact measure_lt_top _ _

private theorem extended_ae (r : ℝ) (t : ℂ) (ν : CoefficientSpec.PlaneCoefficient (DiskSpec.disk 0 r)) :
    (extendedCoefficient r t ν : DiskSpec.S → ℂ) =ᵐ[DiskSpec.sphericalArea]
      Function.extend DiskSpec.sphereFinite ((DiskSpec.disk 0 r).indicator (fun z => t * ν z)) (fun _ => 0) := by
  have hh : (extendedCoefficient r t ν : DiskSpec.S → ℂ) =ᵐ[DiskSpec.sphericalArea.restrict univ]
      Function.extend DiskSpec.sphereFinite ((DiskSpec.disk 0 r).indicator (fun z => t * ν z)) (fun _ => 0) :=
    AEEqFun.coeFn_mk ..
  simpa only [Measure.restrict_univ] using hh

private theorem tail_small (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, weightedArea.real ((Metric.closedBall (0 : ℂ) (m : ℝ))ᶜ) < δ := by
  let _ := weightedArea_finite
  let T : ℕ → Set ℂ := fun n => (Metric.closedBall 0 (n : ℝ))ᶜ
  have hm : Antitone T := fun n m hnm =>
    compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hnm))
  have hi : (⋂ n, T n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z (0 : ℂ))
    exact (mem_iInter.mp hz n) (Metric.mem_closedBall.mpr hn.le)
  have ht : Tendsto (fun m => weightedArea (T m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := weightedArea)
      (fun n => Metric.isClosed_closedBall.isOpen_compl.measurableSet.nullMeasurableSet :
        ∀ n, NullMeasurableSet (T n) weightedArea) hm ⟨0, measure_ne_top _ _⟩
    rwa [hi, measure_empty] at h
  have hr : Tendsto (fun m => weightedArea.real (T m)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).2 ht
  exact (hr.eventually_lt_const hδ).exists

theorem coefficients_in_measure_along : coefficients_in_measure_along_type := by
  intro F r ν t hb hconv
  let _ := finite_sphericalArea
  let _ := weightedArea_finite
  let f : ℕ → ℂ → ℂ := fun n => (DiskSpec.disk 0 (r n)).indicator (fun z => t * ν n z)
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_const.mul (ν n).measurable).indicator Metric.isOpen_ball.measurableSet
  have hae (n : ℕ) : (fun z => extendedCoefficient (r n) t (ν n) (DiskSpec.sphereFinite z))
      =ᵐ[DiskSpec.planeArea] f n := by
    filter_upwards [(sphere_chart_quasiMeasurePreserving .finite).ae (extended_ae (r n) t (ν n))]
      with z hz
    exact hz.trans (finiteEmbedding.injective.extend_apply _ _ z)
  refine ⟨fun n => ?_, ?_⟩
  · apply ae_sphericalArea_of_ae_finite
    have h := (ae_restrict_iff' (μ := DiskSpec.planeArea) Metric.isOpen_ball.measurableSet).mp (hb n)
    filter_upwards [hae n, h] with z hz hbz
    rw [hz]
    by_cases hm : z ∈ DiskSpec.disk 0 (r n)
    · rw [show f n z = t * ν n z from indicator_of_mem hm _ , norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hbz hm)
    · rw [show f n z = 0 from indicator_of_notMem hm _, norm_zero]
      exact norm_nonneg _
  · rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have reduce (n : ℕ) :
        DiskSpec.sphericalArea.real {x | ε ≤ ‖extendedCoefficient (r n) t (ν n) x - constantCoefficient t x‖} =
          weightedArea.real {z | ε ≤ ‖f n z - t‖} := by
      rw [measureReal_def, measureReal_def]
      change (Measure.map DiskSpec.sphereFinite weightedArea _).toReal = _
      rw [Measure.map_apply finiteEmbedding.measurable]
      · congr 1
        apply measure_congr
        have h := (sphere_chart_quasiMeasurePreserving .finite).ae (constant_ae t)
        filter_upwards [((withDensity_absolutelyContinuous _ _).ae_le (hae n)),
          ((withDensity_absolutelyContinuous _ _).ae_le h)] with z hz hz'
        change (ε ≤ ‖extendedCoefficient (r n) t (ν n) (DiskSpec.sphereFinite z) -
          constantCoefficient t (DiskSpec.sphereFinite z)‖) = (ε ≤ ‖f n z - t‖)
        exact congrArg₂ (fun u v : ℂ => ε ≤ ‖u - v‖) hz hz'
      · exact measurableSet_le measurable_const
          ((extendedCoefficient (r n) t (ν n)).measurable.sub
            (constantCoefficient t).measurable).norm
    simp_rw [reduce]
    apply Metric.tendsto_nhds.2
    intro δ hδ
    obtain ⟨m, hm⟩ := tail_small (δ / 2) (by positivity)
    let K := Metric.closedBall (0 : ℂ) (m : ℝ)
    have hK : IsCompact K := isCompact_closedBall _ _
    obtain ⟨_, hint, hlim⟩ := hconv.2 K hK (subset_univ _)
    have hscaled : Tendsto (fun n => ‖t‖ * ∫ z in K, ‖ν n z - 1‖ ∂DiskSpec.planeArea)
        F (𝓝 0) := by simpa using tendsto_const_nhds.mul hlim
    filter_upwards [hconv.1 K hK (subset_univ _), hint,
      hscaled.eventually_lt_const (show 0 < ε * (δ / 2) by positivity)] with n hsub hi hsmall
    let B := {z | ε ≤ ‖f n z - t‖}
    have hbK : DiskSpec.planeArea.real (B ∩ K) < δ / 2 := by
      have heq (z : ℂ) (hz : z ∈ K) :
          ‖f n z - t‖ = ‖t‖ * ‖ν n z - 1‖ := by
        rw [show f n z = t * ν n z from indicator_of_mem (hsub hz) _,
          show t * ν n z - t = t * (ν n z - 1) by ring, norm_mul]
      have hi' : Integrable (fun z => ‖f n z - t‖) (DiskSpec.planeArea.restrict K) := by
        exact ((hi.sub (integrableOn_const (hs := hK.measure_lt_top.ne))).norm.const_mul ‖t‖).congr
          ((ae_restrict_mem hK.measurableSet).mono fun z hz => (heq z hz).symm)
      have hc := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        hi' ε
      have hB : MeasurableSet B := measurableSet_le measurable_const
        (show Measurable (fun z => ‖f n z - t‖) from ((hf n).sub measurable_const).norm)
      change ε * ((DiskSpec.planeArea.restrict K) B).toReal ≤ _ at hc
      rw [Measure.restrict_apply hB] at hc
      have hiEq : (∫ z in K, ‖f n z - t‖ ∂DiskSpec.planeArea) =
          ‖t‖ * ∫ z in K, ‖ν n z - 1‖ ∂DiskSpec.planeArea := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hK.measurableSet heq
      rw [hiEq] at hc
      exact (lt_of_mul_lt_mul_left (hc.trans_lt hsmall) hε.le)
    have hbK' : weightedArea.real (B ∩ K) < δ / 2 :=
      (ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_right hK.measure_lt_top.ne)
        (weightedArea_le (B ∩ K))).trans_lt hbK
    have hcover : B ⊆ (B ∩ K) ∪ Kᶜ := fun z hz => by
      by_cases hk : z ∈ K
      · exact Or.inl ⟨hz, hk⟩
      · exact Or.inr hk
    have hfin := (measureReal_mono (μ := weightedArea) hcover).trans (measureReal_union_le _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hfin.trans_lt (by linarith [hbK', hm])

theorem coefficients_in_measure : coefficients_in_measure_type :=
  coefficients_in_measure_along atTop

/-- Choose one counterexample to the eventual property at each accuracy.
The chosen coefficients still converge in measure as an ordinary sequence. -/
private theorem eventually_of_measure_convergent_sequences {F : Filter ℕ}
    {β : ℕ → DiskSpec.S → ℂ} {β₀ : DiskSpec.S → ℂ} {P : ℕ → Prop}
    (hβ : TendstoInMeasure DiskSpec.sphericalArea β F β₀)
    (hP : ∀ σ : ℕ → ℕ, TendstoInMeasure DiskSpec.sphericalArea (fun n => β (σ n)) atTop β₀ →
      ∀ᶠ n in atTop, P (σ n)) :
    ∀ᶠ n in F, P n := by
  classical
  let _ := finite_sphericalArea
  let δ (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hδ (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendstoInMeasure_iff_measureReal_norm] at hβ
  by_contra h
  have hbad := not_eventually.mp h
  have hex (m : ℕ) : ∃ n, ¬P n ∧
      DiskSpec.sphericalArea.real {x | δ m ≤ ‖β n x - β₀ x‖} < δ m :=
    (hbad.and_eventually ((hβ (δ m) (hδ m)).eventually_lt_const (hδ m))).exists
  choose σ hσbad hσ using hex
  have hσlim : TendstoInMeasure DiskSpec.sphericalArea (fun n => β (σ n)) atTop β₀ := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    apply Metric.tendsto_nhds.2
    intro η hη
    filter_upwards [hδlim.eventually_lt_const (lt_min hε hη)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsubset : {x | ε ≤ ‖β (σ m) x - β₀ x‖} ⊆
        {x | δ m ≤ ‖β (σ m) x - β₀ x‖} :=
      fun x hx => (hm.trans_le (min_le_left _ _)).le.trans hx
    exact ((measureReal_mono hsubset).trans_lt (hσ m)).trans
      (hm.trans_le (min_le_right _ _))
  obtain ⟨m, hm⟩ := (hP σ hσlim).exists
  exact hσbad m hm

private theorem finite_domain_of_fixInfinity (F : DiskSpec.S ≃ₜ DiskSpec.S) (hF : F DiskSpec.sphereInfty = DiskSpec.sphereInfty) :
    QcSpec.sphereMapCoordinateDomain univ F .finite .finite = univ := by
  ext z
  exact iff_of_true ⟨⟨trivial, trivial⟩, fun h =>
    OnePoint.coe_ne_infty z (F.injective (h.trans hF.symm))⟩ trivial

private theorem solution_chart_limits {a b c : ℂ} {L : DiskSpec.S ≃ₜ DiskSpec.S}
    {J : ℕ → DiskSpec.S ≃ₜ DiskSpec.S}
    (hL : NormalizedBeltramiSolution (markedTriple c) (markedTriple 1)
      (constantCoefficient (b / a)) L)
    (hLfinite : ∀ z : ℂ, L (DiskSpec.sphereFinite z) =
      DiskSpec.sphereFinite (realLinearFormula a b z))
    (hJM : UniformSphereLimit (fun n => J n) L)
    (hJM' : UniformSphereLimit (fun n => (J n).symm) L.symm)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => DiskSpec.finiteChart (J n (DiskSpec.sphereFinite z)))
      (realLinearFormula a b) atTop K ∧
    TendstoUniformlyOn (fun n z => DiskSpec.finiteChart ((J n).symm (DiskSpec.sphereFinite z)))
      (fun z => DiskSpec.finiteChart (L.symm (DiskSpec.sphereFinite z))) atTop K := by
  constructor
  · have hdom := finite_domain_of_fixInfinity L (hL.1.2.2 2)
    have hout := (sphere_uniform_limit_chart (fun n => (J n).continuous) hJM .finite .finite
      hK (by rw [hdom]; exact subset_univ K)).2
    have he : QcSpec.sphereMapIn L .finite .finite = realLinearFormula a b :=
      funext fun z => show DiskSpec.finiteChart (L (DiskSpec.sphereFinite z)) = _ by rw [hLfinite]; rfl
    rw [he] at hout
    exact hout
  · have hLinv : L.symm DiskSpec.sphereInfty = DiskSpec.sphereInfty :=
      L.toEquiv.symm_apply_eq.mpr (hL.1.2.2 2).symm
    have hdom := finite_domain_of_fixInfinity L.symm hLinv
    exact (sphere_uniform_limit_chart (fun n => (J n).symm.continuous) hJM' .finite .finite
      hK (by rw [hdom]; exact subset_univ K)).2

theorem linear_solution_limit_along : linear_solution_limit_along_type := by
  intro F a b c r ν hab hc hmark hb hν
  obtain ⟨ht, L, ⟨hL, hLfinite⟩, _⟩ := linear_solution a b c hab hc hmark
  obtain ⟨hβ, hconv⟩ := coefficients_in_measure_along F r ν (b / a) hb hν
  have hp := markedTriple_injective hc
  have hq := markedTriple_injective (one_ne_zero : (1 : ℂ) ≠ 0)
  have hex (n : ℕ) := YeChenII.normalized_beltrami _ _ _ _ ht hp hq (hβ n)
  choose J hJ _ using hex
  have hbound : ∀ᵐ x ∂DiskSpec.sphericalArea, ‖constantCoefficient (b / a) x‖ ≤ ‖b / a‖ :=
    (constant_ae _).mono fun x hx => by rw [hx]
  obtain ⟨A, _, huniq⟩ := YeChenII.normalized_beltrami _ _ _ _ ht hp hq hbound
  let β (n : ℕ) := extendedCoefficient (r n) (b / a) (ν n)
  have hseq (σ : ℕ → ℕ)
      (hs : TendstoInMeasure DiskSpec.sphericalArea (fun n x => β (σ n) x) atTop
        (fun x => constantCoefficient (b / a) x)) :
      UniformSphereLimit (fun n => J (σ n)) L ∧
      UniformSphereLimit (fun n => (J (σ n)).symm) L.symm := by
    obtain ⟨M, hM, hJM, hJMi⟩ := YeChenII.normalized_beltrami_continuity
      _ _ _ (fun n => β (σ n)) _ (fun n => J (σ n)) ht
      (fun n => hβ (σ n)) hs (fun n => hJ (σ n))
    have heq : M = L := (huniq M hM).trans (huniq L hL).symm
    subst M
    exact ⟨hJM, hJMi⟩
  refine ⟨L, J, hL, hLfinite, hJ, ?_, ?_, fun K hK => ⟨?_, ?_⟩⟩
  · intro ε hε
    exact eventually_of_measure_convergent_sequences hconv
      (fun σ hs => (hseq σ hs).1 ε hε)
  · intro ε hε
    exact eventually_of_measure_convergent_sequences hconv
      (fun σ hs => (hseq σ hs).2 ε hε)
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    apply eventually_of_measure_convergent_sequences hconv
    intro σ hs
    obtain ⟨hJσ, hJσi⟩ := hseq σ hs
    exact Metric.tendstoUniformlyOn_iff.1
      (solution_chart_limits hL hLfinite hJσ hJσi hK).1 ε hε
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    apply eventually_of_measure_convergent_sequences hconv
    intro σ hs
    obtain ⟨hJσ, hJσi⟩ := hseq σ hs
    exact Metric.tendstoUniformlyOn_iff.1
      (solution_chart_limits hL hLfinite hJσ hJσi hK).2 ε hε

theorem linear_solution_limit : linear_solution_limit_type :=
  linear_solution_limit_along atTop

end YeChenII.RtLinearQC
