import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpStage
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Order.ProjIcc
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BigOperators

namespace ComplexShiftLimits
noncomputable section
open JumpRealizationSpec JumpStageSpec
open ShiftSpec (Positive Phase Path uniformPrefix ofPrimeValues MarkedLaw markedEmpiricalLaw)
open ResidueSpec (ProfiniteInt residueHaar ModelCharacter localFactorPath AdmissiblePhase)
open PolynomialSpec (polynomialPhasePositionLaw)
open PhaseModelSpec (MarkedPhaseSample poweredPhaseMarkedLaw poweredPhaseWord)
open ShiftLimits.MomentsSpec (fourierMoment)
open ShiftLimits.ProcessSpec (iid)

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private probabilityMap_id from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private integrable_bounded continuous_jumpWord polynomial_rotation rotateBackground
  measurable_rotateBackground from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpStage

private theorem measurable_compoundProduct :
    Measurable (fun x : ℕ × (ℕ → Circle) => ∏ j ∈ Finset.range x.1, x.2 j) := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun y : ℕ → Circle => ∏ j ∈ Finset.range n, y j)
  exact Finset.measurable_prod (Finset.range n) fun i _ =>
    (measurable_pi_apply i : Measurable (fun f : ℕ → Circle => f i))

private theorem circle_exp_counts {ι : Type} [Fintype ι] (u : ι → ℝ) (x : ι → ℕ) :
    Circle.exp (∑ i, u i * (x i : ℝ)) = ∏ i, Circle.exp (u i) ^ x i := by
  let e : ℝ →+ Additive Circle :=
    { toFun := fun t => Additive.ofMul (Circle.exp t)
      map_zero' := Circle.exp_zero
      map_add' := Circle.exp_add }
  change Additive.toMul (e (∑ i, u i * (x i : ℝ))) = _
  rw [map_sum]
  change (∏ i, Circle.exp (u i * (x i : ℝ))) = _
  apply Finset.prod_congr rfl
  intro i _
  have h := e.map_nsmul (x i) (u i)
  rw [nsmul_eq_mul, mul_comm] at h
  exact h

private theorem poisson_power (b : ℝ≥0) (z : ℂ) :
    ∫ n, z ^ n ∂poissonMeasure b = Complex.exp ((b : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = (Real.exp (-(b : ℝ)) : ℂ) * ∑' n, ((b : ℂ) * z) ^ n / (n.factorial : ℂ) := by
      rw [← tsum_mul_left]
      congr with n
      rw [Complex.real_smul, mul_pow]
      push_cast
      ring
    _ = _ := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((b : ℂ) * z)).tsum_eq,
        ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring

private theorem continuous_circle_power (a : ℤ) :
    Continuous (fun z : Circle => (z : ℂ) ^ a) :=
  continuous_subtype_val.zpow₀ a (fun z => Or.inl (Circle.coe_ne_zero z))

private theorem circle_count_power {ι : Type} [Fintype ι] (u : ι → ℝ) (x : ι → ℕ) (a : ℤ) :
    (Circle.exp (∑ i, u i * (x i : ℝ)) : ℂ) ^ a =
      ∏ i, (((Circle.exp (u i) : Circle) : ℂ) ^ a) ^ x i := by
  rw [circle_exp_counts]
  change Circle.coeHom (∏ i, Circle.exp (u i) ^ x i) ^ a = _
  rw [map_prod, ← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, ← zpow_natCast, ← zpow_mul, mul_comm (_ : ℤ) a, zpow_mul, zpow_natCast]
  rfl

private theorem finiteJumpLaw_moment {ι : Type} [Fintype ι] (u : ι → ℝ) (b : ι → ℝ≥0)
    (a : ℤ) :
    fourierMoment (finiteJumpLaw u b) a =
      Complex.exp (∑ i, (b i : ℂ) * (((Circle.exp (u i) : Circle) : ℂ) ^ a - 1)) := by
  simp only [ShiftLimits.MomentsSpec.fourierMoment, finiteJumpLaw, ProbabilityMeasure.toMeasure_map]
  rw [integral_map Measurable.of_discrete.aemeasurable
    (continuous_circle_power a).measurable.aestronglyMeasurable]
  change (∫ x : ι → ℕ, (Circle.exp (∑ i, u i * (x i : ℝ)) : ℂ) ^ a
    ∂(Measure.pi fun i => poissonMeasure (b i))) = _
  simp_rw [circle_count_power]
  rw [integral_fintype_prod_eq_prod]
  simp_rw [poisson_power, Complex.exp_sum]

private theorem compoundPoisson_moment (b : ℝ≥0) (marks : ProbabilityMeasure Circle) (a : ℤ) :
    fourierMoment (compoundPoisson b marks) a =
      Complex.exp ((b : ℂ) * (fourierMoment marks a - 1)) := by
  simp only [ShiftLimits.MomentsSpec.fourierMoment, compoundPoisson, ProbabilityMeasure.toMeasure_map]
  rw [integral_map measurable_compoundProduct.aemeasurable
    (continuous_circle_power a).measurable.aestronglyMeasurable]
  let μ : Measure (ℕ → Circle) := Measure.infinitePi fun _ : ℕ => (marks : Measure Circle)
  let g : Circle → ℂ := fun z => (z : ℂ) ^ a
  have hg : Continuous g := continuous_circle_power a
  have hgn (z : Circle) : ‖g z‖ = 1 := by simp [g, norm_zpow]
  have hpoint (n : ℕ) (x : ℕ → Circle) :
      g (∏ j ∈ Finset.range n, x j) = ∏ j ∈ Finset.range n, g (x j) := by
    change (Circle.coeHom _ : ℂ) ^ a = _
    rw [map_prod, ← Finset.prod_zpow]
    rfl
  change ∫ x, (g ∘ fun x : ℕ × (ℕ → Circle) => ∏ j ∈ Finset.range x.1, x.2 j) x
    ∂(poissonMeasure b).prod μ = _
  rw [integral_prod _ (integrable_bounded _ (hg.measurable.comp measurable_compoundProduct) 1
    (fun x => (hgn _).le))]
  have hinner (n : ℕ) :
      ∫ x, g (∏ j ∈ Finset.range n, x j) ∂μ = (∫ z, g z ∂(marks : Measure Circle)) ^ n := by
    calc
      _ = ∫ x, ∏ i : Finset.range n, g (x i.val) ∂μ := integral_congr_ae
        (Eventually.of_forall fun x => (hpoint n x).trans
          ((Finset.range n).prod_coe_sort (fun i => g (x i))).symm)
      _ = ∫ x : Finset.range n → Circle, ∏ i, g (x i)
          ∂(Measure.pi fun _ : Finset.range n => (marks : Measure Circle)) :=
        integral_restrict_infinitePi (fun _ : ℕ => (marks : Measure Circle))
          (f := fun x : Finset.range n → Circle => ∏ i, g (x i))
          (Finset.measurable_prod _ (fun i _ => hg.measurable.comp
            (measurable_pi_apply i))).aestronglyMeasurable
      _ = _ := by rw [integral_fintype_prod_eq_pow]; simp
  change ∫ n, (∫ x, g (∏ j ∈ Finset.range n, x j) ∂μ) ∂poissonMeasure b = _
  conv_lhs => enter [2, n]; rw [hinner]
  exact poisson_power b _

private def readWindow (H : Finset ℤ) (x : MarkedPhaseSample) : WindowSample H :=
  (x.1, x.2.1, H.restrict x.2.2)

private theorem continuous_readWindow (H : Finset ℤ) : Continuous (readWindow H) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd.snd))

private def noiseWindow {ι : Type} [Fintype ι] (H : Finset ℤ) (u : ι → ℝ)
    (b : ι → ℝ≥0) : ProbabilityMeasure (H → Circle) :=
  (PoissonPrimesSpec.poissonVector H b).map (jumpWord H u)

private theorem noiseWindow_eq {ι : Type} [Fintype ι] (H : Finset ℤ) (u : ι → ℝ)
    (b : ι → ℝ≥0) :
    noiseWindow H u b = ProbabilityMeasure.pi (fun _ : H => finiteJumpLaw u b) := by
  apply (FourierTests.torusLaw_eq_iff_moments _ _).mpr
  intro T a
  let m : H → ℤ := fun h => if h ∈ T then a h else 0
  have hmon (x : H → Circle) :
      ShiftLimits.MomentsSpec.circleMonomial T a x = ∏ h : H, (x h : ℂ) ^ m h := by
    unfold ShiftLimits.MomentsSpec.circleMonomial
    calc
      _ = ∏ h ∈ T, (x h : ℂ) ^ m h := Finset.prod_congr rfl fun h hh => by simp [m, hh]
      _ = _ := Finset.prod_subset (Finset.subset_univ T) (fun h _ hh => by simp [m, hh])
  simp only [ShiftLimits.TorusTestsSpec.moment, hmon, noiseWindow,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
  rw [integral_fintype_prod_eq_prod (fun h : H => fun x : Circle => (x : ℂ) ^ m h)]
  let f : (ι × H → ℕ) → EuclideanSpace ℝ (ι × H) :=
    fun x => WithLp.toLp 2 (fun ih => (x ih : ℝ))
  let g : (H → Circle) → ℂ := fun x => ∏ h : H, (x h : ℂ) ^ m h
  have hg : Continuous g := continuous_finsetProd _ fun h _ =>
    (continuous_circle_power (m h)).comp (continuous_apply h)
  rw [integral_map (continuous_jumpWord H u).measurable.aemeasurable hg.measurable.aestronglyMeasurable]
  change (∫ x, (g ∘ jumpWord H u) x ∂((Measure.pi fun ih : ι × H => poissonMeasure (b ih.1)).map f)) =
    ∏ h : H, fourierMoment (finiteJumpLaw u b) (m h)
  rw [integral_map Measurable.of_discrete.aemeasurable
    (hg.comp (continuous_jumpWord H u)).measurable.aestronglyMeasurable]
  simp only [finiteJumpLaw_moment]
  let α := fun ih : ι × H => ((Circle.exp (u ih.1) : Circle) : ℂ) ^ m ih.2
  have he (x : ι × H → ℕ) :
      g (jumpWord H u (f x)) = ∏ ih : ι × H, α ih ^ x ih := by
    rw [Fintype.prod_prod_type_right]
    exact Finset.prod_congr rfl fun h _ => circle_count_power u (fun i => x (i, h)) (m h)
  change (∫ x, g (jumpWord H u (f x)) ∂(Measure.pi fun ih : ι × H => poissonMeasure (b ih.1))) = _
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun ih : ι × H => fun n : ℕ => α ih ^ n)]
  simp_rw [poisson_power, Complex.exp_sum]
  exact Fintype.prod_prod_type_right _

private def windowInput (H : Finset ℤ) (χ : ModelCharacter) (w : Phase)
    (x : ProfiniteInt × ((ℝ × Path Circle) × (H → Circle))) : WindowSample H :=
  (x.1, x.2.1.1, fun h => localFactorPath χ w x.1 h.val * x.2.1.2 h.val * x.2.2 h)

private theorem measurable_windowInput (H : Finset ℤ) (χ : ModelCharacter) (w : Phase) :
    Measurable (windowInput H χ w) := by
  refine measurable_fst.prodMk (measurable_snd.fst.fst.prodMk (Measurable.of_eval fun h => ?_))
  exact (((measurable_pi_apply h.val).comp
    ((ComplexShiftLimits.measurableLocalFactorPath χ w).comp measurable_fst)).mul
      ((measurable_pi_apply h.val).comp measurable_snd.fst.snd)).mul
        ((measurable_pi_apply h).comp measurable_snd.snd)

private def windowLaw (H : Finset ℤ) (χ : ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle) : ProbabilityMeasure (WindowSample H) :=
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  (R.prod ((polynomialPhasePositionLaw d β).prod
    (ProbabilityMeasure.pi fun _ : H => ρ))).map (windowInput H χ w)

private theorem windowLaw_model {ι : Type} [Fintype ι] (H : Finset ℤ) (χ : ModelCharacter)
    (w : Phase) (d : Positive) (β : ℝ) (u : ι → ℝ) (b : ι → ℝ≥0) :
    windowLaw H χ w d β (finiteJumpLaw u b) = modelWindow H χ w d β u b := by
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let P := polynomialPhasePositionLaw d β
  let Q := PoissonPrimesSpec.poissonVector H b
  have hj := (continuous_jumpWord H u).measurable
  unfold windowLaw modelWindow
  rw [← noiseWindow_eq]
  change (R.prod (P.prod (Q.map (jumpWord H u)))).map _ = (R.prod (P.prod Q)).map _
  have h₁ := ProbabilityMeasure.map_prod_map P Q measurable_id hj
  rw [probabilityMap_id] at h₁
  have h₂ := ProbabilityMeasure.map_prod_map R (P.prod Q) measurable_id (measurable_id.prodMap hj)
  rw [probabilityMap_id] at h₂
  rw [h₁, h₂, probability_map_comp _ (measurable_id.prodMap (measurable_id.prodMap hj))
      (measurable_windowInput H χ w)]
  rfl

private theorem windowLaw_powered (H : Finset ℤ) (χ : ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle) :
    (poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ).map (readWindow H) =
      windowLaw H χ w d β ρ := by
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let P := polynomialPhasePositionLaw d β
  have hm : (iid ρ).map H.restrict = ProbabilityMeasure.pi (fun _ : H => ρ) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.infinitePi_map_restrict (I := H) (fun _ : ℤ => (ρ : Measure Circle))
  simp only [PhaseModelSpec.poweredPhaseMarkedLaw, windowLaw]
  rw [probability_map_comp _ (ComplexShiftLimits.measurablePoweredPhaseSample χ w)
    (continuous_readWindow H).measurable, ← hm]
  change (R.prod (P.prod (iid ρ))).map _ = (R.prod (P.prod ((iid ρ).map H.restrict))).map _
  have h₁ := ProbabilityMeasure.map_prod_map P (iid ρ) measurable_id
    (H.measurable_restrict (X := fun _ : ℤ => Circle))
  rw [probabilityMap_id] at h₁
  have h₂ := ProbabilityMeasure.map_prod_map R (P.prod (iid ρ)) measurable_id
    (measurable_id.prodMap (H.measurable_restrict (X := fun _ : ℤ => Circle)))
  rw [probabilityMap_id] at h₂
  rw [h₁, h₂,
    probability_map_comp _ (measurable_id.prodMap (measurable_id.prodMap H.measurable_restrict))
      (measurable_windowInput H χ w)]
  rfl

private theorem continuous_windowLaw (H : Finset ℤ) (χ : ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) : Continuous (windowLaw H χ w d β) := by
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let P := polynomialPhasePositionLaw d β
  let D := fun z : ProfiniteInt => (z, fun h : H => localFactorPath χ w z h.val)
  have hD : Measurable D := measurable_id.prodMk (Measurable.of_eval fun h =>
    (measurable_pi_apply h.val).comp (ComplexShiftLimits.measurableLocalFactorPath χ w))
  let F := fun x : (ProfiniteInt × (H → Circle)) × ((ℝ × Path Circle) × (H → Circle)) =>
    (x.1.1, x.2.1.1, fun h : H => x.1.2 h * x.2.1.2 h.val * x.2.2 h)
  have hF : Continuous F := continuous_fst.fst.prodMk (continuous_snd.fst.fst.prodMk
    (continuous_pi fun h =>
      (((continuous_apply h).comp continuous_fst.snd).mul
        ((continuous_apply h.val).comp continuous_snd.fst.snd)).mul
          ((continuous_apply h).comp continuous_snd.snd)))
  let A : ProbabilityMeasure Circle →
      ProbabilityMeasure ((ProfiniteInt × (H → Circle)) × ((ℝ × Path Circle) × (H → Circle))) :=
    fun ρ => (R.map D).prod (P.prod (ProbabilityMeasure.pi fun _ : H => ρ))
  have hA : Continuous A :=
    ProbabilityMeasure.continuous_prod.comp (continuous_const.prodMk
      (ProbabilityMeasure.continuous_prod.comp (continuous_const.prodMk
        (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)))))
  have he : windowLaw H χ w d β = fun ρ => (A ρ).map F := by
    funext ρ
    unfold A windowLaw
    change (R.prod (P.prod (ProbabilityMeasure.pi fun _ : H => ρ))).map _ = _
    have hm := ProbabilityMeasure.map_prod_map R (P.prod (ProbabilityMeasure.pi fun _ : H => ρ))
      hD measurable_id
    rw [probabilityMap_id] at hm
    rw [hm, probability_map_comp _ (hD.prodMap measurable_id) hF.measurable]
    rfl
  rw [he]
  exact (ProbabilityMeasure.continuous_map hF).comp hA

private abbrev UnitInterval := Set.Icc (0 : ℝ) 1
private abbrev CompactSample := ProfiniteInt × UnitInterval × Path Circle
private abbrev CompactWindow (H : Finset ℤ) := ProfiniteInt × UnitInterval × (H → Circle)

private def clipPosition {W : Type*} (x : ProfiniteInt × ℝ × W) :
    ProfiniteInt × UnitInterval × W :=
  (x.1, Set.projIcc 0 1 (by norm_num) x.2.1, x.2.2)

private theorem continuous_clipPosition {W : Type*} [TopologicalSpace W] :
    Continuous (clipPosition (W := W)) :=
  continuous_fst.prodMk ((continuous_projIcc.comp continuous_snd.fst).prodMk continuous_snd.snd)

private def unclipPosition {W : Type*} (x : ProfiniteInt × UnitInterval × W) :
    ProfiniteInt × ℝ × W := (x.1, x.2.1.val, x.2.2)

private theorem continuous_unclipPosition {W : Type*} [TopologicalSpace W] :
    Continuous (unclipPosition (W := W)) := by unfold unclipPosition; fun_prop

private theorem unclip_clip {W : Type*} (x : ProfiniteInt × ℝ × W) (hx : x.2.1 ∈ Set.Icc 0 1) :
    unclipPosition (clipPosition x) = x := by
  simp [unclipPosition, clipPosition, Set.projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hx]

private def compactRead (H : Finset ℤ) (x : CompactSample) : CompactWindow H :=
  (x.1, x.2.1, H.restrict x.2.2)

private theorem continuous_compactRead (H : Finset ℤ) : Continuous (compactRead H) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd.snd))

private def windows (j : ℕ) : Finset ℤ := Finset.Icc (-(j : ℤ)) (j : ℤ)

private theorem windows_mono : Monotone windows := by
  intro j k hjk
  apply Finset.Icc_subset_Icc
  · exact neg_le_neg (by exact_mod_cast hjk)
  · exact_mod_cast hjk

private theorem mem_windows (h : ℤ) : h ∈ windows h.natAbs := by
  simp only [windows, Finset.mem_Icc, Int.natCast_natAbs]
  exact ⟨neg_abs_le h, le_abs_self h⟩

private def pad (H : Finset ℤ) (x : CompactWindow H) : CompactSample :=
  (x.1, x.2.1, fun h => if hh : h ∈ H then x.2.2 ⟨h, hh⟩ else 1)

private theorem continuous_pad (H : Finset ℤ) : Continuous (pad H) := by
  refine continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun h => ?_))
  by_cases hh : h ∈ H
  · simpa [pad, hh, Function.comp_def] using (continuous_apply (⟨h, hh⟩ : H)).comp continuous_snd.snd
  · simpa [pad, hh, Function.comp_def] using (continuous_const : Continuous (fun _ : CompactWindow H => (1 : Circle)))

private theorem tendsto_pad (x : CompactSample) :
    Tendsto (fun j => pad (windows j) (compactRead (windows j) x)) atTop (𝓝 x) := by
  refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr ?_))
  intro h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop h.natAbs] with j hj
  simp [compactRead, windows_mono hj (mem_windows h)]

private theorem tendsto_pad_law (μ : ProbabilityMeasure CompactSample) :
    Tendsto (fun j => (μ.map (compactRead (windows j))).map (pad (windows j))) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro g
  have he (j : ℕ) :
      ∫ x, g x ∂((μ.map (compactRead (windows j))).map (pad (windows j)) : Measure _) =
        ∫ x, g (pad (windows j) (compactRead (windows j) x)) ∂(μ : Measure _) := by
    rw [probability_map_comp _ (continuous_compactRead _).measurable (continuous_pad _).measurable,
      ProbabilityMeasure.toMeasure_map, integral_map
        ((continuous_pad _).comp (continuous_compactRead _)).measurable.aemeasurable
        g.continuous.measurable.aestronglyMeasurable]
    rfl
  simp_rw [he]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun j => (g.continuous.comp ((continuous_pad _).comp (continuous_compactRead _))).measurable.aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun x => g.norm_coe_le_norm _)
    (Eventually.of_forall fun x => g.continuous.continuousAt.tendsto.comp (tendsto_pad x))

private theorem tendsto_of_compactWindows (μ : ℕ → ProbabilityMeasure CompactSample)
    (ν : ProbabilityMeasure CompactSample)
    (h : ∀ k, Tendsto (fun j => (μ j).map (compactRead (windows k))) atTop
      (𝓝 (ν.map (compactRead (windows k))))) :
    Tendsto μ atTop (𝓝 ν) := by
  let W := fun a : ProbabilityMeasure CompactSample => fun k : ℕ =>
    a.map (compactRead (windows k))
  have hW : Continuous W :=
    continuous_pi fun k => ProbabilityMeasure.continuous_map (continuous_compactRead (windows k))
  have hWi : Function.Injective W := by
    intro a b hab
    apply tendsto_nhds_unique (tendsto_pad_law a)
    convert tendsto_pad_law b using 1
    funext j
    rw [show a.map (compactRead (windows j)) = b.map (compactRead (windows j)) from
      congrFun hab j]
  exact (hW.isClosedEmbedding hWi).tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr h)

private theorem ae_prefix (N : Positive) :
    ∀ᵐ n ∂(uniformPrefix N : Measure ℕ), n ∈ Finset.Icc 1 (N : ℕ) := by
  change ∀ᵐ n ∂(uniformOn (Set.Icc 1 (N : ℕ))), n ∈ Finset.Icc 1 (N : ℕ)
  apply (ProbabilityTheory.ae_cond_mem (μ := Measure.count) measurableSet_Icc).mono
  intro n hn
  exact Finset.mem_Icc.mpr hn

private theorem prefix_position (N : Positive) {n : ℕ} (hn : n ∈ Finset.Icc 1 (N : ℕ)) :
    (n : ℝ) / (N : ℕ) ∈ Set.Icc 0 1 := by
  refine ⟨by positivity, (div_le_one (by exact_mod_cast N.pos)).mpr ?_⟩
  exact_mod_cast (Finset.mem_Icc.mp hn).2

private theorem empirical_position (F : Phase) (N : Positive) :
    ∀ᵐ x ∂(markedEmpiricalLaw F.circleExtend N : Measure MarkedPhaseSample), x.2.1 ∈ Set.Icc 0 1 := by
  simp only [ShiftSpec.markedEmpiricalLaw, ProbabilityMeasure.toMeasure_map]
  rw [ae_map_iff (measurable_of_countable _).aemeasurable
      (measurableSet_Icc.preimage measurable_snd.fst)]
  exact (ae_prefix N).mono fun n hn => prefix_position N hn

private theorem model_position (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) :
    ∀ᵐ x ∂(poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ :
      Measure MarkedPhaseSample), x.2.1 ∈ Set.Icc 0 1 := by
  have hU : ∀ᵐ x ∂(PolynomialSpec.unitIntervalUniform : Measure ℝ), x ∈ Set.Icc 0 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hP : ∀ᵐ x ∂(polynomialPhasePositionLaw d β : Measure (ℝ × Path Circle)),
      x.1 ∈ Set.Icc 0 1 := by
    simp only [PolynomialSpec.polynomialPhasePositionLaw, ProbabilityMeasure.toMeasure_map]
    have hf : Measurable (fun x : ℝ × (Fin (d : ℕ) → ℝ) =>
        (x.1, PolynomialSpec.polynomialPhasePath d β x.1 x.2)) := by
      unfold PolynomialSpec.polynomialPhasePath PolynomialSpec.leadingPhaseCoefficient
      exact measurable_fst.prodMk (Measurable.of_eval fun _ => by fun_prop)
    rw [ae_map_iff hf.aemeasurable (measurableSet_Icc.preimage measurable_fst)]
    exact Measure.quasiMeasurePreserving_fst.ae hU
  simp only [PhaseModelSpec.poweredPhaseMarkedLaw, ProbabilityMeasure.toMeasure_map]
  rw [ae_map_iff (ComplexShiftLimits.measurablePoweredPhaseSample χ w).aemeasurable
      (measurableSet_Icc.preimage measurable_snd.fst)]
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hP)

private theorem unclip_clip_law (μ : ProbabilityMeasure MarkedPhaseSample)
    (hμ : ∀ᵐ x ∂(μ : Measure MarkedPhaseSample), x.2.1 ∈ Set.Icc 0 1) :
    (μ.map clipPosition).map unclipPosition = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [probability_map_comp _ continuous_clipPosition.measurable continuous_unclipPosition.measurable]
  exact (Measure.map_congr (hμ.mono fun x hx => unclip_clip x hx)).trans Measure.map_id

private theorem prefix_agreement {F G : Phase} {B : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ B → F p = G p) (n : ℕ) (hn : n ≤ B) : F n = G n := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp => exact h p hp hn
  | mul m n hm hi =>
    rcases m.eq_zero_or_pos with rfl | hmpos
    · simp
    rcases n.eq_zero_or_pos with rfl | hnpos
    · simp
    rw [F.map_mul hmpos hnpos, G.map_mul hmpos hnpos, hm (by nlinarith), hi (by nlinarith)]

private theorem stage_for_noise_closure (ρ : ProbabilityMeasure Circle)
    (hρ : ρ ∈ closure finiteJumpNoise) (χ : ModelCharacter) (w : Phase) (hw : AdmissiblePhase w)
    (d : Positive) (β : ℝ) (H : Finset ℤ) (s : ℕ)
    (test : Fin s → BoundedContinuousFunction (WindowSample H) ℂ)
    (ε : ℝ) (hε : 0 < ε) (B : ℕ) (old : ℕ → Circle) (S : Set Positive)
    (hS : ∀ B : ℕ, ∃ N ∈ S, B < (N : ℕ)) :
    ∃ (N : Positive) (F : Phase), N ∈ S ∧ B < (N : ℕ) ∧
      (∀ p : ℕ, p.Prime → p ≤ B → F p = old p) ∧
      ∀ i, ‖(∫ n, test i (windowSample H N F n) ∂(uniformPrefix N : Measure ℕ)) -
        ∫ x, test i x ∂(windowLaw H χ w d β ρ : Measure _)‖ < ε := by
  obtain ⟨ρs, hm, ht⟩ := mem_closure_iff_seq_limit.mp hρ
  have ht' := (continuous_windowLaw H χ w d β).continuousAt.tendsto.comp ht
  have hclose : ∀ᶠ j in atTop, ∀ i : Fin s,
      ‖(∫ x, test i x ∂(windowLaw H χ w d β (ρs j) : Measure _)) -
        ∫ x, test i x ∂(windowLaw H χ w d β ρ : Measure _)‖ < ε / 2 := by
    apply eventually_all.mpr
    intro i
    simpa only [dist_eq_norm, Function.comp_apply] using
      (Metric.tendsto_nhds.mp
        ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht' (test i)) _
        (half_pos hε))
  obtain ⟨j, hj⟩ := hclose.exists
  obtain ⟨k, u, b, hb⟩ := hm j
  obtain ⟨groups, L, N₀, _, _, _, _, _, hstage⟩ :=
    jumpStage u b χ w hw d β B 0 old H s test (ε / 2) (half_pos hε)
  obtain ⟨N, hN, hNbig⟩ := hS (max B (N₀ : ℕ))
  have hNB := (le_max_left B (N₀ : ℕ)).trans_lt hNbig
  obtain ⟨t, _, _, hf⟩ := hstage N ((le_max_right B (N₀ : ℕ)).trans hNbig.le)
  obtain ⟨F, hF, _, _, htest⟩ := hf (fun _ => 1)
  refine ⟨N, F, hN, hNB, hF, fun i => ?_⟩
  have h := hj i
  rw [hb, windowLaw_model] at h
  have hi := htest i
  rw [← dist_eq_norm] at h hi ⊢
  exact (dist_triangle _ _ _).trans_lt (by linarith)

private def compactRestrict {H K : Finset ℤ} (h : H ⊆ K) (x : CompactWindow K) :
    CompactWindow H :=
  (x.1, x.2.1, fun i : H => x.2.2 ⟨i.val, h i.property⟩)

private theorem continuous_compactRestrict {H K : Finset ℤ} (h : H ⊆ K) :
    Continuous (compactRestrict h) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_pi fun i : H => (continuous_apply (⟨i.val, h i.property⟩ : K)).comp continuous_snd.snd))

private theorem integral_window_empirical (N : Positive) (F : Phase) (H : Finset ℤ)
    (g : BoundedContinuousFunction (CompactWindow H) ℂ) :
    ∫ x, g x ∂(((markedEmpiricalLaw F.circleExtend N).map clipPosition).map (compactRead H) :
      Measure (CompactWindow H)) =
    ∫ n, g (clipPosition (windowSample H N F n)) ∂(uniformPrefix N : Measure ℕ) := by
  let f : ℕ → MarkedPhaseSample := fun n => ((n : ProfiniteInt), (n : ℝ) / (N : ℕ),
    fun h => F.circleExtend ((n : ℤ) + h))
  change (∫ x, g x ∂(((((uniformPrefix N).map f).map clipPosition).map (compactRead H)) :
    Measure (CompactWindow H))) = _
  rw [probability_map_comp _ (measurable_of_countable f) continuous_clipPosition.measurable,
    probability_map_comp _ (continuous_clipPosition.measurable.comp (measurable_of_countable f))
      (continuous_compactRead H).measurable]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map ((continuous_compactRead H).measurable.comp
    (continuous_clipPosition.measurable.comp (measurable_of_countable f))).aemeasurable
    g.continuous.measurable.aestronglyMeasurable]
  rfl

private theorem integral_window_model (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) (H : Finset ℤ)
    (g : BoundedContinuousFunction (CompactWindow H) ℂ) :
    ∫ x, g x ∂((((poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ).map
      clipPosition).map (compactRead H)) : Measure (CompactWindow H)) =
    ∫ x, g (clipPosition x) ∂(windowLaw H χ w d β ρ : Measure _) := by
  let μ := poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ
  change (∫ x, g x ∂((μ.map clipPosition).map (compactRead H) : Measure _)) = _
  rw [probability_map_comp _ continuous_clipPosition.measurable (continuous_compactRead H).measurable]
  change (∫ x, g x ∂(μ.map (clipPosition ∘ readWindow H) : Measure _)) = _
  rw [← probability_map_comp _ (continuous_readWindow H).measurable continuous_clipPosition.measurable]
  change (∫ x, g x ∂(((poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ).map
    (readWindow H)).map clipPosition : Measure _)) = _
  rw [windowLaw_powered]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map continuous_clipPosition.measurable.aemeasurable
    g.continuous.measurable.aestronglyMeasurable]

private theorem integral_test_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) (g f : BoundedContinuousFunction X ℂ) :
    ‖(∫ x, g x ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)‖ ≤ ‖g - f‖ := by
  rw [← integral_sub (integrable_bounded _ g.continuous.measurable _ g.norm_coe_le_norm)
    (integrable_bounded _ f.continuous.measurable _ f.norm_coe_le_norm)]
  simpa using (norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
    (Eventually.of_forall (g - f).norm_coe_le_norm))

private theorem tendsto_of_dense_tests {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X]
    (g : ℕ → C(X, ℂ)) (hg : DenseRange g) (μ : ℕ → ProbabilityMeasure X)
    (ν : ProbabilityMeasure X)
    (ht : ∀ k, Tendsto (fun j => ∫ x, g k x ∂(μ j : Measure X)) atTop
      (𝓝 (∫ x, g k x ∂(ν : Measure X)))) :
    Tendsto μ atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hg f.toContinuousMap (ε / 3) (by positivity)
  let G := BoundedContinuousFunction.mkOfCompact (g k)
  have hdist : ‖G - f‖ < ε / 3 := by
    rw [← dist_eq_norm, ← BoundedContinuousFunction.dist_toContinuousMap]
    exact (dist_comm _ _).trans_lt hk
  filter_upwards [Metric.tendsto_nhds.mp (ht k) (ε / 3) (by positivity)] with j hj
  have h₁ := integral_test_bound (μ j) G f
  have h₂ := integral_test_bound ν G f
  rw [← dist_eq_norm] at h₁ h₂
  change dist (∫ x, G x ∂(μ j : Measure X)) (∫ x, G x ∂(ν : Measure X)) < ε / 3 at hj
  have h := dist_triangle4
    (∫ x, f x ∂(μ j : Measure X)) (∫ x, G x ∂(μ j : Measure X))
    (∫ x, G x ∂(ν : Measure X)) (∫ x, f x ∂(ν : Measure X))
  rw [dist_comm] at h₁
  linarith


private theorem realize_powered (ρ : ProbabilityMeasure Circle)
    (hρ : ρ ∈ closure finiteJumpNoise) (χ : ModelCharacter) (w : Phase) (hw : AdmissiblePhase w)
    (d : Positive) (β : ℝ) (B₀ : ℕ) (old : ℕ → Circle) (S : Set Positive)
    (hS : ∀ B : ℕ, ∃ N ∈ S, B < (N : ℕ)) :
    ∃ (F : Phase) (N : ℕ → Positive), (∀ p : ℕ, p.Prime → p ≤ B₀ → F p = old p) ∧
      (∀ j, N j ∈ S) ∧ StrictMono N ∧
      ShiftSpec.IsMarkedShiftLimitAlong (fun _ => F.circleExtend) N
        (poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ) := by
  classical
  have hdense (k : ℕ) : ∃ g : ℕ → C(CompactWindow (windows k), ℂ), DenseRange g :=
    TopologicalSpace.exists_dense_seq _
  choose g hg using hdense
  let J := fun j => Fin (j + 1) × Fin (j + 1)
  let e := fun j => Fintype.equivFin (J j)
  let G := fun k l => BoundedContinuousFunction.mkOfCompact (g k l)
  let test (j : ℕ) (i : J j) : BoundedContinuousFunction (WindowSample (windows j)) ℂ :=
    (G i.1.val i.2.val).compContinuous
      ⟨compactRestrict (windows_mono (by omega : i.1.val ≤ j)) ∘ clipPosition,
        (continuous_compactRestrict _).comp continuous_clipPosition⟩
  let err (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let μ := poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ
  have hstep (j : ℕ) (B : ℕ) (v : Phase) :
      ∃ (N : Positive) (F : Phase), N ∈ S ∧ B < (N : ℕ) ∧
        (∀ p : ℕ, p.Prime → p ≤ B → F p = v p) ∧
        ∀ i : J j, ‖(∫ n, test j i (windowSample (windows j) N F n) ∂(uniformPrefix N : Measure ℕ)) -
          ∫ x, test j i x ∂(windowLaw (windows j) χ w d β ρ : Measure _)‖ < err j := by
    obtain ⟨N, F, hN, hB, hF, ht⟩ := stage_for_noise_closure ρ hρ χ w hw d β
      (windows j) _ (test j ∘ (e j).symm) (err j) (by dsimp [err]; positivity) B v S hS
    exact ⟨N, F, hN, hB, hF, fun i => by simpa using ht (e j i)⟩
  choose nextCut nextPhase hnextS hnextB hnextF hnextT using hstep
  let seq : ℕ → Positive × Phase := fun j =>
    Nat.rec (⟨B₀ + 1, by omega⟩, ofPrimeValues old)
      (fun k x => (nextCut k ((x.1 : ℕ) + k) x.2, nextPhase k ((x.1 : ℕ) + k) x.2)) j
  let B (j : ℕ) := ((seq j).1 : ℕ) + j
  let N (j : ℕ) := (seq (j + 1)).1
  have hBstep (j : ℕ) : B j < ((seq (j + 1)).1 : ℕ) :=
    hnextB j (B j) (seq j).2
  have hBN : Monotone B := monotone_nat_of_le_succ fun j => by
    have h := hBstep j
    dsimp [B] at *
    omega
  have hpersist (j k p : ℕ) (hjk : j ≤ k) (hp : p.Prime) (hpB : p ≤ B j) :
      (seq k).2 p = (seq j).2 p := by
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk ih =>
      exact (hnextF k (B k) (seq k).2 p hp (hpB.trans (hBN hjk))).trans ih
  let F := ofPrimeValues (fun p => (seq p).2 p)
  have hF (j p : ℕ) (hp : p.Prime) (hpB : p ≤ B j) : F p = (seq j).2 p := by
    rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
    rcases le_total j p with hjp | hpj
    · exact hpersist j p p hjp hp hpB
    · exact (hpersist p j p hpj hp (Nat.le_add_left p _)).symm
  have hN : StrictMono N := strictMono_nat_of_lt_succ (fun j => by
    have h := hBstep (j + 1)
    change (N j : ℕ) < (N (j + 1) : ℕ)
    exact (Nat.le_add_right _ _).trans_lt h)
  refine ⟨F, N, fun p hp hpB => ?_, fun j => hnextS j (B j) (seq j).2, hN,
    hN.tendsto_atTop, ?_⟩
  · exact (hF 0 p hp (by simpa [B, seq] using hpB.trans (Nat.le_succ B₀))).trans
      (ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp)
  let M (j : ℕ) := (markedEmpiricalLaw F.circleExtend (N j)).map clipPosition
  have hlim : Tendsto M atTop (𝓝 (μ.map clipPosition)) := by
    apply tendsto_of_compactWindows
    intro k
    apply tendsto_of_dense_tests (g k) (hg k)
    intro l
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have herr : Tendsto err atTop (𝓝 0) := by
      simpa [err, Nat.cast_add, Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop l,
      Metric.tendsto_nhds.mp herr ε hε] with j hjk hjl herrj
    let i : J j := (⟨k, by omega⟩, ⟨l, by omega⟩)
    have ht := hnextT j (B j) (seq j).2 i
    change ‖(∫ n, test j i (windowSample (windows j) (N j) (seq (j + 1)).2 n)
      ∂(uniformPrefix (N j) : Measure ℕ)) -
        ∫ x, test j i x ∂(windowLaw (windows j) χ w d β ρ : Measure _)‖ < err j at ht
    have hsample : ∀ᵐ n ∂(uniformPrefix (N j) : Measure ℕ),
        windowSample (windows j) (N j) F n =
          windowSample (windows j) (N j) (seq (j + 1)).2 n := by
      filter_upwards [ae_prefix (N j)] with n hn
      unfold windowSample
      congr 2
      funext h
      apply prefix_agreement (hF (j + 1)) _
      have hj := (Finset.mem_Icc.mp h.property).2
      have hn' := (Finset.mem_Icc.mp hn).2
      change ((n : ℤ) + h.val).toNat ≤ (N j : ℕ) + (j + 1)
      omega
    have he₁ : (∫ n, test j i (windowSample (windows j) (N j) (seq (j + 1)).2 n)
      ∂(uniformPrefix (N j) : Measure ℕ)) = ∫ x, g k l x
        ∂((M j).map (compactRead (windows k)) : Measure _) := by
      -- Both tests read the same smaller window. Future prime choices
      -- agree throughout the larger window, including its right endpoint.
      change _ = ∫ x, G k l x ∂((((markedEmpiricalLaw F.circleExtend (N j)).map
        clipPosition).map (compactRead (windows k))) : Measure _)
      rw [integral_window_empirical (N j) F (windows k) (G k l)]
      apply integral_congr_ae
      filter_upwards [hsample] with n hn
      rw [← hn]
      rfl
    have he₂ : (∫ x, test j i x ∂(windowLaw (windows j) χ w d β ρ : Measure _)) =
        ∫ x, g k l x ∂((μ.map clipPosition).map (compactRead (windows k)) : Measure _) := by
      change _ = ∫ x, G k l x ∂((μ.map clipPosition).map (compactRead (windows k)) : Measure _)
      rw [integral_window_model, ← windowLaw_powered, ← windowLaw_powered]
      simp only [ProbabilityMeasure.toMeasure_map]
      exact (integral_map (continuous_readWindow (windows j)).measurable.aemeasurable
        (test j i).continuous.measurable.aestronglyMeasurable).trans
        (integral_map (continuous_readWindow (windows k)).measurable.aemeasurable
          ((G k l).continuous.comp continuous_clipPosition).measurable.aestronglyMeasurable).symm
    rw [he₁, he₂] at ht
    rw [dist_eq_norm] at herrj ⊢
    have hnonneg : 0 ≤ err j := by dsimp [err]; positivity
    exact ht.trans (by simpa [abs_of_nonneg hnonneg] using herrj)
  have hfull := (ProbabilityMeasure.continuous_map
    (continuous_unclipPosition (W := Path Circle))).continuousAt.tendsto.comp hlim
  have he (j : ℕ) : (M j).map unclipPosition = markedEmpiricalLaw F.circleExtend (N j) :=
    unclip_clip_law _ (empirical_position F (N j))
  change Tendsto (fun j => (M j).map unclipPosition) atTop
    (𝓝 ((μ.map clipPosition).map unclipPosition)) at hfull
  rw [unclip_clip_law _ (model_position χ w d β ρ)] at hfull
  simpa only [he] using hfull

theorem finiteJumpRealization : finiteJumpRealizationStatement := by
  intro ρ hρ r d β χ w hw B₀ old S hS
  obtain ⟨F, N, hF, hNS, hN, hlim⟩ :=
    realize_powered ρ hρ χ w hw d β B₀ (fun p => old p ^ (r : ℕ)) S hS
  let T := ((Finset.Icc 1 B₀).filter Nat.Prime).attach
  let S₀ : Finset Nat.Primes := T.map
    { toFun := fun (p : ((Finset.Icc 1 B₀).filter Nat.Prime : Finset ℕ)) =>
        (⟨p.val, (Finset.mem_filter.mp p.property).2⟩ : Nat.Primes)
      inj' := fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h) }
  have hS₀ (p : Nat.Primes) : p ∈ S₀ ↔ p.val ≤ B₀ := by
    constructor
    · intro hp
      obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hp
      exact (congrArg (fun p : Nat.Primes => p.val) hq).symm.le.trans
        (Finset.mem_Icc.mp (Finset.mem_filter.mp q.property).1).2
    · intro hp
      exact Finset.mem_map.mpr ⟨⟨p.val, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨p.property.one_le, hp⟩, p.property⟩⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨f, hf, hlift⟩ := prescribedPrimeLift r F S₀ (fun p => old p.val.val)
    (fun p => (hF p.val.val p.val.property ((hS₀ _).mp p.property)).symm)
  exact ⟨f, N, fun p hp hpB => hf ⟨⟨p, hp⟩, (hS₀ _).mpr hpB⟩, hNS, hN,
    hlift.2 N _ hlim⟩

private theorem fourier_tendsto {a : ℕ → ProbabilityMeasure Circle}
    {b : ProbabilityMeasure Circle} (h : ∀ k, Tendsto (fun n => fourierMoment (a n) k) atTop
      (𝓝 (fourierMoment b k))) : Tendsto a atTop (𝓝 b) := by
  let f := fun μ : ProbabilityMeasure Circle => fun k : ℤ => fourierMoment μ k
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    let g : BoundedContinuousFunction Circle ℂ :=
      BoundedContinuousFunction.mkOfCompact ⟨_, continuous_circle_power k⟩
    apply continuous_iff_continuousAt.mpr
    intro μ
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      tendsto_id g
  have hfi : Function.Injective f := fun x y hxy =>
    (ShiftLimits.circleLaw_eq_iff_fourierMoments x y).mpr (congrFun hxy)
  exact (hf.isClosedEmbedding hfi).tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr h)

private theorem cell_moment {k : ℕ} (marks : ProbabilityMeasure Circle)
    (cell : Circle → Fin k) (hc : Measurable cell) (z : Fin k → Circle) (a : ℤ) :
    ∫ x, (z (cell x) : ℂ) ^ a ∂(marks : Measure Circle) =
      ∑ i, (((marks : Measure Circle).map cell {i}).toReal : ℂ) * (z i : ℂ) ^ a := by
  let m := (marks : Measure Circle).map cell
  have hm : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  let g := fun i : Fin k => (z i : ℂ) ^ a
  have hg : Measurable g := Measurable.of_discrete
  rw [← integral_map hc.aemeasurable hg.aestronglyMeasurable,
    integral_fintype (integrable_bounded _ hg 1 (fun x => by simp [g, norm_zpow]))]
  simp [g, measureReal_def, Complex.real_smul]

theorem compoundPoissonApproximation : compoundPoissonApproximationStatement := by
  classical
  rintro ρ ⟨rate, marks, rfl⟩
  obtain ⟨k, cell, hc, _, hdiam⟩ := CompactTests.refiningBorelPartitions Circle
  let z (n : ℕ) (i : Fin (k n)) : Circle :=
    if h : ∃ x, cell n x = i then Classical.choose h else 1
  have hz (n : ℕ) (x : Circle) : cell n (z n (cell n x)) = cell n x := by
    unfold z
    rw [dite_eq_left (show ∃ y, cell n y = cell n x from ⟨x, rfl⟩)]
    exact Classical.choose_spec (show ∃ y, cell n y = cell n x from ⟨x, rfl⟩)
  have hzlim (x : Circle) : Tendsto (fun n => z n (cell n x)) atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    have hpos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    exact (hdiam n _ _ (hz n x)).trans (by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hn)
  let u (n : ℕ) (i : Fin (k n)) := (z n i : ℂ).arg
  let rateAt (n : ℕ) (i : Fin (k n)) : ℝ≥0 :=
    rate * ((marks : Measure Circle).map (cell n) {i}).toNNReal
  let ν (n : ℕ) := finiteJumpLaw (u n) (rateAt n)
  refine seqClosure_subset_closure ⟨ν, (fun n => ⟨k n, u n, rateAt n, rfl⟩), ?_⟩
  apply fourier_tendsto
  intro a
  have he (n : ℕ) :
      fourierMoment (ν n) a = Complex.exp ((rate : ℂ) *
        ((∫ x, (z n (cell n x) : ℂ) ^ a ∂(marks : Measure Circle)) - 1)) := by
    rw [finiteJumpLaw_moment, cell_moment marks (cell n) (hc n) (z n)]
    have hsum : ∑ i : Fin (k n), (((marks : Measure Circle).map (cell n) {i}).toReal : ℂ) = 1 := by
      let m := (marks : Measure Circle).map (cell n)
      have hm : IsProbabilityMeasure m :=
        (Measure.isProbabilityMeasure_map_iff (hc n).aemeasurable).2 inferInstance
      have h := integral_fintype (μ := m) (integrable_const (1 : ℂ))
      simpa [m, Complex.real_smul, measureReal_def] using h.symm
    congr 1
    simp only [u, Circle.exp_arg, rateAt, NNReal.coe_mul, Complex.ofReal_mul]
    change ∑ i, ((rate : ℂ) * (((marks : Measure Circle).map (cell n) {i}).toReal : ℂ)) *
      ((z n i : ℂ) ^ a - 1) = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hsum]
  simp_rw [he, compoundPoisson_moment]
  have ht := tendsto_integral_of_dominated_convergence (μ := (marks : Measure Circle))
    (F := fun n x => (z n (cell n x) : ℂ) ^ a) (fun _ => (1 : ℝ))
    (fun n => ((continuous_circle_power a).measurable.comp
      ((Measurable.of_discrete : Measurable (z n)).comp (hc n))).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => by simp [norm_zpow])
    (Eventually.of_forall fun x =>
      (continuous_circle_power a).continuousAt.tendsto.comp (hzlim x))
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (ht.sub_const 1))

private theorem moving_rotation (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) (c : Circle) :
    poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) (NoiseSpec.rotateLaw c ρ) =
      poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ := by
  let R : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let P := polynomialPhasePositionLaw d β
  let G := iid ρ
  let A : Path Circle → Path Circle := fun x h => c * x h
  have hA : Measurable A := Measurable.of_eval fun h => measurable_const.mul (measurable_pi_apply h)
  have hiid : iid (NoiseSpec.rotateLaw c ρ) = G.map A := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.infinitePi_map_pi (fun _ : ℤ => (ρ : Measure Circle))
      (f := fun _ : ℤ => fun z : Circle => c * z)
      (fun _ => measurable_const.mul measurable_id)).symm
  let read := fun x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
    (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)
  have hr : Measurable read := ComplexShiftLimits.measurablePoweredPhaseSample χ w
  change (R.prod (P.prod (iid (NoiseSpec.rotateLaw c ρ)))).map read = (R.prod (P.prod G)).map read
  rw [hiid]
  have h₁ := ProbabilityMeasure.map_prod_map P G measurable_id hA
  rw [probabilityMap_id] at h₁
  have h₂ := ProbabilityMeasure.map_prod_map R (P.prod G) measurable_id (measurable_id.prodMap hA)
  rw [probabilityMap_id] at h₂
  let V := rotateBackground c
  have hV : Measurable V := measurable_rotateBackground c
  have h₃ := ProbabilityMeasure.map_prod_map P G hV measurable_id
  rw [probabilityMap_id] at h₃
  have h₄ := ProbabilityMeasure.map_prod_map R (P.prod G) measurable_id (hV.prodMap measurable_id)
  rw [probabilityMap_id] at h₄
  have he : read ∘ Prod.map id (Prod.map id A) = read ∘ Prod.map id (Prod.map V id) := by
    funext x
    change (x.1, x.2.1.1, fun h =>
        localFactorPath χ w x.1 h * x.2.1.2 h * (c * x.2.2 h)) =
      (x.1, x.2.1.1, fun h => localFactorPath χ w x.1 h * (c * x.2.1.2 h) * x.2.2 h)
    apply congrArg (fun F : Path Circle => (x.1, x.2.1.1, F))
    funext h
    ac_rfl
  rw [h₁, h₂, probability_map_comp _ (measurable_id.prodMap (measurable_id.prodMap hA)) hr,
    he, ← probability_map_comp _ (measurable_id.prodMap (hV.prodMap measurable_id)) hr,
    ← h₄, ← h₃, polynomial_rotation]

theorem jumpRealization : jumpRealizationStatement := by
  intro ρ hρ c
  have h := (closure_minimal compoundPoissonApproximation isClosed_closure) hρ
  have hx := finiteJumpRealization ρ h
  intro r d β χ w hw B₀ old S hS
  have hr := hx r d β χ w hw B₀ old S hS
  simpa only [PhaseModelSpec.phaseModelMarkedLaw, moving_rotation] using hr

end
end ComplexShiftLimits
