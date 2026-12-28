import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_TESTS
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.StrongIntegral
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_QC_DEF
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.QuasiconvexTest
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.CaratheodoryIntegrands
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal Topology ContDiff
open VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)
open VariationalNotes.Sobolev.QuasiconvexTest (smooth_sobolev_class)
namespace FourVolumeAnalysis.AN17
open private strong_aux from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.StrongIntegral

theorem strong_continuous.{u} : TestsSpecs.strong_continuous.{u} :=
  @integral_tendsto_of_strong.{u}

theorem strong_upper.{u} : TestsSpecs.strong_upper.{u} :=
  @integral_limsup_le_of_strong.{u}

variable {m n : ℕ} {U : Opens (Domain n)} {p : Exponent} {C : ℝ} {f : Gradient m n → ℝ}

theorem unitCube_volume (n : ℕ) : volume (unitCube n : Set (Domain n)) = 1 := by
  let s := Set.univ.pi (fun _ : Fin n => Ioo (0 : ℝ) 1)
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have he : (unitCube n : Set (Domain n)) = WithLp.ofLp ⁻¹' s := by
    ext x
    simp [unitCube, s, Set.mem_pi]
  rw [he, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hs.nullMeasurableSet]
  simp [s, volume_pi_pi, Real.volume_Ioo]

theorem unitCube_bounded (n : ℕ) : Bornology.IsBounded (unitCube n : Set (Domain n)) := by
  apply (Metric.isBounded_iff_subset_ball 0).mpr
  refine ⟨Real.sqrt (∑ _ : Fin n, (1:ℝ)^2) + 1, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  apply lt_add_of_le_of_pos _ zero_lt_one
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have hi : x i ∈ Ioo (0:ℝ) 1 := mem_iInter.mp hx i
  rw [Real.norm_of_nonneg hi.1.le]
  exact pow_le_pow_left₀ hi.1.le hi.2.le _

private def excess (f : Gradient m n → ℝ) (A : Gradient m n)
    (φ : Domain n → State m) (x : Domain n) :=
  f (A + classicalGradient φ x) - f A

private lemma excess_integral (A : Gradient m n) (φ : VectorTest U m)
    [IsFiniteMeasure (domainMeasure U)]
    (hi : Integrable (fun x => f (A + classicalGradient φ x)) (domainMeasure U)) :
    (∫ x, excess f A φ x) = (∫ x, f (A + classicalGradient φ x) ∂domainMeasure U)
      - volume.real (U : Set (Domain n)) * f A := by
  have h : ∀ x ∉ (U : Set (Domain n)), excess f A φ x = 0 := by
    intro x hx
    have he : classicalGradient φ x = 0 := by
      apply PiLp.ext
      intro ij
      have hn : x ∉ tsupport (fun y => φ y ij.1) := by
        intro h
        apply hx
        apply φ.tsupport_subset
        refine closure_mono (s := Function.support (fun y => φ y ij.1)) ?_ h
        intro y hy e
        apply hy
        simp [e]
      simp [classicalGradient, fderiv_of_notMem_tsupport ℝ hn]
    simp [excess, he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h]
  unfold excess
  rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul]
  simp [Measure.real, domainMeasure]

private lemma transfer (A : Gradient m n) (φ : VectorTest U m)
    (hu : Bornology.IsBounded (U : Set (Domain n)))
    (hq : ∀ ψ : VectorTest (unitCube n) m, 0 ≤ ∫ x, excess f A ψ x) :
    0 ≤ ∫ x, excess f A φ x := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Domain n)).mp hu
  obtain ⟨b, h⟩ := exists_gt (max 0 r)
  obtain ⟨hb, hbr⟩ := max_lt_iff.mp h
  let a : Domain n := WithLp.toLp 2 fun _ => -b
  let R := 2*b
  have hR : 0 < R := by unfold R; positivity
  let T : Domain n → Domain n := fun x => R • x + a
  have ht : ContDiff ℝ (⊤ : ℕ∞) T := by unfold T; fun_prop
  let ψ : VectorTest (unitCube n) m :=
    ⟨fun x => R⁻¹ • φ (T x), (φ.contDiff.comp ht).const_smul _,
      (φ.hasCompactSupport.comp_homeomorph
        ((Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addRight a))).smul_left
          (f := fun _ => R⁻¹), by
      intro x hx
      have hy := φ.tsupport_subset (tsupport_comp_subset_preimage φ ht.continuous
        (tsupport_smul_subset_right (fun _ => R⁻¹) (φ ∘ T) hx))
      have hn := hr hy
      rw [Metric.mem_ball, dist_zero_right] at hn
      apply mem_iInter.mpr
      intro i
      have hi := (PiLp.norm_apply_le (T x) i).trans_lt (hn.trans hbr)
      rw [Real.norm_eq_abs] at hi
      change |R * x i + -b| < b at hi
      change 0 < x i ∧ x i < 1
      constructor
      · exact pos_of_mul_pos_right (by linarith [(abs_lt.mp hi).1] : 0 < R * x i) hR.le
      · apply lt_of_mul_lt_mul_left _ hR.le
        unfold R at *
        linarith [(abs_lt.mp hi).2]⟩
  have hg (x) : classicalGradient ψ x = classicalGradient φ (T x) := by
    apply PiLp.ext
    intro ij
    let g := fun y => φ y ij.1
    have dg := ((contDiff_piLp 2).mp φ.contDiff ij.1).differentiable (by simp) (T x)
    have dt := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R).add_const a
    have d := ((show DifferentiableAt ℝ g (T x) from dg).hasFDerivAt.comp x
      (show HasFDerivAt T _ x from dt)).const_smul R⁻¹
    change fderiv ℝ (fun y => R⁻¹ • g (T y)) x _ = fderiv ℝ g (T x) _
    rw [show fderiv ℝ (fun y => R⁻¹ • g (T y)) x = _ from d.fderiv]
    simp [hR.ne']
  have h := hq ψ
  simp only [excess, hg] at h
  change 0 ≤ ∫ x, excess f A φ (R • x + a) at h
  rw [Measure.integral_comp_smul_of_nonneg volume (fun y => excess f A φ (y + a))
    R (hR := hR.le), integral_add_right_eq_self, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

private lemma smooth_realization (hu : Bornology.IsBounded (U : Set (Domain n)))
    (p : Exponent) (φ : VectorTest U m) :
    ∃ u : W1p U m p, value U m p u = testToValueLp U m p φ ∧
      (gradient U m p u : Domain n → Gradient m n) =ᵐ[domainMeasure U] classicalGradient φ := by
  obtain ⟨u, hv, hg⟩ := smooth_sobolev_class U hu p φ φ.contDiff
  refine ⟨u, Lp.ext (hv.trans ?_), hg⟩
  exact (φ.continuous.memLp_of_hasCompactSupport (p := p.ennreal)
    (μ := domainMeasure U) φ.hasCompactSupport).coeFn_toLp.symm

private lemma energy_upper [IsFiniteMeasure (domainMeasure U)]
    (hp : 1 < p.real) (hf : UpperSemicontinuous f)
    (hb : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real))
    (A : Gradient m n) {u : W1p U m p} {v : ℕ → W1p U m p}
    (hv : Tendsto v atTop (𝓝 u)) :
    (∀ w : W1p U m p, Integrable (fun x => f (A + gradient U m p w x)) (domainMeasure U)) ∧
    ∀ b > ∫ x, f (A + gradient U m p u x) ∂domainMeasure U,
      ∀ᶠ j in atTop, (∫ x, f (A + gradient U m p (v j) x) ∂domainMeasure U) < b := by
  let Y := fun w : W1p U m p => Lp.const p.ennreal (domainMeasure U) A + gradient U m p w
  have ht : Tendsto (fun j => Y (v j)) atTop (𝓝 (Y u)) :=
    tendsto_const_nhds.add (((gradient U m p).continuous.tendsto u).comp hv)
  obtain ⟨hi, _, hl⟩ := strong_aux (Zs := fun j => Y (v j)) (Z := Y u) hp hf hb
    (tendsto_iff_norm_sub_tendsto_zero.mp ht)
  have he (w : W1p U m p) : (fun x => f (Y w x)) =ᵐ[domainMeasure U]
      fun x => f (A + gradient U m p w x) := by
    filter_upwards [Lp.coeFn_add (Lp.const p.ennreal (domainMeasure U) A) (gradient U m p w),
      Lp.coeFn_const p.ennreal (domainMeasure U) A] with x hx hy
    simp only [Y, hx, Pi.add_apply, hy, Function.const_apply]
  refine ⟨fun w => (hi (Y w)).congr (he w), ?_⟩
  simp_rw [fun w => integral_congr_ae (he w)] at hl
  exact hl

private lemma smooth_integrable (hu : Bornology.IsBounded (U : Set (Domain n)))
    [IsFiniteMeasure (domainMeasure U)]
    (hp : 1 < p.real) (hf : UpperSemicontinuous f)
    (hb : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real))
    (A : Gradient m n) (φ : VectorTest U m) :
    Integrable (fun x => f (A + classicalGradient φ x)) (domainMeasure U) := by
  obtain ⟨u, _, hg⟩ := smooth_realization hu p φ
  apply ((energy_upper hp hf hb A (u := u) (v := fun _ => u) tendsto_const_nhds).1 u).congr
  filter_upwards [hg] with x hx
  rw [hx]

private lemma finite_domain (hu : Bornology.IsBounded (U : Set (Domain n))) :
    IsFiniteMeasure (domainMeasure U) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hu.measure_lt_top⟩

private lemma smooth_to_zero (hu : Bornology.IsBounded (U : Set (Domain n)))
    (hne : (U : Set (Domain n)).Nonempty)
    (hp : 1 < p.real) (hf : UpperSemicontinuous f)
    (hb : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real))
    (A : Gradient m n) (hq : ∀ ψ : VectorTest (unitCube n) m, 0 ≤ ∫ x, excess f A ψ x)
    (φ : W1pZero U m p) :
    let g := fun x => f (A + gradient U m p φ.val x)
    Integrable g (domainMeasure U) ∧
      f A ≤ (∫ x, g x ∂domainMeasure U) / volume.real (U : Set (Domain n)) := by
  let := finite_domain hu
  have hφ : φ.val ∈ (zeroSubmodule U m p : Set (W1p U m p)) := φ.property
  rw [zero_closure U p] at hφ
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hφ
  obtain ⟨hi, hl⟩ := energy_upper hp hf hb A ht
  have hpos : 0 < volume.real (U : Set (Domain n)) :=
    ENNReal.toReal_pos (U.isOpen.measure_pos volume hne).ne' hu.measure_lt_top.ne
  refine ⟨hi _, (le_div_iff₀ hpos).mpr ?_⟩
  rw [mul_comm]
  by_contra! h
  obtain ⟨j, hj⟩ := (hl _ h).exists
  obtain ⟨ψ, hψ⟩ := hv j
  obtain ⟨w, hw, hg⟩ := smooth_realization hu p ψ
  have he : v j = w := class_injective U p (hψ.trans hw.symm)
  rw [he] at hj
  have hs := transfer A ψ hu hq
  rw [excess_integral A ψ (smooth_integrable hu hp hf hb A ψ), sub_nonneg] at hs
  apply hj.not_ge
  refine hs.trans_eq (integral_congr_ae ?_)
  filter_upwards [hg] with x hx
  rw [hx]

theorem quasiconvex_iff_zero_tests :
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {C : ℝ} {f : Gradient m n → ℝ},
    1 < p.real → UpperSemicontinuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) →
    (IsQuasiconvex f ↔
      ∀ (U : Opens (Domain n)), (U : Set (Domain n)).Nonempty →
        Bornology.IsBounded (U : Set (Domain n)) →
        ∀ (A : Gradient m n) (φ : W1pZero U m p),
          let g := fun x => f (A + gradient U m p φ.val x)
          Integrable g (domainMeasure U) ∧
          f A ≤ (∫ x, g x ∂domainMeasure U) / volume.real (U : Set (Domain n))) := by
  intro m n _ _ p C f hp hf hb
  have hu := unitCube_bounded n
  let := finite_domain hu
  have hv : volume.real (unitCube n : Set (Domain n)) = 1 := by
    simp [Measure.real, unitCube_volume]
  constructor
  · intro h U hne hU A φ
    apply smooth_to_zero hU hne hp hf hb A _ φ
    intro ψ
    have hi := smooth_integrable hu hp hf hb A ψ
    have ht : (f A : EReal) ≤ extendedIntegral (domainMeasure (unitCube n))
        (fun x => f (A + classicalGradient ψ x)) := (h.2 A ψ).2
    rw [extendedIntegral_eq_integral hi, EReal.coe_le_coe_iff] at ht
    rw [excess_integral A ψ hi, hv, one_mul, sub_nonneg]
    exact ht
  · intro h
    refine ⟨hf.measurable, fun A ψ => ?_⟩
    have hi := smooth_integrable hu hp hf hb A ψ
    refine ⟨Or.inl hi.lintegral_lt_top.ne, ?_⟩
    change (f A : EReal) ≤ extendedIntegral (domainMeasure (unitCube n))
        (fun x => f (A + classicalGradient ψ x))
    rw [extendedIntegral_eq_integral hi, EReal.coe_le_coe_iff]
    have hne : (unitCube n : Set (Domain n)).Nonempty :=
      nonempty_of_measure_ne_zero (by rw [unitCube_volume]; exact one_ne_zero)
    obtain ⟨u, hvu, hg⟩ := smooth_realization hu p ψ
    have hz : u ∈ (zeroSubmodule (unitCube n) m p : Set _) := by
      rw [zero_closure (unitCube n) p]
      exact subset_closure ⟨ψ, hvu⟩
    have ht := (h (unitCube n) hne hu A ⟨u, hz⟩).2
    rw [hv, div_one] at ht
    refine ht.trans_eq (integral_congr_ae ?_)
    filter_upwards [hg] with x hx
    simp only [hx]

end FourVolumeAnalysis.AN17
