import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ReactionCompactness
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ProjectedDerivative
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpatialCompact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_10
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace FourVolumes.EQ01.ReactionCompactness
open PolynomialGalerkin.Spec ProjectedDerivative.Spec Time
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

section Product
variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
  {μ : Measure A} {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def Sections (v : Lp (Lp ℝ 2 ν) 2 μ) (x : Lp ℝ 2 (μ.prod ν)) :=
  ∀ᵐ t ∂μ, ⇑(v t) =ᵐ[ν] fun z => x (t,z)

lemma norm_sections {v : Lp (Lp ℝ 2 ν) 2 μ} {x : Lp ℝ 2 (μ.prod ν)}
    (h : Sections v x) : ‖x‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    L2.inner_def, L2.inner_def, integral_prod _ (L2.integrable_inner x x)]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht] with z hz
  rw [hz]

lemma transfer {v : ℕ → Lp (Lp ℝ 2 ν) 2 μ} {x : ℕ → Lp ℝ 2 (μ.prod ν)}
    {u : Lp (Lp ℝ 2 ν) 2 μ} (h : ∀ i, Sections (v i) (x i))
    (hu : Tendsto v atTop (𝓝 u)) :
    ∃ y, Sections u y ∧ Tendsto x atTop (𝓝 y) := by
  have hd (i j : ℕ) : dist (x i) (x j) = dist (v i) (v j) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply norm_sections
    filter_upwards [h i,h j,Lp.coeFn_sub (v i) (v j),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (x i) (x j))] with t hi hj ht hx
    rw [ht, Pi.sub_apply]
    filter_upwards [hi,hj,hx,Lp.coeFn_sub (v i t) (v j t)] with z a b c d
    simp only [d,c,Pi.sub_apply,a,b]
  have hc : CauchySeq x := by
    simpa only [Metric.cauchySeq_iff,hd] using hu.cauchySeq
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,?_,hy⟩
  obtain ⟨s,hs,h1⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨r,hr,h2⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hy.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h1,Measure.ae_ae_of_ae_prod h2,ae_all_iff.mpr h] with t ht hz he
  obtain ⟨l,hl,h3⟩ := (tendstoInMeasure_of_tendsto_Lp
    (ht.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hz,h3,ae_all_iff.mpr he] with z a b c
  exact tendsto_nhds_unique b ((a.comp hl.tendsto_atTop).congr'
    (Eventually.of_forall fun i => (c (s (r (l i)))).symm))
end Product

lemma powerLp {A E : Type} [MeasurableSpace A] {μ : Measure A} [NormedAddCommGroup E]
    {f : A → E} {r B : ℝ} (hr : 0 < r) (hf : AEStronglyMeasurable f μ)
    (h : BoundedIntegral μ B (fun x => ‖f x‖ ^ r)) :
    MemLp f (ENNReal.ofReal r) μ ∧
      eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (B ^ r⁻¹) := by
  have hz := (ENNReal.ofReal_pos.mpr hr).ne'
  have ht := ENNReal.ofReal_ne_top (r := r)
  have hm := (integrable_norm_rpow_iff hf hz ht).mp (by
    rw [ENNReal.toReal_ofReal hr.le]; exact h.1)
  refine ⟨hm,?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm hz ht, ENNReal.toReal_ofReal hr.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h.2 (by positivity))

lemma dual_gt {p : ℕ} (hp : 1 ≤ p) : 1 < dual p := by
  have : (1:ℝ) ≤ p := by exact_mod_cast hp
  unfold dual
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma q_gt {p : ℕ} (hp : 1 ≤ p) : 1 < ENNReal.ofReal (dual p) := by
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (PolynomialGalerkin.dual_pos hp)]
  exact dual_gt hp

lemma testLimit {A : Type} [MeasurableSpace A] {μ : Measure A}
    {p : ℕ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal (dual p))]
    {b : ℕ → Lp ℝ (ENNReal.ofReal (dual p)) μ} {d : Lp ℝ (ENNReal.ofReal (dual p)) μ}
    {f : ℕ → A → ℝ} {g : A → ℝ}
    (hb : ∀ i, ⇑(b i) =ᵐ[μ] f i) (hd : ⇑d =ᵐ[μ] g)
    (hw : ∀ L : Lp ℝ (ENNReal.ofReal (dual p)) μ →L[ℝ] ℝ,
      Tendsto (fun i => L (b i)) atTop (𝓝 (L d)))
    (φ : A → ℝ) (hφ : MemLp φ (2 * (p : ℝ≥0∞)) μ) :
    Tendsto (fun i => ∫ z, f i z * φ z ∂μ) atTop (𝓝 (∫ z, g z * φ z ∂μ)) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h : (dual p).HolderConjugate (2*p) :=
    Real.HolderConjugate.symm ((Real.holderConjugate_iff_eq_conjExponent (by linarith :
      (1:ℝ) < 2*p)).mpr rfl)
  let q := ENNReal.ofReal (dual p)
  let r := 2 * (p : ℝ≥0∞)
  haveI : Fact (1 ≤ r) := ⟨by unfold r; exact_mod_cast (by omega : 1 ≤ 2*p)⟩
  haveI : q.HolderConjugate r := by
    simpa [q,r,ENNReal.ofReal_mul] using h.ennrealOfReal
  let L := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q r).flip (hφ.toLp φ)
  have he (x : Lp ℝ q μ) (y : A → ℝ) (hxy : ⇑x =ᵐ[μ] y) :
      L x = ∫ z, y z * φ z ∂μ := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q r x _ = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hxy,hφ.coeFn_toLp] with z a c
    rw [a,c]; rfl
  rw [← he d g hd]
  exact (hw L).congr fun i => he _ _ (hb i)

lemma time_eq (T : {t : ℝ // 0 < t}) :
    timeMeasure T = volume.restrict (Icc 0 T.val) := restrict_Ioo_eq_restrict_Icc

lemma weakDeriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : {t : ℝ // 0 < t}) {u v d : ℝ → Y} (he : v =ᵐ[timeMeasure T] u)
    (hu : Integrable v (timeMeasure T)) (hd : Integrable d (timeMeasure T))
    (h : ∀ t ∈ Icc 0 T.val, HasDerivWithinAt u (d t) (Icc 0 T.val) t) :
    HasTimeDeriv T v d := by
  refine ⟨IntegrableOn.locallyIntegrableOn hu, IntegrableOn.locallyIntegrableOn hd, ?_⟩
  intro η hη
  have h0 : η 0 = 0 := by
    by_contra hn
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η hn)).1
  have ht : η T.val = 0 := by
    by_contra hn
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η hn)).2
  have e := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (a := 0) (b := T.val) (u := η) (u' := deriv η) (v := u) (v' := d)
    (fun t _ => ((hη.1.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt)
    (by rw [uIcc_of_le T.property.le]; exact h)
    ((hη.1.continuous_deriv (by simp)).intervalIntegrable _ _)
    (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le T.property.le]; rw [time_eq] at hd; exact hd)
  rw [intervalIntegral.integral_of_le T.property.le,intervalIntegral.integral_of_le T.property.le,
    ht,h0,zero_smul,zero_smul,sub_zero,zero_sub,← restrict_Ioo_eq_restrict_Ioc] at e
  rw [show (∫ t, η t • d t ∂timeMeasure T) = _ from e]
  congr 1
  exact integral_congr_ae (he.mono fun t a => by simp [a])

lemma compactPaths {X H Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : {t : ℝ // 0 < t}) (i : X →L[ℝ] H) (J : H →L[ℝ] Y)
    (hc : Translation.IsCompactInclusionChain i J)
    (v : ℕ → ℝ → X) (d : ℕ → ℝ → Y) {B K : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hv : ∀ m, ContinuousOn (v m) (Icc 0 T.val))
    (hd : ∀ m, ContinuousOn (d m) (Icc 0 T.val))
    (hb : ∀ m, BoundedIntegral (timeMeasure T) B (fun t => ‖v m t‖^2))
    (hk : ∀ m, BoundedIntegral (timeMeasure T) K (fun t => ‖d m t‖ ^ dual p))
    (hder : ∀ m t, t ∈ Icc 0 T.val →
      HasDerivWithinAt ((J.comp i) ∘ v m) (d m t) (Icc 0 T.val) t) :
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (w : ℕ → Lp H 2 (timeMeasure T)) (u : Lp H 2 (timeMeasure T)),
      (∀ m, ⇑(w m) =ᵐ[timeMeasure T] i ∘ v m) ∧ Tendsto (w ∘ s) atTop (𝓝 u) := by
  let μ := timeMeasure T
  haveI : IsFiniteMeasure μ := by unfold μ; rw [time_eq]; infer_instance
  have hv' (m : ℕ) : MemLp (v m) 2 μ ∧ eLpNorm (v m) 2 μ ≤ ENNReal.ofReal (B ^ (2:ℝ)⁻¹) := by
    have hm : AEStronglyMeasurable (v m) μ := by
      unfold μ; rw [time_eq]; exact (hv m).aestronglyMeasurable measurableSet_Icc
    simpa using powerLp (B := B) (by norm_num : (0:ℝ) < 2) hm (by simpa using hb m)
  let V := fun m => (hv' m).1.toLp (v m)
  have hb' : Bornology.IsBounded (range V) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(ENNReal.ofReal (B ^ (2:ℝ)⁻¹)).toReal,?_⟩
    rintro _ ⟨m,rfl⟩
    unfold V; rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hv' m).2
  let q := ENNReal.ofReal (dual p)
  let M := ENNReal.ofReal (K ^ (dual p)⁻¹) * μ univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / q.toReal)
  have hM : M ≠ ∞ := by
    unfold M
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top _ _)
    rw [ENNReal.toReal_one,div_one,show q.toReal = dual p from
      ENNReal.toReal_ofReal (PolynomialGalerkin.dual_pos hp).le]
    exact sub_nonneg.mpr (div_le_self zero_le_one (dual_gt hp).le)
  let S := (J.comp i).compLp '' range V
  have hs : Nets.Small T 2 S := by
    have h := (derivativeTranslationBounds T (ContinuousLinearMap.id ℝ Y) 2 1
      (by norm_num) (.inl ⟨by norm_num,rfl⟩)).2 ((fun x : Lp Y 2 μ => ⇑x) '' S) M hM
    have ht : ∀ u ∈ ((fun x : Lp Y 2 μ => ⇑x) '' S), MemLp u 2 (timeMeasure T) ∧
        ∃ g, MemLp g 1 (timeMeasure T) ∧ HasTimeDeriv T u g ∧ eLpNorm g 1 (timeMeasure T) ≤ M := by
      rintro _ ⟨_,⟨_,⟨m,rfl⟩,rfl⟩,rfl⟩
      have hm : AEStronglyMeasurable (d m) μ := by
        unfold μ; rw [time_eq]; exact (hd m).aestronglyMeasurable measurableSet_Icc
      obtain ⟨h1,h2⟩ := powerLp (PolynomialGalerkin.dual_pos hp) hm (hk m)
      have h3 := h1.mono_exponent (q_gt hp).le
      refine ⟨Lp.memLp _,d m,h3,?_,(eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (q_gt hp).le hm).trans (mul_le_mul_left h2 _)⟩
      exact weakDeriv T (((J.comp i).coeFn_compLp' (V m)).trans
        ((hv' m).1.coeFn_toLp.fun_comp (J.comp i))) ((Lp.memLp _).integrable (by norm_num))
        (memLp_one_iff_integrable.mp h3) (hder m)
    exact (h ht).congr fun _ => iSup_image
  have hc' := (aubinLionsSimon T 2 i J hc (range V) hb' hs).1
  obtain ⟨u,_,s,hs',hu⟩ := hc'.tendsto_subseq (x := i.compLp ∘ V)
    (fun m => subset_closure (mem_image_of_mem _ (mem_range_self m)))
  exact ⟨s,hs',_,u,fun m => (i.coeFn_compLp' (V m)).trans
    ((hv' m).1.coeFn_toLp.fun_comp i),hu⟩

section Galerkin
open P201 (Domain Space Test H10 domainMeasure)
variable {n p m : ℕ} {Ω : Domain n} (e : ℕ → Test ℝ Ω)

def zeroMode (j : ℕ) : H10 ℝ Ω :=
  ⟨P201Specs.Truncation.testToH Ω (e j), by
    change P201.Truncation.testToH Ω (e j) ∈
      (P201Specs.hZeroSubmodule ℝ Ω : Set (P201.H ℝ Ω 1))
    rw [P201.Truncation.hZero_eq_closure_test]
    exact subset_closure (mem_range_self _)⟩

lemma synth_ae (a : Fin m → ℝ) :
    ⇑(synth e a) =ᵐ[domainMeasure Ω] field e a := by
  unfold synth field
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (j : Fin m) : ⇑(a j • mode e j) =ᵐ[domainMeasure Ω] fun z => a j * e j z := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [P201.Truncation.testToH_underlying Ω (e j)] with z hz
    change a j * P201.hUnderlying Ω 1 (P201.Truncation.testToH Ω (e j)) z = _
    rw [hz]
  filter_upwards [ae_all_iff.mpr h] with z hz
  simp only [Finset.sum_apply,hz]

open GradientNorm.Spec
variable (E : H10 ℝ Ω ≃L[ℝ] GradientSpace ℝ Ω)
def liftField (a : Fin m → ℝ) := E (∑ j, a j • zeroMode e j)

lemma lift_pivot (a : Fin m → ℝ) :
    ((P201.hZeroUnderlying (𝕜 := ℝ) Ω).comp E.symm.toContinuousLinearMap)
      (liftField e E a) = synth e a := by
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,liftField,
    ContinuousLinearEquiv.symm_apply_apply,map_sum,map_smul]
  rfl

lemma lift_norm (hE : ∀ u, (E u).val = P201.hGradient u.val) (a : Fin m → ℝ) :
    ‖liftField e E a‖ = ‖grad e a‖ := by
  change ‖(liftField e E a).val‖ = _
  simp only [liftField,map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,hE]
  rfl

end Galerkin

theorem compactness : Spec.Compactness := by
  intro n Ω hΩ p hp F _hdeg _hlead e he hd g T c C B a ha
  let μ := timeMeasure T
  let ν := P201.domainMeasure Ω
  let ρ := μ.prod ν
  let q := ENNReal.ofReal (dual p)
  let r := 2 * (p : ℝ≥0∞)
  let w := fun m (z : ℝ × P201.Space (n+1)) => field e (a m z.1) z.2
  have hb := P201.Dirichlet.lipschitz_isBounded Ω hΩ
  haveI : IsFiniteMeasure μ := by unfold μ; rw [time_eq]; infer_instance
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  haveI : Fact (1 ≤ r) := ⟨by unfold r; exact_mod_cast (by omega : 1 ≤ 2*p)⟩
  haveI : Fact (1 ≤ q) := ⟨(q_gt hp).le⟩
  have hcont (m : ℕ) : ContinuousOn (a m) (Icc 0 T.val) :=
    fun t ht => ((ha m).2.1 t ht).continuousWithinAt
  obtain ⟨_,J,hJ,hK⟩ := ProjectedDerivative.projected (Nat.succ_pos n) Ω hb p hp r rfl e he hd
  obtain ⟨K,hk⟩ := hK F g T.val c C B T.property
  obtain ⟨_,E,hE,_,hi⟩ := SpatialCompact.rellich n Ω hΩ
  haveI := (GradientNorm.gradientEquivalence (Nat.succ_pos n) ℝ Ω hb).1
  let i := (P201.hZeroUnderlying (𝕜 := ℝ) Ω).comp E.symm.toContinuousLinearMap
  let V := fun m t => liftField e E (a m t)
  let Dm := fun m t => J (synth e (rhs e F (a m t)))
  have hv (m : ℕ) : ContinuousOn (V m) (Icc 0 T.val) := by
    have h : Continuous (liftField (m := m) e E) := by unfold liftField; fun_prop
    exact h.comp_continuousOn (hcont m)
  have hD (m : ℕ) : ContinuousOn (Dm m) (Icc 0 T.val) := by
    have hs : Continuous (synth (m := m) e) := by unfold synth; fun_prop
    exact (J.continuous.comp (hs.comp (PolynomialGalerkin.smooth_rhs hb e F).continuous)).comp_continuousOn (hcont m)
  have hB (m : ℕ) : BoundedIntegral μ B (fun t => ‖V m t‖^2) := by
    unfold μ V
    simp only [time_eq,lift_norm e E hE]
    exact (ha m).2.2.2.2.1
  have hK' (m : ℕ) : BoundedIntegral μ K (fun t => ‖Dm m t‖ ^ dual p) := by
    unfold μ; rw [time_eq]; exact (hk _ (ha m)).2
  have hiV (m : ℕ) : i ∘ V m = fun t => synth e (a m t) :=
    funext fun _ => lift_pivot e E _
  have hder (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T.val) :
      HasDerivWithinAt ((J.comp i) ∘ V m) (Dm m t) (Icc 0 T.val) t := by
    change HasDerivWithinAt (J ∘ (i ∘ V m)) _ _ _
    rw [hiV]; exact ((hk _ (ha m)).1 t ht).1
  obtain ⟨s,hs,v,u,hv',hu⟩ := compactPaths T i J ⟨hi.1,hi.2.1,hJ.2.1⟩ V Dm hp hv hD hB hK' hder
  have hval (m : ℕ) : ⇑(v m) =ᵐ[μ] fun t => synth e (a m t) := hiV m ▸ hv' m
  have hw (m : ℕ) : MemLp (w m) 2 ρ := by
    unfold ρ μ; rw [time_eq]
    have h := PolynomialGalerkin.spaceTime_int hb e (hcont m) continuous_id
    apply (integrable_norm_rpow_iff h.aestronglyMeasurable (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num)).mp
    exact PolynomialGalerkin.spaceTime_int hb e (hcont m)
      (Real.continuous_rpow_const (by positivity) |>.comp continuous_norm)
  let x := fun m => (hw m).toLp (w m)
  have hsec (m : ℕ) : Sections (v m) (x m) := by
    filter_upwards [hval m,Measure.ae_ae_of_ae_prod (hw m).coeFn_toLp] with t ht hx
    rw [ht]
    exact (synth_ae e _).trans (EventuallyEq.symm hx)
  obtain ⟨y,hy,hxy⟩ := transfer (x := x ∘ s) (fun j => hsec (s j)) hu
  refine ⟨s,hs,v,u,x,y,hval,fun m => (hw m).coeFn_toLp,hy,hu,hxy,?_⟩
  have hreact (m : ℕ) : MemLp (F.eval ∘ x m) q ρ ∧
      eLpNorm (F.eval ∘ x m) q ρ ≤ ENNReal.ofReal (B ^ (dual p)⁻¹) := by
    have hm := F.continuous.comp_aestronglyMeasurable (Lp.memLp (x m)).aestronglyMeasurable
    apply powerLp (PolynomialGalerkin.dual_pos hp) hm
    have h : BoundedIntegral ρ B (fun z => |F.eval (w m z)| ^ dual p) := by
      unfold ρ μ; rw [time_eq]; exact (ha m).2.2.2.2.2.2
    have heq : (fun z => ‖(F.eval ∘ x m) z‖ ^ dual p) =ᵐ[ρ]
        (fun z => |F.eval (w m z)| ^ dual p) := by
      filter_upwards [(hw m).coeFn_toLp] with z hz
      simp only [Function.comp_apply,x,hz,Real.norm_eq_abs]
    exact ⟨h.1.congr heq.symm,(integral_congr_ae heq).trans_le h.2⟩
  let b := fun m => (hreact m).1.toLp (F.eval ∘ x m)
  have hb' (m : ℕ) : ⇑(b m) =ᵐ[ρ] F.eval ∘ w m :=
    (hreact m).1.coeFn_toLp.trans ((hw m).coeFn_toLp.fun_comp F.eval)
  have hbound (m : ℕ) : ‖b m‖ ≤ (ENNReal.ofReal (B ^ (dual p)⁻¹)).toReal := by
    unfold b; rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hreact m).2
  obtain ⟨hd',_,hweak⟩ := continuousReaction (q_gt hp) ENNReal.ofReal_ne_top hxy
    F.continuous (fun k => (hreact (s k)).1) (fun k => hbound (s k))
  exact ⟨inferInstance,b,hd'.toLp _,hb',hd'.coeFn_toLp,hweak,
    testLimit hp (b := b ∘ s) (fun k => hb' (s k)) hd'.coeFn_toLp hweak⟩

end FourVolumes.EQ01.ReactionCompactness
