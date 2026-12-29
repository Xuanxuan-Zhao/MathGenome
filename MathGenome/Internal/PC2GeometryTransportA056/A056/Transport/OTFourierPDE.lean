import Mathlib.Topology.UniformSpace.UniformApproximation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFourierPDE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFPTests
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUData
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped RealInnerProductSpace ContDiff
namespace A056.OT.FourierPDE
variable {n : ℕ} {κ : ℝ} {μ : ℝ → ProbabilityMeasure (E n)}

private def Moments (μ : ℝ → ProbabilityMeasure (E n)) :=
  ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      Integrable (fun x => ‖x‖ ^ 2) (μ t : Measure (E n)) ∧
      (∫ x, ‖x‖ ^ 2 ∂(μ t : Measure (E n))) ≤ C

private lemma lp (M : Moments μ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp id 1 (μ t : Measure (E n)) := by
  obtain ⟨_,h⟩ := M t ht
  exact ((memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2
    (h t ⟨ht,le_rfl⟩).1).mono_exponent (by norm_num)

private def B (n : ℕ) : ContDiffBump (0 : E n) := ⟨1,2,by norm_num,by norm_num⟩
private abbrev S (n : ℕ) := (Ici (0 : ℝ)) ×ˢ (univ : Set (E n))

/- Testing the product of the frequency point mass and the current law gives
   joint continuity for bounded observables. -/
private lemma bc (hm : ContinuousOn μ (Ici 0)) (g : E n × E n → ℂ)
    (hg : Continuous g) (C : ℝ) (hC : ∀ p, ‖g p‖ ≤ C) :
    ContinuousOn (fun z : ℝ × E n => ∫ x, g (z.2,x) ∂(μ z.1 : Measure (E n))) (S n) := by
  let ν := fun z : ℝ × E n => (diracProba z.2).prod (μ z.1)
  have hc : ContinuousOn ν (S n) := ProbabilityMeasure.continuous_prod.comp_continuousOn
    ((continuous_diracProba.comp continuous_snd).continuousOn.prodMk
      (hm.comp continuous_fst.continuousOn (fun _ h => h.1)))
  intro z hz
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (hc z hz)
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
  have e (w : ℝ × E n) : (ν w : Measure (E n × E n)) =
      Measure.map (Prod.mk w.2) (μ w.1 : Measure (E n)) := Measure.dirac_prod _
  have eq (w : ℝ × E n) : (∫ x, (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC) x ∂(ν w : Measure _)) = ∫ x, g (w.2,x) ∂(μ w.1 : Measure _) := by
    change (∫ x, g x ∂(ν w : Measure _)) = _
    rw [e, integral_map (measurable_prodMk_left (x := w.2)).aemeasurable hg.aestronglyMeasurable]
  simp only [eq] at H
  exact H

/- The missing part of a linearly growing observable is bounded by
   r times a quadratic moment, uniformly for frequencies in the family. -/
private lemma cuterr {r A : ℝ} (hr : 0 < r) (ha : 0 ≤ A) (x : E n) (v : ℂ)
    (hv : ‖v‖ ≤ A * ‖x‖) : ‖v - B n (r • x) • v‖ ≤ r*A*‖x‖^2 := by
  by_cases h : ‖r • x‖ ≤ 1
  · have hb : B n (r • x) = 1 := (B n).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right]; exact h)
    rw [hb, one_smul,sub_self,norm_zero]
    positivity
  rw [show v - B n (r • x) • v = (1 - B n (r • x)) • v by rw [sub_smul,one_smul],
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (B n).le_one)]
  rw [norm_smul,Real.norm_of_nonneg hr.le] at h
  calc
    _ ≤ 1 * (A * ‖x‖) := mul_le_mul (sub_le_self _ (B n).nonneg) hv (norm_nonneg _) zero_le_one
    _ ≤ (r*‖x‖) * (A*‖x‖) := mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
    _ = _ := by ring


private lemma lc (hm : ContinuousOn μ (Ici 0)) (M : Moments μ) (g : E n × E n → ℂ)
    (hg : Continuous g) (A : ℝ) (ha : 0 ≤ A) (hA : ∀ p, ‖g p‖ ≤ A * ‖p.2‖) :
    ContinuousOn (fun z : ℝ × E n => ∫ x, g (z.2,x) ∂(μ z.1 : Measure (E n))) (S n) := by
  apply continuousOn_of_locally_uniform_approx_of_continuousWithinAt
  intro z hz u hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨T,hT⟩ := exists_gt z.1
  obtain ⟨C,hC⟩ := M T (le_trans hz.1 hT.le)
  obtain ⟨r,hr,hsmall⟩ : ∃ r : ℝ, 0 < r ∧ r * A * C < ε := by
    have H : Tendsto (fun r : ℝ => r * A * C) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (ht.mul_const A).mul_const C
    exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (H.eventually (gt_mem_nhds hε))).exists
  let F := fun p : E n × E n => B n (r • p.2) • g p
  have cF : Continuous F := by
    unfold F
    exact ((B n).continuous.comp (show Continuous (fun p : E n × E n => r • p.2) by fun_prop)).smul hg
  have bF (p : E n × E n) : ‖F p‖ ≤ A * (2/r) := by
    by_cases hp : ‖r • p.2‖ < 2
    · rw [norm_smul,Real.norm_of_nonneg hr.le] at hp
      rw [show F p = B n (r • p.2) • g p from rfl, norm_smul, Real.norm_of_nonneg (B n).nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (B n).le_one).trans
        ((hA p).trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' hr).2 hp.le) ha))
    · have h : B n (r • p.2) = 0 := (B n).zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt hp)
      simp only [F,h,zero_smul,norm_zero]
      positivity
  refine ⟨S n ∩ {w | w.1 < T}, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt (gt_mem_nhds hT))),
    _,bc hm F cF _ bF z hz, ?_⟩
  rintro w ⟨hw,hwT⟩
  obtain ⟨hi,hb⟩ := hC w.1 ⟨hw.1,le_of_lt hwT⟩
  have ig : Integrable (fun x => g (w.2,x)) (μ w.1 : Measure (E n)) :=
    (((lp M hw.1).integrable le_rfl).norm.const_mul A).mono'
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => hA _)
  have iF : Integrable (fun x => F (w.2,x)) (μ w.1 : Measure (E n)) :=
    Integrable.of_bound (cF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      _ (Eventually.of_forall fun x => bF _)
  apply he
  rw [dist_eq_norm_sub, ← integral_sub ig iF]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.const_mul (r*A)) ?_) ?_
  · exact Eventually.of_forall fun x => cuterr hr ha x _ (hA (w.2,x))
  · rw [integral_const_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity)) hsmall

private def wave (ξ x : E n) := exp (⟪x,ξ⟫ * I)
private lemma wn (ξ x : E n) : ‖wave ξ x‖ = 1 := norm_exp_ofReal_mul_I _
private abbrev H (μ : ℝ → ProbabilityMeasure (E n)) (t : ℝ) := charFun (μ t : Measure (E n))
private lemma hc (hm : ContinuousOn μ (Ici 0)) :
    ContinuousOn (fun z : ℝ × E n => H μ z.1 z.2) (S n) :=
  bc hm (fun p => wave p.1 p.2) (by unfold wave; fun_prop) 1 (fun p => (wn _ _).le)

private lemma df (M : Moments μ) {t : ℝ} (ht : 0 ≤ t) (ξ y : E n) :
    fderiv ℝ (H μ t) ξ y = I * ∫ x, (⟪x,y⟫ : ℂ) * wave ξ x ∂(μ t : Measure (E n)) := by
  simpa [iteratedFDeriv_one_apply,wave] using
    (iteratedFDeriv_charFun (n := 1) (t := ξ) (μ := (μ t : Measure (E n)))
      (by simpa using lp M ht) (fun _ => y))

private lemma dc (hm : ContinuousOn μ (Ici 0)) (M : Moments μ) :
    ContinuousOn (fun z : ℝ × E n => fderiv ℝ (H μ z.1) z.2) (S n) := by
  rw [continuousOn_clm_apply]
  intro y
  have L := lc hm M (fun p => (⟪p.2,y⟫ : ℂ) * wave p.1 p.2) (by unfold wave; fun_prop)
    ‖y‖ (norm_nonneg _) (by
      intro p
      rw [norm_mul,wn,mul_one,norm_real,mul_comm]
      exact norm_inner_le_norm _ _)
  exact (continuousOn_const.mul L).congr fun z hz => df M hz.1 _ _

open Laplacian
private def G (κ : ℝ) (f : E n → ℂ) (x : E n) :=
  laplacian f x - fderiv ℝ f x (κ • x)

private lemma grad (κ : ℝ) (x : E n) : gradient (ouPotential κ) x = κ • x := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,real_inner_smul_left]
  have d := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul κ).mul_const (2:ℝ)⁻¹
  rw [show ouPotential (n:=n) κ = fun x => κ * ‖x‖^2 * (2:ℝ)⁻¹ by ext; simp [ouPotential,div_eq_mul_inv], d.fderiv]
  simp
  ring

private lemma proj {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) (L : ℂ →L[ℝ] ℝ) (x : E n) :
    fpGenerator (ouPotential κ) (L ∘ f) x = L (G κ f x) := by
  rw [fpGenerator,real_inner_comm,inner_gradient_left,grad,
    (hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.laplacian_CLM_comp_left,
    fderiv_comp x L.differentiableAt (hf.differentiable (by simp) x)]
  rw [L.fderiv]
  simp only [G, map_sub, Function.comp_apply, ContinuousLinearMap.comp_apply]


private lemma reg {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) :
    Continuous (G κ f) ∧ HasCompactSupport (G κ f) := by
  have e : G κ f = fun x =>
      (∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ i)) - fderiv ℝ f x (κ • x) := by
    funext x
    simp [G, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin n) ℝ), iteratedFDeriv_two_apply]
  rw [e]
  constructor
  · have h₁ := hf.continuous_fderiv (by simp)
    have h₂ := (hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    fun_prop
  · apply HasCompactSupport.of_support_subset_isCompact cf.isCompact
    intro x hx
    by_contra h
    have a := HasFDerivAt.of_notMem_tsupport ℝ h
    have b := HasFDerivAt.of_notMem_tsupport ℝ (show x ∉ tsupport (fderiv ℝ f) from fun hx => h (tsupport_fderiv_subset ℝ hx))
    apply hx
    simp [a.fderiv,b.fderiv]

private def avg (μ : ℝ → ProbabilityMeasure (E n)) (f : E n → ℂ) (t : ℝ) :=
  ∫ x, f x ∂(μ t : Measure (E n))

private lemma avgC (hm : ContinuousOn μ (Ici 0)) {f : E n → ℂ}
    (hf : Continuous f) (cf : HasCompactSupport f) :
    ContinuousOn (avg μ f) (Ici 0) := by
  obtain ⟨C,hC⟩ := cf.exists_bound_of_continuous hf
  intro t ht
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (hm t ht)
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)

private lemma tests (sol : IsFokkerPlanckSolution (ouPotential κ) (μ 0) μ)
    {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) {t : ℝ} (ht : 0 ≤ t) :
    avg μ f t - avg μ f 0 = ∫ s in (0:ℝ)..t, avg μ (G κ f) s := by
  obtain ⟨cg,sg⟩ := reg (κ := κ) hf cf
  have hi : IntervalIntegrable (avg μ (G κ f)) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht ((avgC sol.2.1 cg sg).mono Icc_subset_Ici_self)
  have e (L : ℂ →L[ℝ] ℝ) :
      L (avg μ f t - avg μ f 0) = L (∫ s in (0:ℝ)..t, avg μ (G κ f) s) := by
    have eq := (OTFPTests.equivalence sol.1 sol.2.1).mp sol (L ∘ f)
      (L.contDiff.comp hf) (cf.comp_left (map_zero L)) t ht
    simp only [proj hf,Function.comp_apply, L.integral_comp_comm
      (hf.continuous.integrable_of_hasCompactSupport cf),
      L.integral_comp_comm (cg.integrable_of_hasCompactSupport sg)] at eq
    rw [map_sub, ← L.intervalIntegral_comp_comm hi]
    exact eq
  exact Complex.ext (e reCLM) (e imCLM)


private lemma dirLp (ξ : E n) (k : ℕ) : MemLp id (k : ENNReal) (Measure.dirac ξ) := by
  exact memLp_dirac (by simp)

private lemma dirEq (ξ : E n) : wave ξ = charFun (Measure.dirac ξ) := by
  funext x
  simp [wave,charFun,real_inner_comm]

/- Differentiate the characteristic function of the point mass at ξ
   with respect to x, then take the trace in an orthonormal basis. -/
private lemma waveG (ξ x : E n) :
    G κ (wave ξ) x = -(‖ξ‖ : ℂ)^2 * wave ξ x -
      κ * (I * ((⟪x,ξ⟫ : ℂ) * wave ξ x)) := by
  have d : fderiv ℝ (wave ξ) x (κ • x) = κ * (I * ((⟪x,ξ⟫ : ℂ) * wave ξ x)) := by
    have h := iteratedFDeriv_charFun (t := x) (dirLp ξ 1) (fun _ => x)
    rw [dirEq]
    simp [iteratedFDeriv_one_apply,real_inner_comm ξ x,charFun] at h ⊢
    left; exact h
  rw [G,d]
  congr 1
  let v := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v]
  have s : ∑ i, (⟪ξ,v i⟫ : ℂ)^2 = (‖ξ‖ : ℂ)^2 := by
    exact_mod_cast (by simpa [Real.norm_eq_abs,sq_abs] using v.sum_sq_norm_inner_left ξ :
      ∑ i, ⟪ξ,v i⟫^2 = ‖ξ‖^2)
  rw [← s,← Finset.sum_neg_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dirEq,iteratedFDeriv_charFun (dirLp ξ 2)]
  simp [Fin.prod_univ_two,I_sq,charFun]
  ring

private lemma ws (ξ : E n) : ContDiff ℝ ∞ (wave ξ) := by
  rw [dirEq]
  exact contDiff_charFun' (dirLp ξ)
private def cut (ξ : E n) (r : ℝ) (x : E n) := B n (r • x) • wave ξ x
private lemma smooth (ξ : E n) (r : ℝ) : ContDiff ℝ ∞ (cut ξ r) := by
  unfold cut
  exact ((B n).contDiff.comp (show ContDiff ℝ ∞ (fun x : E n => r • x) by fun_prop)).smul (ws ξ)
private lemma supp (ξ : E n) {r : ℝ} (hr : 0 < r) : HasCompactSupport (cut ξ r) := by
  exact ((B n).hasCompactSupport.comp_smul hr.ne').smul_right

private abbrev P (n : ℕ) := ℝ × E n × ℂ
/- In translated coordinates the cutoff wave depends on x only through
   the scaled position and the phase. Both range over compact sets wherever
   the cutoff or its derivatives can be nonzero. -/
private def family (ξ : E n) (p : P n) (y : E n) :=
  B n (p.2.1 + p.1 • y) • (p.2.2 * wave ξ y)

private lemma partialD {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Y → Z) (a : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (fun x => fderiv ℝ (f x))) :=
  ContDiff.fderiv (n:=∞) (m:=∞) (g:=Prod.snd) (f := fun p : X × Y => f p.1)
    (a.comp (by fun_prop : ContDiff ℝ ∞ (fun q : (X × Y) × Y => (q.1.1,q.2))))
    contDiff_snd (by simp)

private lemma familySmooth (ξ : E n) : ContDiff ℝ ∞ (Function.uncurry (family ξ)) := by
    unfold Function.uncurry family
    have h : ContDiff ℝ ∞ (fun a : P n × E n => a.1.2.1 + a.1.1 • a.2) := by fun_prop
    have q : ContDiff ℝ ∞ (fun a : P n × E n => a.1.2.2) := by fun_prop
    have v : ContDiff ℝ ∞ (fun a : P n × E n => wave ξ a.2) := (ws ξ).comp contDiff_snd
    exact ((B n).contDiff.comp h).smul (q.mul v)

private lemma jetGeneral {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → E n → ℂ) (a : ContDiff ℝ ∞ (Function.uncurry f)) :
    Continuous (fun p : X => (laplacian (f p) 0, fderiv ℝ (f p) 0)) := by
  have b := partialD f a
  have d := partialD (fun p => fderiv ℝ (f p)) b
  have c : Continuous (fun p : X => fderiv ℝ (fderiv ℝ (f p)) 0) :=
    d.continuous.comp (show Continuous (fun p : X => (p,(0:E n))) by fun_prop)
  refine Continuous.prodMk ?_ (b.continuous.comp (show Continuous (fun p : X => (p,(0:E n))) by fun_prop))
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ),iteratedFDeriv_two_apply]
  apply continuous_finsetSum
  intro i _
  exact (c.clm_apply continuous_const).clm_apply continuous_const

private lemma jets (ξ : E n) :
    Continuous (fun p : P n => (laplacian (family ξ p) 0, fderiv ℝ (family ξ p) 0)) :=
  jetGeneral (family ξ) (familySmooth ξ)

private lemma localG {x : E n} {f g : E n → ℂ} (e : f =ᶠ[𝓝 x] g) :
    G κ f x = G κ g x := by
  simp only [G, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ),iteratedFDeriv_two_apply,
    (e.fderiv (𝕜 := ℝ)).fderiv_eq, e.fderiv_eq]

private lemma bound (κ : ℝ) (ξ : E n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ x, ‖G κ (cut ξ r) x‖ ≤ D * (1 + ‖x‖^2) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1) |>.prod
    ((B n).hasCompactSupport.isCompact.prod (isCompact_closedBall (0:ℂ) 1))).exists_bound_of_continuousOn
      (jets ξ).continuousOn
  refine ⟨|C| * (1 + |κ|), by positivity, ?_⟩
  intro r hr x
  by_cases hx : r • x ∈ tsupport (B n)
  · let p : P n := (r,r • x,wave ξ x)
    have e : family ξ p = fun y => cut ξ r (x+y) := by
      funext y
      simp [family,p,cut,wave,smul_add,inner_add_left,add_mul,Complex.exp_add]
    have b := hC p ⟨⟨hr.1.le,hr.2⟩,hx,by simp [p,Metric.mem_closedBall,wn]⟩
    rw [e, fderiv_comp_add_left, add_zero] at b
    have l : laplacian (fun y => cut ξ r (x+y)) 0 = laplacian (cut ξ r) x := by
      simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin n) ℝ),iteratedFDeriv_comp_add_left,add_zero]
    rw [l,Prod.norm_def,max_le_iff] at b
    unfold G
    refine (norm_sub_le ..).trans ?_
    refine (add_le_add (b.1.trans (le_abs_self C))
      (((fderiv ℝ (cut ξ r) x).le_opNorm (κ • x)).trans
        (mul_le_mul_of_nonneg_right (b.2.trans (le_abs_self C)) (norm_nonneg _)))).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have hx' : ‖x‖ ≤ 1 + ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]
    nlinarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ |C| * |κ| by positivity),
      mul_nonneg (abs_nonneg C) (sq_nonneg ‖x‖)]
  · have he : cut ξ r =ᶠ[𝓝 x] (0 : E n → ℂ) := by
      filter_upwards [(show Continuous (fun y : E n => r • y) by fun_prop).continuousAt
        (isClosed_tsupport _ |>.isOpen_compl |>.mem_nhds hx)] with y hy
      simp [cut,image_eq_zero_of_notMem_tsupport hy]
    rw [localG he]
    simp only [G,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ), iteratedFDeriv_two_apply]
    simp
    positivity

private lemma near (ξ x : E n) : ∀ᶠ r : ℝ in 𝓝[>] 0, cut ξ r =ᶠ[𝓝 x] wave ξ := by
  have h : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 (0 : E n)) := by
    simpa using ((show
      Continuous (fun r : ℝ => r • x) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [h (Metric.ball_mem_nhds _ (B n).rIn_pos)] with r hr
  have hh : Tendsto (fun y => r • y) (𝓝 x) (𝓝 (r • x)) :=
    (show Continuous (fun y : E n => r • y) by fun_prop).tendsto x
  filter_upwards [hh (Metric.isOpen_ball.mem_nhds hr)] with y hy
  simp [cut,(B n).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]

private lemma limH (μ : ℝ → ProbabilityMeasure (E n)) (t : ℝ) (ξ : E n) :
    Tendsto (fun r => avg μ (cut ξ r) t) (𝓝[>] 0) (𝓝 (H μ t ξ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (F := cut ξ) (f := wave ξ) (μ := (μ t : Measure (E n))) (fun _ => 1)
  · exact Eventually.of_forall fun r => (smooth ξ r).continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun r => Eventually.of_forall fun x => by
      rw [cut,norm_smul,wn,mul_one,Real.norm_of_nonneg (B n).nonneg]
      exact (B n).le_one
  · exact integrable_const _
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((near ξ x).mono fun r h => h.eq_of_nhds.symm)

/- First pass to the limit against each law, then on the time interval. -/
private lemma limG (sol : IsFokkerPlanckSolution (ouPotential κ) (μ 0) μ)
    (M : Moments μ) (ξ : E n) {t : ℝ} (ht : 0 ≤ t) :
    H μ t ξ - H μ 0 ξ = ∫ s in (0:ℝ)..t, avg μ (G κ (wave ξ)) s := by
  obtain ⟨D,hD,b⟩ := bound κ ξ
  obtain ⟨C,c⟩ := M t ht
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have sub : Set.uIoc 0 t ⊆ Icc 0 t := by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self
  refine tendsto_nhds_unique_of_eventuallyEq ((limH μ t ξ).sub (limH μ 0 ξ))
    (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun r => avg μ (G κ (cut ξ r))) (fun _ => D * (1+C)) ?_ ?_
      intervalIntegrable_const ?_) ?_
  · filter_upwards [ev] with r hr
    obtain ⟨a,d⟩ := reg (κ := κ) (smooth ξ r) (supp ξ hr.1)
    exact ((avgC sol.2.1 a d).mono (sub.trans Icc_subset_Ici_self)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [ev] with r hr
    filter_upwards with s hs
    obtain ⟨hi,hc⟩ := c s (sub hs)
    have i := ((integrable_const (μ := (μ s : Measure (E n))) (1:ℝ)).add hi)
    refine (norm_integral_le_of_norm_le (i.const_mul D)
      (Eventually.of_forall (b r hr))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const]
    simp only [probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (by gcongr) hD
  · filter_upwards with s hs
    exact tendsto_integral_filter_of_dominated_convergence
      (fun x => D * (1 + ‖x‖^2))
      (ev.mono fun r hr => (reg (κ := κ) (smooth ξ r) (supp ξ hr.1)).1.aestronglyMeasurable)
      (ev.mono fun r hr => Eventually.of_forall (b r hr))
      (((integrable_const _).add (c s (sub hs)).1).const_mul D)
      (Eventually.of_forall fun x => tendsto_const_nhds.congr'
        ((near ξ x).mono fun r h => (localG h).symm))
  · exact ev.mono fun r hr => tests sol (smooth ξ r) (supp ξ hr.1) ht

private def R (κ : ℝ) (μ : ℝ → ProbabilityMeasure (E n)) (t : ℝ) (ξ : E n) :=
  -(‖ξ‖ : ℂ)^2 * H μ t ξ - κ * fderiv ℝ (H μ t) ξ ξ

private lemma rhs (M : Moments μ) {t : ℝ} (ht : 0 ≤ t) (ξ : E n) :
    avg μ (G κ (wave ξ)) t = R κ μ t ξ := by
  have i : Integrable (wave ξ) (μ t : Measure (E n)) :=
    Integrable.of_bound (ws ξ).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => (wn ξ x).le)
  have j : Integrable (fun x => (⟪x,ξ⟫ : ℂ) * wave ξ x) (μ t : Measure (E n)) := by
    refine (((lp M ht).integrable le_rfl).norm.mul_const ‖ξ‖).mono'
      (by unfold wave; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul,wn,mul_one,norm_real]
    exact norm_inner_le_norm _ _
  unfold avg R
  simp_rw [waveG]
  rw [integral_sub (i.const_mul _) ((j.const_mul _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,df M ht]
  rfl

private lemma rc (κ : ℝ) (hm : ContinuousOn μ (Ici 0)) (M : Moments μ) :
    ContinuousOn (Function.uncurry (R κ μ)) (S n) := by
  have a := hc hm
  have b := dc hm M
  unfold Function.uncurry R
  exact (((continuous_ofReal.comp continuous_snd.norm).pow 2).neg.continuousOn.mul a).sub
    (continuousOn_const.mul (b.clm_apply continuous_snd.continuousOn))

private lemma timeD (sol : IsFokkerPlanckSolution (ouPotential κ) (μ 0) μ)
    (M : Moments μ) {t : ℝ} (ht : 0 < t) (ξ : E n) :
    HasDerivAt (fun s => H μ s ξ) (R κ μ t ξ) t := by
  have c : ContinuousOn (avg μ (G κ (wave ξ))) (Ici 0) := by
    have h : ContinuousOn (fun s => R κ μ s ξ) (Ici 0) :=
      (rc κ sol.2.1 M).comp (f := fun s : ℝ => (s,ξ))
        (show ContinuousOn (fun s : ℝ => (s,ξ)) (Ici 0) by fun_prop)
        (fun _ hs => ⟨hs,mem_univ _⟩)
    exact h.congr fun _ hs => rhs M hs ξ
  have a := intervalIntegral.integral_hasDerivAt_right
    (c.mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht.le (μ := volume))
    ⟨Ici 0,Ici_mem_nhds ht,c.aestronglyMeasurable measurableSet_Ici⟩
    (c.continuousAt (Ici_mem_nhds ht))
  rw [← rhs M ht.le]
  refine (a.add_const (H μ 0 ξ)).congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht] with s hs
  exact sub_eq_iff_eq_add.mp (limG sol M ξ hs)

theorem equation : FourierPDESpec.equation := by
  intro n κ μ _ sol M
  refine ⟨hc sol.2.1,?_,fun t ht ξ => timeD sol M ht ξ⟩
  let U := Ioi (0:ℝ) ×ˢ (univ : Set (E n))
  have o : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have sub : U ⊆ S n := fun z hz => ⟨Ioi_subset_Ici_self hz.1,hz.2⟩
  let A := fun t ξ => ContinuousLinearMap.toSpanSingleton ℝ (R κ μ t ξ)
  let D := fun t => fderiv ℝ (H μ t)
  have ca : ContinuousOn (Function.uncurry A) U := by
    rw [continuousOn_clm_apply]
    intro y
    exact continuousOn_const.smul ((rc κ sol.2.1 M).mono sub)
  have cd : ContinuousOn (Function.uncurry D) U := (dc sol.2.1 M).mono sub
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn o.uniqueDiffOn]
  refine ⟨by simp,fun z => (A z.1 z.2).coprod (D z.1 z.2), contDiffOn_zero.mpr ?_,?_⟩
  · rw [continuousOn_clm_apply]
    intro y
    exact (ca.clm_apply continuousOn_const).add (cd.clm_apply continuousOn_const)
  · intro z hz
    have h := o.mem_nhds hz
    refine (hasStrictFDerivAt_uncurry_coprod (f := H μ) (f₁ := A) (f₂ := D)
      ?_ ?_ (ca.continuousAt h) (cd.continuousAt h)).hasFDerivAt.hasFDerivWithinAt
    · filter_upwards [h] with w hw
      exact (timeD sol M hw.1 w.2).hasFDerivAt
    · filter_upwards [h] with w hw
      have q : ContDiff ℝ 1 (H μ w.1) := by
        simpa using (contDiff_charFun (n:=1) (μ := (μ w.1 : Measure (E n)))
          (by simpa using lp M (sub hw).1))
      exact (q.differentiable (by simp) w.2).hasFDerivAt

end A056.OT.FourierPDE
