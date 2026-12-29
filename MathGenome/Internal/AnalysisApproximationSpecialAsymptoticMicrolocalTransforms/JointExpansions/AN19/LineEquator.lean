import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LineEquator
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OrthogonalCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LineAdjoint
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion

noncomputable section
open MeasureTheory Set JointExpansions.AN16 Filter Topology
open scoped ContDiff ComplexConjugate FourierTransform
namespace JointExpansions.AN19.LineEquator

theorem counting : Expected.counting := PolarVolume.zeroSphere

theorem frames : Expected.frames := by
  intro k c
  haveI : Fact (Module.finrank ℝ (E (k+1)) = k+1) := ⟨by simp [E]⟩
  have hc : c.val ≠ 0 := by
    have h := mem_sphere_zero_iff_norm.mp c.property
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  let e₀ : Frame c := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) k hc).repr.symm
  obtain ⟨F,hF,_,h⟩ := OrthogonalCoordinates.frame c
  let L := (perp c).subtypeL.comp e₀.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun p => F (p.1,L p.2), hF.comp
    (contDiffOn_fst.prodMk (L.contDiff.comp contDiff_snd).contDiffOn) (fun _ h => h), ?_⟩
  intro v hv
  obtain ⟨A,_,ha,_,e,he⟩ := h v hv
  exact ⟨e₀.trans e, fun y => (ha _).trans (he (e₀ y)).symm⟩

theorem rescale : Expected.rescale := by
  intro n b p R hR
  have h := Measure.integral_comp_mul_right (fun s => wave b p s (s / R)) R
  simpa only [mul_div_cancel_right₀ _ hR.ne', abs_of_pos (inv_pos.mpr hR),
    Complex.real_smul, Complex.ofReal_inv] using h

theorem inversion : Expected.inversion := by
  intro n b hb hc p
  let f := fun t : ℝ => b (t,0,p)
  have hf : ContDiff ℝ ∞ f := hb.comp (contDiff_id.prodMk contDiff_const)
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.intro (hc.isCompact.image continuous_fst)
    intro t ht
    by_contra h
    exact ht ⟨(t,0,p),subset_closure h,rfl⟩
  let g := hfc.toSchwartzMap hf
  have hi : (∫ s : ℝ, 𝓕 f s) = f 0 := by
    have h := congrFun (hf.continuous.fourierInv_fourier_eq g.integrable
      (𝓕 g).integrable) 0
    simpa [Real.fourierInv_eq'] using h
  have he (s : ℝ) : wave b p (s * (-2 * Real.pi)) 0 = 𝓕 f s := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold wave
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  have hs := Measure.integral_comp_mul_right (fun s => wave b p s 0) (-2 * Real.pi)
  simp only [he,hi] at hs
  simp only [abs_inv,neg_mul,abs_neg,abs_of_pos (by positivity : 0 < 2 * Real.pi),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at hs
  change _ = 2 * (Real.pi : ℂ) * f 0
  rw [hs, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast
    (by positivity : (2 : ℝ) * Real.pi ≠ 0)), one_mul]

variable {k : ℕ}

theorem latitude_dot (v : Direction (k+1)) (e : Frame v) (u : ℝ) (η : Direction k) :
    dot (latitude v e u η) v.val = u := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e η.val).property
  simp [dot, latitude, inner_add_left, real_inner_smul_left, hv, h]

theorem latitude_norm (v : Direction (k+1)) (e : Frame v) {u : ℝ} (hu : |u| ≤ 1)
    (η : Direction k) : ‖latitude v e u η‖ = 1 := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  have hη := mem_sphere_zero_iff_norm.mp η.property
  have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e η.val).property
  have h' : ‖(e η.val).val‖ = 1 := (e.norm_map _).trans hη
  have hp : 0 ≤ 1-u^2 := by nlinarith [sq_abs u, abs_nonneg u]
  have hs : ‖latitude v e u η‖ ^ 2 = 1 := by
    unfold latitude
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm, h]
    simp [norm_smul,hv,h', Real.sq_sqrt hp]
  nlinarith [norm_nonneg (latitude v e u η)]

open private transfer smoothCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
open C01_01

private theorem addSymbol {n : ℕ} {m : ℝ} {a b : Sym n}
    (ha : IsSymbol univ m a) (hb : IsSymbol univ m b) : IsSymbol univ m (a + b) := by
  have aux (ds : List (E n × E n)) :
      ContDiff ℝ ∞ (partials ds a) ∧ ContDiff ℝ ∞ (partials ds b) ∧
      partials ds (a+b) = partials ds a + partials ds b := by
    induction ds with
    | nil =>
      exact ⟨by simpa [partials,contDiffOn_univ] using ha.2.1, by simpa [partials,contDiffOn_univ] using hb.2.1,rfl⟩
    | cons v ds ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih
      refine ⟨(h₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
        (h₂.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,?_⟩
      funext z
      change fderiv ℝ (partials ds (a+b)) z v = _
      rw [h₃, fderiv_add (h₁.differentiable (by simp) z) (h₂.differentiable (by simp) z)]
      rfl
  refine ⟨isOpen_univ, ha.2.1.add hb.2.1, ?_⟩
  intro K hK hc α β
  obtain ⟨A,hA,h⟩ := ha.2.2 K hK hc α β
  obtain ⟨B,hB,g⟩ := hb.2.2 K hK hc α β
  refine ⟨A+B,add_nonneg hA hB,fun x hx ξ => ?_⟩
  rw [add_mul, mixed, (aux _).2.2, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (h x hx ξ) (g x hx ξ))

private theorem extendExpansion {n : ℕ} {a b c : Sym n} {κ ψ : E n → ℂ} {d : ℕ → Sym n}
    (ha : ContDiff ℝ ∞ a) (hb : ClassicalExpansion univ (-1) b ψ d)
    (hc : Smoothing univ c) (hk : SymbolCutoff κ)
    (he : ∀ z, κ z.2 * a z = b z + c z) :
    ClassicalExpansion univ (-1) a ψ d := by
  obtain ⟨R,hR⟩ := hk.2.2
  have eq (z : E n × E n) (hz : R < ‖z.2‖) : a z = b z + c z := by
    simpa only [hR _ hz, one_mul] using he z
  refine ⟨transfer isOpen_univ ha.contDiffOn (addSymbol hb.1 (hc _)).2.2 R eq,
    hb.2.1,hb.2.2.1,?_⟩
  intro N hN
  refine transfer isOpen_univ ?_ (addSymbol (hb.2.2.2 N hN) (hc _)).2.2 R ?_
  · unfold remainderSym
    apply ha.contDiffOn.sub
    apply ContDiffOn.sum
    intro i _ z hz
    exact (smoothCut isOpen_univ (hb.2.2.1 i).2 hb.2.1 hz.1).contDiffWithinAt
  · intro z hz
    simp only [Pi.add_apply,remainderSym,eq z hz]
    ring

theorem existsBand : ∃ ψ, Band ψ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1/2,3/4,by norm_num,by norm_num⟩
  refine ⟨fun u => ↑(f u), Complex.ofRealCLM.contDiff.comp f.contDiff, ?_, ?_⟩
  · filter_upwards [f.eventuallyEq_one] with u hu
    simp [hu]
  · intro u hu
    dsimp only
    rw [f.zero_of_le_dist (x := u) (by simpa [f] using hu),Complex.ofReal_zero]

theorem existsCutoff (n : ℕ) : ∃ κ : E n → ℂ, SymbolCutoff κ := by
  let f : ContDiffBump (0 : E n) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨fun u => 1 - ↑(f u), by exact contDiff_const.sub (show ContDiff ℝ ∞ (fun u => (f u : ℂ)) from Complex.ofRealCLM.contDiff.comp f.contDiff),
    ?_,2,?_⟩
  · filter_upwards [f.eventuallyEq_one] with u hu
    simp [hu]
  · intro u hu
    dsimp only
    rw [f.zero_of_le_dist (x := u) (by simpa [f] using hu.le),Complex.ofReal_zero,sub_zero]

theorem assemble (hoff : Expected.away) (hred : Expected.reduction)
    (hexp : Expected.expansion)
    (hsm : ∀ {k : ℕ}, 1 ≤ k → ∀ (w : LineAdjoint.Weight (k+1)) χ,
      TimeCut χ → ContDiff ℝ ∞ (localSymbol w χ)) :
    Expected.normalExpansion := by
  intro k hk w χ hχ
  obtain ⟨ψ,hψ⟩ := existsBand
  obtain ⟨κ,hκ⟩ := existsCutoff (k+1)
  obtain ⟨b,hb,hc,he,hs⟩ := hred hk w χ ψ hχ hψ
  obtain ⟨φ,a,ha,hlead⟩ := hexp b hb hc κ hκ
  have ho := hoff (Nat.succ_le_succ hk) w χ ψ κ hχ hψ hκ
  refine ⟨φ,a,extendExpansion (hsm hk w χ hχ) ha ho hκ ?_,?_⟩
  · rintro ⟨x,ξ⟩
    by_cases h : ξ = 0
    · simp [h, show κ 0 = 0 from hκ.2.1.self_of_nhds]
    · simp only [hs x ξ h]
      ring
  · intro x v e R hR
    have hn : ‖R • v.val‖ = R := by
      rw [norm_smul,Real.norm_of_nonneg hR.le,mem_sphere_zero_iff_norm.mp v.property,mul_one]
    have hu : unitVec (R • v.val) = v.val := by
      rw [unitVec,hn, inv_smul_smul₀ hR.ne']
    rw [← hlead x (mem_univ _) _ (norm_ne_zero_iff.mp (show ‖R • v.val‖ ≠ 0 by rw [hn]; exact hR.ne'))]
    simp only [hn,hu,he 0 0 x v e,hχ.2.2.self_of_nhds,hψ.2.1.self_of_nhds]
    simp [density,latitude,Complex.conj_mul']

section ParameterIntegral
variable {V Y Z A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  {μ : Measure A} [IsFiniteMeasure μ] {K : Set A}

private theorem finiteIntegralAux (hK : IsCompact K) (hm : ∀ᵐ a ∂μ, a ∈ K)
    {g : A → Y} (hg : Continuous g) (n : ℕ) (F : V × Y → Z)
    (hF : ∀ x a, ContDiffAt ℝ (↑n + 1) F (x,g a)) :
    ContDiff ℝ n (fun x => ∫ a, F (x,g a) ∂μ) := by
  induction n generalizing Z with
  | _ =>
    let L := ContinuousLinearMap.inl ℝ V Y
    let D := fun p => (fderiv ℝ F p).comp L
    have hd (x : V) (a : A) := (hF x a).fderiv_right_succ.clm_comp (contDiffAt_const (c := L))
    have cf (x : V) : Continuous (fun a => F (x,g a)) :=
      continuous_iff_continuousAt.mpr fun a =>
        (hF x a).continuousAt.comp (f := fun a => (x,g a)) (continuousAt_const.prodMk hg.continuousAt)
    have cd : Continuous (fun p : V × A => D (p.1,g p.2)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (hd p.1 p.2).continuousAt.comp (f := fun p : V × A => (p.1,g p.2)) (continuousAt_fst.prodMk (hg.continuousAt.comp continuousAt_snd))
    have der (x : V) : HasFDerivAt (fun y => ∫ a, F (y,g a) ∂μ)
        (∫ a, D (x,g a) ∂μ) x := by
      obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
        cd.continuousOn
      have hi : Integrable (fun a => F (x,g a)) μ := by
        obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (cf x).continuousOn
        exact (integrable_const B).mono' (cf x).aestronglyMeasurable
          (hm.mono fun a ha => hB a ha)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun y a => F (y,g a)) (F' := fun y a => D (y,g a))
        (Metric.closedBall_mem_nhds x zero_lt_one)
        (Eventually.of_forall fun y => (cf y).aestronglyMeasurable) hi
        (cd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (hm.mono fun a ha y hy => hC (y,a) ⟨hy,ha⟩) (integrable_const C) ?_
      filter_upwards with a
      intro y _
      exact ((hF y a).differentiableAt (by simp)).hasFDerivAt.comp y
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (g a) y))
    first
    | exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (der x).continuousAt)
    | rename_i m ih _ _ _
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x => (der x).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (fun y => ∫ a, F (y,g a) ∂μ) = fun x => ∫ a, D (x,g a) ∂μ from
        funext fun x => (der x).fderiv]
      exact ih D (fun y a => by simpa only [Nat.cast_succ] using hd y a)

private theorem smoothIntegralAux (hK : IsCompact K) (hm : ∀ᵐ a ∂μ, a ∈ K)
    {g : A → Y} (hg : Continuous g) (n : ℕ) (F : V × Y → Z)
    (hF : ∀ x a, ContDiffAt ℝ ∞ F (x,g a)) :
    ContDiff ℝ n (fun x => ∫ a, F (x,g a) ∂μ) := by
  exact finiteIntegralAux hK hm hg n F (fun x a => (hF x a).of_le (by simp))
end ParameterIntegral

theorem localSmooth {n : ℕ} [NeZero n] (w : LineAdjoint.Weight n)
    (χ : ℝ → ℂ) (hχ : TimeCut χ) : ContDiff ℝ ∞ (localSymbol w χ) := by
  letI : IsFiniteMeasure (surfaceMeasure n) := (PolarVolume.sphere n).1
  let K := (univ : Set (Direction n)) ×ˢ tsupport χ
  have hK : IsCompact K := isCompact_univ.prod hχ.2.1.isCompact
  let μ := ((surfaceMeasure n).prod (volume : Measure ℝ)).restrict K
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let g := fun a : Direction n × ℝ => (a.1.val,a.2)
  have hg : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let F := fun p : (E n × E n) × E n × ℝ =>
    Complex.exp (Complex.I * ↑(p.2.2 * dot p.2.1 p.1.2)) *
    (χ p.2.2 * (conj (w.W (p.1.1,p.2.1)) * w.W (p.1.1 + p.2.2 • p.2.1,p.2.1)))
  have hf (z : E n × E n) (a : Direction n × ℝ) : ContDiffAt ℝ ∞ F (z,g a) := by
    have hn : a.1.val ≠ 0 := norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp a.1.property]; norm_num)
    have hw (b : (E n × E n) × E n × ℝ → E n) (hb : ContDiffAt ℝ ∞ b (z,g a)) :
        ContDiffAt ℝ ∞ (fun p => w.W (b p,p.2.1)) (z,g a) :=
      (w.smooth.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
        (show (b (z,g a),(g a).1).2 ≠ 0 from hn))).comp (z,g a) (hb.prodMk (contDiffAt_snd.fst))
    unfold F dot
    apply ContDiffAt.mul
    · apply ContDiffAt.cexp
      apply contDiffAt_const.mul
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp (z,g a)
        (contDiffAt_snd.snd.mul (contDiffAt_snd.fst.inner ℝ contDiffAt_fst.snd))
    exact (hχ.1.contDiffAt.comp _ (by fun_prop)).mul
      ((Complex.conjCLE.contDiff.contDiffAt.comp _ (hw (fun p => p.1.1) (by fun_prop))).mul
        (hw (fun p => p.1.1 + p.2.2 • p.2.1) (by fun_prop)))
  have eq : localSymbol w χ = fun z => ∫ a, F (z,g a) ∂μ := by
    funext z
    have cf : Continuous (fun a => F (z,g a)) :=
      continuous_iff_continuousAt.mpr fun a =>
        (hf z a).continuousAt.comp (f := fun a => (z,g a)) (continuousAt_const.prodMk hg.continuousAt)
    have hμ : μ = (surfaceMeasure n).prod (volume.restrict (tsupport χ)) := by
      simp [μ,K,← Measure.prod_restrict]
    have hi : Integrable (fun a => F (z,g a)) μ :=
      cf.continuousOn.integrableOn_compact hK
    rw [hμ] at hi ⊢
    rw [integral_prod _ hi]
    unfold localSymbol
    apply integral_congr_ae
    filter_upwards with θ
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [F,g,image_eq_zero_of_notMem_tsupport ht]
  rw [eq,contDiff_infty]
  exact fun m => smoothIntegralAux hK (ae_restrict_mem hK.measurableSet) hg m F hf

theorem normalExpansion_of_parts (hoff : Expected.away) (hred : Expected.reduction)
    (hexp : Expected.expansion) : Expected.normalExpansion :=
  assemble hoff hred hexp (fun _ w χ hχ => localSmooth w χ hχ)

section Taylor
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- One step of Taylor division in the inverse radius, retaining all parameters. -/
def divideProfile (A : ℝ × P → ℂ) (p : ℝ × P) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ A (t * p.1,p.2) (1,0)

theorem smoothDivide {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (divideProfile A) := by
  let F := fun p : (ℝ × P) × ℝ => fderiv ℝ A (p.2 * p.1.1,p.1.2) (1,0)
  have hf : ContDiff ℝ ∞ F :=
    ((ha.fderiv_right (m := ∞) (by simp)).comp
      ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd)).clm_apply contDiff_const
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (measure_Ioc_lt_top.ne)
  unfold divideProfile
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [contDiff_infty]
  intro n
  exact smoothIntegralAux isCompact_Icc
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h)
    continuous_id n F (fun _ _ => hf.contDiffAt)

theorem divideIdentity {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (r : ℝ) (p : P) :
    (r : ℂ) * divideProfile A (r,p) = A (r,p) - A (0,p) := by
  let f := fun t : ℝ => A (t,p)
  let d := fun t : ℝ => fderiv ℝ A (t,p) (1,0)
  have hd : Continuous d :=
    ((ha.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hder (t : ℝ) : HasDerivAt f (d t) t := by
    exact ((ha.differentiable (by simp) (t,p)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := f) (f' := d) (z₀ := 0) (z₁ := r)
    (hd.comp (by fun_prop : Continuous (fun t : ℝ => 0 + t • r))).continuousOn
    (fun t _ => hder _)
  simpa [Complex.real_smul,divideProfile,f,d] using h

def profiles (A : ℝ × P → ℂ) : ℕ → ℝ × P → ℂ
  | 0 => A
  | n+1 => divideProfile (profiles A n)

theorem smoothProfiles {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (n : ℕ) :
    ContDiff ℝ ∞ (profiles A n) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact smoothDivide ih

theorem profileRemainder {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A)
    (r : ℝ) (p : P) (n : ℕ) :
    A (r,p) - ∑ j ∈ Finset.range n, (r : ℂ)^j * profiles A j (0,p) =
      (r : ℂ)^n * profiles A n (r,p) := by
  induction n with
  | zero => simp [profiles]
  | succ n ih =>
    rw [Finset.sum_range_succ,← sub_sub,ih,pow_succ,mul_assoc,profiles,
      divideIdentity (smoothProfiles ha n),mul_sub]
end Taylor

section Scaling
variable {n : ℕ}
abbrev Phase (n : ℕ) := E n × E n

def dilate (n : ℕ) (t : ℝ) : Phase n →L[ℝ] Phase n :=
  (ContinuousLinearMap.fst ℝ (E n) (E n)).prod
    (t⁻¹ • ContinuousLinearMap.snd ℝ (E n) (E n))

/-- On fixed nonzero covectors z.2, pull back by ξ = z.2 / t. After extracting t^d the remaining factor extends smoothly across t = 0. -/
def Rescaled (a : Sym n) (d : ℕ) : Prop :=
  ∃ (R : ℝ) (F : ℝ × Phase n → ℂ),
    (∀ p, p.2.2 ≠ 0 → ContDiffAt ℝ ∞ F p) ∧
    ∀ t : ℝ, 0 < t → ∀ z : Phase n, z.2 ≠ 0 → R < ‖(dilate n t z).2‖ →
      a (dilate n t z) = (t : ℂ)^d * F (t,z)

theorem rescaledDerivative {a : Sym n} {d q : ℕ} (ha : ContDiff ℝ ∞ a)
    (h : Rescaled a d) (v : Phase n)
    (hv : ∀ t : ℝ, 0 < t → dilate n t (t^q • v) = v) :
    Rescaled (fun z => fderiv ℝ a z v) (d+q) := by
  obtain ⟨R,F,hF,he⟩ := h
  refine ⟨R,fun p => fderiv ℝ F p (0,v), fun p hp =>
    ((hF p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,?_⟩
  intro t ht z hz hr
  have eq : (fun w => a (dilate n t w)) =ᶠ[𝓝 z]
      fun w => (t : ℂ)^d * F (t,w) := by
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hz,
      (isOpen_lt continuous_const ((dilate n t).continuous.snd.norm)).mem_nhds hr]
      with w hw hw'
    exact he t ht w hw hw'
  have hl := (ha.differentiable (by simp) (dilate n t z)).hasFDerivAt.comp z
    (dilate n t).hasFDerivAt
  have hr' := ((hF (t,z) hz).differentiableAt (by simp)).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z))
  have hh := hl.unique ((hr'.const_mul ((t : ℂ)^d)).congr_of_eventuallyEq eq)
  have hh' := DFunLike.congr_fun hh (t^q • v)
  simp only [ContinuousLinearMap.comp_apply, hv t ht, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] at hh'
  dsimp only
  rw [hh',pow_add,mul_assoc]
  have heq : ((0 : ℝ),t^q • v) = t^q • ((0 : ℝ),v) := by simp
  rw [heq,map_smul,Complex.real_smul,Complex.ofReal_pow]

private theorem smoothPartials {a : Sym n} (ha : ContDiff ℝ ∞ a) (ds : List (Phase n)) :
    ContDiff ℝ ∞ (partials ds a) := by
  induction ds with
  | nil => exact ha
  | cons v ds ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Differentiating in x preserves the exponent. For a frequency direction v, use t • v before dilation and gain one power of t. -/
theorem rescaledMixed {a : Sym n} {d : ℕ} (ha : ContDiff ℝ ∞ a)
    (h : Rescaled a d) (α β : MI n) :
    Rescaled (mixed α β a) (d + ∑ i, β i) := by
  have hy (l : List (E n)) : Rescaled (partials (l.map (fun v => (0,v))) a) (d + l.length) := by
    induction l with
    | nil => exact h
    | cons v l ih =>
      exact rescaledDerivative (q := 1) (smoothPartials ha _) ih (0,v) (by
        intro t ht
        simp [dilate,inv_smul_smul₀ ht.ne'])
  have hx (l : List (E n)) :
      Rescaled (partials (l.map (fun v => (v,0)) ++ (coords β).map (fun v => (0,v))) a)
        (d + (coords β).length) := by
    induction l with
    | nil => exact hy _
    | cons v l ih =>
      exact rescaledDerivative (q := 0) (smoothPartials ha _) ih (v,0) (by
        intro t ht
        simp [dilate])
  have hl : (coords β).length = ∑ i, β i := by
    simp [coords,List.length_flatMap,← List.ofFn_eq_map,List.sum_ofFn]
  rw [← hl]
  exact hx _
end Scaling

section Bounds
variable {n : ℕ}

theorem rescaledBound {a : Sym n} {d : ℕ} (ha : Continuous a) (h : Rescaled a d)
    {K : Set (E n)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ‖a (x,ξ)‖ * rho ξ ^ d ≤ C := by
  obtain ⟨R,F,hF,he⟩ := h
  have hc : Continuous (fun z : Phase n => ‖a z‖ * rho z.2 ^ d) := by
    unfold rho
    exact ha.norm.mul ((continuous_const.add (continuous_snd.norm.pow 2)).sqrt.pow d)
  obtain ⟨A,hA⟩ := (hk.prod (isCompact_closedBall (0 : E n) (max 1 R))).exists_bound_of_continuousOn
    hc.continuousOn
  have hcf : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ K ×ˢ Metric.sphere 0 1) := by
    intro p hp
    exact (hF p (norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hp.2.2]; norm_num))).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (hk.prod (isCompact_sphere _ _))).exists_bound_of_continuousOn hcf
  refine ⟨max |A| (|B| * 2^d),by positivity,fun x hx ξ => ?_⟩
  rcases le_or_gt ‖ξ‖ (max 1 R) with hξ|hξ
  · have hb := hA (x,ξ) ⟨hx,by simpa using hξ⟩
    exact le_max_of_le_left ((le_abs_self _).trans (hb.trans (le_abs_self _)))
  obtain ⟨h1,hR⟩ := max_lt_iff.mp hξ
  have h0 : 0 < ‖ξ‖ := by linarith
  let t := ‖ξ‖⁻¹
  have ht : 0 < t := inv_pos.mpr h0
  have hu : ‖t • ξ‖ = 1 := by rw [norm_smul,Real.norm_of_nonneg ht.le,inv_mul_cancel₀ h0.ne']
  have hd : dilate n t (x,t • ξ) = (x,ξ) := by simp [dilate,inv_smul_smul₀ ht.ne']
  have hb := hB (t,x,t • ξ) ⟨⟨ht.le,inv_le_one_of_one_le₀ h1.le⟩,hx,
    mem_sphere_zero_iff_norm.mpr hu⟩
  have hval := he t ht (x,t • ξ) (norm_ne_zero_iff.mp (by dsimp; rw [hu];norm_num)) (by
    rw [hd]; exact hR)
  rw [hd] at hval
  have hr : t * rho ξ ≤ 2 := by
    rw [show t = ‖ξ‖⁻¹ from rfl,inv_mul_le_iff₀ h0]
    unfold rho
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  apply le_max_of_le_right
  rw [hval,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le,
    mul_comm (t^d),mul_assoc,← mul_pow]
  exact mul_le_mul (hb.trans (le_abs_self _))
    (pow_le_pow_left₀ (by unfold rho; positivity) hr d) (by unfold rho; positivity) (abs_nonneg _)

theorem rescaledSymbol {a : Sym n} {d : ℕ} (ha : ContDiff ℝ ∞ a) (h : Rescaled a d) :
    IsSymbol univ (-(d : ℝ)) a := by
  refine ⟨isOpen_univ,ha.contDiffOn,?_⟩
  intro K _ hk α β
  obtain ⟨C,hC,hb⟩ := rescaledBound (smoothPartials ha _).continuous (rescaledMixed ha h α β) hk
  refine ⟨C,hC,fun x hx ξ => ?_⟩
  have hp : 0 < rho ξ := by unfold rho; positivity
  rw [← neg_add', Real.rpow_neg hp.le,← Nat.cast_add,Real.rpow_natCast,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (hb x hx ξ)
end Bounds

section Radial
variable {n : ℕ}
abbrev Profile (n : ℕ) := ℝ × Phase n → ℂ

def radial (d : ℕ) (A : Profile n) : Sym n := fun z =>
  ((‖z.2‖⁻¹ : ℝ) : ℂ)^d * A (‖z.2‖⁻¹,z.1,unitVec z.2)

theorem unitVec_smul (ξ : E n) {t : ℝ} (ht : 0 < t) :
    unitVec (t • ξ) = unitVec ξ := by
  unfold unitVec
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_inv_rev,smul_smul, mul_assoc,
    inv_mul_cancel₀ ht.ne',mul_one]

theorem radialRescaled (d : ℕ) {A : Profile n} (hA : ContDiff ℝ ∞ A)
    {κ : E n → ℂ} (hκ : SymbolCutoff κ) :
    Rescaled (fun z => κ z.2 * radial d A z) d := by
  obtain ⟨R,hR⟩ := hκ.2.2
  refine ⟨R,fun p => ((‖p.2.2‖⁻¹ : ℝ) : ℂ)^d *
    A (p.1 * ‖p.2.2‖⁻¹,p.2.1,unitVec p.2.2),?_,?_⟩
  · intro p hp
    have hi : ContDiffAt ℝ ∞ (fun q : ℝ × Phase n => ‖q.2.2‖⁻¹) p :=
      (contDiffAt_snd.snd.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hi).pow d).mul
      (hA.contDiffAt.comp p ((contDiffAt_fst.mul hi).prodMk
        (contDiffAt_snd.fst.prodMk (hi.smul contDiffAt_snd.snd))))
  · intro t ht z hz hr
    dsimp only
    rw [hR _ hr,one_mul]
    change radial d A (z.1,t⁻¹ • z.2) = _
    simp only [radial,unitVec_smul _ (inv_pos.mpr ht),norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ht).le,mul_inv,inv_inv,Complex.ofReal_mul,mul_pow,mul_assoc]

theorem radialSmooth (d : ℕ) {A : Profile n} (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ (radial d A) (univ ×ˢ {ξ | ξ ≠ 0}) := by
  intro z hz
  have hi : ContDiffAt ℝ ∞ (fun q : Phase n => ‖q.2‖⁻¹) z :=
    (contDiffAt_snd.norm ℝ hz.2).inv (norm_ne_zero_iff.mpr hz.2)
  exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp z hi).pow d).mul
    (hA.contDiffAt.comp z (hi.prodMk
      (contDiffAt_fst.prodMk (hi.smul contDiffAt_snd))))).contDiffWithinAt

theorem radialSymbol (d : ℕ) {A : Profile n} (hA : ContDiff ℝ ∞ A)
    {κ : E n → ℂ} (hκ : SymbolCutoff κ) :
    IsSymbol univ (-(d : ℝ)) (fun z => κ z.2 * radial d A z) :=
  rescaledSymbol (contDiff_iff_contDiffAt.mpr fun _ =>
    smoothCut isOpen_univ (radialSmooth d hA) hκ (mem_univ _)) (radialRescaled d hA hκ)

def frozen (A : Profile n) (j : ℕ) : Profile n :=
  fun p => profiles A j (0,p.2)

theorem radialClassical {A : Profile n} (hA : ContDiff ℝ ∞ A)
    {κ : E n → ℂ} (hκ : SymbolCutoff κ) :
    ClassicalExpansion univ (-1) (fun z => κ z.2 * radial 1 A z) κ
      (fun j => radial (1+j) (frozen A j)) := by
  have hf (j : ℕ) : ContDiff ℝ ∞ (frozen A j) :=
    (smoothProfiles hA j).comp (contDiff_const.prodMk contDiff_snd)
  refine ⟨by simpa using radialSymbol 1 hA hκ,hκ,?_,?_⟩
  · intro j
    refine ⟨?_,radialSmooth _ (hf j)⟩
    intro x _ ξ hξ r hr
    rw [show (-1 : ℝ) - j = -((1+j : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hr.le,Real.rpow_natCast,Complex.real_smul]
    simp only [radial,frozen,unitVec_smul _ hr,norm_smul,Real.norm_of_nonneg hr.le,
      mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,inv_pow,mul_assoc]
  · intro N _
    have he : remainderSym (fun z => κ z.2 * radial 1 A z) κ
        (fun j => radial (1+j) (frozen A j)) N =
        fun z => κ z.2 * radial (1+N) (profiles A N) z := by
      funext z
      simp only [remainderSym,radial,frozen,pow_add,pow_one,mul_assoc,
        ← Finset.mul_sum,← mul_sub,profileRemainder hA]
    rw [he,show (-1 : ℝ) - N = -((1+N : ℕ) : ℝ) by push_cast; ring]
    exact radialSymbol _ (smoothProfiles hA N) hκ

def waveProfile (b : Amp n) : Profile n := fun p =>
  ∫ s : ℝ, wave b p.2 s (s * p.1)

theorem expansion_of_smooth (h : ∀ {n : ℕ} (b : Amp n), ContDiff ℝ ∞ b →
    HasCompactSupport b → ContDiff ℝ ∞ (waveProfile b)) : Expected.expansion := by
  intro n b hb hc κ hκ
  have he : scaled b = radial 1 (waveProfile b) := by
    funext z
    simp [scaled,radial,waveProfile,div_eq_mul_inv]
  rw [he]
  refine ⟨κ,_,radialClassical (h b hb hc) hκ,?_⟩
  intro x _ ξ hξ
  simp [radial,frozen,profiles,waveProfile,inversion b hb hc]
  ring
end Radial

section Moments
variable {V Y Z W A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  {μ : Measure A}

open ContinuousLinearMap in
def composeBoth (L : V →L[ℝ] Y) (M : Z →L[ℝ] W) : (Y →L[ℝ] Z) →L[ℝ] V →L[ℝ] W :=
  (compL ℝ V Z W M).comp ((compL ℝ V Y Z).flip L)

theorem composeBoth_bound (L : V →L[ℝ] Y) (M : Z →L[ℝ] W) :
    ‖composeBoth L M‖ ≤ ‖M‖ * ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  change ‖M.comp (B.comp L)‖ ≤ _
  calc
    _ ≤ ‖M‖ * (‖B‖ * ‖L‖) := (M.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (B.opNorm_comp_le L) (norm_nonneg _))
    _ = _ := by ring

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 800000 in
/-- For parameter x, differentiate the integral of M(a)b(u(a) + L(a)x). Each derivative introduces one more L(a), controlled by the next moment. -/
theorem smoothAffineIntegral {u : A → Y} (hu : Continuous u)
    {L : A → V →L[ℝ] Y} (hl : Continuous L)
    (m : ℕ) {M : A → Z →L[ℝ] W} (hm : Continuous M)
    (hi : ∀ j ≤ m+1, ∃ g : A → ℝ, Integrable g μ ∧ ∀ a, ‖M a‖ * ‖L a‖^j ≤ g a)
    {b : Y → Z} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ContDiff ℝ m (fun x => ∫ a, M a (b (u a + L a x)) ∂μ) := by
  induction m generalizing Z W with
  | _ =>
    let D := fun a => composeBoth (L a) (M a)
    have hd : Continuous D := by unfold D composeBoth; fun_prop
    let F := fun x a => M a (b (u a + L a x))
    let G := fun x a => D a (fderiv ℝ b (u a + L a x))
    have cf (x : V) : Continuous (F x) :=
      hm.clm_apply (hb.continuous.comp (hu.add (hl.clm_apply continuous_const)))
    have hb' := hb.fderiv_right (m := ∞) (by simp)
    have cg (x : V) : Continuous (G x) :=
      hd.clm_apply (hb'.continuous.comp (hu.add (hl.clm_apply continuous_const)))
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hb.continuous
    obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hb'.continuous
    obtain ⟨g₀,iM,h₀⟩ := hi 0 (by omega)
    obtain ⟨g₁,iD,h₁⟩ := hi 1 (by omega)
    simp only [pow_zero,mul_one] at h₀
    simp only [pow_one] at h₁
    have der (x : V) : HasFDerivAt (fun y => ∫ a, F y a ∂μ) (∫ a, G x a ∂μ) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G)
        univ_mem (Eventually.of_forall fun y => (cf y).aestronglyMeasurable)
        ((iM.mul_const B).mono' (cf x).aestronglyMeasurable ?_)
        (cg x).aestronglyMeasurable ?_ (iD.mul_const C) ?_
      · filter_upwards with a
        exact ((M a).le_opNorm _).trans (mul_le_mul (h₀ a) (hB _) (norm_nonneg _)
          ((norm_nonneg _).trans (h₀ a)))
      · filter_upwards with a
        intro y _
        have hle : ‖D a‖ ≤ g₁ a := (composeBoth_bound _ _).trans (h₁ a)
        exact ((D a).le_opNorm _).trans (mul_le_mul hle (hC _) (norm_nonneg _)
          ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (h₁ a)))
      · filter_upwards with a
        intro y _
        exact (M a).hasFDerivAt.comp y (((hb.differentiable (by simp) _).hasFDerivAt).comp y
          ((L a).hasFDerivAt.const_add (u a)))
    first
    | exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (der x).continuousAt)
    | rename_i k ih _ _ _ _ _
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x => (der x).differentiableAt, by simp, ?_⟩
      change ContDiff ℝ _ (fderiv ℝ (fun y => ∫ a, F y a ∂μ))
      rw [show fderiv ℝ (fun y => ∫ a, F y a ∂μ) = fun x => ∫ a, G x a ∂μ from
        funext fun x => (der x).fderiv]
      refine ih hd ?_ hb' (hc.fderiv ℝ)
      intro j hj
      obtain ⟨g,hg,h⟩ := hi (j+1) (by omega)
      refine ⟨g,hg,fun a => le_trans ?_ (h a)⟩
      rw [pow_succ',← mul_assoc]
      exact mul_le_mul_of_nonneg_right (composeBoth_bound _ _) (by positivity)
end Moments

section FourierDecay
variable {n : ℕ} {b : Amp n}

def timeD (b : Amp n) : Amp n := fun z => fderiv ℝ b z (1,0)

theorem smoothTimeD (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (timeD b) :=
  (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem compactTimeD (hc : HasCompactSupport b) : HasCompactSupport (timeD b) :=
  hc.fderiv_apply ℝ (1,0)

theorem waveIntegrable (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (p : Phase n) (s u : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (Complex.I * ↑(t * s)) * b (t,u,p)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (by fun_prop : Continuous (fun t : ℝ => Complex.exp (Complex.I * ↑(t * s)))).mul
      (hb.continuous.comp (continuous_id.prodMk continuous_const))
  apply HasCompactSupport.intro (hc.isCompact.image continuous_fst)
  intro t ht
  rw [image_eq_zero_of_notMem_tsupport (show (t,u,p) ∉ tsupport b from
    fun h => ht ⟨_,h,rfl⟩),mul_zero]

theorem waveFourier (b : Amp n) (p : Phase n) (s u : ℝ) :
    wave b p s u = 𝓕 (fun t : ℝ => b (t,u,p)) (s / (-2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold wave
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul]
  congr 2
  rw [show -2 * Real.pi * t * (s / (-2 * Real.pi)) = t*s by
    have := Real.pi_pos
    field_simp]
  ring

theorem waveTimeDAt (p : Phase n) (s u : ℝ)
    (hdiff : ∀ t, DifferentiableAt ℝ b (t,u,p))
    (hf : Integrable fun t : ℝ => b (t,u,p))
    (hi' : Integrable fun t : ℝ => timeD b (t,u,p)) :
    wave (timeD b) p s u = -Complex.I * s * wave b p s u := by
  let f := fun t : ℝ => b (t,u,p)
  have hd (t : ℝ) : HasDerivAt f (timeD b (t,u,p)) t :=
    ((hdiff t).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (u,p)))
  have he : deriv f = fun t => timeD b (t,u,p) := funext fun t => (hd t).deriv
  have hi : Integrable (deriv f) := by rw [he]; exact hi'
  change Integrable f at hf
  rw [waveFourier,waveFourier,← he,Real.fourier_deriv hf (fun t => (hd t).differentiableAt) hi]
  dsimp only [f]
  rw [smul_eq_mul]
  congr 1
  push_cast
  have hn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem waveTimeD (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (p : Phase n) (s u : ℝ) :
    wave (timeD b) p s u = -Complex.I * s * wave b p s u := by
  apply waveTimeDAt p s u (fun t => hb.differentiable (by simp) _)
  · simpa using waveIntegrable hb hc p 0 u
  · simpa using waveIntegrable (smoothTimeD hb) (compactTimeD hc) p 0 u

/-- Apply (1 − ∂ₜ²)^m on the time side. The multiplier controls growth from parameter derivatives in waveProfileSmooth. -/
theorem waveWeights (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (m : ℕ) :
    ∃ c : Amp n, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧
      ∀ p s u, wave c p s u = (↑(1+s^2 : ℝ) : ℂ)^m * wave b p s u := by
  induction m with
  | zero => exact ⟨b,hb,hc,fun _ _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨c,hc,hk,he⟩ := ih
    have hd := smoothTimeD hc
    have ht := compactTimeD hk
    refine ⟨c - timeD (timeD c),hc.sub (smoothTimeD hd),hk.sub (compactTimeD ht),?_⟩
    intro p s u
    have eq : wave (c - timeD (timeD c)) p s u =
        wave c p s u - wave (timeD (timeD c)) p s u := by
      simp only [wave,Pi.sub_apply,mul_sub,integral_sub (waveIntegrable hc hk p s u)
        (waveIntegrable (smoothTimeD hd) (compactTimeD ht) p s u)]
    rw [eq,waveTimeD hd ht,waveTimeD hc hk,he]
    push_cast
    ring_nf
    simp [Complex.I_sq]
end FourierDecay

section WaveSmooth
variable {n : ℕ}
abbrev Parameters (n : ℕ) := ℝ × Phase n
abbrev Arguments (n : ℕ) := ℝ × Parameters n

def waveLinear (n : ℕ) (a : ℝ × ℝ) : Parameters n →L[ℝ] Arguments n :=
  (0 : Parameters n →L[ℝ] ℝ).prod
    ((a.1 • ContinuousLinearMap.fst ℝ ℝ (Phase n)).prod
      (ContinuousLinearMap.snd ℝ ℝ (Phase n)))

def waveMultiplier (N : ℕ) (a : ℝ × ℝ) : ℂ →L[ℝ] ℂ :=
  (((↑(1+a.1^2 : ℝ) : ℂ)^N)⁻¹ * Complex.exp (Complex.I * ↑(a.2*a.1))) •
    ContinuousLinearMap.id ℝ ℂ

theorem waveLinearContinuous (n : ℕ) : Continuous (waveLinear n) := by
  unfold waveLinear
  apply continuous_clm_apply.mpr
  intro x
  change Continuous (fun a : ℝ × ℝ => ((0 : ℝ),a.1 • x.1,x.2))
  fun_prop

theorem waveMultiplierContinuous (N : ℕ) : Continuous (waveMultiplier N) := by
  unfold waveMultiplier
  have h : Continuous (fun a : ℝ × ℝ => ((↑(1+a.1^2 : ℝ) : ℂ)^N)⁻¹ * Complex.exp (Complex.I * ↑(a.2*a.1))) := by
    fun_prop (disch := intros; apply pow_ne_zero; exact Complex.ofReal_ne_zero.mpr (by positivity))
  exact h.smul continuous_const

theorem waveLinearBound (n : ℕ) (a : ℝ × ℝ) : ‖waveLinear n a‖ ≤ 1+a.1^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h : ‖x‖ ≤ (1+a.1^2)*‖x‖ := le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)
  change ‖((0 : ℝ),a.1 • x.1,x.2)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,norm_zero,norm_smul]
  refine max_le (by positivity) (max_le ?_ ((norm_snd_le x).trans h))
  exact mul_le_mul (by rw [Real.norm_eq_abs]; nlinarith [sq_abs a.1]) (norm_fst_le x)
    (norm_nonneg _) (by positivity)

theorem waveMoments (n m : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] (j : ℕ) (hj : j ≤ m+1) :
    Integrable (fun a => ‖waveMultiplier (m+2) a‖ * ‖waveLinear n a‖ ^ j)
      (volume.prod ν) := by
  apply (integrable_inv_one_add_sq.comp_fst ν).mono'
    (((waveMultiplierContinuous _).norm.mul ((waveLinearContinuous _).norm.pow _)).aestronglyMeasurable)
  filter_upwards with a
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  have h : 0 < 1 + a.1^2 := by positivity
  have hm : ‖waveMultiplier (m+2) a‖ = ((1+a.1^2)^(m+2))⁻¹ := by
    rw [waveMultiplier,norm_smul,norm_mul,norm_inv,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg h.le,Complex.norm_exp_I_mul_ofReal,ContinuousLinearMap.norm_id,
      mul_one,mul_one]
  rw [hm]
  change _ ≤ (1 + a.1^2)⁻¹
  rw [inv_mul_le_iff₀ (by positivity),pow_succ, mul_assoc, mul_inv_cancel₀ h.ne',mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) (waveLinearBound n a) _).trans
    (pow_le_pow_right₀ (by nlinarith) hj)

set_option maxHeartbeats 800000 in
theorem waveProfileSmooth (b : Amp n) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ContDiff ℝ ∞ (waveProfile b) := by
  rw [contDiff_infty]
  intro m
  obtain ⟨c,hc',hk,he⟩ := waveWeights hb hc (m+2)
  let K := Prod.fst '' tsupport c
  have hK : IsCompact K := hk.isCompact.image continuous_fst
  let ν : Measure ℝ := volume.restrict K
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let u := fun a : ℝ × ℝ => (a.2, (0 : Parameters n))
  let L := waveLinear n
  let M := waveMultiplier (m+2)
  have hu : Continuous u := continuous_snd.prodMk continuous_const
  have hl := waveLinearContinuous n
  have hm := waveMultiplierContinuous (m+2)
  let F := fun (x : Parameters n) a => M a (c (u a + L a x))
  have hF (x : Parameters n) : Integrable (F x) (volume.prod ν) := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc'.continuous
    have hi : Integrable (fun a => ‖M a‖) (volume.prod ν) := by
      simpa using waveMoments n m ν 0 (by omega)
    have hf : Continuous (F x) :=
      hm.clm_apply (hc'.continuous.comp (hu.add (hl.clm_apply continuous_const)))
    exact (hi.mul_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun a =>
      ((M a).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)))
  have eq : waveProfile b = fun x => ∫ a, F x a ∂volume.prod ν := by
    funext x
    rw [integral_prod _ (hF x)]
    unfold waveProfile
    apply integral_congr_ae
    filter_upwards with s
    have aux (t : ℝ) : F x (s,t) = ((↑(1+s^2 : ℝ) : ℂ)^(m+2))⁻¹ *
        (Complex.exp (Complex.I * ↑(t*s)) * c (t,s*x.1,x.2)) := by
      simp [F,M,waveMultiplier,u,L,waveLinear,mul_assoc]
    simp_rw [aux]
    rw [integral_const_mul]
    have hh : (∫ t, Complex.exp (Complex.I * ↑(t*s)) * c (t,s*x.1,x.2) ∂ν) =
        wave c x.2 s (s*x.1) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [image_eq_zero_of_notMem_tsupport (show (t,s*x.1,x.2) ∉ tsupport c from
        fun h => ht ⟨_,h,rfl⟩),mul_zero]
    rw [hh,he,inv_mul_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity)))]
  rw [eq]
  exact smoothAffineIntegral hu hl m hm (fun j hj => ⟨_,waveMoments n m ν j hj,fun _ => le_rfl⟩) hc' hk

theorem expansion : Expected.expansion := expansion_of_smooth waveProfileSmooth
end WaveSmooth

section Reduction
open LineAdjoint (Weight amplitude)
variable {k : ℕ}

def angularValue (w : Weight (k+1)) (χ ψ : ℝ → ℂ) (t u : ℝ) (x : E (k+1))
    (v : Direction (k+1)) (e : Frame v) : ℂ :=
  χ t * ψ u * (density k u : ℂ) *
    ∫ η, let θ := latitude v e u η
         conj (w.W (x,θ)) * w.W (x+t • θ,θ) ∂surfaceMeasure k

theorem angleReduction (hs : Expected.slicing) (hk : 1 ≤ k)
    (w : Weight (k+1)) {χ ψ : ℝ → ℂ} (hχ : TimeCut χ) (hψ : Band ψ)
    {b : Amp (k+1)} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (he : ∀ t u x (v : Direction (k+1)) e, b (t,u,x,v.val) = angularValue w χ ψ t u x v e)
    (x ξ : E (k+1)) (hξ : ξ ≠ 0) :
    part w χ ψ (x,ξ) = scaled b (x,ξ) := by
  haveI : IsFiniteMeasure (surfaceMeasure (k+1)) := (PolarVolume.sphere _).1
  have hp := norm_pos_iff.mpr hξ
  let v : Direction (k+1) := ⟨unitVec ξ,mem_sphere_zero_iff_norm.mpr (by
    rw [unitVec,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne'])⟩
  obtain ⟨_,_,hv⟩ := frames v
  obtain ⟨e,_⟩ := hv v (Metric.mem_ball_self (by norm_num))
  let f := fun θ : E (k+1) => fun t : ℝ =>
    ψ (dot θ v.val) * (Complex.exp (Complex.I * ↑(t * dot θ ξ)) *
      (χ t * (conj (w.W (x,θ)) * w.W (x+t • θ,θ))))
  have cf (θ : E (k+1)) (hθ : ‖θ‖ = 1) (t : ℝ) :
      ContinuousAt (Function.uncurry f) (θ,t) := by
    have hn : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
    have hw (y : E (k+1) × ℝ → E (k+1)) (hy : Continuous y) :
        ContinuousAt (fun p => w.W (y p,p.1)) (θ,t) :=
      (w.smooth.continuousOn.continuousAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
        (show (y (θ,t),θ).2 ≠ 0 from hn))).comp (f := fun p => (y p,p.1))
          (hy.prodMk continuous_fst).continuousAt
    have h₁ := hw (fun _ => x) continuous_const
    have h₂ := hw (fun p => x+p.2 • p.1) (by fun_prop)
    have cp := hψ.1.continuous
    have ct := hχ.1.continuous
    unfold Function.uncurry f dot
    fun_prop
  let g := fun θ : Direction (k+1) => f θ.val
  have cg : Continuous (Function.uncurry g) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (cf _ (mem_sphere_zero_iff_norm.mp p.1.property) p.2).comp
      (f := fun q : Direction (k+1) × ℝ => (q.1.val,q.2))
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
  have kg : HasCompactSupport (Function.uncurry g) := by
    apply HasCompactSupport.intro ((isCompact_univ (X := Direction (k+1))).prod hχ.2.1.isCompact)
    rintro ⟨θ,t⟩ ht
    have ht' : t ∉ tsupport χ := fun h => ht ⟨mem_univ _,h⟩
    simp [Function.uncurry,g,f,image_eq_zero_of_notMem_tsupport ht']
  let G := fun t u : ℝ => Complex.exp (Complex.I * ↑(t * (u * ‖ξ‖))) * b (t,u,x,v.val)
  have cG : Continuous (Function.uncurry G) := by
    have := hb.continuous
    unfold Function.uncurry G
    exact (by fun_prop : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * ↑(p.1 * (p.2 * ‖ξ‖))))).mul
      (hb.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have kG : HasCompactSupport (Function.uncurry G) := by
    apply HasCompactSupport.intro (hc.isCompact.image
      (continuous_fst.prodMk continuous_snd.fst))
    rintro ⟨t,u⟩ ht
    have h : (t,u,x,v.val) ∉ tsupport b := fun h => ht ⟨_,h,rfl⟩
    simp [Function.uncurry,G,image_eq_zero_of_notMem_tsupport h]
  have slice (t : ℝ) : (∫ θ, g θ t ∂surfaceMeasure (k+1)) = ∫ u, G t u := by
    have hft : ContinuousOn (fun θ => f θ t) (Metric.sphere 0 1) := by
      intro θ hθ
      exact ((cf θ (mem_sphere_zero_iff_norm.mp hθ) t).comp
        (f := fun y => (y,t)) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    refine (hs hk v e _ hft).trans ?_
    have outside (u : ℝ) (hu : u ∉ Ioo (-1 : ℝ) 1) : G t u = 0 := by
      have h : 3/4 ≤ |u| := by
        by_contra! h
        obtain ⟨h₁,h₂⟩ := abs_lt.mp h
        exact hu ⟨by linarith,by linarith⟩
      simp [G,he t u x v e,angularValue,hψ.2.2 u h]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero outside]
    apply integral_congr_ae
    filter_upwards with u
    have hd (η : Direction k) : dot (latitude v e u η) ξ = u * ‖ξ‖ := by
      have hh := latitude_dot v e u η
      change inner ℝ _ (‖ξ‖⁻¹ • ξ) = u at hh
      rw [real_inner_smul_right,mul_comm,← div_eq_mul_inv,(div_eq_iff hp.ne')] at hh
      exact hh
    simp only [f,latitude_dot,hd,G,he t u x v e,angularValue,integral_const_mul]
    ring
  calc
    _ = ∫ θ, ∫ t, g θ t ∂volume ∂surfaceMeasure (k+1) := by
      simp only [part,g,f,integral_const_mul,amplitude,LineAdjoint.Weight.eval,v]
    _ = ∫ t, ∫ θ, g θ t ∂surfaceMeasure (k+1) ∂volume :=
      integral_integral_swap_of_hasCompactSupport cg kg
    _ = ∫ t, ∫ u, G t u := by simp_rw [slice]
    _ = ∫ u, ∫ t, G t u := integral_integral_swap_of_hasCompactSupport cG kG
    _ = _ := rescale b (x,v.val) ‖ξ‖ hp

theorem frameIndependent [NeZero k] (w : Weight (k+1)) (χ ψ : ℝ → ℂ)
    (t u : ℝ) (x : E (k+1)) (v : Direction (k+1)) (e e' : Frame v) :
    angularValue w χ ψ t u x v e = angularValue w χ ψ t u x v e' := by
  let A := e'.trans e.symm
  let B := fun η : Direction k => (⟨A η.val,by simp⟩ : Direction k)
  have hB : MeasurableEmbedding B := by
    apply Continuous.measurableEmbedding
    · exact (A.continuous.comp continuous_subtype_val).subtype_mk _
    · intro η ζ h
      exact Subtype.ext (A.injective (congrArg Subtype.val h))
  unfold angularValue
  congr 1
  rw [← (PolarVolume.invariant k A).integral_comp hB]
  simp [latitude,A]

theorem smoothSphereIntegralAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NeZero k] (p : P) {F : P × E k → ℂ}
    (h : ∀ᶠ q in 𝓝 p, ∀ η : Direction k, ContDiffAt ℝ ∞ F (q,η.val)) :
    ContDiffAt ℝ ∞ (fun q => ∫ η, F (q,η.val) ∂surfaceMeasure k) p := by
  haveI : IsFiniteMeasure (surfaceMeasure k) := (PolarVolume.sphere _).1
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let φ : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
  let G := fun z : P × E k => (φ z.1 : ℂ) * F z
  have hg (q : P) (η : Direction k) : ContDiffAt ℝ ∞ G (q,η.val) := by
    by_cases hq : q ∈ Metric.closedBall p r
    · exact ((Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp contDiff_fst)).contDiffAt).mul
        (hsub hq η)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [((Metric.isClosed_closedBall.isOpen_compl.preimage continuous_fst).mem_nhds
        (show (q,η.val) ∈ Prod.fst ⁻¹' (Metric.closedBall p r)ᶜ from hq))] with z hz
      have hh : φ z.1 = 0 := φ.zero_of_le_dist (le_of_not_ge hz)
      simp [G,hh]
  have hh : ContDiff ℝ ∞ (fun q => ∫ η, G (q,η.val) ∂surfaceMeasure k) :=
    contDiff_infty.mpr fun m => smoothIntegralAux isCompact_univ
      (Eventually.of_forall fun _ => mem_univ _) continuous_subtype_val m G hg
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [φ.eventuallyEq_one] with q hq
  simp [G,hq]

def normalizeDir {n : ℕ} (ξ : E n) (h : ξ ≠ 0) : Direction n :=
  ⟨unitVec ξ,mem_sphere_zero_iff_norm.mpr (by
    have hp := norm_pos_iff.mpr h
    rw [unitVec,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne'])⟩

def chooseFrame (v : Direction (k+1)) : Frame v :=
  Classical.choose ((Classical.choose_spec (frames v)).2 v (Metric.mem_ball_self (by norm_num)))

open Classical in
def bandAmplitude (w : Weight (k+1)) (χ ψ : ℝ → ℂ) : Amp (k+1) := fun p =>
  if h : p.2.2.2 ≠ 0 then
    let v := normalizeDir _ h
    angularValue w χ ψ p.1 p.2.1 p.2.2.1 v (chooseFrame v)
  else 0

theorem bandAmplitude_zero (w : Weight (k+1)) {χ ψ : ℝ → ℂ} (hψ : Band ψ)
    (p : Arguments (k+1)) (h : 3/4 ≤ |p.2.1|) : bandAmplitude w χ ψ p = 0 := by
  unfold bandAmplitude
  split
  · simp [angularValue,hψ.2.2 _ h]
  · rfl

theorem smoothUnitVecAt {n : ℕ} {x : E n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ unitVec x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem bandSmoothAt [NeZero k] (w : Weight (k+1)) {χ ψ : ℝ → ℂ}
    (hχ : TimeCut χ) (hψ : Band ψ) (p : Arguments (k+1)) (hp : p.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (bandAmplitude w χ ψ) p := by
  by_cases hu : |p.2.1| < 1
  case neg =>
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_snd.fst.abs).mem_nhds
      (show (3 : ℝ)/4 < |p.2.1| by linarith)] with q hq
    exact bandAmplitude_zero w hψ q (le_of_lt hq)
  let c := normalizeDir _ hp
  obtain ⟨F,hF,hframe⟩ := frames c
  let U := fun q : Arguments (k+1) => unitVec q.2.2.2
  let T := fun z : Arguments (k+1) × E k =>
    z.1.2.1 • U z.1 + Real.sqrt (1-z.1.2.1^2) • F (U z.1,z.2)
  let H := fun z : Arguments (k+1) × E k =>
    conj (w.W (z.1.2.2.1,T z)) * w.W (z.1.2.2.1+z.1.1 • T z,T z)
  have hU : ContDiffAt ℝ ∞ U p :=
    (smoothUnitVecAt hp).comp (f := fun q : Arguments (k+1) => q.2.2.2) p contDiffAt_snd.snd.snd
  have hn : c.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp c.property]; norm_num)
  have hadd : U p + c.val ≠ 0 := by
    change c.val + c.val ≠ 0
    rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) hn
  have nh : ∀ᶠ q in 𝓝 p, q.2.2.2 ≠ 0 ∧ |q.2.1| < 1 ∧
      U q + c.val ≠ 0 ∧ dist (U q) c.val < 2 := by
    have hd : dist (U p) c.val < 2 := by change dist c.val c.val < 2; simp
    have h₃ : ∀ᶠ q in 𝓝 p, U q + c.val ≠ 0 :=
      (hU.continuousAt.add continuousAt_const).eventually (isOpen_ne.mem_nhds hadd)
    have h₄ : ∀ᶠ q in 𝓝 p, dist (U q) c.val < 2 :=
      (hU.continuousAt.dist continuousAt_const).eventually (gt_mem_nhds hd)
    filter_upwards [(isOpen_ne_fun continuous_snd.snd.snd continuous_const).mem_nhds hp,
      (isOpen_lt continuous_snd.fst.abs continuous_const).mem_nhds hu,h₃,h₄]
      with q h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hi : ContDiffAt ℝ ∞ (fun q => ∫ η, H (q,η.val) ∂surfaceMeasure k) p := by
    apply smoothSphereIntegralAt
    filter_upwards [nh] with q hq
    intro η
    let v := normalizeDir _ hq.1
    obtain ⟨e,he⟩ := hframe v hq.2.2.2
    have ht : T (q,η.val) ≠ 0 := by
      have ht' : T (q,η.val) = latitude v e q.2.1 η := by
        unfold T latitude
        dsimp only
        rw [← he]
        rfl
      rw [ht']
      exact norm_ne_zero_iff.mp (by rw [latitude_norm _ _ hq.2.1.le]; norm_num)
    have hg : ContDiffAt ℝ ∞ (fun z : Arguments (k+1) × E k => U z.1) (q,η.val) :=
      (smoothUnitVecAt hq.1).comp (f := fun z : Arguments (k+1) × E k => z.1.2.2.2) (q,η.val) contDiffAt_fst.snd.snd.snd
    have hf : ContDiffAt ℝ ∞ F (U q,η.val) :=
      hF.contDiffAt ((isOpen_ne_fun (continuous_fst.add continuous_const)
        continuous_const).mem_nhds hq.2.2.1)
    have ht' : ContDiffAt ℝ ∞ T (q,η.val) := by
      have hpos : 0 < 1-q.2.1^2 := by nlinarith [hq.2.1,sq_abs q.2.1,abs_nonneg q.2.1]
      exact (contDiffAt_fst.snd.fst.smul hg).add
        (((contDiffAt_const.sub (contDiffAt_fst.snd.fst.pow 2)).sqrt hpos.ne').smul
          (hf.comp (q,η.val) (hg.prodMk contDiffAt_snd)))
    have hw (y : Arguments (k+1) × E k → E (k+1)) (hy : ContDiffAt ℝ ∞ y (q,η.val)) :
        ContDiffAt ℝ ∞ (fun z => w.W (y z,T z)) (q,η.val) :=
      (w.smooth.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
        (show (y (q,η.val),T (q,η.val)).2 ≠ 0 from ht))).comp (q,η.val) (hy.prodMk ht')
    exact (Complex.conjCLE.contDiff.contDiffAt.comp _ (hw _ contDiffAt_fst.snd.snd.fst)).mul
      (hw _ (contDiffAt_fst.snd.snd.fst.add (contDiffAt_fst.fst.smul ht')))
  have hd : ContDiffAt ℝ ∞ (fun q : Arguments (k+1) => density k q.2.1) p := by
    have hpos : 0 < 1-p.2.1^2 := by nlinarith [sq_abs p.2.1,abs_nonneg p.2.1]
    exact (contDiffAt_const.sub (contDiffAt_snd.fst.pow 2)).rpow_const_of_ne hpos.ne'
  apply ((((hχ.1.contDiffAt.comp p contDiffAt_fst).mul
    (hψ.1.contDiffAt.comp p contDiffAt_snd.fst)).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p hd)).mul hi).congr_of_eventuallyEq
  filter_upwards [nh] with q hq
  let v := normalizeDir _ hq.1
  obtain ⟨e,he⟩ := hframe v hq.2.2.2
  rw [bandAmplitude,dite_eq_left hq.1]
  refine (frameIndependent w χ ψ _ _ _ v _ e).trans ?_
  simp only [angularValue,H,T,show U q = v.val from rfl,he,latitude]
  rfl

set_option maxHeartbeats 800000 in
theorem reduction_of_slicing (hs : Expected.slicing) : Expected.reduction := by
  intro k hk w χ ψ hχ hψ
  haveI : NeZero k := ⟨by omega⟩
  let φ : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let b : Amp (k+1) := fun p => (φ ‖p.2.2.2‖ : ℂ) * bandAmplitude w χ ψ p
  have hb : ContDiff ℝ ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases h : p.2.2.2 = 0
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_snd.snd.snd.norm continuous_const).mem_nhds
        (show ‖p.2.2.2‖ < 1/2 by rw [h];norm_num)] with q hq
      have hz : φ ‖q.2.2.2‖ = 0 := by
        apply φ.zero_of_le_dist
        change (1 : ℝ)/2 ≤ dist ‖q.2.2.2‖ 1
        rw [Real.dist_eq]
        change ‖q.2.2.2‖ < 1/2 at hq
        linarith [neg_le_abs (‖q.2.2.2‖ - 1)]
      simp [b,hz]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (φ.contDiffAt.comp p (contDiffAt_snd.snd.snd.norm ℝ h))).mul (bandSmoothAt w hχ hψ p h)
  have he (t u : ℝ) (x : E (k+1)) (v : Direction (k+1)) (e : Frame v) :
      b (t,u,x,v.val) = angularValue w χ ψ t u x v e := by
    have hn := mem_sphere_zero_iff_norm.mp v.property
    have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    have hu : normalizeDir _ hv = v := Subtype.ext (by simp [normalizeDir,unitVec,hn])
    change (φ ‖v.val‖ : ℂ) * bandAmplitude w χ ψ (t,u,x,v.val) = _
    rw [hn,show φ 1 = 1 from φ.eventuallyEq_one.self_of_nhds,Complex.ofReal_one,
      one_mul,bandAmplitude,dite_eq_left hv]
    exact (congrArg (fun z => angularValue w χ ψ t u x z (chooseFrame z)) hu).trans
      (frameIndependent w χ ψ t u x v (chooseFrame v) e)
  have hc : HasCompactSupport b := by
    obtain ⟨K,hK,h⟩ := LineAdjoint.support (Nat.succ_le_succ hk) w
    apply HasCompactSupport.intro (hχ.2.1.isCompact.prod
      ((isCompact_closedBall (0 : ℝ) 1).prod (hK.prod (isCompact_closedBall (0 : E (k+1)) 2))))
    rintro ⟨t,u,x,y⟩ hnot
    by_cases hy : y = 0
    · simp [b,bandAmplitude,hy]
    by_cases hu : 3/4 ≤ |u|
    · simp only [b,bandAmplitude_zero w hψ (t,u,x,y) hu,mul_zero]
    let v := normalizeDir _ hy
    let e := chooseFrame v
    change (φ ‖y‖ : ℂ) * bandAmplitude w χ ψ (t,u,x,y) = 0
    rw [bandAmplitude,dite_eq_left hy]
    by_cases ht : t ∈ tsupport χ
    case neg => simp [angularValue,image_eq_zero_of_notMem_tsupport ht]
    by_cases hy' : ‖y‖ ≤ 2
    case neg =>
      have hz : φ ‖y‖ = 0 := by
        apply φ.zero_of_le_dist
        change (1 : ℝ)/2 ≤ dist ‖y‖ 1
        rw [Real.dist_eq]
        linarith [le_abs_self (‖y‖ - 1)]
      simp [hz]
    have hx : x ∉ K := fun hx => hnot ⟨ht,by simpa using
      (show |u| ≤ 1 by linarith),hx,by simpa using hy'⟩
    have hz (η : Direction k) :
        conj (w.W (x,latitude v e u η)) *
          w.W (x+t • latitude v e u η,latitude v e u η) = 0 := by
      let θ : Direction (k+1) := ⟨_,mem_sphere_zero_iff_norm.mpr
        (latitude_norm v e (show |u| ≤ 1 by linarith) η)⟩
      by_contra hn
      exact hx (h x θ t hn).1
    change _ * angularValue w χ ψ t u x v e = 0
    simp [angularValue,hz]
  exact ⟨b,hb,hc,he,angleReduction hs hk w hχ hψ hb hc he⟩
end Reduction

section Slicing
open Real
open private polarIntegral from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LineAdjoint
variable {k : ℕ}

private theorem cosSubstitution (hk : 1 ≤ k) (f : ℝ → ℂ) :
    (∫ u in Ioo (-1 : ℝ) 1, (density k u : ℂ) * f u) =
      ∫ t in Ioo (0 : ℝ) π, (sin t ^ (k-1)) • f (cos t) := by
  have him : cos '' Ioo 0 π = Ioo (-1 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      simpa using And.intro
        (strictAntiOn_cos (show t ∈ Icc 0 π from Ioo_subset_Icc_self ht)
          (right_mem_Icc.mpr pi_pos.le) ht.2)
        (strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le)
          (show t ∈ Icc 0 π from Ioo_subset_Icc_self ht) ht.1)
    · intro hu
      exact ⟨arccos u,⟨arccos_pos.mpr hu.2,arccos_lt_pi.mpr hu.1⟩,cos_arccos hu.1.le hu.2.le⟩
  rw [← him,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hasDerivAt_cos t).hasDerivWithinAt)
    (strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have h := sin_pos_of_mem_Ioo ht
  have he : sin t * density k (cos t) = sin t ^ (k-1) := by
    rw [density,← sin_sq,← Real.rpow_natCast_mul h.le]
    calc
      _ = sin t ^ (1 + ((2 : ℕ) : ℝ) * (((k : ℝ)-2)/2)) := by
        rw [Real.rpow_add h,Real.rpow_one]
      _ = _ := by rw [← Real.rpow_natCast,Nat.cast_sub hk]; push_cast; congr 1;ring
  dsimp only
  rw [abs_neg,abs_of_pos h,Complex.real_smul,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,he]

private theorem planePolar (G : ℝ × ℝ → ℂ) :
    (∫ p in univ ×ˢ Ioi (0 : ℝ), G p) =
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π, p.1 • G (p.1 * cos p.2,p.1 * sin p.2) := by
  let s := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
  rw [← integral_indicator (show MeasurableSet s from MeasurableSet.univ.prod measurableSet_Ioi),
    ← integral_comp_polarCoord_symm]
  let T := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioo
  have hhT : polarCoord.target ∩ T = T := inter_eq_self_of_subset_right (fun p h => ⟨h.1,lt_trans (neg_lt_zero.mpr pi_pos) h.2.1,h.2.2⟩)
  conv_rhs => change ∫ p in T, p.1 • G (p.1 * cos p.2,p.1 * sin p.2); rw [← hhT, ← setIntegral_indicator hT]
  · apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    rintro ⟨r,t⟩ ⟨hr,ht⟩
    change 0 < r at hr
    change t ∈ Ioo (-π) π at ht
    dsimp only
    by_cases h : 0 < t
    · have hs : polarCoord.symm (r,t) ∈ s := ⟨trivial,mul_pos hr (sin_pos_of_mem_Ioo ⟨h,ht.2⟩)⟩
      rw [indicator_of_mem hs,indicator_of_mem (show (r,t) ∈ T from ⟨hr,h,ht.2⟩)]
      rfl
    · have hn : sin t ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h) ht.1.le
      have hs : polarCoord.symm (r,t) ∉ s :=
        fun hh => (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hn)) hh.2
      rw [indicator_of_notMem hs,smul_zero,indicator_of_notMem (show (r,t) ∉ T from fun h' => h h'.2.1)]

def cylinder (v : Direction (k+1)) (e : Frame v) (s : ℝ) (y : E k) :=
  s • v.val + (e y).val

theorem cylinderNorm (v : Direction (k+1)) (e : Frame v) (s : ℝ) (y : E k) :
    ‖cylinder v e s y‖^2 = s^2 + ‖y‖^2 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e y).property
  rw [cylinder,norm_add_sq_real,real_inner_smul_left,h,norm_smul,
    mem_sphere_zero_iff_norm.mp v.property,show ‖(e y).val‖ = ‖y‖ from e.norm_map y]
  simp

private theorem cylinderIntegral (v : Direction (k+1)) (e : Frame v)
    (K : E (k+1) → ℂ) (hi : Integrable K) :
    (∫ z, K z) = ∫ s : ℝ, ∫ y : E k, K (cylinder v e s y) := by
  let L := fun p : ℝ × E k => cylinder v e p.1 p.2
  have hm : MeasurePreserving L volume volume :=
    (FiberVolume.directionSplit v).1.comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod e.measurePreserving)
  have he : MeasurableEmbedding L := by
    apply Continuous.measurableEmbedding
    · unfold L cylinder
      fun_prop
    · rintro ⟨s,y⟩ ⟨t,z⟩ he
      have h : cylinder v e (s-t) (y-z) = 0 := by
        change cylinder v e s y = cylinder v e t z at he
        rw [← sub_eq_zero] at he
        unfold cylinder at *
        rw [sub_smul,map_sub,Submodule.coe_sub]
        convert he using 1
        abel
      have hn := cylinderNorm v e (s-t) (y-z)
      rw [h,norm_zero] at hn
      have hst : s = t := sub_eq_zero.mp (by nlinarith [sq_nonneg ‖y-z‖])
      have hyz : y = z := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg (s-t)]))
      rw [hst,hyz]
  exact (hm.integral_comp he K).symm.trans (integral_prod _ ((hm.integrable_comp_emb he).mpr hi))

local instance [NeZero k] : IsFiniteMeasure (surfaceMeasure k) := (PolarVolume.sphere k).1

def planeFunction (v : Direction (k+1)) (e : Frame v) (K : E (k+1) → ℂ)
    (p : ℝ × ℝ) := p.2 ^ (k-1) •
      ∫ η, K (cylinder v e p.1 (p.2 • η.val)) ∂surfaceMeasure k

/-- Split volume along v and use polar coordinates in its orthogonal complement. Integrate the transverse angles first. -/
private theorem planeFunctionIntegral [NeZero k] (v : Direction (k+1)) (e : Frame v)
    (K : E (k+1) → ℂ) (hK : Continuous K) (hz : ∀ z, 2 ≤ ‖z‖ → K z = 0) :
    (∫ z, K z) = ∫ p in univ ×ˢ Ioi (0 : ℝ), planeFunction v e K p := by
  have hkc : HasCompactSupport K := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 2)
    intro z hz'
    exact hz z (le_of_not_ge (by simpa using hz'))
  rw [cylinderIntegral v e K (hK.integrable_of_hasCompactSupport hkc)]
  have norm (p : ℝ × ℝ) (η : Direction k) :
      ‖cylinder v e p.1 (p.2 • η.val)‖^2 = p.1^2 + p.2^2 := by
    rw [cylinderNorm,norm_smul,mem_sphere_zero_iff_norm.mp η.property,mul_one,Real.norm_eq_abs,sq_abs]
  have co : Continuous (planeFunction v e K) := by
    unfold planeFunction
    apply Continuous.smul (continuous_snd.pow _)
    obtain ⟨B,hB⟩ := hkc.exists_bound_of_continuous hK
    apply continuous_of_dominated _ (fun _ => Eventually.of_forall fun _ => hB _) (integrable_const B)
    · filter_upwards with η
      unfold cylinder
      fun_prop
    · intro p
      apply Continuous.aestronglyMeasurable
      unfold cylinder
      fun_prop
  have ck : HasCompactSupport (planeFunction v e K) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 2)
    intro p hp
    have aux (η : Direction k) : K (cylinder v e p.1 (p.2 • η.val)) = 0 := by
      apply hz
      simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
        not_le,lt_max_iff] at hp
      rcases hp with h|h <;> nlinarith [norm_nonneg (cylinder v e p.1 (p.2 • η.val)),norm p η,sq_abs p.1,sq_abs p.2,sq_nonneg p.1,sq_nonneg p.2]
    simp [planeFunction,aux]
  have hi := (co.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ).prod volume) ck).restrict
    (s := univ ×ˢ Ioi (0 : ℝ))
  rw [← Measure.prod_restrict,Measure.restrict_univ] at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with s
  have hzero (y : E k) (hy : 2 < ‖y‖) : K (cylinder v e s y) = 0 :=
    hz _ (by nlinarith [norm_nonneg (cylinder v e s y),cylinderNorm v e s y,sq_nonneg s])
  have hc : Continuous (fun y => K (cylinder v e s y)) := by unfold cylinder;fun_prop
  have hs : HasCompactSupport (fun y => K (cylinder v e s y)) :=
    HasCompactSupport.intro (isCompact_closedBall 0 2) (fun y hy => hzero y (by simpa using hy))
  rw [polarIntegral _ (hc.integrable_of_hasCompactSupport hs)]
  let g := fun η : Direction k => fun r : ℝ => r^(k-1) • K (cylinder v e s (r • η.val))
  have cg : Continuous (Function.uncurry g) := by unfold Function.uncurry g cylinder; fun_prop
  have kg : HasCompactSupport (Function.uncurry g) := by
    apply HasCompactSupport.intro ((isCompact_univ (X := Direction k)).prod
      (isCompact_closedBall (0 : ℝ) 2))
    rintro ⟨η,r⟩ hr
    have h : 2 < ‖r • η.val‖ := by
      simpa [norm_smul,mem_sphere_zero_iff_norm.mp η.property] using hr
    simp [Function.uncurry,g,hzero _ h]
  exact (integral_integral_swap_of_hasCompactSupport (μ := surfaceMeasure k)
    (ν := volume.restrict (Ioi (0 : ℝ))) cg kg).trans (by simp [g,planeFunction,integral_const_mul])

private def testRadius : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

private theorem radiusZero {r : ℝ} (h : r ≤ 1/2 ∨ 2 ≤ r) : testRadius r = 0 := by
  apply testRadius.zero_of_le_dist
  change (1 : ℝ)/2 ≤ dist r 1
  rw [Real.dist_eq]
  rcases h with h|h <;> linarith [le_abs_self (r-1), neg_le_abs (r-1)]

private theorem radiusPositive (k : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r^k * testRadius r := by
  have hc : Continuous (fun r : ℝ => r^k * testRadius r) :=
    (continuous_id.pow _).mul testRadius.continuous
  have hk : HasCompactSupport (fun r : ℝ => r^k * testRadius r) :=
    testRadius.hasCompactSupport.mul_left
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro r hr
    rw [radiusZero (.inl ((not_lt.mp hr).trans (by norm_num))),mul_zero])]
  apply integral_pos_of_integrable_nonneg_nonzero (x := 1) hc (hc.integrable_of_hasCompactSupport hk)
  · intro r
    dsimp
    rcases le_total 0 r with h|h
    · exact mul_nonneg (pow_nonneg h _) testRadius.nonneg
    · rw [radiusZero (.inl (by linarith)),mul_zero]
  · simp [show testRadius 1 = 1 from testRadius.eventuallyEq_one.self_of_nhds]

/- Test Euclidean volume against a radial bump times f of the direction. Compare ordinary polar coordinates with cylindrical coordinates followed by polar coordinates on the upper half-plane. The common radial integral is positive. -/
set_option maxHeartbeats 800000 in
theorem slicing : Expected.slicing := by
  intro k hk v e f hf
  haveI : NeZero k := ⟨by omega⟩
  let K := fun z : E (k+1) => testRadius ‖z‖ • f (unitVec z)
  have hz (z : E (k+1)) (h : 2 ≤ ‖z‖) : K z = 0 := by
    rw [show K z = testRadius ‖z‖ • f (unitVec z) from rfl,radiusZero (.inr h),zero_smul]
  have hK : Continuous K := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x = 0
    · subst x
      apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : E (k+1)) (by norm_num : (0 : ℝ) < 1/2)] with z h
      have h' : ‖z‖ ≤ 1/2 := (by simpa using h : ‖z‖ < 1/2).le
      simp [K,radiusZero (.inl h')]
    have hu : ContinuousAt (fun z => f (unitVec z)) x := by
      refine (hf _ (normalizeDir x h).property).tendsto.comp (f := unitVec) (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
      · exact (smoothUnitVecAt h).continuousAt
      · filter_upwards [isOpen_ne.mem_nhds h] with z hz'
        exact (normalizeDir z hz').property
    exact (testRadius.continuous.comp continuous_norm).continuousAt.smul hu
  have hkc : HasCompactSupport K :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E (k+1)) 2)
      (fun z h => hz z (le_of_not_ge (by simpa using h)))
  have he (r : ℝ) (hr : 0 < r) (z : E (k+1)) (hn : ‖z‖ = 1) :
      K (r • z) = testRadius r • f z := by
    simp [K,unitVec_smul _ hr,norm_smul,Real.norm_of_nonneg hr.le,hn,
      show unitVec z = z by simp [unitVec,hn]]
  let c : ℝ := ∫ r in Ioi (0 : ℝ), r^k * testRadius r
  have ha : (∫ z, K z) = c • ∫ θ, f θ.val ∂surfaceMeasure (k+1) := by
    rw [polarIntegral K (hK.integrable_of_hasCompactSupport hkc),← integral_smul]
    apply integral_congr_ae
    filter_upwards with θ
    unfold c
    rw [← integral_smul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [he r hr _ (mem_sphere_zero_iff_norm.mp θ.property),smul_smul,Nat.add_sub_cancel]
  let g := fun u : ℝ => ∫ η, f (latitude v e u η) ∂surfaceMeasure k
  have hh (t : ℝ) (ht : t ∈ Ioo 0 π) (r : ℝ) (hr : 0 < r) :
      r • planeFunction v e K (r*cos t,r*sin t) =
        (r^k * testRadius r) • (sin t^(k-1) • g (cos t)) := by
    have hsin := sin_pos_of_mem_Ioo ht
    have hcos : |cos t| ≤ 1 := abs_cos_le_one _
    have hη (η : Direction k) :
        K (cylinder v e (r*cos t) ((r*sin t) • η.val)) =
          testRadius r • f (latitude v e (cos t) η) := by
      rw [← he r hr _ (latitude_norm v e hcos η)]
      simp [cylinder,latitude,← sin_sq,sqrt_sq hsin.le,smul_add,mul_smul]
    simp only [planeFunction,hη,integral_smul,g,smul_smul,mul_pow]
    congr 1
    rw [show r^k = r^(k-1)*r from (pow_succ _ _).symm.trans
      (by rw [Nat.sub_add_cancel hk]) |>.symm]
    ring
  have hmain : (∫ z, K z) = c • ∫ t in Ioo 0 π, sin t^(k-1) • g (cos t) := by
    rw [planeFunctionIntegral v e K hK hz,planePolar]
    unfold c
    rw [← integral_prod_smul,Measure.prod_restrict]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    exact fun p hp => hh p.2 hp.2 p.1 hp.1
  apply smul_right_injective ℂ (show c ≠ 0 from (radiusPositive k).ne')
  dsimp only
  rw [← ha,cosSubstitution hk]
  exact hmain
end Slicing

theorem reduction : Expected.reduction := reduction_of_slicing slicing

section Oscillation
/-- A sufficiently high power of the inverse radius gives finite differentiability across zero even with the singular phase. -/
def osc (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ)^(N+2) * Complex.exp (Complex.I * ↑(p.2 * p.1⁻¹))

private theorem oscZero (N : ℕ) {p : ℝ × ℝ} (hp : p.1 = 0) :
    HasFDerivAt (osc N) (0 : (ℝ × ℝ) →L[ℝ] ℂ) p := by
  rw [hasFDerivAt_iff_tendsto]
  have ht : Tendsto (fun q : ℝ × ℝ => ‖q.1‖^(N+1)) (𝓝 p) (𝓝 0) := by
    simpa [hp] using (continuous_fst.norm.continuousAt (x := p)).tendsto.pow (N+1)
  apply squeeze_zero' _ _ ht
  · filter_upwards with q
    positivity
  · filter_upwards with q
    simp only [osc,hp,Complex.ofReal_zero,zero_pow (by omega : N+2 ≠ 0),zero_mul,
      sub_zero,map_zero,ContinuousLinearMap.zero_apply,norm_mul,norm_pow,Complex.norm_real,
      Complex.norm_exp_I_mul_ofReal,mul_one]
    by_cases h : q = p
    · simp [h,hp]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h)),pow_succ']
    exact mul_le_mul_of_nonneg_right (by simpa [hp] using norm_fst_le (q-p)) (by positivity)

set_option maxHeartbeats 500000 in
private theorem oscDerivative (N : ℕ) (p : ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (osc (N+2)) p v = osc N p *
      (↑(N+4 : ℕ) * (p.1 : ℂ) * v.1 + Complex.I * (↑(v.2*p.1 - p.2*v.1 : ℝ))) := by
  by_cases h : p.1 = 0
  · simp [(oscZero (N+2) h).fderiv,osc,h]
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).pow (N+2+2)
  have he := (Complex.ofRealCLM.hasFDerivAt.comp p
    (hasFDerivAt_snd.mul ((hasDerivAt_inv h).comp_hasFDerivAt p hasFDerivAt_fst))).const_mul
      Complex.I
  rw [show fderiv ℝ (osc (N+2)) p = _ from (hd.mul he.cexp).fderiv]
  simp [osc,ContinuousLinearMap.smul_apply,smul_eq_mul,nsmul_eq_mul]
  have hn := Complex.ofReal_ne_zero.mpr h
  push_cast
  simp only [pow_succ]
  field_simp
  <;> ring

theorem oscSmooth (m : ℕ) : ContDiff ℝ m (osc (2*m)) := by
  have diff (N : ℕ) : Differentiable ℝ (osc N) := by
    intro p
    by_cases h : p.1 = 0
    · exact (oscZero N h).differentiableAt
    unfold osc
    fun_prop (disch := assumption)
  induction m with
  | zero => exact contDiff_zero.mpr (diff _).continuous
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨diff _,by simp,fun v => ?_⟩
    simp_rw [Nat.mul_succ,oscDerivative]
    apply ih.mul
    simp only [← Complex.ofRealCLM_apply]
    fun_prop
end Oscillation

section Away
open LineAdjoint (Weight amplitude)
variable {n : ℕ}

def lineAmp (w : Weight n) (χ : ℝ → ℂ) : Amp n := fun p =>
  χ p.1 * (conj (w.W p.2.2) * w.W (p.2.2.1 + p.1 • p.2.2.2,p.2.2.2))

def GoodTime (b : Amp n) (S : Set ℝ) : Prop :=
  (∀ p : Arguments n, p.2.2.2 ≠ 0 → ContDiffAt ℝ ∞ b p) ∧
  (∀ p : Arguments n, p.1 ∉ S → b p = 0)

theorem lineGood (w : Weight n) {χ : ℝ → ℂ} (hχ : TimeCut χ) :
    GoodTime (lineAmp w χ) (tsupport χ) := by
  constructor
  · intro p hp
    have hw (y : Arguments n → E n) (hy : ContDiffAt ℝ ∞ y p) :
        ContDiffAt ℝ ∞ (fun q => w.W (y q,q.2.2.2)) p :=
      (w.smooth.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
        (show (y p,p.2.2.2).2 ≠ 0 from hp))).comp p (hy.prodMk contDiffAt_snd.snd.snd)
    exact (hχ.1.contDiffAt.comp p contDiffAt_fst).mul
      ((Complex.conjCLE.contDiff.contDiffAt.comp p (hw _ contDiffAt_snd.snd.fst)).mul
        (hw _ (contDiffAt_snd.snd.fst.add (contDiffAt_fst.smul contDiffAt_snd.snd.snd))))
  · intro p hp
    simp [lineAmp,image_eq_zero_of_notMem_tsupport hp]

variable {S : Set ℝ} {b : Amp n}

theorem GoodTime.derivative (h : GoodTime b S) (hs : IsCompact S) :
    GoodTime (timeD b) S := by
  refine ⟨fun p hp => ((h.1 p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,?_⟩
  intro p hp
  have he : b =ᶠ[𝓝 p] (0 : Amp n) := by
    filter_upwards [(hs.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
      (show p ∈ Prod.fst ⁻¹' Sᶜ from hp)] with q hq
    exact h.2 q hq
  rw [timeD,he.fderiv_eq]
  simp

theorem GoodTime.integrable (h : GoodTime b S) (hs : IsCompact S) (x : E n)
    (η : Direction n) : Integrable fun t : ℝ => b (t,0,x,η.val) := by
  have hn : η.val ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp η.property];norm_num)
  apply Continuous.integrable_of_hasCompactSupport
  · exact continuous_iff_continuousAt.mpr fun t =>
      (h.1 (t,0,x,η.val) hn).continuousAt.comp (f := fun s => (s,0,x,η.val))
        (continuous_id.prodMk continuous_const).continuousAt
  exact HasCompactSupport.intro hs (fun t ht => h.2 _ ht)

theorem GoodTime.powers (h : GoodTime b S) (hs : IsCompact S) (N : ℕ) :
    ∃ c : Amp n, GoodTime c S ∧ ∀ x (η : Direction n) s,
      wave c (x,η.val) s 0 = (-Complex.I * s)^N * wave b (x,η.val) s 0 := by
  induction N with
  | zero => exact ⟨b,h,by simp⟩
  | succ N ih =>
    obtain ⟨c,hc,he⟩ := ih
    have hd := hc.derivative hs
    refine ⟨timeD c,hd,?_⟩
    intro x η s
    have hn : η.val ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp η.property];norm_num)
    rw [waveTimeDAt _ _ _ (fun t => (hc.1 (t,0,x,η.val) hn).differentiableAt (by simp))
      (hc.integrable hs x η) (hd.integrable hs x η),he,pow_succ',mul_assoc]
    ring

def angularQuotient (ψ : ℝ → ℂ) (N : ℕ) (p : Phase n) : ℂ :=
  (1 - ψ (dot p.1 (unitVec p.2))) / (-Complex.I * dot p.1 p.2)^N

theorem quotientSmooth {ψ : ℝ → ℂ} (hψ : Band ψ) (N : ℕ) (p : Phase n)
    (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (angularQuotient ψ N) p := by
  have h : ContDiffAt ℝ ∞ (fun q : Phase n => dot q.1 (unitVec q.2)) p :=
    contDiffAt_fst.inner ℝ ((smoothUnitVecAt hp).comp (f := Prod.snd) p contDiffAt_snd)
  by_cases hz : dot p.1 p.2 = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have ht : Tendsto (fun q : Phase n => dot q.1 (unitVec q.2)) (𝓝 p) (𝓝 0) := by
      have he : dot p.1 (unitVec p.2) = 0 := by
        rw [unitVec,dot,real_inner_smul_right,← dot,hz,mul_zero]
      exact he ▸ h.continuousAt
    filter_upwards [ht.eventually hψ.2.1] with q hq
    simp [angularQuotient,hq]
  unfold angularQuotient
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.sub (hψ.1.contDiffAt.comp p h)).mul (
    (((contDiffAt_const (c := -Complex.I)).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (contDiffAt_fst.inner ℝ contDiffAt_snd))).pow N).inv
    (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hz))))

def offProfile (b : Amp n) (ψ : ℝ → ℂ) (d : ℕ) : Profile n := fun p =>
  if p.1 = 0 then 0 else
    ∫ η, (p.1 : ℂ)⁻¹ ^ d * (1 - ψ (dot η.val (unitVec p.2.2))) *
      wave b (p.2.1,η.val) (dot η.val p.2.2 * p.1⁻¹) 0 ∂surfaceMeasure n

def offIntegrand (c : Amp n) (ψ : ℝ → ℂ) (d m : ℕ)
    (z : Parameters n × E n × ℝ) : ℂ :=
  angularQuotient ψ (d+(2*m+2)) (z.2.1,z.1.2.2) *
    osc (2*m) (z.1.1,z.2.2 * dot z.2.1 z.1.2.2) * c (z.2.2,0,z.1.2.1,z.2.1)

theorem offIntegrandSmooth {ψ : ℝ → ℂ} (hψ : Band ψ) (d m : ℕ)
    (hc : GoodTime b S) (p : Parameters n) (hp : p.2.2 ≠ 0) (η : Direction n) (t : ℝ) :
    ContDiffAt ℝ m (offIntegrand b ψ d m) (p,η.val,t) := by
  have hn : η.val ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp η.property];norm_num)
  apply ContDiffAt.mul
  · apply ContDiffAt.mul
    · exact ((quotientSmooth hψ _ (η.val,p.2.2) hp).of_le (show (m : WithTop ℕ∞) ≤ ∞ by simp)).comp (p,η.val,t)
        (contDiffAt_snd.fst.prodMk contDiffAt_fst.snd.snd)
    · exact (oscSmooth m).contDiffAt.comp (p,η.val,t) (contDiffAt_fst.fst.prodMk
        (contDiffAt_snd.snd.mul (contDiffAt_snd.fst.inner ℝ contDiffAt_fst.snd.snd)))
  · exact ((hc.1 (t,0,p.2.1,η.val) hn).of_le (show (m : WithTop ℕ∞) ≤ ∞ by simp)).comp (p,η.val,t)
      (contDiffAt_snd.snd.prodMk (contDiffAt_const.prodMk
        (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd.fst)))

private theorem quotientCancel {ψ : ℝ → ℂ} (hψ : Band ψ)
    (p : Phase n) (N : ℕ) :
    angularQuotient ψ N p * (-Complex.I * dot p.1 p.2)^N =
      (1 - ψ (dot p.1 (unitVec p.2))) := by
  unfold angularQuotient
  by_cases hz : dot p.1 p.2 = 0
  · have he : dot p.1 (unitVec p.2) = 0 := by
      rw [unitVec,dot,real_inner_smul_right,← dot,hz,mul_zero]
    simp [he,hψ.2.1.self_of_nhds]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hz)))

/-- For d powers of decay and m derivatives use d + 2m + 2 time derivatives. The angular quotient is smooth because the complementary cutoff vanishes near the equator. -/
theorem offIdentity {ψ : ℝ → ℂ} (hψ : Band ψ) (d m : ℕ)
    {c : Amp n} (he : ∀ x (η : Direction n) s,
      wave c (x,η.val) s 0 = (-Complex.I * s)^(d+(2*m+2)) * wave b (x,η.val) s 0)
    (p : Parameters n) :
    offProfile b ψ d p =
      ∫ η, ∫ t : ℝ, offIntegrand c ψ d m (p,η.val,t) ∂volume ∂surfaceMeasure n := by
  unfold offProfile
  split
  next hp => simp [offIntegrand,osc,hp]
  next hp =>
    apply integral_congr_ae
    filter_upwards with η
    let a := dot η.val p.2.2
    have hi : (∫ t : ℝ, offIntegrand c ψ d m (p,η.val,t)) =
        (angularQuotient ψ (d+(2*m+2)) (η.val,p.2.2) * (p.1 : ℂ)^(2*m+2)) *
          wave c (p.2.1,η.val) (a * p.1⁻¹) 0 := by
      unfold wave offIntegrand osc
      simp only [mul_assoc,integral_const_mul,a]
    rw [hi,he,Complex.ofReal_mul,Complex.ofReal_inv,← mul_assoc (-Complex.I),mul_pow]
    have hq := quotientCancel hψ (η.val,p.2.2) (d+(2*m+2))
    change angularQuotient ψ _ (η.val,p.2.2) * (-Complex.I * a)^_ = _ at hq
    have ht := Complex.ofReal_ne_zero.mpr hp
    rw [← hq]
    rw [pow_add ((p.1 : ℂ)⁻¹),inv_pow,inv_pow]
    field_simp
    <;> ring

local instance [NeZero n] : IsFiniteMeasure (surfaceMeasure n) := (PolarVolume.sphere n).1

set_option maxHeartbeats 600000 in
theorem offSmooth [NeZero n] {ψ : ℝ → ℂ} (hψ : Band ψ) (d : ℕ)
    (hb : GoodTime b S) (hs : IsCompact S) (p : Parameters n) (hp : p.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (offProfile b ψ d) p := by
  rw [contDiffAt_infty]
  intro m
  obtain ⟨c,hc,he⟩ := hb.powers hs (d+(2*(m+1)+2))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_ne_fun continuous_snd.snd continuous_const).mem_nhds
      (show p.2.2 ≠ 0 from hp))
  let φ : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
  let K := (univ : Set (Direction n)) ×ˢ S
  let μ := ((surfaceMeasure n).prod (volume : Measure ℝ)).restrict K
  have hk : IsCompact K := isCompact_univ.prod hs
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  let F := fun z : Parameters n × E n × ℝ =>
    (φ z.1 : ℂ) * offIntegrand c ψ d (m+1) z
  let g := fun a : Direction n × ℝ => (a.1.val,a.2)
  have hg : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hf (q : Parameters n) (a : Direction n × ℝ) :
      ContDiffAt ℝ (↑m+1) F (q,g a) := by
    by_cases hq : q ∈ Metric.closedBall p r
    · apply ContDiffAt.mul
      · exact (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp contDiff_fst)).contDiffAt
      · simpa only [Nat.cast_succ] using offIntegrandSmooth hψ d (m+1) hc q (hsub hq) a.1 a.2
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [((Metric.isClosed_closedBall.isOpen_compl.preimage continuous_fst).mem_nhds
        (show (q,g a) ∈ Prod.fst ⁻¹' (Metric.closedBall p r)ᶜ from hq))] with z hz
      have hh : φ z.1 = 0 := φ.zero_of_le_dist (le_of_not_ge hz)
      simp [F,hh]
  have h : ContDiff ℝ m (fun q => ∫ a, F (q,g a) ∂μ) :=
    finiteIntegralAux hk (ae_restrict_mem hk.measurableSet) hg m F hf
  apply h.contDiffAt.congr_of_eventuallyEq
  filter_upwards [φ.eventuallyEq_one] with q hq
  have cf : Continuous (fun a => F (q,g a)) := continuous_iff_continuousAt.mpr fun a =>
    (hf q a).continuousAt.comp (f := fun a => (q,g a)) (continuousAt_const.prodMk hg.continuousAt)
  have hμ : μ = (surfaceMeasure n).prod (volume.restrict S) := by
    simp [μ,K,← Measure.prod_restrict]
  have hi : Integrable (fun a => F (q,g a)) μ := cf.continuousOn.integrableOn_compact hk
  rw [hμ] at hi ⊢
  rw [offIdentity hψ d (m+1) he,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with η
  simp only [F,g,show φ q = 1 from hq,Complex.ofReal_one,one_mul]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  simp [offIntegrand,hc.2 (t,0,q.2.1,η.val) ht]

theorem angularIntegrable [NeZero n] (hb : GoodTime b S) (hs : IsCompact S)
    (x ξ : E n) {l : Direction n → ℂ} (hl : Continuous l) :
    Integrable (fun η : Direction n => l η * wave b (x,η.val) (dot η.val ξ) 0)
      (surfaceMeasure n) := by
  let F := fun a : Direction n × ℝ => l a.1 *
    (Complex.exp (Complex.I * ↑(a.2 * dot a.1.val ξ)) * b (a.2,0,x,a.1.val))
  have cb : Continuous (fun a : Direction n × ℝ => b (a.2,0,x,a.1.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hn : a.1.val ≠ 0 := norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp a.1.property];norm_num)
    exact (hb.1 (a.2,0,x,a.1.val) hn).continuousAt.comp
      (f := fun a : Direction n × ℝ => (a.2,0,x,a.1.val))
      (by fun_prop)
  have cf : Continuous F := by
    unfold F dot
    apply (hl.comp continuous_fst).mul
    exact (by fun_prop : Continuous (fun a : Direction n × ℝ =>
      Complex.exp (Complex.I * ↑(a.2 * inner ℝ a.1.val ξ)))).mul cb
  have hf : HasCompactSupport F := by
    apply HasCompactSupport.intro ((isCompact_univ (X := Direction n)).prod hs)
    rintro ⟨η,t⟩ ht
    have h : t ∉ S := fun h => ht ⟨mem_univ _,h⟩
    simp [F,hb.2 (t,0,x,η.val) h]
  have hi := cf.integrable_of_hasCompactSupport (μ := (surfaceMeasure n).prod volume) hf
  simpa only [F,wave,integral_const_mul] using hi.integral_prod_left

theorem offValue [NeZero n] (w : Weight n) {χ ψ : ℝ → ℂ}
    (hχ : TimeCut χ) (hψ : Band ψ) (d : ℕ) {t : ℝ} (ht : 0 < t) (z : Phase n) :
    localSymbol w χ (dilate n t z) - part w χ ψ (dilate n t z) =
      (t : ℂ)^d * offProfile (lineAmp w χ) ψ d (t,z) := by
  let ξ := t⁻¹ • z.2
  let l := fun η : Direction n => ψ (dot η.val (unitVec ξ))
  let B := fun η : Direction n => wave (lineAmp w χ) (z.1,η.val) (dot η.val ξ) 0
  have hl : Continuous l := hψ.1.continuous.comp (continuous_subtype_val.inner continuous_const)
  have h₁ : Integrable B (surfaceMeasure n) := by
    simpa only [one_mul] using angularIntegrable (lineGood w hχ) hχ.2.1.isCompact
      z.1 ξ (continuous_const (y := (1 : ℂ)))
  have h₂ := angularIntegrable (lineGood w hχ) hχ.2.1.isCompact z.1 ξ hl
  change (∫ η, B η ∂surfaceMeasure n) - (∫ η, l η * B η ∂surfaceMeasure n) = _
  rw [← integral_sub h₁ h₂]
  simp only [offProfile,if_neg ht.ne',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  have he : dot η.val ξ = dot η.val z.2 * t⁻¹ := by
    rw [dot,show ξ = t⁻¹ • z.2 from rfl,real_inner_smul_right,mul_comm]
    rfl
  have hu : unitVec ξ = unitVec z.2 := unitVec_smul _ (inv_pos.mpr ht)
  simp only [l,B,hu,he,inv_pow]
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  <;> ring

theorem away : Expected.away := by
  intro n hn w χ ψ κ hχ hψ hκ
  haveI : NeZero n := ⟨by omega⟩
  let a := fun z : Phase n => localSymbol w χ z - part w χ ψ z
  have ha : ContDiffOn ℝ ∞ a (univ ×ˢ {ξ | ξ ≠ 0}) := by
    have he : a = fun z => offProfile (lineAmp w χ) ψ 0 (1,z) := by
      funext z
      have hd : dilate n 1 z = z := by simp [dilate]
      simpa only [hd,pow_zero,one_mul] using offValue w hχ hψ 0 zero_lt_one z
    rw [he]
    intro z hz
    exact ((offSmooth hψ 0 (lineGood w hχ) hχ.2.1.isCompact (1,z) hz.2).comp
      (f := fun y => (1,y)) z (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hc : ContDiff ℝ ∞ (fun z => κ z.2 * a z) :=
    contDiff_iff_contDiffAt.mpr fun z => smoothCut isOpen_univ ha hκ (mem_univ _)
  intro m
  obtain ⟨d,hd⟩ := exists_nat_gt (-m)
  obtain ⟨R,hR⟩ := hκ.2.2
  have hs : Rescaled (fun z => κ z.2 * a z) d := by
    refine ⟨R,offProfile (lineAmp w χ) ψ d,offSmooth hψ d (lineGood w hχ)
      hχ.2.1.isCompact,?_⟩
    intro t ht z hz hr
    dsimp only
    rw [hR _ hr,one_mul]
    exact offValue w hχ hψ d ht z
  have h := rescaledSymbol hc hs
  refine ⟨isOpen_univ,h.2.1,?_⟩
  intro K hK hk α β
  obtain ⟨C,hC,hb⟩ := h.2.2 K hK hk α β
  refine ⟨C,hC,fun x hx ξ => (hb x hx ξ).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le _ (by linarith)
  unfold rho
  exact Real.one_le_sqrt.mpr (by nlinarith)
end Away

theorem normalExpansion : Expected.normalExpansion :=
  normalExpansion_of_parts away reduction expansion

end JointExpansions.AN19.LineEquator
