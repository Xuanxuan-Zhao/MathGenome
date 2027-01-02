import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.PSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignBlock

noncomputable section
namespace IndexGeometry.GEO12.SignKernel
open JointExpansions.AN19 TopologicalSpace Filter MeasureTheory Topology Complex SignBlock Set
open scoped Real ContDiff
set_option maxHeartbeats 800000
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
namespace Periodic
open private rayProof waveExp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignBlock

abbrev Plane := E 1 × E 1
abbrev whole : Opens (E 1) := ⊤
abbrev Test := KernelTest whole

def distribution (f : Plane → ℂ) : Kernel whole :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume f

lemma distribution_apply {f : Plane → ℂ} (hf : Continuous f) (φ : Test) :
    distribution f φ = kernelPairing f φ := by
  unfold distribution
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (hf.continuousOn.locallyIntegrableOn (kernelDomain whole).isOpen.measurableSet)]
  change (∫ z, φ z * f z) = ∫ z, f z * φ z
  simp_rw [mul_comm (φ _) (f _)]

def osc (σ : ℝ) (n : ℕ) (z : Plane) : ℂ :=
  exp (I * (σ : ℂ) * ((n : ℂ)+1) * ((z.1 0 : ℂ) - z.2 0))

lemma osc_cont (σ : ℝ) (n : ℕ) : Continuous (osc σ n) := by unfold osc; fun_prop

lemma osc_norm (σ : ℝ) (n : ℕ) (z : Plane) : ‖osc σ n z‖ = 1 := by
  simp [osc,norm_exp]

def part (b : ℝ → ℂ) (σ : ℝ) (n : ℕ) (z : Plane) := b (z.1 0) * osc σ n z
def seq (b : ℝ → ℂ) (σ : ℝ) (φ : Test) (n : ℕ) := kernelPairing (part b σ n) φ
def D := KernelLimit.dyTest whole (0 : Fin 1)

lemma ibp {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (σ : ℝ) (φ : Test) (n : ℕ) :
    seq b σ (D φ) n = (I * ((σ : ℂ) * (n+1))) * seq b σ φ n := by
  let p : E 1 × E 1 × E 1 → ℂ := fun z => b (z.1 0)
  let ξ : E 1 := WithLp.toLp 2 (fun _ => σ * (n+1))
  let P : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hp : KernelLimit.smoothAmp whole p := (hb.comp (P.contDiff.comp contDiff_fst)).contDiffOn
  have hd : KernelLimit.dy 0 p = 0 := by
    funext z
    let F : E 1 × E 1 × E 1 →L[ℝ] ℝ := P.comp (ContinuousLinearMap.fst ℝ _ _)
    have e : p = b ∘ F := rfl
    rw [KernelLimit.dy,e,fderiv_comp _ (hb.differentiable (by simp) _) (F.differentiable _),
      F.fderiv,ContinuousLinearMap.comp_apply]
    exact map_zero _
  have e (ψ : Test) : (∫ z, KernelLimit.tested p ψ ξ z) = seq b σ ψ n := by
    change _ = ∫ z, part b σ n z * ψ z
    apply integral_congr_ae
    filter_upwards with z
    have he : KernelLimit.wave (z.1-z.2) ξ = osc σ n z := by
      unfold KernelLimit.wave osc
      congr 1
      rw [show dot (z.1-z.2) ξ = (z.1 0-z.2 0) * (σ * (n+1)) by
        simp [dot,PiLp.inner_apply,RCLike.inner_apply,ξ,mul_comm]]
      push_cast
      ring
    rw [KernelLimit.tested,he]
    unfold p part
    ring
  have h := KernelLimit.tested_ibp hp 0 φ ξ
  rw [hd,e,e] at h
  simpa [D,KernelLimit.tested,ξ] using h

def weight (n : ℕ) : ℂ := -(((n : ℂ) + 1)^2)⁻¹

lemma weight_sum : Summable weight := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  apply Summable.of_norm
  simpa [Function.comp_def,weight,norm_inv,norm_pow,one_div,
    show ∀ n : ℕ, ‖(n:ℂ)+1‖ = (n:ℝ)+1 from fun n => by
      simpa using (Complex.norm_natCast (n+1))] using h

lemma weighted {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (φ : Test) (n : ℕ) : weight n * seq b σ (D (D φ)) n = seq b σ φ n := by
  rw [ibp hb,ibp hb,weight]
  have hn : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases hs with rfl|rfl <;> push_cast <;> field_simp <;> ring_nf <;> simp

lemma part_cont {b : ℝ → ℂ} (hb : Continuous b) (σ : ℝ) (n : ℕ) :
    Continuous (part b σ n) :=
  (hb.comp (show Continuous (fun z : Plane => z.1 0) by fun_prop)).mul (osc_cont σ n)

lemma pair_sum {b : ℝ → ℂ} (hb : Continuous b) (σ : ℝ) (φ : Test)
    {w : ℕ → ℂ} (hw : Summable w) {f : Plane → ℂ}
    (he : ∀ z, HasSum (fun n => w n * part b σ n z) (f z)) :
    HasSum (fun n => w n * seq b σ φ n) (kernelPairing f φ) := by
  let g := fun z : Plane => b (z.1 0) * φ z
  have hg : Integrable g := ((hb.comp (show Continuous (fun z : Plane => z.1 0) by fun_prop)).mul
    φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  change HasSum (fun n => w n * ∫ z, part b σ n z * φ z) (∫ z, f z * φ z)
  simp_rw [← integral_const_mul]
  apply hasSum_integral_of_dominated_convergence (fun n z => ‖w n‖ * ‖g z‖)
  · intro n
    exact (continuous_const.mul ((part_cont hb σ n).mul φ.contDiff.continuous)).aestronglyMeasurable
  · intro n
    filter_upwards with z
    simp [g,part,osc_norm]
  · exact .of_forall fun z => hw.norm.mul_right _
  · simp_rw [tsum_mul_right]
    exact hg.norm.const_mul _
  · filter_upwards with z
    simpa only [mul_assoc] using (he z).mul_right (φ z)

def primitive (b : ℝ → ℂ) (σ : ℝ) (z : Plane) := ∑' n, weight n * part b σ n z
def half (b : ℝ → ℂ) (σ : ℝ) : Kernel whole :=
  (distribution (primitive b σ)).comp (D.comp D)

lemma half_sum {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (φ : Test) : HasSum (seq b σ φ) (half b σ φ) := by
  have h (z : Plane) : Summable (fun n => weight n * osc σ n z) := by
    apply Summable.of_norm
    simp only [norm_mul,osc_norm,mul_one]
    exact weight_sum.norm
  have he (z : Plane) : HasSum (fun n => weight n * part b σ n z) (primitive b σ z) := by
    apply Summable.hasSum
    simpa only [part,mul_left_comm (b _)] using (h z).mul_left (b (z.1 0))
  have hc : Continuous (primitive b σ) := by
    have e : primitive b σ = fun z => b (z.1 0) * ∑' n, weight n * osc σ n z :=
      funext fun z => (he z).unique (by simpa only [part,mul_left_comm (b _)] using (h z).hasSum.mul_left (b (z.1 0)))
    rw [e]
    exact (hb.continuous.comp (show Continuous (fun z : Plane => z.1 0) by fun_prop)).mul
      (continuous_tsum (fun n => continuous_const.mul (osc_cont σ n)) weight_sum.norm
        (fun n z => by simp [osc_norm]))
  change HasSum _ (distribution _ (D (D φ)))
  rw [distribution_apply hc]
  exact (pair_sum hb.continuous σ _ weight_sum he).congr_fun (fun n => (weighted hb hs φ n).symm)

def geom := rayProof.choose
def remainder := rayProof.choose_spec.choose
lemma geom_analytic (z : ℂ) (hz : exp z ≠ 1) : AnalyticAt ℂ geom z :=
  rayProof.choose_spec.choose_spec.1 z hz
lemma remainder_analytic (z : ℂ) (hz : z = 0 ∨ exp z ≠ 1) : AnalyticAt ℂ remainder z :=
  rayProof.choose_spec.choose_spec.2.1 z hz

def argAt (σ s : ℝ) (z : Plane) : ℂ :=
  (s : ℂ) - I * (σ : ℂ) * ((z.1 0 : ℂ) - z.2 0)
def imageAt (b : ℝ → ℂ) (σ s : ℝ) (z : Plane) : ℂ :=
  b (z.1 0) * geom (argAt σ s z)
def decay (s : ℝ) (n : ℕ) := exp (-(s : ℂ)) ^ (n+1)
lemma decay_sum {s : ℝ} (h : 0 < s) : Summable (decay s) :=
  (rayProof.choose_spec.choose_spec.2.2.1 (s : ℂ) h).1.summable

lemma image_sum (b : ℝ → ℂ) (σ : ℝ) {s : ℝ} (h : 0 < s) (z : Plane) :
    HasSum (fun n => decay s n * part b σ n z) (imageAt b σ s z) := by
  have hz : 0 < (argAt σ s z).re := by simp [argAt,h]
  apply HasSum.congr_fun (((rayProof.choose_spec.choose_spec.2.2.1 _ hz).1).mul_left _)
  intro n
  unfold decay part osc
  rw [← exp_nat_mul,← exp_nat_mul,mul_left_comm (exp _) (b _),← exp_add]
  unfold argAt
  push_cast
  ring_nf

lemma image_limit {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (φ : Test) : Tendsto (fun s => kernelPairing (imageAt b σ s) φ)
      (𝓝[>] 0) (𝓝 (half b σ φ)) := by
  have h := half_sum hb hs φ
  rw [← h.tsum_eq]
  apply (rayProof.choose_spec.choose_spec.2.2.2 _ h.summable).congr'
  filter_upwards [self_mem_nhdsWithin] with s hpos
  exact (pair_sum hb.continuous σ φ (decay_sum hpos) (image_sum b σ hpos)).tsum_eq

def middle (z : Plane) := (1 + twist (z.1 0))/2
lemma middle_cont : Continuous middle := by unfold middle twist; fun_prop
def periodic : Kernel whole := KernelLimit.coeff 1 •
  (half twist 1 + half (fun _ => 1) (-1) + distribution middle)
def regular (s : ℝ) (z : Plane) := KernelLimit.coeff 1 *
  (imageAt twist 1 s z + imageAt (fun _ => 1) (-1) s z + middle z)

lemma image_cont {b : ℝ → ℂ} (hb : Continuous b) (σ : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (imageAt b σ s) := by
  apply Continuous.mul (hb.comp (show Continuous (fun z : Plane => z.1 0) by fun_prop))
  rw [continuous_iff_continuousAt]
  intro z
  have hn : exp (argAt σ s z) ≠ 1 := by
    intro he
    have h := congrArg norm he
    rw [norm_exp,norm_one,Real.exp_eq_one_iff] at h
    simp [argAt,hs.ne'] at h
  exact (geom_analytic _ hn).continuousAt.comp (f := argAt σ s) (by unfold argAt; fun_prop)

lemma regular_cont {s : ℝ} (hs : 0 < s) : Continuous (regular s) :=
  continuous_const.mul (((image_cont extensionResult.2.1.continuous 1 hs).add
    (image_cont continuous_const (-1) hs)).add middle_cont)

lemma regular_limit (φ : Test) :
    Tendsto (fun s => kernelPairing (regular s) φ) (𝓝[>] 0) (𝓝 (periodic φ)) := by
  have h := ((image_limit extensionResult.2.1 (.inl rfl) φ).add
    (image_limit (b := fun _ => 1) contDiff_const (.inr rfl) φ)).add
      (tendsto_const_nhds (x := distribution middle φ))
  apply (h.const_mul (KernelLimit.coeff 1)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hi {f : Plane → ℂ} (hf : Continuous f) : Integrable (fun z => f z * φ z) :=
    (hf.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hp := hi (image_cont extensionResult.2.1.continuous 1 hs)
  have hn := hi (image_cont (b := fun _ => 1) continuous_const (-1) hs)
  rw [distribution_apply middle_cont]
  simp only [kernelPairing,regular,add_mul,mul_assoc,euclideanVolume]
  erw [integral_const_mul,integral_add (hp.add hn) (hi middle_cont),integral_add hp hn]
  rfl

open BundleCalculus.Extension
open private subst_pair transport_test transport pull wt jac op trans_maps from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

lemma regular_eq (s : ℝ) : SignKernel.regular geom s = regular s := by
  funext z
  simp [SignKernel.regular, regular, KernelLimit.coeff, imageAt, argAt, middle]

def phase (x : E 1) := exp (I * (x 0 : ℂ))
lemma phase_eq (x : E 1) : phase x = fourier 1 (point x) := by
  change _ = SignBlock.wave (x 0) 1
  simp [waveExp, phase]

lemma phase_inj {x y : E 1} (h : phase x = phase y) : point x = point y := by
  rw [phase_eq,phase_eq,fourier_one,fourier_one] at h
  exact AddCircle.injective_toCircle (show 2 * π ≠ 0 by positivity) (Subtype.ext h)

lemma plus_exp (s : ℝ) (z : Plane) :
    exp (argAt 1 s z) = exp s * (phase z.2 / phase z.1) := by
  unfold phase argAt
  rw [← exp_sub,← exp_add]
  push_cast
  ring_nf

lemma minus_exp (s : ℝ) (z : Plane) :
    exp (argAt (-1) s z) = exp s * (phase z.1 / phase z.2) := by
  unfold phase argAt
  rw [← exp_sub,← exp_add]
  push_cast
  ring_nf

lemma geom_eq {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (h : exp x = exp y) :
    geom x = geom y := by
  have a := (rayProof.choose_spec.choose_spec.2.2.1 x hx).1
  have b := (rayProof.choose_spec.choose_spec.2.2.1 y hy).1
  simp only [exp_neg,h] at a b
  exact a.unique b

lemma invariant {x y : Plane} (h : point x.1 = point y.1) (k : point x.2 = point y.2)
    {s : ℝ} (hs : 0 < s) : regular s x = regular s y := by
  have p : phase x.1 = phase y.1 := by rw [phase_eq,phase_eq,h]
  have q : phase x.2 = phase y.2 := by rw [phase_eq,phase_eq,k]
  have t (u : E 1) : twist (u 0) = -(phase u)⁻¹ := by
    rw [twist,neg_mul,mul_comm,exp_neg]; rfl
  have a : geom (argAt 1 s x) = geom (argAt 1 s y) :=
    geom_eq (by simp [argAt,hs]) (by simp [argAt,hs]) (by rw [plus_exp,plus_exp,p,q])
  have b : geom (argAt (-1) s x) = geom (argAt (-1) s y) :=
    geom_eq (by simp [argAt,hs]) (by simp [argAt,hs]) (by rw [minus_exp,minus_exp,p,q])
  simp only [regular,imageAt,middle,t,p,a,b]

def restrictKernel (U V : Opens (E 1)) : RectangleTest U V →L[ℂ] ℂ :=
  periodic.comp (TestFunction.monoCLM ℂ)

lemma restricted_limit {U V : Opens (E 1)} (φ : RectangleTest U V) :
    Tendsto (fun s => ∫ z, regular s z * φ z ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 (restrictKernel U V φ)) := by
  have h : rectangle U V ≤ kernelDomain whole := fun _ _ => ⟨trivial,trivial⟩
  have he : ⇑(TestFunction.monoCLM ℂ φ : Test) = φ := by
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,h⟩]
  have hl := regular_limit (TestFunction.monoCLM ℂ φ)
  unfold kernelPairing at hl
  rw [he] at hl
  exact hl

lemma arg_ne {z : Plane} (hz : point z.1 ≠ point z.2) (s : ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : exp (argAt σ s z) ≠ 1 := by
  intro h
  have hs := congrArg norm h
  rw [norm_exp,norm_one,Real.exp_eq_one_iff] at hs
  have : s = 0 := by simpa [argAt] using hs
  subst s
  apply hz
  apply phase_inj
  rcases hσ with rfl|rfl
  · rw [plus_exp,ofReal_zero,exp_zero,one_mul,phase,phase,div_eq_one_iff_eq (exp_ne_zero _)] at h
    exact h.symm
  · rw [minus_exp,ofReal_zero,exp_zero,one_mul,phase,phase,div_eq_one_iff_eq (exp_ne_zero _)] at h
    exact h

lemma joint {p : ℝ × Plane} (hp : point p.2.1 ≠ point p.2.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Plane => regular q.1 q.2) p := by
  have g {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      ContDiffAt ℝ ∞ (fun q : ℝ × Plane => geom (argAt σ q.1 q.2)) p :=
    ((geom_analytic _ (arg_ne hp p.1 hσ)).contDiffAt.restrict_scalars ℝ).comp p
      (f := fun q : ℝ × Plane => argAt σ q.1 q.2) (by
        let P : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
        have c := ofRealCLM.contDiff.comp (P.contDiff (n := ∞))
        exact ((ofRealCLM.contDiff.comp contDiff_fst).sub (contDiff_const.mul
          ((c.comp (contDiff_fst.comp contDiff_snd)).sub
            (c.comp (contDiff_snd.comp contDiff_snd))))).contDiffAt)
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × Plane => twist (q.2.1 0)) p := by
    let P : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
    exact (extensionResult.2.1.comp (P.contDiff.comp (contDiff_fst.comp contDiff_snd))).contDiffAt
  exact contDiffAt_const.mul (((ht.mul (g (.inl rfl))).add
    (contDiffAt_const.mul (g (.inr rfl)))).add ((contDiffAt_const.add ht).div_const _))

lemma off_pair {U V : Opens (E 1)} (φ : RectangleTest U V)
    (h : ∀ z ∈ tsupport φ, point z.1 ≠ point z.2) :
    restrictKernel U V φ = ∫ z, regular 0 z * φ z ∂volume.prod volume := by
  let f := fun s : ℝ => fun z : Plane => regular s z * φ z
  have hc : ContinuousOn (Function.uncurry f) (univ ×ˢ univ) := by
    intro p _
    apply ContinuousAt.continuousWithinAt
    by_cases hp : p.2 ∈ tsupport φ
    · exact (joint (p := p) (h _ hp)).continuousAt.mul
        (φ.contDiff.continuous.continuousAt.comp (f := Prod.snd) continuousAt_snd)
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hp)] with q hq
      exact show regular q.1 q.2 * φ q.2 = 0 by rw [image_eq_zero_of_notMem_tsupport hq,mul_zero]
  have hi := continuousOn_integral_of_compact_support (μ := volume.prod volume)
    (f := f) φ.hasCompactSupport hc (by
      intro s z _ hz
      simp [f,image_eq_zero_of_notMem_tsupport hz])
  exact tendsto_nhds_unique (restricted_limit φ)
    ((continuousOn_univ.mp hi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

variable {A : SmoothAtlas 1}

lemma glue_pair (hshift : ∀ i j t, t ∈ overlap A i j → point (transition A i j t) = point t)
    (hj : ∀ i j t, t ∈ overlap A i j → absJacobian (transition A i j) t = 1)
    (u v : Idx A) (φ : BundleCalculus.Extension.Test A u)
    (ψ : BundleCalculus.Extension.Test A v) (hφ : tsupport φ ⊆ dom A v u)
    (he : ⇑ψ = (dom A u v).indicator (fun x => φ (move A u v x))) :
    restrictKernel _ _ φ = restrictKernel _ _ ψ := by
  apply tendsto_nhds_unique (restricted_limit φ)
  apply (restricted_limit ψ).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  symm
  have h0 (x) (hx : x ∉ dom A v u) : regular s x * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hφ x) hx),mul_zero]
  have h1 (x) (hx : x ∉ dom A u v) : regular s x * ψ x = 0 := by
    rw [he,indicator_of_notMem hx,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,subst_pair,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h1]
  apply setIntegral_congr_fun (op _ _ _).measurableSet
  intro x hx
  have e : regular s (move A u v x) = regular s x :=
    invariant (hshift _ _ _ hx.1) (hshift _ _ _ hx.2) hs
  dsimp only
  rw [jac,hj _ _ _ hx.1,hj _ _ _ hx.2,mul_one,one_smul,e,he,indicator_of_mem hx]

lemma bundle_exists (B R : FrameBundle A 1)
    (hb : ∀ i j t, t ∈ overlap A i j → ∀ a b, B.S i j t a b = 1)
    (hr : ∀ i j t, t ∈ overlap A i j → ∀ a b, R.S i j t a b = 1)
    (hj : ∀ i j t, t ∈ overlap A i j → absJacobian (transition A i j) t = 1)
    (hshift : ∀ i j t, t ∈ overlap A i j → point (transition A i j t) = point t) :
    ∃ L : BundleKernel B R, ∀ i j a b, L.val i j a b = restrictKernel _ _ := by
  refine ⟨⟨fun _ _ _ _ => restrictKernel _ _, ?_⟩,fun _ _ _ _ => rfl⟩
  intro i j k l a b φ hφ
  choose ψ he using fun c d => transport_test B R (I := (i,j)) (J := (k,l)) a b c d φ hφ
  refine ⟨ψ, ?_, ?_⟩
  · intro c d
    rw [he,transport,pull]
    congr 1
    funext z
    unfold wt move
    dsimp [Prod.map]
    ring
  · rw [Fin.sum_univ_one,Fin.sum_univ_one]
    apply glue_pair hshift hj (i,j) (k,l) φ (ψ 0 0) hφ
    rw [he,transport,pull]
    funext z
    by_cases hz : z ∈ dom A (i,j) (k,l)
    · rw [indicator_of_mem hz,indicator_of_mem hz,wt,hr _ _ _ hz.1,
        hb _ _ _ (trans_maps A j l hz.2),hj _ _ _ hz.1]
      simp
    · rw [indicator_of_notMem hz,indicator_of_notMem hz]

lemma ray_data : RayData geom remainder :=
  ⟨geom_analytic,remainder_analytic,rayProof.choose_spec.choose_spec.2.2.1⟩

end Periodic

theorem exists_kernel : Spec.exists_kernel := by
  intro A e he B R hb hr hj
  have shift (i j : A.Index) (t) (ht : t ∈ overlap A i j) :
      point (transition A i j t) = point t := by
    apply e.injective
    rw [transition,he i _ ((A.chart i).map_source ht.2),he j _ ht.1]
    exact (A.chart i).left_inv ht.2
  obtain ⟨L,hL⟩ := Periodic.bundle_exists B R hb hr hj shift
  refine ⟨Periodic.geom,Periodic.remainder,L,
    Periodic.ray_data,?_,?_⟩
  · intro i j a b W
    have sep (z) (hz : z ∈ W) : point z.1 ≠ point z.2 := by
      intro h
      apply hz.2
      rw [← he i _ hz.1.1,← he j _ hz.1.2,h]
    refine ⟨Periodic.regular 0,?_,?_⟩
    · intro z hz
      exact ((Periodic.joint (p := (0,z)) (sep z hz)).comp z
        (f := fun x : Periodic.Plane => ((0 : ℝ),x))
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    · intro φ hφ
      rw [hL]
      exact Periodic.off_pair φ (fun z hz => sep z (hφ hz))
  · intro i j a b φ
    rw [hL]
    simp_rw [Periodic.regular_eq]
    exact Periodic.restricted_limit φ

end IndexGeometry.GEO12.SignKernel
