import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerShellClassical
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.OpenVectorKernel
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerShellClassical
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerShellLimit
/-! Test the split kernels on separate input and output functions. This allows
us to use left quantization directly, with the input Fourier transform providing
the integrable weight. The density of product tests then identifies the kernel. -/

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.Bolker.DiagonalPsi

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem single_of_shells (limit : Expected.shell_limit)
    (classicality : Expected.shell_classical) : SinglePhase := by
  intro n N l m S φ a Γ D hn hD hd hf hz τ hτ
  obtain ⟨⟨χ,hχ,ha⟩, H⟩ :=
    limit (S := S) (φ := φ) (a := a) hn hD hd hf hz τ hτ
  obtain ⟨_,bound,converges⟩ := H χ hχ ha
  exact ⟨bound,_,classicality (S := S) (φ := φ) (a := a) hn hD hd hf hz τ hτ χ hχ ha,
    converges⟩

namespace Tensor
open KernelLimit
variable {n : ℕ} {U V : Opens (E n)} {m : ℝ}

open JointAnalysis.AN07 in
private theorem ext {K L : Kernel U} (h : ∀ u v, kernelAction K u v = kernelAction L u v) :
    K = L := by
  let e := splitCoords n n
  let P : TestSpace (productOpen U U) →L[ℂ] KernelTest U :=
    pullTest ℂ e.symm fun z hz => by
      change e (e.symm z) ∈ (U : Set _) ×ˢ (U : Set _) at hz
      rwa [e.apply_symm_apply] at hz
  have same : K.comp P = L.comp P := by
    have sub : (productSpan U U : Set _) ⊆ {w | K.comp P w = L.comp P w} := by
      intro w hw
      change (K.comp P) w = (L.comp P) w
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v,u,hw⟩ := hw
        have eq : P w = kernelTensor v u := by
          apply TestFunction.ext
          intro z
          change w (e.symm z) = v z.1 * u z.2
          rw [hw]
          change v (e (e.symm z)).1 * u (e (e.symm z)).2 = _
          rw [e.apply_symm_apply]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eq]
        exact h u v
      | zero => simp
      | add _ _ _ _ ih jh => rw [map_add,map_add,ih,jh]
      | smul _ _ _ ih => rw [map_smul,map_smul,ih]
    exact ContinuousLinearMap.ext fun w =>
      closure_minimal sub (isClosed_eq (K.comp P).continuous (L.comp P).continuous)
        (JointAnalysis.AN11.OpenKernel.density U U w)
  let Q : KernelTest U →L[ℂ] TestSpace (productOpen U U) :=
    pullTest ℂ e fun _ hz => hz
  apply ContinuousLinearMap.ext
  intro w
  have inv : P (Q w) = w := by
    apply TestFunction.ext
    intro z
    change w (e (e.symm z)) = w z
    rw [e.apply_symm_apply]
  rw [← inv]
  exact DFunLike.congr_fun same (Q w)

open private add_symbol from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical

private theorem on_open {a : Sym n} (U : Opens (E n)) (ha : IsSymbol Set.univ m a) :
    IsSymbol U m a :=
  ⟨U.isOpen,ha.2.1.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _)),
   fun X _ => ha.2.2 X (Set.subset_univ _)⟩

private theorem high_cut {τ : E n → ℂ} (ht : FrequencyCutoff τ) :
    SymbolCutoff (fun ξ => 1 - τ ξ) := by
  obtain ⟨R,hR⟩ := ht.2.1.isCompact.isBounded.exists_norm_le
  refine ⟨contDiff_const.sub ht.1,ht.2.2.mono (fun ξ h => sub_eq_zero.mpr h.symm),
    R,fun ξ h => ?_⟩
  change 1 - τ ξ = 1
  rw [image_eq_zero_of_notMem_tsupport (fun he => h.not_ge (hR ξ he)),sub_zero]

private theorem sum_on {ι : Type} [Fintype ι] (U : Opens (E n)) (a : ι → Sym n)
    (ha : ∀ i, ClassicalSymbol Set.univ m (a i)) :
    ClassicalSymbol U m (∑ i, a i) := by
  classical
  obtain ⟨τ,hτ⟩ := exists_cutoff n
  let χ : E n → ℂ := fun ξ => 1 - τ ξ
  have hχ : SymbolCutoff χ := high_cut hτ
  have all (i) : ∃ c, ClassicalExpansion Set.univ m (a i) χ c := by
    obtain ⟨_,c,hc⟩ := ha i
    exact ⟨c,C01_01.change_cutoff hc hχ⟩
  choose c hc using all
  have sum_sym {d : ℝ} (b : ι → Sym n) (hb : ∀ i, IsSymbol Set.univ d (b i)) :
      IsSymbol U d (∑ i, b i) := by
    apply on_open
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      change IsSymbol Set.univ d (fun _ => 0)
      simpa using (C01_01.cutoff_smoothing (a := (0 : Sym n)) isOpen_univ
        contDiffOn_const hχ hχ d)
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact add_symbol (hb i) ih
  refine ⟨χ,fun j => ∑ i, c i j,sum_sym a (fun i => (hc i).1),hχ,?_,?_⟩
  · intro j
    change HomogeneousOn _ _ (∑ i, c i j) ∧ ContDiffOn ℝ ∞ (∑ i, c i j) _
    rw [show (∑ i, c i j) = fun w => ∑ i, c i j w by ext; simp]
    refine ⟨?_,ContDiffOn.sum fun i _ => ((hc i).2.2.1 j).2.mono
      (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _))⟩
    intro x _ ξ hξ r hr
    simp only [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => ((hc i).2.2.1 j).1 x trivial ξ hξ r hr
  · intro d hd
    have eq : remainderSym (∑ i, a i) χ (fun j => ∑ i, c i j) d =
        ∑ i, remainderSym (a i) χ (c i) d := by
      funext w
      simp only [remainderSym,Finset.sum_apply,Finset.mul_sum,Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Finset.range d)]
    rw [eq]
    exact sum_sym _ fun i => (hc i).2.2.2 d hd

private theorem is_symbol {a : Sym n} (ha : ClassicalSymbol Set.univ m a) :
    IsSymbol Set.univ m a := by
  obtain ⟨_,_,h⟩ := ha
  exact h.1

private def factor (a : Sym n) (u v : TestSpace U) (p : E n × E n) :=
  phaseInput a u p.1 p.2 * v p.2

private def action (a : Sym n) (u v : TestSpace U) :=
  coeff n * ∫ p, factor a u v p

private theorem action_sum {ι : Type} [Fintype ι] (a : ι → Sym n)
    (ha : ∀ i, ClassicalSymbol Set.univ m (a i)) (u v : TestSpace U) :
    action (∑ i, a i) u v = ∑ i, action (a i) u v := by
  have eq : factor (∑ i, a i) u v = fun p => ∑ i, factor (a i) u v p := by
    funext p
    simp only [factor,phaseInput,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum]
  unfold action
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (factor (a i) u v) :=
    phase_integrable (on_open U (is_symbol (ha i))) u v
  rw [eq]
  erw [integral_finsetSum _ hi,Finset.mul_sum]

private theorem action_left {K : Kernel U} {a : Sym n}
    (ha : IsSymbol U m a) (hk : IsAmplitudeKernel (left a) K) (u v : TestSpace U) :
    kernelAction K u v = action a u v := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have hi : Integrable (factor a u v) := phase_integrable ha u v
  have h : Integrable (fun ξ => ∫ z, tested (left a) (kernelTensor v u) ξ z) := by
    simp_rw [tested_left]
    exact hi.integral_prod_left
  refine (tendsto_nhds_unique (hk χ hχ (kernelTensor v u))
    (convergence_of_tested (leftAmplitude ha) _ hχ h)).trans ?_
  unfold action
  erw [integral_prod _ hi]
  simp_rw [tested_left]
  rfl

private theorem pairing_int {k : E n × E n → ℂ} (hk : Continuous k) (w : KernelTest U) :
    Integrable (fun z => k z * w z) :=
  (hk.mul w.contDiff.continuous).integrable_of_hasCompactSupport
    (w.hasCompactSupport.mul_left)

private theorem fourier_test (u : TestSpace U) :
    Continuous (fourier u) ∧ Integrable (fourier u) ∧
    ∀ y, u y = coeff n * ∫ ξ, wave y ξ * fourier u ξ := by
  have hl := FourierScale.l1 (n := n) u
    (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)
  have hi : Integrable (fourier u) := by
    apply (rho_pow_integrable 0 u).mono' hl.1.aestronglyMeasurable
    simp
  exact ⟨hl.1,hi,fun y => (hl.2.2.2 hi).2 y u.contDiff.continuous.continuousAt⟩

/-- Fourier inversion in the input variable. Factoring out the output
wave leaves precisely the phase with displacement y - x. -/
private theorem input_integral {k : E n × E n → ℂ} {x : E n}
    (hk : Integrable (fun y => k (x,y))) (u : TestSpace U) :
    (∫ y, k (x,y) * u y) = coeff n * ∫ ξ, phaseInput (partialTransform k) u ξ x := by
  obtain ⟨hc,hi,inv⟩ := fourier_test u
  let f := fun y ξ => k (x,y) * (wave y ξ * fourier u ξ)
  have ht : Integrable (Function.uncurry f) := by
    refine (hk.norm.mul_prod hi.norm).mono' (hk.aestronglyMeasurable.comp_fst.mul
      (wave_cont.mul (hc.comp continuous_snd)).aestronglyMeasurable) ?_
    filter_upwards with z
    simp [Function.uncurry,f,CompactSymbolTransform.norm_wave]
  calc
    _ = coeff n * ∫ y, ∫ ξ, f y ξ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold f
      rw [inv y, integral_const_mul]
      ring
    _ = _ := by
      rw [integral_integral_swap ht]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      change _ = wave x ξ * ((∫ y, wave (y-x) ξ * k (x,y)) * fourier u ξ)
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      have hw : wave x ξ * wave (y-x) ξ = wave y ξ := by
        unfold wave dot
        rw [← Complex.exp_add,← mul_add,← Complex.ofReal_add,← inner_add_left,add_sub_cancel]
      unfold f
      rw [← hw]
      ring

private theorem action_transform {k : E n × E n → ℂ} (hc : Continuous k)
    (hi : Integrable k) (u v : TestSpace U)
    (hf : Integrable (factor (partialTransform k) u v)) :
    kernelPairing k (kernelTensor v u) = action (partialTransform k) u v := by
  unfold kernelPairing euclideanVolume action
  erw [integral_prod _ (pairing_int hc (kernelTensor v u)),integral_prod_symm _ hf,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  change (∫ y, k (x,y) * (v x * u y)) =
    coeff n * ∫ ξ, phaseInput (partialTransform k) u ξ x * v x
  rw [integral_mul_const, ← mul_assoc, ← input_integral (k := k) (x := x) hx u,
    ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun y => by ring)

private theorem factor_meas {k : E n × E n → ℂ} (hc : Continuous k)
    (u v : TestSpace U) : AEStronglyMeasurable (factor (partialTransform k) u v) volume := by
  have h : Continuous (fun p : (E n × E n) × E n =>
      wave (p.2-p.1.2) p.1.1 * k (p.1.2,p.2)) := by
    unfold wave dot
    fun_prop
  have ht := h.stronglyMeasurable.integral_prod_right' (ν := volume)
  exact ((wave_cont.comp continuous_swap).stronglyMeasurable.mul
    (ht.mul ((fourier_test u).1.comp continuous_fst).stronglyMeasurable)).mul
      (v.contDiff.continuous.comp continuous_snd).stronglyMeasurable |>.aestronglyMeasurable

/-- The polynomial majorant is only needed over the compact support of v.
The input test absorbs every real power of the Japanese bracket. -/
private theorem pairing_limit {k : ℝ → E n × E n → ℂ} {b : Sym n}
    (hc : ∀ ε, 0 < ε → Continuous (k ε) ∧ Integrable (k ε))
    (bound : ∀ X : Set (E n), IsCompact X → ∃ C d : ℝ, 0 ≤ C ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ ξ, ‖partialTransform (k ε) (x,ξ)‖ ≤ C * rho ξ ^ d)
    (lim : ∀ w, Tendsto (fun ε => partialTransform (k ε) w) (𝓝[>] 0) (𝓝 (b w)))
    (u v : TestSpace U) :
    Tendsto (fun ε => kernelPairing (k ε) (kernelTensor v u)) (𝓝[>] 0)
      (𝓝 (action b u v)) := by
  obtain ⟨C,d,_,h⟩ := bound (tsupport v) v.hasCompactSupport
  let M := fun p : E n × E n => (C * (rho p.1 ^ d * ‖fourier u p.1‖)) * ‖v p.2‖
  have hM : Integrable M := ((rho_pow_integrable d u).const_mul C).mul_prod
    (v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).norm
  let F := fun ε => factor (partialTransform (k ε)) u v
  have hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact factor_meas (hc ε hε).1 u v
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p, ‖F ε p‖ ≤ M p := by
    filter_upwards [h] with ε hs
    filter_upwards with p
    unfold F factor M
    rw [norm_mul,norm_phaseInput]
    by_cases hx : p.2 ∈ tsupport v
    · rw [← mul_assoc C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs _ hx _)
        (norm_nonneg _)) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hl : Tendsto (fun ε => ∫ p, F ε p) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, factor b u v p)) := by
    refine tendsto_integral_filter_of_dominated_convergence M hm hb hM ?_
    filter_upwards with p
    exact ((lim (p.2,p.1)).mul_const _ |>.const_mul _).mul_const _
  apply (hl.const_mul (coeff n)).congr'
  filter_upwards [hm,hb,self_mem_nhdsWithin] with ε hme hbound hε
  exact (action_transform (hc ε hε).1 (hc ε hε).2 u v (hM.mono' hme hbound)).symm

section Regularization
variable {N l : ℕ} {S : Set ((E n × E n) × E N)}
  {φ : (E n × E n) × E N → ℝ} {a : (E n × E n) × E N → ℂ}
  {Γ : Set (Mixed.Cot (E (n+n)))} {D : E (n+n) ≃L[ℝ] (E n × E n)}

/-- For a fixed cutoff scale the integral is over a compact frequency set.
The phase need only be smooth on its cone, even in the original coordinates. -/
private theorem regularized {e : ℕ} {s : ℝ}
    (hf : Composition.NormalForm (liftBase D ⁻¹' S) (φ ∘ liftBase D) Γ e
      (a ∘ liftBase D) s)
    (hz : ∀ᶠ t in 𝓝 (0 : E N), ∀ z, a (z,t) = 0) {τ : E N → ℂ} (hτ : FrequencyCutoff τ)
    (ε : ℝ) (hε : 0 < ε) :
    Continuous (phaseCutoffKernel φ a τ ε) ∧ Integrable (phaseCutoffKernel φ a τ ε) := by
  have hp := hf.1.2.1.1
  have ha : ContDiff ℝ ∞ (a ∘ liftBase D) := by
    apply contDiffOn_univ.mp
    simpa using hf.1.2.2.1.1.1
  obtain ⟨K,hK,hsub,hloc⟩ := hf.1.2.2.2.1
  let g : E (n+n) × E N → ℂ := fun q =>
    Complex.exp (Complex.I * ((φ ∘ liftBase D) q : ℂ)) * (a ∘ liftBase D) q
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases ht : q.2 = 0
    · have t : Tendsto Prod.snd (𝓝 q) (𝓝 (0 : E N)) := ht ▸ continuousAt_snd
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [t.eventually hz] with p h
      simp [g,liftBase,h]
    by_cases h : q ∈ tsupport (a ∘ liftBase D)
    · have hm := (hp.1.2 _ (hsub (hloc q h ht))).2 ‖q.2‖ (norm_pos_iff.mpr ht)
      have hq : q ∈ liftBase D ⁻¹' S := by
        simpa only [smul_inv_smul₀ (norm_ne_zero_iff.mpr ht),Prod.mk.eta] using hm
      have hd := hp.2.1.contDiffAt (hp.1.1.mem_nhds hq)
      exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q hd)).cexp.mul
        ha.contDiffAt
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with p he
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport he)
  let χ := fun t : E N => τ (ε • t)
  have hχ : HasCompactSupport χ := hτ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hε.ne')
  let F := fun q : (E n × E n) × E N => g (D.symm q.1,q.2) * χ q.2
  have hs : ContDiff ℝ ∞ F :=
    (hg.comp ((D.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd)).mul
      (hτ.1.comp (by fun_prop))
  have heq : phaseCutoffKernel φ a τ ε = fun z =>
      phaseFactor (Module.finrank ℝ (E n × E n)) N * ∫ t, F (z,t) := by
    funext z
    simp [phaseCutoffKernel,euclideanVolume,F,g,liftBase,χ,mul_assoc]
  rw [heq]
  have hc := (CompactSymbolTransform.compact_smooth hs hχ.isCompact
    (fun x t ht => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport ht))).continuous
  refine ⟨continuous_const.mul hc,(continuous_const.mul hc).integrable_of_hasCompactSupport ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (hK.image (D.continuous.comp continuous_fst))
  intro z hz'
  by_contra h
  have hz0 (t : E N) : a (z,t) = 0 := by
    by_cases ht : t = 0
    · exact ht.symm ▸ hz.self_of_nhds z
    by_contra hne
    have hm : (D.symm z,t) ∈ tsupport (a ∘ liftBase D) :=
      subset_tsupport _ (by simpa [liftBase] using hne)
    exact h ⟨_,hloc _ hm ht,D.apply_symm_apply z⟩
  apply hz'
  simp [F,g,liftBase,hz0]

private theorem phase_action (single : SinglePhase) (hn : n ≤ l) (hD : MeasurePreserving D)
    (hd : Γ ⊆ diagonal D)
    (hf : Composition.NormalForm (liftBase D ⁻¹' S) (φ ∘ liftBase D) Γ (l-n)
      (a ∘ liftBase D) (m+m))
    (hz : ∀ᶠ t in 𝓝 (0 : E N), ∀ z, a (z,t) = 0) {τ : E N → ℂ} (hτ : FrequencyCutoff τ) :
    (∀ ε, 0 < ε → Continuous (phaseCutoffKernel φ a τ ε)) ∧
    ∃ b : Sym n, ClassicalSymbol Set.univ (2*m + ((l : ℝ)-n)/2) b ∧
      ∀ u v : TestSpace U, Tendsto
        (fun ε => kernelPairing (phaseCutoffKernel φ a τ ε) (kernelTensor v u))
        (𝓝[>] 0) (𝓝 (action b u v)) := by
  obtain ⟨bound,b,hb,lim⟩ := single (S := S) (φ := φ) (a := a) hn hD hd hf hz τ hτ
  have reg := regularized (S := S) (φ := φ) (a := a) hf hz hτ
  exact ⟨fun ε hε => (reg ε hε).1,b,hb,pairing_limit reg bound lim⟩

end Regularization

section Remainder

/-- Compact frequency support gives the estimates at every order,
including the estimates for mixed derivatives. -/
private theorem amplitude_of_band {q : Triple n → ℂ} (hq : ContDiff ℝ ∞ q)
    {B : Set (E n)} (hB : IsCompact B) (hs : ∀ z, z.2.2 ∉ B → q z = 0)
    (U : Opens (E n)) (m : ℝ) : IsAmplitude U m q := by
  refine ⟨U.isOpen,hq.contDiffOn,?_⟩
  intro X _ hX Y _ hY α γ β
  let ds := ampWord α γ β
  let d := m - (∑ i, β i : ℕ)
  have hd : Continuous (partials ds q) :=
    (contDiffOn_univ.mp (smooth_partials isOpen_univ hq.contDiffOn ds)).continuous
  have hw : Continuous (fun z : Triple n => rho z.2.2 ^ d) := by
    have h : Continuous (fun z : Triple n => rho z.2.2) := by unfold rho; fun_prop
    exact h.rpow_const fun _ => .inl (rho_pos _).ne'
  obtain ⟨C,hC⟩ := (hX.prod (hY.prod hB)).exists_bound_of_continuousOn
    (hd.norm.div hw fun z => (Real.rpow_pos_of_pos (rho_pos _) d).ne').continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x hx y hy ξ => ?_⟩
  have hp := Real.rpow_pos_of_pos (rho_pos ξ) d
  change ‖partials ds q (x,y,ξ)‖ ≤ max C 0 * rho ξ ^ d
  by_cases h : ξ ∈ B
  · exact (div_le_iff₀ hp).mp ((le_abs_self _).trans
      ((hC (x,y,ξ) ⟨hx,hy,h⟩).trans (le_max_left _ _)))
  · have he : q =ᶠ[𝓝 (x,y,ξ)] 0 := by
      have hc : Continuous (fun z : Triple n => z.2.2) := continuous_snd.comp continuous_snd
      filter_upwards [hc.continuousAt (x := (x,y,ξ)) (hB.isClosed.isOpen_compl.mem_nhds h)]
        with w hw
      exact hs _ hw
    rw [CompactSymbolTransform.zero_partials he,norm_zero]
    exact mul_nonneg (le_max_right _ _) hp.le

private theorem bump_integral (n : ℕ) :
    ∃ χ : E n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ coeff n * (∫ ξ, χ ξ) = 1 := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
  let c := (2 * (Real.pi : ℂ)) ^ n
  refine ⟨fun ξ => c * (b.normed volume ξ : ℂ),
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp b.contDiff_normed),?_,?_⟩
  · exact (b.hasCompactSupport_normed (μ := volume)).comp_left
      (g := fun t : ℝ => c * (t : ℂ)) (by simp)
  · rw [integral_const_mul,integral_complex_ofReal,b.integral_normed,Complex.ofReal_one,mul_one]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

/-- Cancel the quantization wave against an opposite phase. The remaining
normalized bump integrates to exactly the given smooth kernel. -/
private theorem encode_remainder {r : E n × E n → ℂ} (hr : ContDiff ℝ ∞ r)
    (U : Opens (E n)) (m : ℝ) :
    ∃ q, IsAmplitude U m q ∧ ∀ R : Kernel U, IsAmplitudeKernel q R →
      ∀ w : KernelTest U, R w = kernelPairing r w := by
  obtain ⟨χ,hχ,hc,hn⟩ := bump_integral n
  let q : Triple n → ℂ := fun z =>
    Complex.exp (-(Complex.I * (dot (z.1-z.2.1) z.2.2 : ℂ))) * (χ z.2.2 * r (z.1,z.2.1))
  have hq : IsAmplitude U m q := by
    apply amplitude_of_band _ hc.isCompact
    · intro z hz
      simp [q,image_eq_zero_of_notMem_tsupport hz]
    · unfold q dot
      apply ContDiff.mul
      · apply ContDiff.cexp
        apply ContDiff.neg
        apply contDiff_const.mul
        exact Complex.ofRealCLM.contDiff.comp
          ((contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).inner ℝ
            (contDiff_snd.comp contDiff_snd))
      · fun_prop
  refine ⟨q,hq,fun R hR w => ?_⟩
  have eq : (fun ξ => ∫ z, tested q w ξ z) = fun ξ => χ ξ * kernelPairing r w := by
    funext ξ
    unfold kernelPairing euclideanVolume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [tested,wave,q,Complex.exp_neg,← mul_assoc]
    rw [mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]
  have hi : Integrable (fun ξ => ∫ z, tested q w ξ z) := by
    rw [eq]
    exact (hχ.continuous.integrable_of_hasCompactSupport hc).mul_const _
  obtain ⟨τ,hτ⟩ := exists_cutoff n
  have h := tendsto_nhds_unique (hR τ hτ w) (convergence_of_tested hq w hτ hi)
  rw [eq,integral_mul_const,← mul_assoc,hn,one_mul] at h
  exact h

private theorem amplitude_add {p q : Triple n → ℂ}
    (hp : IsAmplitude U m p) (hq : IsAmplitude U m q) : IsAmplitude U m (p + q) := by
  refine ⟨U.isOpen,hp.2.1.add hq.2.1,?_⟩
  intro X hx hX Y hy hY α γ β
  obtain ⟨A,hA,ha⟩ := hp.2.2 X hx hX Y hy hY α γ β
  obtain ⟨B,hB,hb⟩ := hq.2.2 X hx hX Y hy hY α γ β
  refine ⟨A+B,add_nonneg hA hB,fun x h y g ξ => ?_⟩
  rw [AmplitudeReduction.add_partials U.isOpen hp.2.1 hq.2.1 _
    (show (x,y,ξ) ∈ _ from ⟨hx h,hy g,trivial⟩),Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha x h y g ξ) (hb x h y g ξ))

end Remainder

/-- A formula on tensor tests with a global left symbol, restricted to
any base open, and a smooth remainder. -/
private def LeftForm (m : ℝ) (K : Kernel U) : Prop :=
  ∃ (a : Sym n) (r : E n × E n → ℂ),
    (∀ V : Opens (E n), ClassicalSymbol V m a) ∧ ContDiff ℝ ∞ r ∧
    ∀ u v : TestSpace U,
      kernelAction K u v = kernelPairing r (kernelTensor v u) + action a u v

private theorem pairing_sum {ι : Type} [Fintype ι] (r : ι → E n × E n → ℂ)
    (hr : ∀ i, Continuous (r i)) (w : KernelTest U) :
    kernelPairing (fun z => ∑ i, r i z) w = ∑ i, kernelPairing (r i) w := by
  unfold kernelPairing euclideanVolume
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => pairing_int (hr i) w

private theorem LeftForm.sum {ι : Type} [Fintype ι] (K : ι → Kernel U)
    (hk : ∀ i, LeftForm m (K i)) : LeftForm m (∑ i, K i) := by
  choose a r ha hr he using hk
  have hg (i : ι) : ClassicalSymbol Set.univ m (a i) := ha i ⊤
  refine ⟨∑ i, a i,fun z => ∑ i, r i z,fun V => sum_on V a hg,
    ContDiff.sum fun i _ => hr i,fun u v => ?_⟩
  rw [pairing_sum r (fun i => (hr i).continuous),action_sum a hg,← Finset.sum_add_distrib]
  change (∑ i, K i) (kernelTensor v u) = _
  rw [sum_apply]
  exact Finset.sum_congr rfl fun i _ => he i u v

/-- Identify the kernel itself by density. The amplitude includes the
smooth error, while the asserted classical left symbol is modulo smoothing. -/
private theorem LeftForm.toPsi {K : Kernel U} (h : LeftForm m K) : IsClassicalPsi m K := by
  obtain ⟨a,r,ha,hr,hact⟩ := h
  have has : IsSymbol U m a := on_open U (is_symbol (ha ⊤))
  have hl := leftAmplitude has
  obtain ⟨q,hq,rep⟩ := encode_remainder hr U m
  have hp := amplitude_add hl hq
  obtain ⟨L,hL,_⟩ := distributionLimit hl
  obtain ⟨P,hP,_⟩ := distributionLimit hp
  have diff : IsAmplitudeKernel q (P - L) := by
    simpa only [add_sub_cancel_left] using AmplitudeReduction.kernel_sub hp hl hP hL
  have eq : K = P := by
    apply ext
    intro u v
    rw [hact, ← rep _ diff, ← action_left has hL]
    unfold kernelAction
    rw [sub_apply,sub_add_cancel]
  rw [eq]
  obtain ⟨k,hk⟩ := regular hp hP
  have res : KernelRestriction P P := ⟨le_rfl,fun _ => rfl⟩
  exact ⟨⟨⟨k,hk.1,hk.2.1⟩,fun _ hx => ⟨U,hx,P,res,_,hp,hP⟩⟩,
    fun _ hx => ⟨U,hx,a,⟨P,res,has,L,hL,r,hr.contDiffOn,rep _ diff⟩,ha U⟩⟩

private theorem leftForm_of_limits {ι : Type} [Fintype ι] {K : Kernel U}
    {r : E n × E n → ℂ} (hr : ContDiff ℝ ∞ r) (k : ι → ℝ → E n × E n → ℂ)
    (hK : ∀ w : KernelTest U, Tendsto
      (fun ε => kernelPairing (fun z => r z + ∑ i, k i ε z) w) (𝓝[>] 0) (𝓝 (K w)))
    (h : ∀ i, (∀ ε, 0 < ε → Continuous (k i ε)) ∧
      ∃ b : Sym n, ClassicalSymbol Set.univ m b ∧ ∀ u v : TestSpace U,
        Tendsto (fun ε => kernelPairing (k i ε) (kernelTensor v u))
          (𝓝[>] 0) (𝓝 (action b u v))) :
    LeftForm m K := by
  choose a ha hl using fun i => (h i).2
  refine ⟨∑ i, a i,r,fun V => sum_on V a ha,hr,fun u v => ?_⟩
  let w := kernelTensor v u
  rw [action_sum a ha]
  apply tendsto_nhds_unique (hK w)
  have hs : Tendsto (fun ε => ∑ i, kernelPairing (k i ε) w) (𝓝[>] 0)
      (𝓝 (∑ i, action (a i) u v)) :=
    tendsto_finsetSum _ fun i _ => hl i u v
  apply (hs.const_add (kernelPairing r w)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hc (i) : Continuous (k i ε) := (h i).1 ε hε
  rw [← pairing_sum (fun i => k i ε) hc w]
  unfold kernelPairing euclideanVolume
  simp only [add_mul]
  exact (integral_add (pairing_int hr.continuous w)
    (pairing_int (continuous_finsetSum _ fun i _ => hc i) w)).symm

open Mixed Matching in
private theorem leftForm_of_split (single : SinglePhase)
    {l N M : ℕ} {Y : Opens (E l)} {P : FioLimits.Patch U Y N} {Q : FioLimits.Patch Y U M}
    {L : Coordinates N M l} {b : E l} {S : Set (Point n n N M l)}
    {Λ : Set (Cot (E n × E n))} {K : Kernel U} (hn : n ≤ l)
    (hP : P.order = m) (hQ : Q.order = m)
    (hs : Composition.Split P Q L b S (l-n) Λ K)
    (hd : Λ ⊆ {q | ∃ (x : E n) (ξ : E n →L[ℝ] ℝ), q = ((x,x),ξ.coprod (-ξ))}) :
    LeftForm (2*m + ((l : ℝ)-n)/2) K := by
  obtain ⟨D,hD,d,ψ,χ,r,hχ,hr,_,forms,lim⟩ := hs
  obtain ⟨τ,hτ⟩ := exists_cutoff (N+M+l)
  let φ := combined L b P.φ Q.φ
  let a := fun i => Composition.product P Q L b χ (ψ i)
  let Γ := (fun p : Cot (E n × E n) =>
    (D.symm p.1,p.2.comp D.toContinuousLinearMap)) '' Λ
  have hΓ : Γ ⊆ diagonal D := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨x,ξ,rfl⟩ := hd hp
    exact ⟨x,ξ,rfl⟩
  apply leftForm_of_limits hr (fun i => phaseCutoffKernel φ (a i) τ) (lim τ hτ)
  intro i
  have hf : Composition.NormalForm (liftBase D ⁻¹' S) (φ ∘ liftBase D) Γ (l-n)
      (a i ∘ liftBase D) (P.order + Q.order) := (forms i).2
  rw [hP,hQ] at hf
  have hz : ∀ᶠ t in 𝓝 (0 : E (N+M+l)), ∀ z, a i (z,t) = 0 := by
    filter_upwards [hχ.2.1] with t ht
    intro z
    simp [a,Composition.product,ht]
  exact phase_action (S := S) (φ := φ) (a := a i) single hn hD hΓ hf hz hτ

end Tensor

/-- The two shell statements concern the same cutoff and the same symbol.
The split already provides the clean normal forms in their own coordinates. -/
theorem of_splits_conditional (limit : Expected.shell_limit)
    (classicality : Expected.shell_classical) : Expected.of_splits := by
  intro n l r X Y N M P Q m L b S Λ A hn hP hQ _data hs hd
  have single : SinglePhase := single_of_shells limit classicality
  apply Tensor.LeftForm.toPsi
  apply Tensor.LeftForm.sum
  intro i
  apply Tensor.LeftForm.sum
  intro j
  exact Tensor.leftForm_of_split single hn (hP i) (hQ j) (hs i j) (hd i j)

end JointExpansions.AN19.Bolker.DiagonalPsi

theorem _root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«of_splits» : _root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«Expected».«of_splits» :=
  @_root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«of_splits_conditional» (@_root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«shell_limit») (@_root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«shell_classical»)
