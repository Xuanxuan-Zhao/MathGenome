import Mathlib.Analysis.Complex.CauchyIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_08
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open Filter Topology Metric MeasureTheory
open JointExpansions.AN19 JointExpansions.AN16.ProjectionFamily
open JointAnalysis.AN11 (compactExtension compactExtension_spec)
open ExpandedFA.Fourier.PaleyWiener (realFrequency)

namespace JointExpansions.AN16.D03_01
variable {n : ℕ}

private lemma continuation (F : ComplexEuclidean n → ℂ) (hd : Differentiable ℂ F)
    (U : Set (Direction n)) (hne : U.Nonempty) (ho : IsOpen U)
    (hz : ∀ ω ∈ U, ∀ r : ℝ, F (realFrequency (r • ω.val)) = 0)
    (ξ : E n) : F (realFrequency ξ) = 0 := by
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨V,hV,rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp ho
  have hn : ‖ω.val‖ = 1 := norm_eq_of_mem_sphere ω
  have ha : ω.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hc : ContinuousAt (fun x : E n => ‖x‖⁻¹ • x) ω.val :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr ha)).smul continuousAt_id
  have hv : ‖ω.val‖⁻¹ • ω.val ∈ V := by rw [hn, inv_one, one_smul]; exact hω
  have cone : ∀ᶠ x : E n in 𝓝 ω.val, F (realFrequency x) = 0 := by
    filter_upwards [hc (hV.mem_nhds hv), eventually_ne_nhds ha] with x hx hx0
    let v : Direction n := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
    simpa only [v, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0)] using hz v hx ‖x‖
  let g := fun z : ℂ => F (realFrequency ω.val + z • (realFrequency ξ - realFrequency ω.val))
  have dg : Differentiable ℂ g := hd.comp (by fun_prop)
  have ht : Tendsto (fun t : ℝ => ω.val + t • (ξ - ω.val)) (𝓝[≠] 0) (𝓝 ω.val) := by
    simpa using (show Continuous (fun t : ℝ => ω.val + t • (ξ - ω.val)) by
      fun_prop).continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
  have hi : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ => dg.analyticAt z
  have eq : g = fun _ => 0 := by
    apply hg.eq_of_frequently_eq analyticOnNhd_const (z₀ := 0)
    apply hi.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually cone] with t h
    refine Eq.trans (congrArg F ?_) h
    ext i
    simp [realFrequency]
  simpa [g] using congrFun eq 1

private lemma extension_zero (T : Dist n) (h : IsCompact (relativeSupport T))
    (hz : T = 0) : compactExtension T h = 0 := by
  subst T
  exact ((compactExtension_spec 0 h).2.1 0 (fun _ => rfl)).symm

theorem distribution : Expected.distribution := by
  intro n _ T h U hne ho D hD hzero
  obtain ⟨B,hB,hbound⟩ := h.isBounded.exists_pos_norm_le
  have hK : IsSupportSet (closedBall (0 : E n) B) :=
    ⟨⟨0, mem_closedBall_self hB.le⟩, isCompact_closedBall _ _, convex_closedBall _ _⟩
  obtain ⟨_,hd,_,hr⟩ := Direct.distribution hK T
    (fun x hx => mem_closedBall_zero_iff.mpr (hbound x hx))
  have hf : ∀ ξ, compactFourier T h ξ = 0 := by
    intro ξ
    rw [← hr]
    apply continuation _ hd U hne ho _ ξ
    intro ω hω r
    obtain ⟨k,_,_,hs⟩ := hD ω
    obtain ⟨_,_,_,_,he,_⟩ := CompactTransform.compact (D ω) k
    obtain ⟨e,_,he'⟩ := he (line r)
    rw [hr, ← hs, he', extension_zero _ k (hzero ω hω)]
    rfl
  obtain ⟨t,et,_,ft,_⟩ := CompactTransform.compact T h
  have hz : fourierDual t = 0 := by
    ext φ
    rw [(ft φ).2]
    simp [hf]
  have ht : t = 0 := by
    rw [← ((TemperedTransform.dual n).2.2 t).1, hz]
    rfl
  ext φ
  rw [← et φ, ht]
  rfl

theorem smooth : Expected.smooth := by
  intro n hn f hf hc U hne ho hz
  obtain ⟨T,h,ht,hr⟩ := ProjectionFamily.regular f hf hc
  obtain ⟨D,hD,_⟩ := C05_08.distribution hn T h
  have hT : T = 0 := by
    apply distribution hn T h U hne ho D hD
    intro ω hω
    obtain ⟨k,_⟩ := hD ω
    ext φ
    refine ((compactExtension_spec (D ω) k).1 φ).symm.trans ?_
    refine (hr D hD ω k (P102.U4.testToSmooth ℂ φ)).trans ?_
    simp [hz ω hω]
  apply (Continuous.ae_eq_iff_eq volume hf.continuous continuous_zero).mp
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.continuous.locallyIntegrable
  intro g hg _
  let ψ : Smooth n := ⟨Complex.ofRealCLM ∘ g,
    (Complex.ofRealCLM.contDiff.comp hg).contDiffOn, fun x hx => (hx trivial).elim⟩
  have he := ht ψ
  rw [extension_zero T h hT] at he
  change 0 = ∫ x, f x * (g x : ℂ) at he
  simpa only [Complex.real_smul, mul_comm] using he.symm

end JointExpansions.AN16.D03_01
