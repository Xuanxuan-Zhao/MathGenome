import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DetectorConstruction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseRecursion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D03_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_02
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LocalizedMask
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_02
noncomputable section
open JointExpansions.AN19 MeasureTheory Filter Topology
open private W wc wiff kernel from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_02
namespace JointExpansions.AN16.Visible
open LocalizedMask

theorem multiplier_conditional (ha : LocalizedMask.Expected.agreement) :
    Expected.multiplier := ha

variable {n : ℕ}
local notation "Dist" => DistributionSpace (n := n) ⊤
local notation "Test" => TestSpace (n := n) ⊤

private theorem smoothTransform {u : Dist} (hu : SmoothOutput u) (χ : Test) :
    ∃ f : SchwartzTests n, localizedFourier u χ = ⇑f := by
  obtain ⟨g,hg,he⟩ := hu
  let ψ := P102.U4.coefficientTestProduct ⟨g,hg.contDiffOn⟩ χ
  refine ⟨fourierSchwartz n (P102.U4.testToSchwartz n ℂ ψ), ?_⟩
  rw [TemperedTransform.forward_apply]
  funext ξ
  obtain ⟨_,_,_,_,_,hw,_⟩ := CompactTransform.localized u χ
  obtain ⟨e,ee,he'⟩ := hw ξ
  rw [he',he]
  apply integral_congr_ae
  filter_upwards with x
  change g x * (e.val x * χ x) = _ * (g x * χ x)
  rw [ee]
  ring

private theorem transfer {u v : Dist} (hu : SmoothOutput (u - v)) (χ : Test) :
    ∃ f : SchwartzTests n, ∀ ξ, localizedFourier u χ ξ = localizedFourier v χ ξ + f ξ := by
  obtain ⟨f,hf⟩ := smoothTransform hu χ
  refine ⟨f, fun ξ => ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact congrFun hf ξ

private theorem smoothTransfer {u v : Dist} (hu : SmoothOutput (u - v)) {q : E n × E n}
    (hv : smoothRegularAt v q) : smoothRegularAt u q := by
  obtain ⟨χ,hχ,D,hd,hq,hr⟩ := hv
  obtain ⟨f,hf⟩ := transfer hu χ
  refine ⟨χ,hχ,D,hd,hq,fun k => ?_⟩
  obtain ⟨C,hC⟩ := hr k
  refine ⟨C + 2 ^ k * (Finset.Iic (k,0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f, fun x hx => ?_⟩
  have hp : 0 ≤ rho x := Real.sqrt_nonneg _
  have hb : rho x ≤ 1 + ‖x‖ := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [norm_nonneg x]⟩
  rw [hf]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hp k)).trans ?_
  rw [add_mul]
  refine add_le_add (hC x hx) ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hb k) (norm_nonneg _)).trans ?_
  simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (k,0)) (k := k) (n := 0) le_rfl le_rfl f x

private theorem sobTransfer {u v : Dist} (hu : SmoothOutput (u - v)) {q : E n × E n}
    {s : ℝ} (hv : sobolevRegularAt s v q) : sobolevRegularAt s u q := by
  obtain ⟨χ,hχ,D,hd,hq,hr⟩ := hv
  obtain ⟨f,hf⟩ := transfer hu χ
  refine ⟨χ,hχ,D,hd,hq,?_⟩
  obtain ⟨_,_,_,_,_,_,hu',_⟩ := CompactTransform.localized u χ
  obtain ⟨_,_,_,_,_,_,hv',_⟩ := CompactTransform.localized v χ
  rw [wiff s hu'.continuous]
  rw [wiff s hv'.continuous] at hr
  have h := hr.add ((kernel f s).2.mono_measure (Measure.restrict_le_self (s := D)))
  apply h.mono (wc s hu'.continuous).aestronglyMeasurable
  filter_upwards with x
  have hp : 0 ≤ rho x ^ s := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  rw [Real.norm_of_nonneg (show 0 ≤ W s (localizedFourier u χ) x from
    mul_nonneg hp (norm_nonneg _))]
  apply le_trans _ (le_abs_self _)
  simp only [Pi.add_apply,W,hf,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hp

private theorem flipSmooth {u v : Dist} (hu : SmoothOutput (u - v)) :
    SmoothOutput (v - u) := by
  obtain ⟨g,hg,he⟩ := hu
  refine ⟨-g,hg.neg,fun φ => ?_⟩
  rw [← neg_sub,neg_apply,he]
  simp only [testPairing,Pi.neg_apply,neg_mul,integral_neg]

open private pairCLM pair_apply pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

open BundleCalculus MicrolocalInverse
private abbrev euclid (n : ℕ) : SmoothAtlas n where
  Base := E n
  Index := Unit
  chart _ := OpenPartialHomeomorph.refl _
  cover _ := ⟨(),Set.mem_univ _⟩
  smooth _ _ := contDiff_id.contDiffOn

private def line (n : ℕ) : FrameBundle (euclid n) 1 where
  S _ _ _ := 1
  smooth _ _ _ _ := contDiffOn_const
  unit _ _ _ := rfl
  cocycle _ _ _ _ _ _ := one_mul _

private def cov (x ξ : E n) (hξ : ξ ≠ 0) : PuncturedCotangent (euclid n) :=
  ⟨⟨x,⟨fun _ _ => ξ, by
    intro i j hi hj
    change ξ = ContinuousLinearMap.adjoint (fderiv ℝ (id : E n → E n) x) ξ
    simp [ContinuousLinearMap.adjoint_id]⟩⟩,fun _ _ => hξ⟩

local notation "BK" => BundleKernel (line n) (line n)
local notation "Ker" => Kernel (n := n) ⊤

private def pack (K : Ker) : BK where
  val _ _ _ _ := K
  glue i j k l a b φ _ := by
    refine ⟨fun _ _ => φ,?_,by rw [Fin.sum_univ_one,Fin.sum_univ_one]⟩
    intro c d
    funext z
    rw [Set.indicator_of_mem (show z ∈ overlap (euclid n) i k ×ˢ overlap (euclid n) j l from
      ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩)]
    have hj : absJacobian (transition (euclid n) i k) z.1 = 1 := by
      change |LinearMap.det (fderiv ℝ (id : E n → E n) z.1).toLinearMap| = 1
      simp
    rw [hj,Subsingleton.elim c a,Subsingleton.elim d b]
    simp [line]
    rfl

private def unpack (L : BK) : Ker := L.val () () 0 0

private theorem support_eq (L : BK) :
    bundleKernelSupport L = kernelSupport (unpack L) := by
  ext z
  constructor
  · intro h
    refine ⟨⟨trivial,trivial⟩,fun hz => ?_⟩
    obtain ⟨W,⟨ho,hs,he⟩,hw⟩ := Set.mem_sUnion.mp hz
    apply h
    refine ⟨(),(),W,trivial,trivial,ho,hw,hs,?_⟩
    intro a b
    rw [Subsingleton.elim a 0,Subsingleton.elim b 0]
    exact he
  · rintro h ⟨i,j,W,_,_,ho,hw,hs,he⟩
    change Unit at i j
    cases i
    cases j
    exact h.2 (Set.mem_sUnion.mpr ⟨W,⟨ho,hs,he 0 0⟩,hw⟩)

private theorem packProper {m : ℝ} {K : Ker} (h : IsProperPsi m K) :
    Proper m (pack K) := by
  refine ⟨?_,fun _ _ _ _ => h.1.1,fun _ _ _ => h.1⟩
  unfold BundleProperlySupported
  rw [support_eq]
  exact ⟨fun C hc => (h.2 C (Set.subset_univ _) hc).1,
    fun C hc => (h.2 C (Set.subset_univ _) hc).2⟩

private theorem unpackProper {m : ℝ} {L : BK} (h : Proper m L) :
    IsProperPsi m (unpack L) := by
  refine ⟨h.2.2 () 0 0,fun C _ hc => ?_⟩
  rw [← support_eq]
  exact ⟨h.1.1 C hc,h.1.2 C hc⟩

private theorem action_eq (L : BK) (u v : Fin 1 → Test) :
    bundleKernelAction L () () u v = kernelAction (unpack L) (u 0) (v 0) := by
  unfold bundleKernelAction
  rw [Fin.sum_univ_one,Fin.sum_univ_one]
  rfl

private theorem component_eq (u : Test) (x : E n) :
    components (line n) () () (fun _ => u) x 0 = u x := by
  unfold components
  rw [Set.indicator_of_mem (show x ∈ overlap (euclid n) () () from ⟨trivial,trivial⟩)]
  simp [line]
  rfl

private theorem bundle_product {K L M : BK} (h : Product L K M)
    {T : Test →L[ℂ] Test} (ht : ∀ u v, kernelAction (unpack K) u v = testPairing (T u) v)
    (u v : Test) : kernelAction (unpack M) u v = kernelAction (unpack L) (T u) v := by
  have ho : Output K () (fun _ => u) 1 (fun _ => ()) (fun _ _ => T u) := by
    intro i w
    change Unit at i
    cases i
    refine (action_eq K (fun _ => u) w).trans ?_
    rw [Fin.sum_univ_one]
    simp only [Fin.sum_univ_one,component_eq]
    exact ht u (w 0)
  have e := (h () (fun _ => u)).2 _ _ _ ho () (fun _ => v)
  rw [Fin.sum_univ_one,action_eq,action_eq] at e
  exact e

open private constant from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseRecursion

private theorem negativeId (n : ℕ) :
    ∃ J : Kernel (n := n) ⊤, IsProperPsi 0 J ∧
      ∀ u v, kernelAction J u v = -testPairing u v := by
  let U : TopologicalSpace.Opens (E n) := ⊤
  have hs : IsSymbol (U : Set (E n)) 0 (fun _ => -1) := constant U.isOpen _
  have ha := KernelLimit.leftAmplitude hs
  obtain ⟨J,hJ,_⟩ := KernelLimit.distributionLimit ha
  obtain ⟨g,hg,eg,_⟩ := KernelLimit.regular ha hJ
  have he (u v : TestSpace U) : kernelAction J u v = -testPairing u v := by
    rw [KernelLimit.agreement hs hJ]
    have eq : Op (fun _ => -1) u = -⇑u := by
      funext x
      have e : inverseFourier (fourier u) x = u x :=
        congrFun (FourierScale.schwartz (P102.U4.testToSchwartz n ℂ u)).2.2.1 x
      change inverseFourier (fun ξ => -1 * fourier u ξ) x = -u x
      rw [← e]
      simp [inverseFourier,integral_neg]
    rw [eq]
    simp [testPairing,integral_neg]
  refine ⟨J,⟨⟨⟨g,hg,eg⟩,fun x hx => ⟨U,hx,J,⟨le_rfl,fun _ => rfl⟩,_,ha,hJ⟩⟩,?_⟩,he⟩
  let T := -(ContinuousLinearMap.id ℂ (TestSpace U))
  have hc : Composition.Controlled T := by
    intro C hu hk
    refine ⟨C,hu,hk,fun u h => ?_⟩
    change tsupport (⇑(-u)) ⊆ C
    simpa using h
  have et (u v : TestSpace U) : kernelAction J u v = testPairing (T u) v := by
    rw [he]
    change _ = testPairing (-⇑u) v
    simp [testPairing,integral_neg]
  apply Composition.proper_of_actions hc hc et
  intro u v
  rw [← et,he,he]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

open private coord_len from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail
open private separation rho_le from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ConeConvolution
open private weightInt weightedBound from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ConeDecay
open private one from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_02
open P102.Specs.U3.TemperedFourier (Induces)
open DetectorConstruction (ray rays rays_open)

private theorem localized_tempered {T : Tempered n} {F : E n → ℂ}
    (h : Induces (fourierDual T) F) (ψ : Test) (ξ : E n) :
    localizedFourier (restrictTest T) ψ ξ = ((2 * (Real.pi : ℂ)) ^ n)⁻¹ *
      ∫ η, fourier ψ (ξ - η) * F η := by
  obtain ⟨_,_,_,_,_,he,_⟩ := CompactTransform.localized (restrictTest T) ψ
  obtain ⟨e,he,eq⟩ := he ξ
  let w := P102.U4.coefficientTestProduct e ψ
  let φ := P102.U4.testToSchwartz n ℂ w
  rw [eq]
  change T φ = _
  have et : T φ = fourierDual T (inverseFourierSchwartz n φ) := by
    exact congrArg (fun S : Tempered n => S φ) ((TemperedTransform.dual n).2.2 T).1.symm
  rw [et,(h _).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  have eh : inverseFourier φ η = ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * fourier ψ (ξ - η) := by
    unfold inverseFourier AN19.fourier euclideanVolume
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change Complex.exp (Complex.I * (dot η x : ℂ)) * (e.val x * ψ x) =
      Complex.exp (-Complex.I * (dot x (ξ - η) : ℂ)) * ψ x
    unfold dot
    rw [he,real_inner_comm x η,inner_sub_right,Complex.ofReal_sub,mul_sub,
      sub_eq_add_neg,Complex.exp_add,neg_mul,neg_mul,neg_mul,neg_neg]
    unfold dot
    ring
  rw [TemperedTransform.inverse_apply,eh]
  ring

private theorem coneIntegral {F : E n → ℂ} {m : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hg : ∀ η, ‖F η‖ ≤ A * (1 + ‖η‖)^m)
    {Γ Δ : Set (E n)} (ho : JointAnalysis.AN11.IsOpenCone Γ)
    (hd : JointAnalysis.AN11.IsOpenCone Δ) (hs : closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ)
    (hr : JointAnalysis.AN11.RapidDecayOn F Γ) (ψ : Test) :
    rapidOn (fun z => ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * ∫ η, AN19.fourier ψ (z - η) * F η) Δ := by
  intro k
  obtain ⟨B,hB,hsep⟩ := separation ho hd.2.2 hs
  obtain ⟨C,hC⟩ := weightedBound F hr k m A B ha hB hg hsep
  let f := fourierSchwartz n (P102.U4.testToSchwartz n ℂ ψ)
  have hf : fourier ψ = ⇑f := (TemperedTransform.forward_apply (P102.U4.testToSchwartz n ℂ ψ)).symm
  let g := fun y => C * ((1 + ‖y‖)^(m+k) * ‖f y‖)
  have hi : Integrable g := by simpa [g] using (weightInt f 0 (m+k)).const_mul C
  refine ⟨‖((2 * (Real.pi : ℂ)) ^ n)⁻¹‖ * ∫ y, g y,fun z hz' => ?_⟩
  dsimp only
  rw [hf,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (rho_le z) k) (norm_nonneg _)).trans ?_
  rw [← le_div_iff₀ (by positivity),div_eq_mul_inv,← integral_sub_left_eq_self g volume z,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.comp_sub_left z).mul_const _)
  filter_upwards with η
  rw [norm_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  change ‖f (z - η)‖ * ‖F η‖ * _ ≤ g (z - η)
  unfold g
  convert! mul_le_mul_of_nonneg_left (hC z hz' η) (norm_nonneg (f (z - η))) using 1 <;> ring

private theorem cone_smooth {T : Tempered n} {F : E n → ℂ}
    (h : Induces (fourierDual T) F) {m : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hg : ∀ η, ‖F η‖ ≤ A * (1 + ‖η‖)^m)
    {Γ Δ : Set (E n)} (ho : JointAnalysis.AN11.IsOpenCone Γ)
    (hd : JointAnalysis.AN11.IsOpenCone Δ) (hs : closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ)
    (hz : ∀ η ∈ Γ, F η = 0) (x ξ : E n) (hx : ξ ∈ Δ) :
    smoothRegularAt (restrictTest T) (x,ξ) := by
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff (U := ⊤) (isCompact_singleton (x := x))
    (Set.subset_univ _)
  refine ⟨ψ,hψ x rfl,Δ,hd,hx,?_⟩
  rw [show localizedFourier (restrictTest T) ψ = _ from funext (localized_tempered h ψ)]
  apply coneIntegral ha hg ho hd hs
  intro j
  exact ⟨0,fun y hy => by simp [hz y hy]⟩

private theorem small_cones (a : Direction n → ℂ) (ξ : E n) (hξ : ξ ≠ 0)
    (h : ∀ᶠ v in 𝓝 (dir ξ hξ), a v = 0)
    (h' : ∀ᶠ v in 𝓝 (⟨-(dir ξ hξ).val, by simp⟩ : Direction n), a v = 0) :
    ∃ Γ Δ : Set (E n), JointAnalysis.AN11.IsOpenCone Γ ∧ JointAnalysis.AN11.IsOpenCone Δ ∧
      ξ ∈ Δ ∧ closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ ∧ ∀ η ∈ Γ, MaskedMultiplier.symbol a η = 0 := by
  let w := dir ξ hξ
  let neg : Direction n → Direction n := fun v => ⟨-v.val, by simp⟩
  have hc : Continuous neg := Continuous.subtype_mk continuous_subtype_val.neg _
  have he : ∀ᶠ v in 𝓝 w, a v = 0 ∧ a (neg v) = 0 :=
    h.and ((hc.tendsto w).eventually h')
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  have ed (η : E n) (hn : η ≠ 0) : (dir η hn).val = ray η := one_smul ℝ _
  refine ⟨_,_,rays_open (Metric.isOpen_ball (x := w.val) (ε := r)),
    rays_open (Metric.isOpen_ball (x := w.val) (ε := r/2)),⟨hξ,?_⟩,?_,?_⟩
  · rw [← ed ξ hξ]
    exact Metric.mem_ball_self (by positivity)
  · have eq (y : E n) (hy : y ∈ Metric.sphere (0 : E n) 1) : ray y = y := by
      rw [Metric.mem_sphere,dist_zero_right] at hy
      simp [ray,hy]
    have sub : rays (Metric.ball w.val (r/2)) ∩ Metric.sphere 0 1 ⊆
        Metric.closedBall w.val (r/2) := by
      intro y hy
      rw [← eq y hy.2]
      exact Metric.ball_subset_closedBall hy.1.2
    intro y hy
    have hy' := closure_minimal Set.inter_subset_right Metric.isClosed_sphere hy
    exact ⟨by intro heq; simp [heq] at hy', by
      rw [eq y hy']
      exact Metric.closedBall_subset_ball (by linarith : r/2 < r)
        (closure_minimal sub Metric.isClosed_closedBall hy)⟩
  · intro η hη
    have hm : dir η hη.1 ∈ Metric.ball w r := by
      change dist (dir η hη.1).val w.val < r
      rw [ed]
      exact hη.2
    obtain ⟨e,d⟩ := hs hm
    unfold MaskedMultiplier.symbol
    rw [dite_eq_left hη.1]
    simp [dir,neg] at e d
    simp [e,d]

set_option maxHeartbeats 600000 in
private theorem invisible_conditional (hl : LocalizedMask.Expected.localization)
    (hn : 2 ≤ n) (a : Direction n → ℂ) (ha : SmoothMask a) (x ξ : E n) (hξ : ξ ≠ 0)
    (h : ∀ᶠ v in 𝓝 (dir ξ hξ), a v = 0)
    (h' : ∀ᶠ v in 𝓝 (⟨-(dir ξ hξ).val, by simp⟩ : Direction n), a v = 0)
    (u : Dist) (hu : IsCompact (relativeSupport u)) : smoothRegularAt (N a u hu) (x,ξ) := by
  obtain ⟨Γ,Δ,ho,hd,hx,hs,hz⟩ := small_cones a ξ hξ h h'
  obtain ⟨χ,_,_,_,_,_,_,_,hp,_,_,_,hf⟩ := hl hn a ha
  obtain ⟨_,_,hH,eq,hL,_⟩ := hf u hu
  rw [eq]
  apply smoothTransfer (v := restrictTest (applySymbol (χ * MaskedMultiplier.symbol a)
    (compactFourier u hu))) (by rw [add_sub_cancel_left]; exact hL)
  obtain ⟨_,_,_,_,_,_,m,hm⟩ := CompactTransform.compact u hu
  obtain ⟨A,hA,hg⟩ := hm []
  obtain ⟨B,hB,hb⟩ := hp.1.2.2 {0} (Set.subset_univ _) isCompact_singleton 0 0
  refine cone_smooth hH (m := m) (mul_nonneg hB hA) ?_ ho hd hs
    (fun η hy => by simp [hz η hy]) x ξ hx
  intro η
  have e : ‖(χ * MaskedMultiplier.symbol a) η‖ ≤ B * rho η ^ (1 - (n : ℝ)) := by
    have ez : coords (0 : MI n) = [] := by
      apply List.length_eq_zero_iff.mp
      rw [coord_len]
      simp
    simpa [mixed,ez,partials,HomogeneousMultiplier.liftSym] using hb 0 rfl η
  have hle : rho η ^ (1 - (n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one η) (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                                     linarith)
  rw [Pi.mul_apply,norm_mul,mul_assoc]
  exact mul_le_mul (e.trans (mul_le_of_le_one_right hB hle))
    ((hg η).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (rho_le η) m) hA)) (norm_nonneg _) hB

open private tailWeight tailLp pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_02

private theorem compact_negative (u : Dist) (hu : IsCompact (relativeSupport u)) :
    ∃ s : ℝ, memLocalSobolev s u := by
  obtain ⟨_,_,_,_,_,hc,m,hm⟩ := CompactTransform.compact u hu
  obtain ⟨A,hA,hg⟩ := hm []
  let s := -((n : ℝ)+1) - m
  have hs : MemLp (W s (compactFourier u hu)) 2 volume := by
    apply ((tailLp (n := n)).const_mul A).mono (wc s hc.continuous).aestronglyMeasurable
    filter_upwards with x
    have hp := pos x
    have e : ‖compactFourier u hu x‖ ≤ A * rho x ^ m := hg x
    rw [Real.norm_of_nonneg (show 0 ≤ W s (compactFourier u hu) x from
      mul_nonneg (Real.rpow_nonneg hp.le _) (norm_nonneg _))]
    refine (mul_le_mul_of_nonneg_left e (Real.rpow_nonneg hp.le s)).trans ?_
    rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hp,
      show s + (m : ℝ) = -((n : ℝ)+1) by unfold s; ring]
    exact le_abs_self _
  let D : Set (E n) := {x | x ≠ 0}
  have hd : JointAnalysis.AN11.IsOpenCone D :=
    ⟨isOpen_ne,fun h => h rfl,fun _ hx _ ht => smul_ne_zero ht.ne' hx⟩
  have hs' := (wiff s hc.continuous D).mpr (hs.mono_measure Measure.restrict_le_self)
  refine ⟨s,fun ψ => ?_⟩
  have hi : closure ((Set.univ : Set (E n)) ∩ Metric.sphere 0 1) ⊆ D := by
    intro x hx he
    have := closure_minimal Set.inter_subset_right Metric.isClosed_sphere hx
    simp [he] at this
  have ht := (C04_02.shrink u hu ψ D Set.univ hd (fun _ _ _ _ => trivial) hi).1 s hs'
  obtain ⟨_,_,_,_,_,_,hc',_⟩ := CompactTransform.localized u ψ
  rw [wiff s hc'.continuous,Measure.restrict_univ] at ht
  have hw : Continuous (fun x : E n => rho x ^ s) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (pos x).ne')
  apply ht.mono (hw.smul hc'.continuous).aestronglyMeasurable
  filter_upwards with x
  change ‖sobolevWeight s (localizedFourier u ψ) x‖ ≤ _
  rw [DetectorConstruction.norm_weight]
  exact le_abs_self _

private theorem smoothing_action {M : Kernel (n := n) ⊤} (hm : IsSmoothingKernel M)
    (hp : ProperlySupported M) {A} (ha : LocalMapping.DualAction M A)
    (u : Dist) (hu : ∃ s, memLocalSobolev s u) : SmoothOutput (A u) := by
  obtain ⟨s,hs⟩ := hu
  have hall (k : ℕ) : memLocalSobolev k (A u) := by
    have hk : IsProperPsi (s-k) M := ⟨ProperCalculus.psi_of_smooth hm _,hp⟩
    simpa using (LocalMapping.mapping hk).2 A ha |>.1 s u hs
  obtain ⟨g,hg,he⟩ := SobolevEmbedding.localSmooth _ hall
  exact ⟨g,contDiffOn_univ.mp hg,fun φ => (he φ).2⟩

private def ErrorPatch (q : E n × E n) (R : Ker) : Prop :=
  ∃ V, ConicNeighborhood Set.univ q V ∧ ∀ (m : ℝ) (D : Ker),
    IsProperPsi m D → kernelMicrosupport D ⊆ V →
    ∃ M, ProperCalculus.ProductKernel D R M ∧ IsSmoothingKernel M ∧ ProperlySupported M

private theorem dual_product {D R M : Ker} {A C} (ha : LocalMapping.DualAction D A)
    (hc : LocalMapping.DualAction R C) (h : ProperCalculus.ProductKernel D R M) :
    LocalMapping.DualAction M (A.comp C) := by
  obtain ⟨_,T,ht,he⟩ := h
  obtain ⟨S,hs,hS⟩ := ha
  obtain ⟨F,hf,hF⟩ := hc
  refine ⟨F.comp S,fun w v => ?_,fun w v => (hS (C w) v).trans (hF w (S v))⟩
  rw [he,hs,ContinuousLinearMap.comp_apply,← hf,ht.1]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

private def DetectedError (q : E n × E n) (R : Kernel (n := n) ⊤) : Prop :=
  ∃ G D M, DetectorConstruction.Detects q G D ∧
    ProperCalculus.ProductKernel D R M ∧ IsSmoothingKernel M ∧ ProperlySupported M

private theorem detected_smooth {q : E n × E n} {R : Kernel (n := n) ⊤}
    (h : DetectedError q R) {C} (hc : LocalMapping.DualAction R C)
    (u : Dist) (hu : IsCompact (relativeSupport u)) :
    ∃ G D A, DetectorConstruction.Detects q G D ∧ LocalMapping.DualAction D A ∧
      SmoothOutput (A (C u)) := by
  obtain ⟨G,D,M,hd,hprod,hm,hp⟩ := h
  have hD : IsProperPsi 0 D := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hD,_⟩ := hd
    exact hD
  obtain ⟨A,ha⟩ := (LocalMapping.mapping hD).1
  refine ⟨G,D,A,hd,ha,?_⟩
  exact smoothing_action hm hp (dual_product ha hc hprod) u (compact_negative u hu)

private theorem shrinkCone {Γ : Set (E n)} (ho : JointAnalysis.AN11.IsOpenCone Γ)
    {ξ : E n} (hx : ξ ∈ Γ) :
    ∃ Δ, JointAnalysis.AN11.IsOpenCone Δ ∧ ξ ∈ Δ ∧ closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ := by
  have hn : ξ ≠ 0 := fun e => ho.2.1 (e ▸ hx)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ho.1.mem_nhds (ho.2.2 ξ hx _ (inv_pos.mpr (norm_pos_iff.mpr hn))))
  refine ⟨_,rays_open (Metric.isOpen_ball (x := ray ξ) (ε := r)),
    ⟨hn,Metric.mem_ball_self hr⟩,?_⟩
  apply Set.Subset.trans _ hs
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have he : ray y = y := by
    have h := hy.2
    rw [Metric.mem_sphere,dist_zero_right] at h
    simp [ray,h]
  change y ∈ Metric.closedBall (ray ξ) r
  rw [← he]
  exact Metric.ball_subset_closedBall hy.1.2

open DetectorConstruction (Detects Multiplier times)
private theorem complementary {γ : E n → ℂ} (hm : Multiplier γ) {Γ : Set (E n)}
    (ho : JointAnalysis.AN11.IsOpenCone Γ) {R : ℝ} (hr : 0 < R)
    (he : ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → γ ξ = 1) (u : Dist) (c b : Test)
    {Δ : Set (E n)} (hd : JointAnalysis.AN11.IsOpenCone Δ)
    (hs : closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ) :
    rapidOn (fun z => KernelLimit.coeff n * ∫ η, AN19.fourier b (z - η) *
      ((1 - γ η) * localizedFourier u c η)) Δ := by
  obtain ⟨_,_,_,_,_,_,_,m,h⟩ := CompactTransform.localized u c
  obtain ⟨A,hA,hg⟩ := h []
  obtain ⟨C,hC⟩ := hm.bound 0
  rw [show coords (0 : MI n) = [] by simp [coords]] at hC
  have hb (η : E n) : ‖γ η‖ ≤ |C| := (show ‖γ η‖ ≤ C from hC η).trans (le_abs_self _)
  let B := (1 + |C|) * A
  have hB : 0 ≤ B := by unfold B; positivity
  have hp (η : E n) : ‖(1 - γ η) * localizedFourier u c η‖ ≤ B * (1 + ‖η‖)^m := by
    rw [norm_mul,show B = (1 + |C|) * A from rfl,mul_assoc]
    exact mul_le_mul ((norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl (hb η)))
      ((hg η).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (rho_le η) m) hA)) (norm_nonneg _) (by positivity)
  apply coneIntegral hB hp ho hd hs
  intro k
  refine ⟨B * (1+R)^m * (1+R)^k,fun η hη => ?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  by_cases ht : R ≤ ‖η‖
  · dsimp only
    rw [he η hη ht,sub_self,zero_mul,norm_zero,zero_mul]
    positivity
  have hv := add_le_add_right (le_of_not_ge ht) (1 : ℝ)
  exact mul_le_mul ((hp η).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hv m) hB)) (pow_le_pow_left₀ (by positivity) hv k)
    (by positivity) (by positivity)

set_option maxHeartbeats 900000 in
private theorem detector_difference {q : E n × E n} {G} {D : Ker} {A}
    (h : Detects q G D) (ha : LocalMapping.DualAction D A) (u : Dist) :
    ∃ b θ : Test, ∃ Δ, (∀ᶠ x in 𝓝 q.1, b x = 1) ∧ JointAnalysis.AN11.IsOpenCone Δ ∧
      q.2 ∈ Δ ∧ rapidOn (localizedFourier u b - localizedFourier (A u) θ) Δ := by
  obtain ⟨c,b,γ,Γ,hb,hc,hm,ho,hq,⟨R,hR,he,_⟩,hk,_⟩ := h
  obtain ⟨Δ,hd,hx,hs⟩ := shrinkCone ho hq
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff b.hasCompactSupport b.tsupport_subset
  have et : times b θ = b := by
    ext x
    change θ x * b x = b x
    by_cases hy : x ∈ tsupport b
    · rw [(hθ x hy).self_of_nhds,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  obtain ⟨v,hv,eq,_⟩ := C04_02.changeCutoff u c b (fun x hy => by rw [(hc x hy).self_of_nhds]; exact one_ne_zero)
  have ev : v = b := by
    ext x
    rw [hv]
    by_cases hy : x ∈ tsupport b
    · rw [(hc x hy).self_of_nhds,div_one]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_div]
  rw [ev] at eq
  obtain ⟨hcpt,ef,_⟩ := CompactTransform.localized u c
  have er := complementary hm ho hR he u c b hd hs
  refine ⟨b,θ,Δ,hb,hd,hx,?_⟩
  convert er using 1
  funext z
  rw [Pi.sub_apply,sub_eq_iff_eq_add]
  have ed : localizedFourier u b z = KernelLimit.coeff n *
      (∫ η, AN19.fourier b (z-η) * ((1 - γ η) * localizedFourier u c η)) + localizedFourier (A u) θ z := by
    have eo := DetectorConstruction.output_formula b c hm hk ha u θ z
    rw [et] at eo
    obtain ⟨hi,ec⟩ := ConeConvolution.cutoff _ hcpt b z
    rw [← ef] at hi ec
    obtain ⟨C,hC⟩ := hm.bound 0
    rw [show coords (0 : MI n) = [] by simp [coords]] at hC
    have hj := hi.bdd_mul hm.smooth.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (show ∀ η, ‖γ η‖ ≤ C from hC))
    rw [eq,ec,eo]
    rw [show (fun η => KernelLimit.coeff n * AN19.fourier b (z - η) *
      (γ η * localizedFourier u c η)) = (fun η => KernelLimit.coeff n *
        (γ η * (AN19.fourier b (z-η) * localizedFourier u c η))) by funext; ring,
      integral_const_mul,← mul_add,← integral_add (hi.sub hj |>.congr
        (by filter_upwards with y; rw [Pi.sub_apply]; ring)) hj]
    congr 1
    apply integral_congr_ae
    filter_upwards with η
    ring
  exact ed

private theorem detector_converse {q : E n × E n} {G} {D : Ker} {A} {u : Dist}
    (h : Detects q G D) (ha : LocalMapping.DualAction D A)
    (hu : SmoothOutput (A u)) : smoothRegularAt u q := by
  obtain ⟨b,θ,Δ,hb,hd,hx,er⟩ := detector_difference h ha u
  obtain ⟨f,hf⟩ := smoothTransform hu θ
  refine ⟨b,hb,Δ,hd,hx,fun k => ?_⟩
  obtain ⟨M,hM⟩ := er k
  refine ⟨M + 2 ^ k * (Finset.Iic (k,0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,fun z hz => ?_⟩
  have ed : localizedFourier u b z =
      (localizedFourier u b - localizedFourier (A u) θ) z + f z := by
    rw [Pi.sub_apply,hf,sub_add_cancel]
  rw [ed]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (pos z).le k)).trans ?_
  rw [add_mul]
  refine add_le_add (hM z hz) ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pos z).le (rho_le z) k) (norm_nonneg _)).trans ?_
  simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (k,0)) (k := k) (n := 0) le_rfl le_rfl f z

private def point (p : PuncturedCotangent (euclid n)) : E n × E n :=
  (p.val.1,p.val.2.coord () trivial)

private theorem point_inj : Function.Injective (point (n := n)) := by
  rintro ⟨⟨x,⟨f,hf⟩⟩,h⟩ ⟨⟨y,⟨g,hg⟩⟩,h'⟩ he
  have hxy : x = y := congrArg Prod.fst he
  subst y
  have e : f = g := by
    funext i hi
    change Unit at i
    cases i
    exact congrArg Prod.snd he
  subst g
  rfl

private theorem pack_micro {G : Set (PuncturedCotangent (euclid n))} {D : Ker}
    (h : kernelMicrosupport D ⊆ coneChart (euclid n) G ()) :
    bundleMicrosupport (pack D) ⊆ G := by
  intro p hp
  have hm : point p ∈ kernelMicrosupport D := by
    refine ⟨trivial,p.property () trivial,fun hr => hp ?_⟩
    exact ⟨(),trivial,fun _ _ => hr⟩
  obtain ⟨w,hw,_,he⟩ := h hm
  exact (point_inj (show point p = point w from he)).symm ▸ hw

set_option maxHeartbeats 700000 in
private theorem smoothing_detector {G : Set (PuncturedCotangent (euclid n))} {R : BK}
    {p : PuncturedCotangent (euclid n)} (hg : BundleOpenCone (euclid n) G) (hp : p ∈ G)
    (hr : IsProperPsi 0 (unpack R)) (hs : SmoothingProducts G R) :
    ErrorPatch (point p) (unpack R) := by
  refine ⟨coneChart (euclid n) G (),⟨hg (),p,hp,trivial,rfl⟩,?_⟩
  intro m D hd hsub
  obtain ⟨M,hm,hsm⟩ := (hs (F := line n) (l := m)).1 (pack D)
    (packProper hd) (pack_micro hsub)
  obtain ⟨Y,⟨P,T,ht,hy⟩,hY⟩ := Composition.proper_product hd hr
  have e : Y = unpack M := by
    apply Composition.kernel_ext
    intro u v
    exact (hy u v).trans (bundle_product hm ht.1 u v).symm
  refine ⟨Y,⟨P,T,ht,hy⟩,?_,hY⟩
  rw [e]
  exact hsm.2 () 0 0

private theorem detect_patch {q : E n × E n} {R : Ker} (h : ErrorPatch q R) :
    DetectedError q R := by
  obtain ⟨V,hv,hs⟩ := h
  obtain ⟨c,hc⟩ := ProperAction.compact_cutoff (U := ⊤) (isCompact_singleton (x := q.1))
    (Set.subset_univ _)
  have hd : JointAnalysis.AN11.IsOpenCone {ξ : E n | ξ ≠ 0} :=
    ⟨isOpen_ne,fun h => h rfl,fun _ hx _ ht => smul_ne_zero ht.ne' hx⟩
  obtain ⟨_,_,D,_,_,_,hD⟩ := DetectorConstruction.construct q V hv c (hc _ rfl)
    _ hd (hv.1.2 q hv.2).2.1
  have hpair : IsProperPsi 0 D ∧ kernelMicrosupport D ⊆ V := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha,_,hb,_⟩ := hD
    exact ⟨ha,hb⟩
  obtain ⟨M,hm⟩ := hs 0 D hpair.1 hpair.2
  exact ⟨V,D,M,hD,hm⟩

/-- Scalar kernel form of the left inverse identity on tests. -/
private def LeftInverseAt (m : ℝ) (K : Kernel (n := n) ⊤) (q : E n × E n) :=
  ∃ L R : Kernel (n := n) ⊤, IsProperPsi (-m) L ∧ IsProperPsi 0 R ∧
    ErrorPatch q R ∧ ∃ T : Test →L[ℂ] Test,
      (∀ w v, kernelAction K w v = testPairing (T w) v) ∧
      ∀ w v, kernelAction R w v = kernelAction L (T w) v - testPairing w v

private theorem inverse_action {m : ℝ} {K : Ker} {q : E n × E n}
    {A} (ha : LocalMapping.DualAction K A) (hi : LeftInverseAt m K q) :
    ∃ L R : Ker, IsProperPsi (-m) L ∧ ErrorPatch q R ∧
      ∃ B C, LocalMapping.DualAction L B ∧ LocalMapping.DualAction R C ∧
        (∀ u, C u = B (A u) - u) ∧ ∀ w, SmoothOutput w → SmoothOutput (B w) := by
  obtain ⟨L,R,hl,hr,hrapid,T,ht,he⟩ := hi
  obtain ⟨P,_,_,S,_,hs,hp,_,B,_,hb,_⟩ := ProperAction.actions hl
  obtain ⟨C,hc⟩ := (LocalMapping.mapping hr).1
  refine ⟨L,R,hl,hrapid,B,C,⟨S,fun w v => hs.1 v w,hb⟩,hc,?_,?_⟩
  · intro u
    obtain ⟨D,hd,hd'⟩ := hc
    obtain ⟨F,hF,hF'⟩ := ha
    show C u = B (A u) - u
    ext φ
    have e : D φ = F (S φ) - φ := by
      apply pair_ext
      intro w
      rw [map_sub,pair_apply,pair_apply,pair_apply,← hd,he]
      have es : kernelAction L (T w) φ = testPairing (S φ) (T w) := hs.1 φ (T w)
      rw [es,← hF,ht]
      congr 1
      · apply integral_congr_ae
        filter_upwards with y
        exact mul_comm _ _
      · apply integral_congr_ae
        filter_upwards with y
        exact mul_comm _ _
    rw [hd',e,map_sub]
    change _ = B (A u) φ - u φ
    rw [hb,hF']
  · intro w hv
    obtain ⟨g,hg,hg'⟩ := hv
    let f : P102.U4.SmoothFunctions ℂ (⊤ : TopologicalSpace.Opens (E n)) :=
      ⟨g,hg.contDiffOn,fun y hy => (hy (Set.mem_univ _)).elim⟩
    refine ⟨(P f).val,contDiffOn_univ.mp (P f).property.1,fun φ => ?_⟩
    rw [hb,hg',hp]

set_option maxHeartbeats 600000 in
private theorem recover_local
    {m : ℝ} {K : Kernel (n := n) ⊤} {x ξ : E n}
    {A} (ha : LocalMapping.DualAction K A) (hi : LeftInverseAt m K (x,ξ)) :
    ∃ L : Kernel (n := n) ⊤, IsProperPsi (-m) L ∧ ∃ B, LocalMapping.DualAction L B ∧
      ∀ u v : Dist, IsCompact (relativeSupport u) → SmoothOutput (v - A u) → smoothRegularAt (B v - u) (x,ξ) := by
  obtain ⟨L,R,hl,hpatch,B,C,hB,hC,eq,hpres⟩ := inverse_action ha hi
  refine ⟨L,hl,B,hB,fun u v hu hv => ?_⟩
  obtain ⟨_,_,_,hdA,haA,hsm⟩ := detected_smooth (detect_patch hpatch) hC u hu
  apply smoothTransfer _ (detector_converse hdA haA hsm)
  rw [eq,sub_sub_sub_cancel_right,← map_sub]
  exact hpres _ hv

set_option maxHeartbeats 500000 in
private theorem recovery_of_scalar_inverse (hl : LocalizedMask.Expected.localization)
    (inv : ∀ {d : ℕ} {m : ℝ} {K : Kernel (n := d) ⊤} {q},
      IsProperPsi m K → KernelEllipticAt m K q → LeftInverseAt m K q) :
    Expected.recovery := by
  intro d hn a ha x ξ hξ w ν hv
  obtain ⟨_,_,_,_,_,K,_,hp,_,he,A,hA,hf⟩ := hl hn a ha
  obtain ⟨L,hL,B,hB,hreg⟩ := recover_local hA (inv hp ((he x ξ hξ).1 hv))
  rw [show -(1 - (d : ℝ)) = d - 1 by ring] at hL
  exact ⟨L,hL,B,hB,fun u h => hreg u _ h (hf u h).2.2.2.2.2.2⟩

set_option maxHeartbeats 900000 in
private theorem scalar_inverse (hi : MicrolocalInverse.Expected.twoSided)
    {m : ℝ} {K : Ker} {q : E n × E n}
    (hp : IsProperPsi m K) (he : KernelEllipticAt m K q) : LeftInverseAt m K q := by
  obtain ⟨V,a,hv,ha⟩ := he
  have hq := ha.2.choose_spec.1
  have hn := (hq.1.2 q hq.2).2.1
  let p := cov q.1 q.2 hn
  have hb : BundleEllipticAt m (pack K) p :=
    ⟨(),trivial,V,fun w _ _ => a w,le_top,fun _ _ => hv,Conic.scalar.mp ha⟩
  obtain ⟨G,hG,hg,L,hl,_,R,_,⟨M,hm,hr⟩,_,_,hsm,_⟩ := hi (packProper hp) hb
  have hL := unpackProper hl
  obtain ⟨P,_,T,_,ht,_⟩ := ProperAction.actions hp
  have em := bundle_product hm ht.1
  have hM : IsProperPsi 0 (unpack M) := by
    obtain ⟨Y,⟨_,T',ht',hy⟩,hY,_⟩ := Composition.composition hL hp
    have et (w : Test) : T w = T' w := by
      apply pair_ext
      intro v
      rw [pair_apply,pair_apply,← ht.1,← ht'.1]
    have e : unpack M = Y := by
      apply Composition.kernel_ext
      intro w v
      rw [em,hy,et]
    rw [e]
    simpa using hY
  have er (u v : Test) :
      kernelAction (unpack R) u v = kernelAction (unpack M) u v - testPairing u v := by
    have e := hr () () (fun _ => u) (fun _ => v)
    rw [action_eq,action_eq,Fin.sum_univ_one] at e
    simp only [component_eq] at e
    exact e
  obtain ⟨J,hJ,ej⟩ := negativeId n
  have e : unpack R = unpack M + J := by
    apply Composition.kernel_ext
    intro u v
    rw [er,sub_eq_add_neg,← ej]
    rfl
  have hR : IsProperPsi 0 (unpack R) := by
    rw [e]
    exact ⟨Composition.psi_add hM.1 hJ.1,Composition.proper_add hM.2 hJ.2⟩
  exact ⟨unpack L,unpack R,hL,hR,smoothing_detector hG hg hR hsm,T,ht.1,
    fun w v => by rw [er,em]⟩

theorem recovery_conditional (hl : LocalizedMask.Expected.localization)
    (hi : MicrolocalInverse.Expected.twoSided) :
    Expected.recovery :=
  recovery_of_scalar_inverse hl (fun hp he => scalar_inverse hi hp he)

open private tailBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_02
private theorem detector_sob {q : E n × E n} {G} {D : Ker} {A} {u : Dist} {s : ℝ}
    (h : Detects q G D) (ha : LocalMapping.DualAction D A)
    (hu : memLocalSobolev s (A u)) : sobolevRegularAt s u q := by
  obtain ⟨b,θ,Δ,hb,hd,hx,hr⟩ := detector_difference h ha u
  refine ⟨b,hb,Δ,hd,hx,?_⟩
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := CompactTransform.localized u b
  rw [wiff s hc.continuous]
  obtain ⟨C,hC,he⟩ := tailBound hr s
  have ht := (((tailLp (n := n)).const_mul C).add (hu θ).norm).mono_measure
    (Measure.restrict_le_self (s := Δ))
  apply ht.mono (wc s hc.continuous).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hd.1.measurableSet] with z hz
  have hp := Real.rpow_nonneg (pos z).le s
  rw [Real.norm_of_nonneg (show 0 ≤ W s (localizedFourier u b) z from
    mul_nonneg hp (norm_nonneg _))]
  refine le_trans ?_ (le_abs_self _)
  change rho z ^ s * ‖localizedFourier u b z‖ ≤ C * tailWeight z + ‖sobolevWeight s (localizedFourier (A u) θ) z‖
  rw [DetectorConstruction.norm_weight]
  have eq := norm_sub_le (localizedFourier u b z - localizedFourier (A u) θ z)
    (-localizedFourier (A u) θ z)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at eq
  refine (mul_le_mul_of_nonneg_left eq hp).trans ?_
  rw [mul_add]
  exact add_le_add (he z hz) le_rfl

private theorem local_sub {s : ℝ} {u v : Dist}
    (hu : memLocalSobolev s u) (hv : memLocalSobolev s v) : memLocalSobolev s (u-v) := by
  intro ψ
  have e : sobolevWeight s (localizedFourier (u-v) ψ) =
      sobolevWeight s (localizedFourier u ψ) - sobolevWeight s (localizedFourier v ψ) := by
    funext z
    exact smul_sub (rho z ^ s) (localizedFourier u ψ z) (localizedFourier v ψ z)
  rw [e]
  exact (hu ψ).sub (hv ψ)

private theorem input_detector {q : E n × E n} {s : ℝ} {u : Dist}
    (h : sobolevRegularAt s u q) :
    ∃ D : Ker, IsProperPsi 0 D ∧ KernelEllipticAt 0 D q ∧
      ∃ A, LocalMapping.DualAction D A ∧ memLocalSobolev s (A u) := by
  obtain ⟨c,hc,Γ,ho,hq,hf⟩ := h
  have hg : ConicNeighborhood (Set.univ : Set (E n)) q (Set.univ ×ˢ Γ) :=
    ⟨DetectorConstruction.product_cone (U := ⊤) isOpen_univ (Set.subset_univ _) ho,trivial,hq⟩
  obtain ⟨b,γ,D,hm,hs,hk,hd⟩ := DetectorConstruction.construct q _ hg c hc Γ ho hq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hp,he,_⟩ := hd
  obtain ⟨A,ha⟩ := (LocalMapping.mapping hp).1
  obtain ⟨_,_,_,_,_,_,hu,_⟩ := CompactTransform.localized u c
  exact ⟨D,hp,he,A,ha,DetectorConstruction.local_output b c hm hk ha u s
    (DetectorConstruction.multiplier_mem hm ho.1 hs hu.continuous hf)⟩

private def Tight (G : Set (E n × E n)) (a : Sym n) :=
  ∀ z : E n × E n, z.2 ≠ 0 → z ∉ G →
    ∃ H, ConicNeighborhood Set.univ z H ∧ ∀ w ∈ H, a w = 0

set_option maxHeartbeats 850000 in
private theorem tight_detector {q : E n × E n} {G} (hg : ConicNeighborhood Set.univ q G) :
    ∃ D : Ker, Detects q G D ∧ ∃ a, HasLocalLeftSymbol ⊤ 0 D a ∧ Tight G a := by
  obtain ⟨_,hn,ht⟩ := hg.1.2 q hg.2
  have hq : (q.1,ray q.2) ∈ G := ht _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  obtain ⟨X,hX,Y,hY,hsub⟩ := mem_nhds_prod_iff.mp (hg.1.1.mem_nhds hq)
  obtain ⟨f,hf⟩ := DetectorConstruction.choose_bump hX
  obtain ⟨g,hg'⟩ := DetectorConstruction.choose_bump hY
  obtain ⟨γ,hm,hs,he⟩ := DetectorConstruction.angular g
  let b : Test := ⟨fun y => (f y : ℂ),Complex.ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),Set.subset_univ _⟩
  have hb : ∀ᶠ y in 𝓝 q.1, b y = 1 := f.eventuallyEq_one.mono fun y hy =>
    (congrArg Complex.ofReal hy).trans Complex.ofReal_one
  have hx : tsupport b ⊆ X := by
    apply Set.Subset.trans _ hf
    apply closure_mono
    intro y hy hy'
    exact hy (by change (f y : ℂ) = 0; rw [show f y = 0 from hy']; simp)
  obtain ⟨c,hc⟩ := ProperAction.compact_cutoff b.hasCompactSupport b.tsupport_subset
  have link (x : E n) (h : x ∈ tsupport b) (ξ : E n) (hξ : ξ ≠ 0)
      (hy : ray ξ ∈ tsupport g) : (x,ξ) ∈ G := by
    have e := (hg.1.2 (x,ray ξ) (hsub ⟨hx h,hg' hy⟩)).2.2 ‖ξ‖ (norm_pos_iff.mpr hξ)
    change (x,‖ξ‖ • ‖ξ‖⁻¹ • ξ) ∈ G at e
    rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hξ)] at e
  have tight : Tight G (DetectorConstruction.full b γ) := by
    intro z hz hout
    let H := {w : E n × E n | w.2 ≠ 0 ∧ (w.1,ray w.2) ∉ tsupport b ×ˢ tsupport g}
    have op : IsOpen H := by
      apply isOpen_iff_mem_nhds.mpr
      intro w hw
      have hcont : ContinuousAt (fun y : E n × E n => (y.1,ray y.2)) w :=
        continuousAt_fst.prodMk ((DetectorConstruction.ray_smooth hw.1).continuousAt.comp
          continuousAt_snd)
      exact inter_mem (isOpen_ne.preimage continuous_snd |>.mem_nhds hw.1)
        (hcont (((isClosed_tsupport b).prod (isClosed_tsupport g)).isOpen_compl.mem_nhds hw.2))
    refine ⟨H,⟨⟨op,fun w hw => ⟨trivial,hw.1,fun t ht => ?_⟩⟩,
      hz,fun h => hout (link _ h.1 _ hz h.2)⟩,?_⟩
    · exact ⟨smul_ne_zero ht.ne' hw.1,by
        change (w.1,ray (t • w.2)) ∉ _
        rw [DetectorConstruction.ray_smul _ ht]
        exact hw.2⟩
    · intro w hw
      by_contra h
      exact hw.2 ⟨subset_tsupport b (left_ne_zero_of_mul h),(hs _ (right_ne_zero_of_mul h)).2⟩
  obtain ⟨D,hD,hd⟩ := DetectorConstruction.detector_of_cutoffs b c hm q G trivial hb hc
    _ (rays_open Metric.isOpen_ball) ⟨hn,Metric.mem_ball_self g.rIn_pos⟩ 2 (by norm_num) he
    (fun x h ξ _ hγ => link x h ξ (hs ξ hγ).1 (hs ξ hγ).2) (fun z _ => tight z)
  exact ⟨D,hd,_,DetectorConstruction.hasSymbol b c hm hc hD
    (DetectorConstruction.full_symbol b hm),tight⟩

private theorem rapid_product {V : TopologicalSpace.Opens (E n)} {m : ℝ} {a b c : Sym n}
    {H} (hg : OpenCone V H) (hz : ∀ w ∈ H, a w = 0)
    (hc : IsSymbol V (0+m) c) (he : Composition.SymbolProduct V 0 m a b c) :
    RapidOnCone V H c := by
  refine ⟨⟨_,hc⟩,hg,?_⟩
  intro s _
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (m-s))
  have hn : 0 < N := by exact_mod_cast (le_max_left (0:ℝ) (m-s)).trans_lt hN
  have hb := Conic.coneOrder hg (he.1 N hn) (s := s) (by linarith [le_max_right (0:ℝ) (m-s)])
  intro X Y hx hy h1 hsub α β
  obtain ⟨C,hC,hb⟩ := hb X Y hx hy h1 hsub α β
  refine ⟨C,hC,fun x hxx ω hw t ht => ?_⟩
  have ev (z : E n × E n) (h : z ∈ H) :
      c - CompactComposition.expansion a b N =ᶠ[𝓝 z] c := by
    filter_upwards [hg.1.eventually_mem h] with w hwd
    rw [Pi.sub_apply,sub_eq_self]
    apply Finset.sum_eq_zero
    intro i _
    rw [mixed,DetectorConstruction.partials_vanish ((hg.1.eventually_mem hwd).mono hz),
      zero_mul,zero_div]
  have h := (hg.2 (x,ω) (hsub ⟨hxx,hw⟩)).2.2 t ht
  have eq (ds : List (E n × E n)) (z : E n × E n) (h : z ∈ H) :
      partials ds (c - CompactComposition.expansion a b N) z = partials ds c z := by
    induction ds generalizing z with
    | nil => exact (ev z h).self_of_nhds
    | cons v ds ih =>
      have e : partials ds (c - CompactComposition.expansion a b N) =ᶠ[𝓝 z] partials ds c :=
        (hg.1.eventually_mem h).mono ih
      change fderiv ℝ (partials ds (c - CompactComposition.expansion a b N)) z v = fderiv ℝ (partials ds c) z v
      rw [e.fderiv_eq]
  specialize hb x hxx ω hw t ht
  unfold mixed at hb
  rwa [eq _ _ h] at hb

private theorem detector_product {q : E n × E n} {G} (hg : ConicNeighborhood Set.univ q G)
    {m : ℝ} {P : Ker} (hp : IsProperPsi m P) :
    ∃ D M : Ker, Detects q G D ∧ ProperCalculus.ProductKernel D P M ∧
      IsProperPsi m M ∧ kernelMicrosupport M ⊆ G := by
  obtain ⟨D,hd,a,ha,ht⟩ := tight_detector hg
  have hD : IsProperPsi 0 D := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩ := hd
    exact e
  obtain ⟨M,hm,hM,_,he⟩ := Composition.composition hD hp
  refine ⟨D,M,hd,hm,by simpa using hM,?_⟩
  intro z hz
  by_contra hn
  obtain ⟨H,⟨ho,hz'⟩,hv⟩ := ht z hz.2.1 hn
  obtain ⟨V,hx,b,hb⟩ := Conic.localSymbolExists Change.reduction hp.1 hz.1
  obtain ⟨c,hc,hs⟩ := he V a b (Composition.restrict_local le_top ha) hb
  have hg' : OpenCone V (H ∩ Prod.fst ⁻¹' (V : Set _)) :=
    ⟨ho.1.inter (V.isOpen.preimage continuous_fst),fun w hw =>
      ⟨hw.2,(ho.2 w hw.1).2.1,fun t ht => ⟨(ho.2 w hw.1).2.2 t ht,hw.2⟩⟩⟩
  exact hz.2.2 ⟨V,_,c,H ∩ Prod.fst ⁻¹' (V : Set (E n)),hc,⟨hz',hx⟩,
    rapid_product hg' (fun w hw => hv w hw.1) (Conic.localOrder hc) hs⟩

private theorem smoothing_sob {M : Ker} (hm : IsSmoothingKernel M) (hp : ProperlySupported M)
    {A} (ha : LocalMapping.DualAction M A) {u : Dist} (hu : ∃ s, memLocalSobolev s u)
    (t : ℝ) : memLocalSobolev t (A u) := by
  obtain ⟨s,hs⟩ := hu
  have hk : IsProperPsi (s-t) M := ⟨ProperCalculus.psi_of_smooth hm _,hp⟩
  simpa using ((LocalMapping.mapping hk).2 A ha).1 s u hs

/- Test the output in a prescribed cone. A parametrix of the input detector
lets us use ordinary local Sobolev mapping on the detected input. -/
set_option maxHeartbeats 800000 in
private theorem forward_detect (hi : MicrolocalInverse.Expected.twoSided)
    {q : E n × E n} {V} (hv : ConicNeighborhood Set.univ q V)
    {m s : ℝ} {P : Ker} (hp : IsProperPsi m P) {A} (ha : LocalMapping.DualAction P A)
    {u : Dist} (hu : ∃ l, memLocalSobolev l u) (hr : sobolevRegularAt s u q) :
    ∃ G D F, Detects q G D ∧ kernelMicrosupport D ⊆ V ∧ LocalMapping.DualAction D F ∧
      memLocalSobolev (s-m) (F (A u)) := by
  obtain ⟨K,hK,he,T,hT,hreg⟩ := input_detector hr
  obtain ⟨L,R,hL,⟨W,hw,hs⟩,B,C,hB,hC,eq,_⟩ :=
    inverse_action hT (scalar_inverse hi hK he)
  have hg : ConicNeighborhood Set.univ q (V ∩ W) :=
    ⟨⟨hv.1.1.inter hw.1.1,fun z hz => ⟨trivial,(hv.1.2 z hz.1).2.1,fun t ht =>
      ⟨(hv.1.2 z hz.1).2.2 t ht,(hw.1.2 z hz.2).2.2 t ht⟩⟩⟩,hv.2,hw.2⟩
  obtain ⟨D,M,hd,hm,hM,hsub⟩ := detector_product hg hp
  have hpair : IsProperPsi 0 D ∧ kernelMicrosupport D ⊆ V := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hD,_,hμ,_⟩ := hd
    exact ⟨hD,hμ.trans Set.inter_subset_left⟩
  obtain ⟨F,hF⟩ := (LocalMapping.mapping hpair.1).1
  refine ⟨_,D,F,hd,hpair.2,hF,?_⟩
  obtain ⟨Y,hy,hY,hpy⟩ := hs m M hM (hsub.trans Set.inter_subset_right)
  have hFA := dual_product hF ha hm
  have hsm := smoothing_sob hY hpy (dual_product hFA hC hy) hu (s-m)
  have hb : memLocalSobolev s (B (T u)) := by
    simpa using ((LocalMapping.mapping hL).2 B hB).1 s _ hreg
  have hgood := ((LocalMapping.mapping hM).2 _ hFA).1 s _ hb
  have h := local_sub hgood hsm
  change memLocalSobolev (s-m) (F (A (B (T u))) - F (A (C u))) at h
  rwa [eq,map_sub,map_sub,sub_sub_cancel] at h

set_option maxHeartbeats 800000 in
private theorem elliptic_sob (hi : MicrolocalInverse.Expected.twoSided)
    {q : E n × E n} {m s : ℝ} {P : Ker} (hp : IsProperPsi m P)
    (he : KernelEllipticAt m P q) {A} (ha : LocalMapping.DualAction P A)
    {u : Dist} (hu : IsCompact (relativeSupport u)) :
    sobolevRegularAt s u q ↔ sobolevRegularAt (s-m) (A u) q := by
  obtain ⟨L,R,hL,⟨V,hv,hs⟩,B,C,hB,hC,eq,_⟩ :=
    inverse_action ha (scalar_inverse hi hp he)
  have hneg := compact_negative u hu
  constructor
  · intro h
    obtain ⟨_,_,_,hd,_,hf,hr⟩ := forward_detect hi hv hp ha hneg h
    exact detector_sob hd hf hr
  · intro h
    have hneg' : ∃ l, memLocalSobolev l (A u) := by
      obtain ⟨t,ht⟩ := hneg
      exact ⟨t-m,((LocalMapping.mapping hp).2 A ha).1 t u ht⟩
    obtain ⟨G,D,F,hd,hsub,hF,hr⟩ := forward_detect hi hv hL hB hneg' h
    have hD : IsProperPsi 0 D := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hD,_⟩ := hd
      exact hD
    obtain ⟨Y,hy,hY,hpy⟩ := hs 0 D hD hsub
    have hsm := smoothing_sob hY hpy (dual_product hF hC hy) hneg s
    rw [show s - m - -m = s by ring] at hr
    have hh := local_sub hr hsm
    change memLocalSobolev s (F (B (A u)) - F (C u)) at hh
    rw [eq,map_sub,sub_sub_cancel] at hh
    exact detector_sob hd hF hh

theorem regularity_conditional (hl : LocalizedMask.Expected.localization)
    (hi : MicrolocalInverse.Expected.twoSided) : Expected.regularity := by
  intro n hn a ha x ξ hξ
  constructor
  · intro hv u h s
    obtain ⟨_,_,_,_,_,K,_,hp,_,he,A,hA,hf⟩ := hl hn a ha
    have herr : SmoothOutput (N a u h - A u) := (hf u h).2.2.2.2.2.2
    have e := elliptic_sob hi (s := s) hp ((he x ξ hξ).1 hv) hA h
    rw [show s - (1 - (n : ℝ)) = s + n - 1 by ring] at e
    exact ⟨fun h' => sobTransfer herr (e.mp h'),
      fun h' => e.mpr (sobTransfer (flipSmooth herr) h')⟩
  · exact invisible_conditional hl hn a ha x ξ hξ

end JointExpansions.AN16.Visible

theorem _root_.«JointExpansions».«AN16».«Visible».«multiplier» : _root_.«JointExpansions».«AN16».«Visible».«Expected».«multiplier» :=
  @_root_.«JointExpansions».«AN16».«Visible».«multiplier_conditional» (@_root_.«JointExpansions».«AN16».«LocalizedMask».«agreement»)
theorem _root_.«JointExpansions».«AN16».«Visible».«recovery» : _root_.«JointExpansions».«AN16».«Visible».«Expected».«recovery» :=
  @_root_.«JointExpansions».«AN16».«Visible».«recovery_conditional» (@_root_.«JointExpansions».«AN16».«LocalizedMask».«localization») (@_root_.«JointExpansions».«AN19».«MicrolocalInverse».«twoSided»)
theorem _root_.«JointExpansions».«AN16».«Visible».«regularity» : _root_.«JointExpansions».«AN16».«Visible».«Expected».«regularity» :=
  @_root_.«JointExpansions».«AN16».«Visible».«regularity_conditional» (@_root_.«JointExpansions».«AN16».«LocalizedMask».«localization») (@_root_.«JointExpansions».«AN19».«MicrolocalInverse».«twoSided»)
