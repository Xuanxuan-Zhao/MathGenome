import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DetectorConstruction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactComposition
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C06_01
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CommutatorBound
noncomputable section
open TopologicalSpace Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace JointExpansions.AN19.PropagationEstimate
open CommutatorSymbols RealPrincipal.Geometry LocalMapping CommutatorSquare SobolevCore
variable {n : ℕ} {U : Opens (E n)}

/-- Sequential Banach-Alaoglu in the Riesz representation of L². -/
theorem weakSubsequence (f : ℕ → Hilbert n) {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
    ∃ g : Hilbert n, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ x : Hilbert n, Tendsto (fun i => ⟪f (σ i), x⟫_ℂ) atTop (𝓝 ⟪g,x⟫_ℂ) := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let D := InnerProductSpace.toDual ℂ (Hilbert n)
  let a : ℕ → WeakDual ℂ (Hilbert n) := fun i => StrongDual.toWeakDual (D (f i))
  have ha : ∀ i, a i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C := by
    intro i
    change D (f i) ∈ Metric.closedBall 0 C
    simpa [Metric.mem_closedBall] using h i
  obtain ⟨l, _, σ, hs, hl⟩ := WeakDual.isSeqCompact_closedBall ℂ (Hilbert n) 0 C ha
  refine ⟨D.symm l.toStrongDual, σ, hs, fun x => ?_⟩
  dsimp [D]
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous x).tendsto l).comp hl

lemma pairingVector (φ : TestSpace U) :
    ∃ x : Hilbert n, ∀ f : Hilbert n, testPairing f φ = ⟪x,f⟫_ℂ := by
  have hm : MemLp (fun z => conj (φ z)) 2 volume :=
    (continuous_star.comp φ.contDiff.continuous).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := star) (star_zero _))
  refine ⟨hm.toLp _, fun f => ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with z hz
  simp [RCLike.inner_apply, hz]

theorem identifyLimit {w z : DistributionSpace U} {B : ℝ → Kernel U}
    (hb : CommutatorBound.UniformL2 w B)
    (hc : ∀ φ : TestSpace U, ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) →
      ∀ T : ℕ → DistributionSpace U →L[ℂ] DistributionSpace U,
      (∀ i, DualAction (B (ε i)) (T i)) →
      Tendsto (fun i => T i w φ) atTop (𝓝 (z φ))) :
    ∃ g : Hilbert n, ∀ φ : TestSpace U, z φ = testPairing g φ := by
  obtain ⟨C, _, hC⟩ := hb
  obtain ⟨ε, _, he, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0:ℝ) < 1)
  have ht' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun i => (he i).1⟩
  choose T hT f hf hpair using fun i => hC (ε i) ⟨(he i).1,(he i).2.le⟩
  obtain ⟨g, σ, hσ, hg⟩ := weakSubsequence f hf
  refine ⟨g, fun φ => ?_⟩
  obtain ⟨x, hx⟩ := pairingVector φ
  have h := (hc φ ε ht' T hT).comp hσ.tendsto_atTop
  simp only [Function.comp_def, hpair, hx] at h
  rw [hx]
  apply tendsto_nhds_unique h
  simpa only [inner_conj_symm] using (show Tendsto (fun i => conj ⟪f (σ i),x⟫_ℂ) atTop (𝓝 (conj ⟪g,x⟫_ℂ)) from (Complex.continuous_conj.tendsto _).comp (hg x))

/-- The full left symbol differs by one order, uniformly on the tube. -/
theorem ellipticZero {G H : Set (Phase n)} {s : ℝ} {N : ℕ} {B : ℝ → Kernel U}
    {b : ℝ → Phase n → ℝ} (hB : Quantizes s N G B b)
    {z : Phase n} (hz : ConicNeighborhood U z H)
    {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ w ∈ H, 2 ≤ radial w → δ * rho w.2 ^ s ≤ |b 0 w|) :
    KernelEllipticAt s (B 0) z := by
  obtain ⟨p,hp,hr⟩ := hB
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hu := hp.1.1 0 h0
  have hs : IsSymbol U s (p 0) :=
    ⟨U.isOpen, hu.2.1.mono (prod_mono (subset_univ _) Subset.rfl),
      fun _ _ _ α β => by
        obtain ⟨C,hC,h⟩ := hu.2.2 α β
        exact ⟨C,hC,fun x _ => h x (mem_univ x)⟩⟩
  refine ⟨U,p 0,⟨B 0,⟨le_rfl,fun _ => rfl⟩,hs,B 0,(hp.2.2.2 0 h0).2,?_⟩,hs,H,hz,?_⟩
  · rw [sub_self]
    exact ⟨fun _ => 0, contDiffOn_const, fun φ => by simp [kernelPairing]⟩
  obtain ⟨C,_,hC⟩ := hr.2.1 0 0
  refine ⟨δ/2, max 2 (C/(δ/2)), by positivity, by positivity, fun w hw hR => ?_⟩
  have hρ : ‖w.2‖ ≤ rho w.2 := by
    unfold rho
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < rho w.2 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2)
    ((le_max_left _ _).trans (hR.trans hρ))
  have hδ : C / rho w.2 ≤ δ/2 := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < δ/2)).mp ((le_max_right _ _).trans (hR.trans hρ))
  have hz' : coords (0 : MI n) = [] := by simp [coords, List.flatMap_eq_nil_iff]
  have he : ‖p 0 w - (b 0 w : ℂ)‖ ≤ C * rho w.2 ^ (s-1) := by
    simpa [mixed,hz',partials] using hC 0 h0 w
  rw [Real.rpow_sub_one hpos.ne', ← mul_div_assoc, mul_comm C, mul_div_assoc] at he
  have hl := hb w hw ((le_max_left _ _).trans hR)
  have ht' := norm_sub_norm_le (b 0 w : ℂ) (p 0 w)
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at ht'
  linarith [he.trans (mul_le_mul_of_nonneg_left hδ (Real.rpow_nonneg hpos.le s))]

open P102.Specs.U3.TemperedFourier (regularLp_value)

lemma weightZero (f : E n → ℂ) : sobolevWeight 0 f = f := by funext x; simp [sobolevWeight]

theorem localL2 {z : DistributionSpace U}
    (hz : ∃ g : Hilbert n, ∀ φ : TestSpace U, z φ = testPairing g φ) :
    memLocalSobolev 0 z := by
  obtain ⟨g,hg⟩ := hz
  intro χ
  obtain ⟨_,_,T,hT,hF,_,hcont,_⟩ := CompactTransform.localized z χ
  have hχm : MemLp χ ⊤ volume :=
    χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  have hm : MemLp (⇑g * ⇑χ) 2 volume := (Lp.memLp g).mul hχm
  let f : Hilbert n := hm.toLp _
  obtain ⟨hf,G,_,_,_,he,_⟩ := TemperedTransform.l2 f
  have ht : T = regularLp_value f := by
    ext ψ
    rw [hT,hg,(hf ψ).2]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx'
    change g x * (ψ x * χ x) = hm.toLp _ x * ψ x
    rw [hx',Pi.mul_apply]
    ring
  rw [ht,he] at hF
  have hae : localizedFourier z χ =ᵐ[volume] ⇑G := by
    apply ae_eq_of_integral_contDiff_smul_eq hcont.continuous.locallyIntegrable
      ((Lp.memLp G).locallyIntegrable (by norm_num))
    intro b hb hc
    let ψ : SchwartzTests n := (hc.comp_left (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hb)
    have e := (hF ψ).2.symm.trans (((TemperedTransform.l2 G).1 ψ).2)
    change (∫ x, localizedFourier z χ x * (b x : ℂ)) = ∫ x, G x * (b x : ℂ) at e
    simpa only [Complex.real_smul,mul_comm] using e
  have hmem := (Lp.memLp G).ae_eq hae.symm
  simpa [weightZero,euclideanVolume] using hmem

theorem regularL2 {z : DistributionSpace U}
    (hz : ∃ g : Hilbert n, ∀ φ : TestSpace U, z φ = testPairing g φ) :
    sobolevWavefrontSet 0 z = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro q ⟨hx,hξ,bad⟩
  apply bad
  obtain ⟨a,_,W,hw,_,ha⟩ := P102.U4.cutoff n U ⟨{q.1},isCompact_singleton⟩
    (singleton_subset_iff.mpr hx)
  let χ : TestSpace U := TestFunction.postcompCLM Complex.ofRealCLM a
  have hχ : ∀ᶠ y in 𝓝 q.1, χ y = 1 := by
    filter_upwards [W.isOpen.mem_nhds (hw (show q.1 ∈ ({q.1} : Set (E n)) from rfl))] with y hy
    change (a y : ℂ) = 1
    rw [ha y hy,Complex.ofReal_one]
  refine ⟨χ,hχ,{ξ | ξ ≠ 0},⟨isOpen_ne,fun h => h rfl,
    fun _ h _ ht => smul_ne_zero ht.ne' h⟩,hξ,?_⟩
  have hmem : MemLp (localizedFourier z χ) 2 volume := by
    simpa [weightZero,euclideanVolume] using localL2 hz χ
  have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  simpa [weightedSquareFiniteOn,euclideanVolume] using
    (hint.integrableOn (s := {ξ | ξ ≠ 0}))

/-- Integrate the frequency response against a compact localization.
Uniform decay of the response absorbs the polynomial distribution growth. -/
lemma frequencyLimit (w : DistributionSpace U) (h : TestSpace U)
    (a : ℝ → E n → ℂ)
    (hc : ∀ ε ∈ Ioc (0:ℝ) 1, Continuous (a ε))
    (hd : ∀ j : ℕ, ∃ C : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ ξ, ‖a ε ξ‖ * rho ξ ^ j ≤ C)
    (ht : ∀ ξ, Tendsto (fun ε => a ε ξ) (𝓝[>] 0) (𝓝 (a 0 ξ))) :
    Tendsto (fun ε => testPairing (localizedFourier w h) (a ε)) (𝓝[>] 0)
      (𝓝 (testPairing (localizedFourier w h) (a 0))) := by
  obtain ⟨_,_,_,_,_,_,hs,M,hM⟩ := CompactTransform.localized w h
  obtain ⟨B,hB,hb⟩ := hM []
  obtain ⟨C,hC⟩ := hd (M+(n+1))
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  have hi : Integrable (fun x : E n => (B*C) * (rho x ^ (n+1))⁻¹) volume := by
    have hdim : (Module.finrank ℝ (E n) : ℝ) < ((n+1 : ℕ) : ℝ) := by
      simp [E]
    apply (integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim).const_mul (B*C) |>.congr
    filter_upwards with x
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_div_two_eq_sqrt _ (by positivity),
      Real.rpow_natCast]
    rfl
  unfold testPairing euclideanVolume
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact he.mono fun ε hε => (hs.continuous.mul (hc ε hε)).aestronglyMeasurable
  · filter_upwards [he] with ε hε
    filter_upwards with x
    have hp : 0 < rho x := by unfold rho; positivity
    rw [norm_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hx : ‖localizedFourier w h x‖ ≤ B * rho x ^ M := hb x
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      (pow_nonneg hp.le _)).trans
    have hc' := mul_le_mul_of_nonneg_left (hC ε hε x) hB
    rw [pow_add] at hc'
    convert hc' using 1
    ring
  · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (ht x)

/-- Fixed frequency convergence for compactly supported base tests,
including a plane wave times a test. -/
lemma fixedFrequency {s gain : ℝ} {b : ℝ → Phase n → ℝ}
    (hb : Family s gain b) (ξ : E n) (φ : E n → ℂ) (hφ : Integrable φ volume) :
    Tendsto (fun ε => ∫ x, (b ε (x,ξ) : ℂ) * φ x) (𝓝[>] 0)
      (𝓝 (∫ x, (b 0 (x,ξ) : ℂ) * φ x)) := by
  obtain ⟨hs,hbound,_,ht⟩ := hb
  obtain ⟨C,_,hC⟩ := hbound 0 0
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Icc (0:ℝ) 1 :=
    mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (hφ.norm.const_mul (C * rho ξ ^ s)) ?_
  · filter_upwards [he] with ε hε
    exact (Complex.continuous_ofReal.comp ((hs ε hε).continuous.comp
      (continuous_id.prodMk (continuous_const (y := ξ))))).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable
  · filter_upwards [he] with ε hε
    filter_upwards with x
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hz : coords (0 : MI n) = [] := by simp [coords, List.flatMap_eq_nil_iff]
    simpa [mixed,hz,partials] using hC ε hε (x,ξ)
  · filter_upwards with x
    have ht' := (tendstoLocallyUniformlyOn_univ.mpr (ht 0)).tendsto_at (mem_univ (x,ξ))
    have h : Tendsto (fun ε => b ε (x,ξ)) (𝓝[>] 0) (𝓝 (b 0 (x,ξ))) :=
      ((continuousMultilinearCurryFin0 ℝ (Phase n) ℝ).continuous.tendsto _).comp ht'
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul tendsto_const_nhds

open scoped ContDiff
open Bookkeeping
open P102.U4 (coefficientTestProduct testToSchwartz)
open private coord coord_eq norm_eq pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J onto ae_J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open private eval_cont coord_add transferTest from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping

private abbrev Whole (n : ℕ) := TestSpace (⊤ : Opens (E n))
private def allTest (v : TestSpace U) : Whole n :=
  ⟨v,v.contDiff,v.hasCompactSupport,subset_univ _⟩
private def cut (v : TestSpace U) (f : Whole n) : TestSpace U :=
  coefficientTestProduct ⟨f,f.contDiff.contDiffOn⟩ v

private def liftBase (h : TestSpace U) : Sym n := fun z => h z.1
private def complexSym (b : Phase n → ℝ) : Sym n := fun z => b z

private lemma baseSymbol (h : TestSpace U) :
    IsSymbol univ 0 (liftBase h) := by
  have hm : DetectorConstruction.Multiplier (fun _ : E n => (1:ℂ)) :=
    DetectorConstruction.multiplier_of_rays contDiff_const (by intros; rfl)
  have e : DetectorConstruction.full (allTest h) (fun _ => 1) = liftBase h := by
    funext z
    change h z.1 * 1 = _
    rw [mul_one]; rfl
  rw [← e]
  exact DetectorConstruction.full_symbol (allTest h) hm

private lemma baseSupport (h : TestSpace U) :
    CompactComposition.Base (tsupport h) (liftBase h) :=
  fun x hx _ => show h x = 0 from image_eq_zero_of_notMem_tsupport hx

private lemma commonBound {A : Set (Sym n)} {m : ℝ}
    (h : ∀ α β : MI n, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ x ξ,
      ‖mixed α β a (x,ξ)‖ ≤ C * rho ξ ^ (m - degree β)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ z, Bound N C m a z := by
  choose c hc hbd using h
  let t := CompactComposition.indices n (N+1)
  let C := ∑ α ∈ t, ∑ β ∈ t, c α β
  have hp (α) : 0 ≤ ∑ β ∈ t, c α β := Finset.sum_nonneg fun β _ => hc α β
  refine ⟨C,Finset.sum_nonneg fun α _ => hp α,?_⟩
  intro a ha z α β hN
  apply (hbd α β a ha z.1 z.2).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (CompactComposition.rp _).le _)
  have hα : α ∈ t := CompactComposition.index_mem.mpr (by omega)
  have hβ : β ∈ t := CompactComposition.index_mem.mpr (by omega)
  exact (Finset.single_le_sum (f := c α) (fun i _ => hc α i) hβ).trans
    (Finset.single_le_sum (fun i _ => hp i) hα)

private def localizedSymbols (b : ℝ → Phase n → ℝ) (χ : TestSpace U) :=
  (fun ε => liftBase χ * complexSym (b ε)) '' Icc (0:ℝ) 1

private lemma localizedFamily {s gain : ℝ} {b : ℝ → Phase n → ℝ}
    (hb : Family s gain b) (χ : TestSpace U) :
    CompactComposition.Family (tsupport χ) s (localizedSymbols b χ) := by
  have hs (ε) (he : ε ∈ Icc (0:ℝ) 1) : ContDiff ℝ ∞ (complexSym (b ε)) :=
    Complex.ofRealCLM.contDiff.comp (hb.1 ε he)
  have hu : ContDiff ℝ ∞ (liftBase χ) := χ.contDiff.comp contDiff_fst
  refine ⟨χ.hasCompactSupport,?_,?_⟩
  · rintro _ ⟨ε,he,rfl⟩
    refine ⟨hu.mul (hs ε he),fun x hx ξ => ?_⟩
    simp [baseSupport χ x hx]
  intro α β
  let N := degree α + degree β
  have hχ := CompactComposition.singleton_family χ.hasCompactSupport (baseSupport χ) (baseSymbol χ)
  obtain ⟨A,hA,ha⟩ := commonBound hχ.2.2 N
  obtain ⟨B,hB,hb'⟩ := commonBound
    (A := (fun ε => complexSym (b ε)) '' Icc (0:ℝ) 1) (m := s) (by
      intro i j
      obtain ⟨C,hC,h⟩ := hb.2.1 i j
      refine ⟨C,hC,?_⟩
      rintro _ ⟨ε,he,rfl⟩ x ξ
      exact h ε he (x,ξ)) N
  obtain ⟨C,hC,h⟩ := C01_02.product_bounds N A B hA hB
  refine ⟨C,hC,?_⟩
  rintro _ ⟨ε,he,rfl⟩ x ξ
  have hprod := h isOpen_univ (mem_univ x) hu.contDiffOn (hs ε he).contDiffOn
    (ha _ rfl (x,ξ)) (hb' _ ⟨ε,he,rfl⟩ (x,ξ)) α β le_rfl
  simpa only [zero_add] using hprod

private lemma composeFamily {s gain : ℝ} {b : ℝ → Phase n → ℝ}
    (hb : Family s gain b) (χ h : TestSpace U) :
    CompactComposition.Family (tsupport χ) s
      ((fun ε => CompactComposition.composeSymbol (liftBase χ * complexSym (b ε)) (liftBase h))
        '' Icc (0:ℝ) 1) := by
  have h1 := localizedFamily hb χ
  have h2 := CompactComposition.singleton_family h.hasCompactSupport (baseSupport h) (baseSymbol h)
  have hc := CompactComposition.uniformExpansion h1 h2 0
  simp only [add_zero,Nat.cast_zero,sub_zero] at hc
  have mem (ε) (he : ε ∈ Icc (0:ℝ) 1) :
      ∃ a ∈ localizedSymbols b χ, ∃ d ∈ ({liftBase h} : Set (Sym n)),
      CompactComposition.composeSymbol (liftBase χ * complexSym (b ε)) (liftBase h) =
        CompactComposition.composeSymbol a d - CompactComposition.expansion a d 0 := by
    refine ⟨_,⟨ε,he,rfl⟩,_,rfl,?_⟩
    funext z
    simp [CompactComposition.expansion,CompactComposition.indices]
  refine ⟨hc.1,?_,?_⟩
  · rintro _ ⟨ε,he,rfl⟩
    exact hc.2.1 _ (mem ε he)
  intro α β
  obtain ⟨C,hC,hb'⟩ := hc.2.2 α β
  refine ⟨C,hC,?_⟩
  rintro _ ⟨ε,he,rfl⟩
  exact hb' _ (mem ε he)

private lemma symbolAt {s gain : ℝ} {b : ℝ → Phase n → ℝ}
    (hb : Family s gain b) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) :
    IsSymbol U s (complexSym (b ε)) := by
  refine ⟨U.isOpen,(Complex.ofRealCLM.contDiff.comp (hb.1 ε he)).contDiffOn,?_⟩
  intro K _ _ α β
  obtain ⟨C,hC,h⟩ := hb.2.1 α β
  exact ⟨C,hC,fun x _ ξ => h ε he (x,ξ)⟩

private lemma rightAction {s : ℝ} {a : Sym n} {K : Kernel U}
    (ha : IsSymbol U s a) (h : TestSpace U)
    (hk : IsAmplitudeKernel (fun z => a (z.1,z.2.2) * h z.2.1) K)
    (u v : TestSpace U) :
    kernelAction K u v = testPairing (Op a (cut h (allTest u))) v := by
  obtain ⟨L,hL,_⟩ := KernelLimit.distributionLimit (KernelLimit.leftAmplitude ha)
  rw [← KernelLimit.agreement ha hL]
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  apply tendsto_nhds_unique (hk χ hχ (kernelTensor v u))
  apply (hL χ hχ (kernelTensor v (cut h (allTest u)))).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  have eq : cutoffKernel (fun z => a (z.1,z.2.2) * h z.2.1) χ ε z =
      cutoffKernel (KernelLimit.left a) χ ε z * h z.2 := by
    unfold cutoffKernel inverseFourier KernelLimit.left
    rw [mul_assoc _ _ (h z.2),← integral_mul_const]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  change cutoffKernel (KernelLimit.left a) χ ε z * (v z.1 * (u z.2 * h z.2)) =
    cutoffKernel _ χ ε z * (v z.1 * u z.2)
  rw [eq]
  ring

private lemma absorb {θ h : TestSpace U} (ht : ∀ x ∈ tsupport h, ∀ᶠ y in 𝓝 x, θ y = 1)
    (u : Whole n) : cut h (allTest (cut θ u)) = cut h u := by
  ext x
  change u x * θ x * h x = u x * h x
  by_cases hx : x ∈ tsupport h
  · rw [(ht x hx).self_of_nhds,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma transposeSupport {θ h : TestSpace U}
    (ht : ∀ x ∈ tsupport h, ∀ᶠ y in 𝓝 x, θ y = 1)
    {a : Sym n} {w v : TestSpace U}
    (hw : ∀ u : TestSpace U, testPairing w u = testPairing (Op a (cut h (allTest u))) v) :
    cut θ (allTest w) = w := by
  apply DetectorConstruction.test_ext
  intro u
  have e := hw (cut θ (allTest u))
  rw [absorb ht,← hw u] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with x
  change w x * θ x * u x = w x * (u x * θ x)
  ring

private lemma composedPairing {s gain : ℝ} {b : ℝ → Phase n → ℝ}
    (hb : Family s gain b) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1)
    (h χ v : TestSpace U) (hχ : ∀ x ∈ tsupport v, ∀ᶠ y in 𝓝 x, χ y = 1)
    (u : Whole n) :
    testPairing (Op (CompactComposition.composeSymbol
      (liftBase χ * complexSym (b ε)) (liftBase h)) u) v =
    testPairing (Op (complexSym (b ε)) (cut h u)) v := by
  have hf := localizedFamily hb χ
  have hm : liftBase χ * complexSym (b ε) ∈ localizedSymbols b χ := ⟨ε,he,rfl⟩
  obtain ⟨_,_,act⟩ := CompactComposition.exactComposition χ.hasCompactSupport h.hasCompactSupport
    (hf.2.1 _ hm).2 (baseSupport h) (hf.symbol hm) (baseSymbol h)
  have eq : Op (liftBase h) u = ⇑(cut h u) := by
    funext x
    have hi := congrFun (FourierScale.schwartz (n := n)
      (u.hasCompactSupport.toSchwartzMap u.contDiff)).2.2.1 x
    change inverseFourier (fourier u) x = u x at hi
    change inverseFourier (fun ξ => h x * fourier u ξ) x = u x * h x
    rw [← hi]
    unfold inverseFourier
    rw [mul_comm _ (h x),mul_left_comm (h x),← integral_const_mul (h x)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport v
  · rw [← act u x,eq]
    simp only [Pi.mul_apply,liftBase,(hχ x hx).self_of_nhds,one_mul]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hx]

open KernelLimit in
private lemma smoothLimit {s gain : ℝ} {b : ℝ → Phase n → ℝ}
    (hb : CommutatorSymbols.Family s gain b) (u v : TestSpace U) :
    Tendsto (fun ε => testPairing (Op (complexSym (b ε)) u) v) (𝓝[>] 0)
      (𝓝 (testPairing (Op (complexSym (b 0)) u) v)) := by
  let F := fun (ε : ℝ) (z : Phase n) => phaseInput (complexSym (b ε)) u z.1 z.2 * v z.2
  have hi (ε) (he : ε ∈ Icc (0:ℝ) 1) : Integrable (F ε) volume :=
    phase_integrable (symbolAt hb he) u v
  have eq (ε) (he : ε ∈ Icc (0:ℝ) 1) :
      testPairing (Op (complexSym (b ε)) u) v = coeff n * ∫ z, F ε z := by
    erw [integral_prod_symm _ (hi ε he),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [F]
    rw [integral_mul_const,← mul_assoc]
    rfl
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Icc (0:ℝ) 1 :=
    mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self
  rw [eq 0 ⟨le_rfl,zero_le_one⟩]
  suffices Tendsto (fun ε => ∫ z, F ε z) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, F 0 z)) from
    (this.const_mul _).congr' (hev.mono fun ε he => (eq ε he).symm)
  obtain ⟨C,_,hC⟩ := hb.2.1 0 0
  have hφ := v.contDiff.continuous.integrable_of_hasCompactSupport
    (μ := volume) v.hasCompactSupport
  refine tendsto_integral_filter_of_dominated_convergence _
    (hev.mono fun ε he => (hi ε he).aestronglyMeasurable) ?_
    (((rho_pow_integrable s u).const_mul C).mul_prod hφ.norm) ?_
  · filter_upwards [hev] with ε he
    filter_upwards with z
    dsimp only [F]
    rw [norm_mul,norm_phaseInput,← mul_assoc C]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [CompactComposition.mix0,complexSym] using hC ε he (z.2,z.1)
  · filter_upwards with z
    have ht := (tendstoLocallyUniformlyOn_univ.mpr (hb.2.2.2 0)).tendsto_at
      (mem_univ (z.2,z.1))
    have h : Tendsto (fun ε => b ε (z.2,z.1)) (𝓝[>] 0) (𝓝 (b 0 (z.2,z.1))) :=
      ((continuousMultilinearCurryFin0 ℝ (Phase n) ℝ).continuous.tendsto _).comp ht
    exact (tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul tendsto_const_nhds)).mul
        tendsto_const_nhds

private lemma denseInputs (r : ℝ) (g : Hilbert n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : Hilbert n) (u : Whole n), dist g k < δ ∧
      ∀ ψ, (coord r k).val ψ = testPairing u ψ := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hj : DenseRange (@J n r) :=
    hd.comp (onto r).denseRange (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous
  have hs : DenseRange (fun k : Hilbert n => factor n • k) :=
    Function.Surjective.denseRange (fun k => ⟨(factor n)⁻¹ • k,smul_inv_smul₀ (pos n).ne' _⟩)
  obtain ⟨u,hu⟩ := (hs.comp (hj.comp (P102.U4.testToSchwartz_denseRange n ℂ)
    (J r).continuous) (by fun_prop)).exists_dist_lt g hδ
  obtain ⟨t,ht,hr⟩ := SobolevDensity.inclusion n r (testToSchwartz n ℂ u)
  let z : SobolevSpace n r := ⟨t,_,hr⟩
  refine ⟨(coord r).symm z,u,?_,?_⟩
  · have eq : (coord r).symm z = factor n • J r (testToSchwartz n ℂ u) := by
      rw [coord_eq (u := z) hr]
      exact congrArg (fun k : Hilbert n => factor n • k)
        (Lp.ext (hr.1.coeFn_toLp.trans (ae_J _ _).symm))
    rw [eq]
    exact hu
  · rw [Equiv.apply_symm_apply]
    exact ht

private lemma uniformEvaluation {K : Set (E n)} {A : Set (Sym n)} {s : ℝ}
    (hf : CompactComposition.Family K s A) (v : Whole n) (r : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ w : Whole n,
      (∀ u : Whole n, testPairing (Op a u) v = testPairing u w) →
      ∀ g k : Hilbert n, dist g k < δ →
      dist ((coord r g).val (testToSchwartz n ℂ w))
        ((coord r k).val (testToSchwartz n ℂ w)) < ε := by
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n r s K hf.1
  obtain ⟨B,hB,h⟩ := commonBound hf.2.2 N
  obtain ⟨d,hd,hsmall⟩ := (Metric.continuousAt_iff (a := (0 : Hilbert n))).mp
    (eval_cont (r-s) (testToSchwartz n ℂ v) (n := n)).continuousAt
    ε he
  refine ⟨d/(C*B+1),by positivity,?_⟩
  intro a ha w hw g k hg
  obtain ⟨T,add,_,bound,act⟩ := H 0 a (hf.symbol ha) (fun x ξ hx =>
    (hf.2.1 _ ha).2 x (by simpa using hx) ξ)
  have hb := bound B hB (fun x _ ξ => h a ha (x,ξ))
  have tr := transferTest T add (mul_nonneg hC hB) hb v w (fun u y hy => by
    rw [(act u y hy _).2,hy]
    exact hw u)
  have hdiff : (coord r (g-k)).val + (coord r k).val = (coord r g).val := by
    rw [← coord_add, sub_add_cancel]
  have hz : (coord (r-s) (0 : Hilbert n)).val = 0 := by
    have hz' := coord_add (r-s) (0 : Hilbert n) 0
    rw [zero_add] at hz'
    exact (add_left_cancel (show (coord (r-s) (0 : Hilbert n)).val + 0 = _ from
      (add_zero _).trans hz')).symm
  have hs : dist ((coord (r-s)).symm (T (coord r (g-k)))) 0 < d := by
    rw [dist_zero_right,← norm_eq]
    apply (hb _).trans_lt
    rw [norm_eq,Equiv.symm_apply_apply]
    rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hg
    nlinarith [norm_nonneg (g-k)]
  have small := hsmall hs
  simp only [Equiv.apply_symm_apply,hz,tr,zero_apply,dist_zero_right] at small
  rw [dist_eq_norm,← hdiff,add_apply,add_sub_cancel_right]
  exact small

/-- Convergence on distributions via uniform estimates at a fixed negative
Sobolev order. The fixed right cutoff localizes the input independently of ε. -/
theorem distributionLimitOnTests {B : ℝ → Kernel U}
    {s gain : ℝ} {b : ℝ → Phase n → ℝ}
    (hb : Family s gain b) (hamp : ∃ h : TestSpace U, ∀ ε ∈ Icc (0:ℝ) 1,
      IsAmplitudeKernel (fun z => (b ε (z.1,z.2.2) : ℂ) * h z.2.1) (B ε))
    (T₀) (hT₀ : DualAction (B 0) T₀) (w : DistributionSpace U)
    (v : TestSpace U) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝[>] 0))
    (T : ℕ → DistributionSpace U →L[ℂ] DistributionSpace U)
    (hT : ∀ i, DualAction (B (ε i)) (T i)) :
    Tendsto (fun i => T i w v) atTop (𝓝 (T₀ w v)) := by
  obtain ⟨h,hamp⟩ := hamp
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff (U := U) h.hasCompactSupport h.tsupport_subset
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := U) v.hasCompactSupport v.tsupport_subset
  obtain ⟨N,t,ht,hN⟩ := CompactOrder.localized w θ
  let r : ℝ := -(N : ℝ)
  let z : SobolevSpace n r := ⟨t,(hN N le_rfl).2⟩
  let g := (coord r).symm z
  have hg : coord r g = z := Equiv.apply_symm_apply _ _
  apply Metric.tendsto_nhds.mpr
  intro d hd
  obtain ⟨δ,hδ,small⟩ := uniformEvaluation (composeFamily hb χ h) (allTest v) r
    (show 0 < d/3 by positivity)
  obtain ⟨k,u,hk,hu⟩ := denseInputs r g hδ
  let f := fun e => testPairing (Op (complexSym (b e)) (cut h u)) v
  have approx (e : ℝ) (hem : e ∈ Icc (0:ℝ) 1) (P) (hp : DualAction (B e) P) :
      dist (P w v) (f e) < d/3 := by
    obtain ⟨S,hS,hs⟩ := hp
    have pair (a : TestSpace U) :
        testPairing (S v) a = testPairing (Op (complexSym (b e)) (cut h (allTest a))) v :=
      (hS a v).symm.trans (rightAction (symbolAt hb hem) h (hamp e hem) a v)
    have hcut := transposeSupport hθ pair
    have hpair (a : Whole n) :
        testPairing (Op (complexSym (b e)) (cut h a)) v = testPairing a (allTest (S v)) := by
      have eq := pair (cut θ a)
      rw [absorb hθ] at eq
      rw [← eq]
      conv_rhs => rw [← hcut]
      apply integral_congr_ae
      filter_upwards with x
      change S v x * (a x * θ x) = a x * (S v x * θ x)
      ring
    have low := small _ ⟨e,hem,rfl⟩ (allTest (S v))
      (fun a => (composedPairing hb hem h χ v hχ a).trans (hpair a)) g k hk
    rw [hg,hu] at low
    change dist (t _) _ < _ at low
    rw [ht] at low
    change dist (w (cut θ (allTest (S v)))) (testPairing u (allTest (S v))) < _ at low
    rw [hcut,← hpair u] at low
    rw [hs]
    exact low
  have h0 := approx 0 ⟨le_rfl,zero_le_one⟩ T₀ hT₀
  have hf : Tendsto (fun i => f (ε i)) atTop (𝓝 (f 0)) :=
    (smoothLimit hb (cut h u) v).comp he
  filter_upwards [he.eventually (Ioc_mem_nhdsGT zero_lt_one),
    Metric.tendsto_nhds.mp hf (d/3) (by positivity)] with i hi hfi
  have h1 := approx (ε i) ⟨hi.1.le,hi.2⟩ (T i) (hT i)
  change dist (T i w v) (T₀ w v) < d
  rw [dist_comm] at h0
  exact lt_of_le_of_lt (dist_triangle4 (T i w v) (f (ε i)) (f 0) (T₀ w v)) (by linarith)

open JointExpansions.AN19.Composition Adjoint
open private transfer from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

/-- Apply global product quantization to the identity times a proper operator. -/
lemma globalLeft {Q : Kernel U} {s : ℝ} (hq : IsProperPsi s Q) :
    ∃ a, HasLeftSymbol s Q a := by
  have hone := Commutator.constSym U.isOpen 1
  obtain ⟨I,hi,_⟩ := KernelLimit.distributionLimit (U := U) (KernelLimit.leftAmplitude hone)
  have e (u v : TestSpace U) : kernelAction I u v = testPairing u v := by
    rw [KernelLimit.agreement hone hi]
    have hi' : Op (fun _ => 1) u = ⇑u := by
      funext x
      change inverseFourier (fun ξ => 1 * fourier u ξ) x = u x
      simp only [one_mul]
      exact congrFun
        (FourierScale.schwartz (n := n) (u.hasCompactSupport.toSchwartzMap u.contDiff)).2.2.1 x
    rw [hi']
  let idT := ContinuousLinearMap.id ℂ (TestSpace U)
  have hid : Controlled idT := fun C hu hc => ⟨C,hu,hc,fun _ h => h⟩
  have hp : ProperlySupported I := by
    apply proper_of_actions hid hid e
    intro u v
    rw [e]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  obtain ⟨k,hk,hpair,_⟩ := KernelLimit.regular (KernelLimit.leftAmplitude hone) hi
  have hI : IsProperPsi 0 I :=
    ⟨⟨⟨k,hk,hpair⟩,fun _ hx => ⟨U,hx,I,⟨le_rfl,fun _ => rfl⟩,_,
      KernelLimit.leftAmplitude hone,hi⟩⟩,hp⟩
  obtain ⟨P,_,T,_,hT,_⟩ := ProperAction.actions hq
  have prod : ProperCalculus.ProductKernel I Q Q := ⟨P,T,hT,fun u v =>
    (hT.1 u v).trans (e _ _).symm⟩
  obtain ⟨a,ha,h⟩ := global_product_symbol hI hq prod
  rw [zero_add] at ha
  exact ⟨a,ha,Q,h,by rw [sub_self]; exact ⟨0,contDiffOn_const,by simp [kernelPairing]⟩⟩

private lemma asLocal {K : Kernel U} {m : ℝ} {a : Sym n} (h : HasLeftSymbol m K a) :
    HasLocalLeftSymbol U m K a := ⟨K,⟨le_rfl,fun _ => rfl⟩,h⟩

private lemma fromLocal {K : Kernel U} {m : ℝ} {a : Sym n} (h : HasLocalLeftSymbol U m K a) :
    HasLeftSymbol m K a := by
  obtain ⟨L,⟨_,he⟩,hL⟩ := h
  have eq : K = L := ContinuousLinearMap.ext fun φ => he φ
  exact eq.symm ▸ hL

private lemma patchOrder {a : Sym n} {m l : ℝ} (ha : IsSymbol U m a)
    (hl : ∀ x ∈ U, ∃ V : Opens (E n), x ∈ V ∧ IsSymbol V l a) :
    IsSymbol U l a := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro K hK hc α β
  have aux (x : K) : ∃ D : Set (E n), x.val ∈ interior D ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D, ∀ ξ,
        ‖mixed α β a (y,ξ)‖ ≤ C * rho ξ ^ (l - degree β) := by
    obtain ⟨V,hx,hv⟩ := hl x (hK x.property)
    obtain ⟨D,hd,hx',hdv⟩ := exists_compact_between isCompact_singleton V.isOpen
      (singleton_subset_iff.mpr hx)
    exact ⟨D,hx' rfl,hv.2.2 D hdv hd α β⟩
  choose D hD C hC h using aux
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun x => interior (D x)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hD _⟩)
  refine ⟨∑ i ∈ t, C i,Finset.sum_nonneg (fun i _ => hC i),fun x hx ξ => ?_⟩
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact (h i x (interior_subset hx') ξ).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) hi) (Real.rpow_nonneg (CompactComposition.rp ξ).le _))

/-- A complex frequency cutoff is harmless since it is one at infinity. -/
private lemma conjugateDifference {Q : Kernel U} {a : Sym n} {q : Phase n → ℝ}
    (ha : HasLeftSymbol 1 Q a)
    (hlead : ∃ χ, SymbolCutoff χ ∧ Leading 1 Q (fun z => χ z.2 * q z)) :
    IsSymbol U 0 ((fun z => conj (a z)) - a) := by
  obtain ⟨χ,hχ,hq⟩ := hlead
  obtain ⟨R,hR⟩ := hχ.2.2
  apply patchOrder (symbol_sub (conj_symbol ha.1) ha.1)
  intro x hx
  obtain ⟨V,b,hx',hb,_,hrem⟩ := hq x hx
  have hv : V ≤ U := by obtain ⟨_,⟨h,_⟩,_⟩ := hb; exact h
  have he := local_unique ProperCalculus.uniqueSymbol (restrict_local hv (asLocal ha)) hb 0
  rw [sub_self] at hrem
  let p : Sym n := fun z => χ z.2 * q z
  have h : IsSymbol V 0 (a-p) := by
    rw [show a-p = (a-b)+(b-p) by abel]
    exact symbol_add he hrem
  refine ⟨V,hx',transfer V.isOpen ((symbol_sub (conj_symbol (symbol_mono hv ha.1))
    (symbol_mono hv ha.1)).2.1) (symbol_sub (conj_symbol h) h).2.2 R ?_⟩
  intro z hz
  simp [p,hR _ hz]

private lemma scaleLeft {Q : Kernel U} {m : ℝ} {a : Sym n}
    (ha : HasLeftSymbol m Q a) (c : ℂ) :
    HasLeftSymbol m (c • Q) (fun z => c * a z) := by
  obtain ⟨hs,L,hL,k,hk,he⟩ := ha
  refine ⟨symbol_scale hs c,c • L,?_,fun z => c * k z,contDiffOn_const.mul hk,?_⟩
  · intro χ hχ φ
    change Tendsto _ _ (𝓝 (c * L φ))
    apply ((hL χ hχ φ).const_mul c).congr'
    filter_upwards with ε
    unfold kernelPairing
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [← mul_assoc]
    congr 1
    unfold cutoffKernel inverseFourier
    rw [mul_left_comm c,← integral_const_mul c]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  · intro φ
    rw [sub_apply,smul_apply,smul_apply,← smul_sub,← sub_apply,he,smul_eq_mul]
    unfold kernelPairing
    rw [← integral_const_mul]
    simp only [mul_assoc]

private lemma scaleProper {Q : Kernel U} (h : ProperlySupported Q) {c : ℂ} (hc : c ≠ 0) :
    ProperlySupported (c • Q) := by
  have he : kernelSupport (c • Q) = kernelSupport Q := by
    simp [kernelSupport,smul_apply,smul_eq_mul,hc]
  unfold ProperlySupported
  rw [he]
  exact h

private lemma starEval {Q H : Kernel U} (h : StarKernel (fun _ => 1) Q H)
    {φ ψ : KernelTest U} (he : ∀ z ∈ kernelDomain U, ψ z = conj (φ z.swap)) :
    H φ = conj (Q ψ) := by
  obtain ⟨τ,hτ,eq⟩ := h φ
  have et : τ = ψ := by
    ext z
    by_cases hz : z ∈ kernelDomain U
    · simp [hτ z hz,he z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (τ.tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (fun h => hz (ψ.tsupport_subset h))]
  rw [eq,et]

private lemma adjointCorrection {Q H : Kernel U} (h : StarKernel (fun _ => 1) Q H) :
    StarKernel (fun _ => 1) ((-Complex.I) • (H-Q)) ((-Complex.I) • (H-Q)) := by
  intro φ
  obtain ⟨ψ,hψ,eq⟩ := h φ
  have he : ∀ z ∈ kernelDomain U, φ z = conj (ψ z.swap) := by
    intro z hz
    simp [hψ z.swap ⟨hz.2,hz.1⟩]
  refine ⟨ψ,hψ,?_⟩
  simp only [smul_apply,smul_eq_mul,sub_apply,eq,starEval h he,map_mul,map_neg,map_sub,
    Complex.conj_I,starRingEnd_self_apply]
  ring

private lemma realRepresentative {Q : Kernel U} {a : Sym n}
    (hp : ProperlySupported Q) (ha : HasLeftSymbol 0 Q a)
    (hself : StarKernel (fun _ => 1) Q Q) :
    ∃ c : Phase n → ℝ, IsSymbol U 0 (complexSym c) ∧ Leading 0 Q (complexSym c) := by
  obtain ⟨H,b,_,_,⟨hh,_,hb,_,_,hr⟩,_⟩ := Adjoint.euclidean hp ha
  have eq : H = Q := by
    apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨ψ,hψ,he⟩ := hh φ
    exact he.trans (starEval hself (ψ := ψ) (by simpa using hψ)).symm
  subst H
  have diff := local_unique ProperCalculus.uniqueSymbol (asLocal ha) (asLocal hb) (0-1)
  have hs := symbol_add diff hr
  rw [sub_add_sub_cancel] at hs
  let c : Phase n → ℝ := fun z => (a z).re
  have h1 : complexSym c = fun z => (2:ℂ)⁻¹ * (a + (fun z => conj (a z))) z := by
    funext z
    simp only [complexSym,c,Pi.add_apply,Complex.add_conj]
    push_cast
    ring
  have h2 : a - complexSym c = fun z => (2:ℂ)⁻¹ * (a - (fun z => conj (a z))) z := by
    rw [h1]
    funext z
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have hc : IsSymbol U 0 (complexSym c) := by
    rw [h1]
    exact symbol_scale (symbol_add ha.1 (conj_symbol ha.1)) _
  exact ⟨c,hc,fun _ hx => ⟨U,a,hx,asLocal ha,hc,by rw [h2]; exact symbol_scale hs _⟩⟩

theorem prepareInput {Q : Kernel U} {q : Phase n → ℝ}
    (hp : IsProperPsi 1 Q) (hq : RealHomogeneousOn (puncturedChart U) 1 q)
    (hl : ∃ χ, SymbolCutoff χ ∧ Leading 1 Q (fun z => χ z.2 * q z)) :
    ∃ Qstar c μ, Input Q Qstar q c μ := by
  obtain ⟨a,ha⟩ := globalLeft hp
  obtain ⟨H,b,_,_,⟨hh,hH,hb,_,_,hr⟩,_⟩ := Adjoint.euclidean hp.2 ha
  rw [sub_self] at hr
  have hd := symbol_add hr (conjugateDifference ha hl)
  rw [sub_add_sub_cancel] at hd
  have hD := fromLocal (Commutator.localDifference (asLocal hb) (asLocal ha) hd)
  obtain ⟨c,hc,hc'⟩ := realRepresentative
    (scaleProper (Commutator.properSub hH hp.2) (neg_ne_zero.mpr Complex.I_ne_zero))
    (scaleLeft hD _) (adjointCorrection hh)
  exact ⟨H,c,fun _ => 1,⟨contDiffOn_const,fun _ _ => one_pos⟩,hp,hh,hq,hl,hc,hc'⟩

/-- With just the positive commutator bound, obtain a single proper compactly
supported operator elliptic on the whole tube whose output belongs to L². -/
theorem ellipticTube (bound : CommutatorBound.Expected.bound) :
  ∀ {n : ℕ} {U : Opens (E n)} {Q : Kernel U} {q : Phase n → ℝ}
    {W : Set (Phase n)} {V I : Set (Box n)} {F : Phase n → Box n}
    {u v : ℝ} {y : Trans n},
    IsProperPsi 1 Q → RealHomogeneousOn (puncturedChart U) 1 q →
    (∃ χ, SymbolCutoff χ ∧ CommutatorSquare.Leading 1 Q (fun z => χ z.2 * q z)) →
    HamiltonFlowBox U q W V F →
    u ≤ v → (∀ t ∈ Icc u v, (t,y) ∈ V) → IsOpen I → (u,y) ∈ I →
    ∀ T, DualAction Q T → ∀ (s : ℝ) (w : DistributionSpace U),
    microlocallySobolevOn s (T w) W → microlocallySobolevOn (s-1/2) w W →
    microlocallySobolevOn s w (W ∩ F ⁻¹' I) →
    ∃ (l r : ℝ) (D : Set (Trans n)), l < u ∧ v < r ∧ IsOpen D ∧ y ∈ D ∧
      Ioo l r ×ˢ D ⊆ V ∧
      ∃ (P : Kernel U) (A : DistributionSpace U →L[ℂ] DistributionSpace U),
        IsProperPsi s P ∧ IsCompact (kernelSupport P) ∧ DualAction P A ∧
        (∃ g : Hilbert n, ∀ φ : TestSpace U, A w φ = testPairing g φ) ∧
        ∀ z ∈ W ∩ F ⁻¹' (Ioo l r ×ˢ D), KernelEllipticAt s P z := by
  intro n U Q q W V I F u v y hQ hq hlead hbox huv hseg hi hy T hT s w hf hw hin
  obtain ⟨Qstar,c,μ,hinput⟩ := prepareInput hQ hq hlead
  obtain ⟨N,k,L,a,b,d,e,hsym,A,B,D,Err,R,S,_,hB,_,_,_,_,hamp,_,hL2⟩ :=
    bound hinput hbox huv hseg hi hy T hT s w hf hw hin
  obtain ⟨hk,_,_,hfamily,_,_,_,δ,hd,hb⟩ := hsym
  obtain ⟨hl,hu,hv,hr,ho,hy',hone,_,hsub,_⟩ := hk
  let J := Ioo k.stop k.start ×ˢ k.small
  let H := W ∩ F ⁻¹' J
  have hsub' : J ⊆ V := by
    intro x hx
    exact hsub ⟨⟨(hl.trans hx.1.1).le,(hx.1.2.trans hr).le⟩,
      subset_tsupport k.side (show k.side x.2 ≠ 0 by rw [hone _ hx.2]; exact one_ne_zero)⟩
  have hcone : OpenCone U H := by
    obtain ⟨⟨hop,hpun,hscale⟩,_,_,hF,_,hdeg,_⟩ := hbox
    refine ⟨hF.continuousOn.isOpen_inter_preimage hop (isOpen_Ioo.prod ho), fun z hz =>
      ⟨(hpun hz.1).1,(hpun hz.1).2,fun r hr' => ⟨hscale z hz.1 r hr',?_⟩⟩⟩
    change F (z.1,r • z.2) ∈ J
    rw [hdeg z hz.1 r hr']
    exact hz.2
  have hp : IsProperPsi s (B 0) := by
    obtain ⟨p,hp,_⟩ := hB
    exact (hp.2.2.2 0 ⟨le_rfl,zero_le_one⟩).1
  obtain ⟨T₀,hT₀⟩ := (LocalMapping.mapping hp).1
  refine ⟨k.stop,k.start,k.small,hu,hv,ho,hy',hsub',B 0,T₀,hp,?_,hT₀,
    identifyLimit hL2 (distributionLimitOnTests hfamily hamp T₀ hT₀ w),?_⟩
  · obtain ⟨p,hp',_⟩ := hB
    obtain ⟨C,hU,hC,hs⟩ := hp'.2.1.1
    have hsub := (hs 0 ⟨le_rfl,zero_le_one⟩).1
    have eq : kernelSupport (B 0) ∩ Prod.fst ⁻¹' C = kernelSupport (B 0) :=
      inter_eq_self_of_subset_left (fun _ hz => (hsub hz).1)
    rw [← eq]
    exact (hp.2 C hU hC).1
  · intro z hz
    exact ellipticZero hB ⟨hcone,hz⟩ hd (fun x hx => hb x hx.1 hx.2)

/-- Only the scalar, compactly supported, L²-output case is needed. -/
def EllipticL2 : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {P : Kernel U} {A} {s : ℝ} {w : DistributionSpace U},
    IsProperPsi s P → IsCompact (kernelSupport P) → DualAction P A →
    (∃ g : Hilbert n, ∀ φ : TestSpace U, A w φ = testPairing g φ) →
    ∀ z ∈ puncturedChart U, KernelEllipticAt s P z → sobolevRegularAt s w z

theorem ellipticL2_of_wavefront (act : OperatorAction.Expected.wavefront) : EllipticL2 := by
  intro n U P A s w hp _ hA hout z hz hell
  by_contra bad
  have hm := (((act hp).2 A hA s w).2.2 z hell).1.mpr ⟨hz.1,hz.2,bad⟩
  rw [sub_self,regularL2 hout] at hm
  exact hm

theorem propagate_of_ellipticL2 (bound : CommutatorBound.Expected.bound)
    (ell : EllipticL2) : Expected.propagate := by
  intro n U Q q W V I F u v y hQ hq hlead hbox huv hseg hi hy T hT s w hf hw hin
  obtain ⟨l,r,D,hl,hr,ho,hy',hsub,P,A,hp,hc,hA,hout,hell⟩ :=
    ellipticTube bound hQ hq hlead hbox huv hseg hi hy T hT s w hf hw hin
  have hfull : microlocallySobolevOn s w (W ∩ F ⁻¹' (Ioo l r ×ˢ D)) :=
    fun z hz => ell hp hc hA hout z (hbox.1.2.1 hz.1) (hell z hz)
  refine ⟨?_,l,r,D,hl,hr,ho,hy',hsub,hfull⟩
  intro z hz
  apply hfull z
  exact ⟨hz.1,⟨hl.trans_le hz.2.1.1, lt_of_le_of_lt hz.2.1.2 hr⟩,
    (show (F z).2 = y from hz.2.2).symm ▸ hy'⟩

theorem reducePropagation (bound : CommutatorBound.Expected.bound)
    (act : OperatorAction.Expected.wavefront) : Expected.propagate :=
  propagate_of_ellipticL2 bound (ellipticL2_of_wavefront act)

namespace Scalar
open BundleCalculus MicrolocalInverse
variable [hU : Nonempty ↥U]

def chart (U : Opens (E n)) [h : Nonempty ↥U] : OpenPartialHomeomorph ↥U (E n) where
  toFun := Subtype.val
  invFun := (U.openPartialHomeomorphSubtypeCoe h).symm
  source := univ
  target := U
  map_source' := fun x _ => x.property
  map_target' := fun _ _ => trivial
  left_inv' := fun _ hx => (U.openPartialHomeomorphSubtypeCoe h).left_inv hx
  right_inv' := fun _ hx => (U.openPartialHomeomorphSubtypeCoe h).right_inv (by simpa using hx)
  open_source := isOpen_univ
  open_target := U.isOpen
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by simpa using (U.openPartialHomeomorphSubtypeCoe h).continuousOn_symm

abbrev atlas (U : Opens (E n)) [Nonempty ↥U] : SmoothAtlas n where
  Base := ↥U
  Index := Unit
  chart := fun _ => chart U
  cover := fun _ => ⟨(),trivial⟩
  smooth := fun _ _ => contDiffOn_id.congr fun _ hx => (chart U).right_inv hx.1

def line (U : Opens (E n)) [Nonempty ↥U] : FrameBundle (atlas U) 1 where
  S := fun _ _ _ => 1
  smooth := fun _ _ _ _ => contDiffOn_const
  unit := fun _ _ _ => rfl
  cocycle := fun _ _ _ _ _ _ => one_mul _

theorem tr {x : E n} (hx : x ∈ U) : transition (atlas U) () () x = x :=
  (chart U).right_inv hx

theorem derivTr {x : E n} (hx : x ∈ U) :
    fderiv ℝ (transition (atlas U) () ()) x = ContinuousLinearMap.id ℝ _ := by
  have h : transition (atlas U) () () =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy => tr hy
  rw [h.fderiv_eq, fderiv_id]

abbrev BK (U : Opens (E n)) [Nonempty ↥U] := BundleKernel (line U) (line U)

def lift (K : Kernel U) : BK U where
  val := fun _ _ _ _ => K
  glue := by
    classical
    intro i j k l a b φ hs
    change Unit at i j k l
    cases i; cases j; cases k; cases l
    refine ⟨fun _ _ => φ,?_,by simp⟩
    intro c d
    fin_cases a; fin_cases b; fin_cases c; fin_cases d
    funext z
    rw [indicator_apply]
    split
    · next hz =>
        have hx : z.1 ∈ U := hz.1.1
        have hy : z.2 ∈ U := hz.2.1
        simp [absJacobian,derivTr hx,tr hx,tr hy,line]
    · next hz => exact image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))

def lower (K : BK U) : Kernel U := K.val () () 0 0

def point (z : E n × E n) (hz : z ∈ puncturedChart U) : PuncturedCotangent (atlas U) :=
  ⟨⟨⟨z.1,hz.1⟩,⟨fun _ _ => z.2,by
    intro i j _ _
    change Unit at i j
    cases i; cases j
    change z.2 = ContinuousLinearMap.adjoint
      (fderiv ℝ (transition (atlas U) () ()) (transition (atlas U) () () z.1)) z.2
    rw [tr hz.1,derivTr hz.1]
    rw [ContinuousLinearMap.adjoint_id]; rfl⟩⟩,fun _ _ => hz.2⟩

theorem elliptic {K : Kernel U} {m : ℝ} {z : E n × E n} (hz : z ∈ puncturedChart U)
    (he : KernelEllipticAt m K z) : BundleEllipticAt m (lift K) (point z hz) := by
  obtain ⟨V,a,ha,hG,G,hg,c,R,hc,hR,h⟩ := he
  have hv : V ≤ U := by obtain ⟨_,⟨hv,_⟩,_⟩ := ha; exact hv
  refine ⟨(), trivial,V,fun x _ _ => a x,hv,fun _ _ => ha,fun _ _ => hG,
    G,hg,c,R,hc,hR,?_⟩
  intro w hw hr v hv
  have e : Matrix.toEuclideanLin (fun (_ _ : Fin 1) => a w) v = a w • v := by
    ext i
    fin_cases i
    change Matrix.mulVec (fun (_ _ : Fin 1) => a w) v.ofLp 0 = _
    simp [Matrix.mulVec, dotProduct]
  rw [e,norm_smul,hv,mul_one]
  exact h w hw hr

def incl (U : Opens (E n)) : ↥U × ↥U → E n × E n := Prod.map Subtype.val Subtype.val

theorem support (K : BK U) :
    incl U '' bundleKernelSupport K = kernelSupport (lower K) := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    refine ⟨⟨x.property,y.property⟩,?_⟩
    intro he
    obtain ⟨W,⟨ho,hs,hv⟩,hz⟩ := mem_sUnion.mp he
    apply h
    refine ⟨(),(),W,trivial,trivial,ho,hz,hs,?_⟩
    intro i j
    fin_cases i; fin_cases j
    exact hv
  · rintro ⟨hz,h⟩
    refine ⟨(⟨z.1,hz.1⟩,⟨z.2,hz.2⟩),?_,rfl⟩
    rintro ⟨i,j,W,_,_,ho,hz,hs,hv⟩
    change Unit at i j
    cases i; cases j
    exact h (mem_sUnion.mpr ⟨W,⟨ho,hs,hv 0 0⟩,hz⟩)

theorem compactProj (K : BK U) (p : ↥U × ↥U → ↥U) (q : E n × E n → E n)
    (he : ∀ z, q (incl U z) = (p z).val) (C : Set ↥U) :
    IsCompact (bundleKernelSupport K ∩ p ⁻¹' C) ↔
      IsCompact (kernelSupport (lower K) ∩ q ⁻¹' (Subtype.val '' C)) := by
  have hi : IsEmbedding (incl U) := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have eq : p ⁻¹' C = incl U ⁻¹' (q ⁻¹' (Subtype.val '' C)) := by
    ext z
    simp [he, Subtype.val_injective.eq_iff]
  rw [hi.isCompact_iff,eq,image_inter_preimage,support]

theorem proper (K : BK U) :
    BundleProperlySupported K ↔ ProperlySupported (lower K) := by
  constructor
  · intro h C hu hc
    let D : Set ↥U := Subtype.val ⁻¹' C
    have eq : Subtype.val '' D = C := by
      exact image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hu)
    have hd : IsCompact D := IsEmbedding.subtypeVal.isCompact_iff.mpr (eq.symm ▸ hc)
    have a := (compactProj K Prod.fst Prod.fst (fun _ => rfl) D).mp (h.1 D hd)
    have b := (compactProj K Prod.snd Prod.snd (fun _ => rfl) D).mp (h.2 D hd)
    rw [eq] at a b
    exact ⟨a,b⟩
  · intro h
    have hc (C : Set ↥U) (hC : IsCompact C) :=
      h (Subtype.val '' C) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
        (hC.image continuous_subtype_val)
    exact ⟨fun C hC => (compactProj K Prod.fst Prod.fst (fun _ => rfl) C).mpr (hc C hC).1,
      fun C hC => (compactProj K Prod.snd Prod.snd (fun _ => rfl) C).mpr (hc C hC).2⟩

theorem liftProper {K : Kernel U} {m : ℝ} (h : IsProperPsi m K) : Proper m (lift K) := by
  refine ⟨(proper _).mpr h.2,?_,fun _ _ _ => h.1⟩
  intro i j a b W
  change Unit at i j
  cases i; cases j
  obtain ⟨f,hf,hk⟩ := h.1.1
  have hw : W ⊆ {z : E n × E n | z ∈ kernelDomain U ∧ z.1 ≠ z.2} :=
    fun _ hz => ⟨hz.1,fun e => hz.2 (congrArg (chart U).symm e)⟩
  exact ⟨f,hf.mono hw,fun φ hφ => hk φ (hφ.trans hw)⟩

theorem coord_inj :
    Function.Injective (fun p : PuncturedCotangent (atlas U) =>
      ((p.val.1 : E n),p.val.2.coord () trivial)) := by
  rintro ⟨⟨x,⟨a,ha⟩⟩,hx⟩ ⟨⟨y,⟨b,hb⟩⟩,hy⟩ h
  have e : x = y := Subtype.ext (congrArg Prod.fst h)
  subst y
  have e : a = b := by
    funext i hi
    cases i
    exact congrArg Prod.snd h
  subst b
  rfl

theorem micro {K : Kernel U} {G : Set (PuncturedCotangent (atlas U))}
    (h : kernelMicrosupport K ⊆ coneChart (atlas U) G ()) :
    bundleMicrosupport (lift K) ⊆ G := by
  intro p hp
  obtain ⟨q,hq,_,e⟩ := h (show ((p.val.1 : E n),p.val.2.coord () trivial) ∈
    kernelMicrosupport K from ⟨p.val.1.property,p.property () trivial,
      fun hr => hp ⟨(),trivial,fun _ _ => hr⟩⟩)
  exact (coord_inj (U := U) (a₁ := p) (a₂ := q) e).symm ▸ hq

theorem compTest (u : TestSpace U) :
    (fun x => components (line U) () () (fun _ => u) x 0) = u := by
  funext x
  by_cases hx : x ∈ U
  · unfold components
    rw [indicator_of_mem (show x ∈ overlap (atlas U) () () from ⟨hx,trivial⟩)]
    simp [line,tr hx]
    rfl
  · unfold components
    rw [indicator_of_notMem (show x ∉ overlap (atlas U) () () from fun h => hx h.1),
      image_eq_zero_of_notMem_tsupport (fun h => hx (u.tsupport_subset h))]
    rfl

theorem action (K : BK U) (u v : Fin 1 → TestSpace U) :
    bundleKernelAction K () () u v = kernelAction (lower K) (u 0) (v 0) := by
  simp [bundleKernelAction,kernelAction,lower]
  rfl

theorem product (K L M : BK U) (h : Product K L M) (u w : TestSpace U)
    (hw : ∀ v, kernelAction (lower L) u v = testPairing w v) (v : TestSpace U) :
    kernelAction (lower M) u v = kernelAction (lower K) w v := by
  have ho : Output L () (fun _ => u) 1 (fun _ => ()) (fun _ _ => w) := by
    intro i t
    cases i
    refine (action L (fun _ => u) t).trans ((hw (t 0)).trans ?_)
    simp only [Fin.sum_univ_one]
    exact congrArg (fun f => testPairing f (t 0)) (compTest w).symm
  have he := (h () (fun _ => u)).2 _ _ _ ho () (fun _ => v)
  simpa only [action,Fin.sum_univ_one] using he

open private pairCLM pair_apply pair_comm pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open JointExpansions.AN19.Composition

omit hU in
theorem subControlled {T S : TestSpace U →L[ℂ] TestSpace U}
    (ht : Controlled T) (hs : Controlled S) : Controlled (T - S) := by
  intro C hu hc
  obtain ⟨D,hd,cd,d⟩ := ht C hu hc
  obtain ⟨F,hf,cf,f⟩ := hs C hu hc
  refine ⟨D ∪ F, union_subset hd hf, cd.union cf,fun u h => closure_minimal ?_
    (cd.union cf).isClosed⟩
  intro x hx
  by_contra hh
  have a := image_eq_zero_of_notMem_tsupport (f := ⇑(T u)) (x := x)
    (fun he => hh (.inl (d u h he)))
  have b := image_eq_zero_of_notMem_tsupport (f := ⇑(S u)) (x := x)
    (fun he => hh (.inr (f u h he)))
  apply hx
  change T u x - S u x = 0
  rw [a,b,sub_zero]

omit hU in
theorem both {m : ℝ} {K : Kernel U} {A} (hp : IsProperPsi m K) (ha : DualAction K A) :
    ∃ T S : TestSpace U →L[ℂ] TestSpace U, Controlled T ∧ Controlled S ∧
      (∀ u v, kernelAction K u v = testPairing (T u) v) ∧
      (∀ u v, kernelAction K u v = testPairing (S v) u) ∧ ∀ w v, A w v = w (S v) := by
  obtain ⟨_,_,T,S,ht,hs,_⟩ := ProperAction.actions hp
  obtain ⟨S',hs',h⟩ := ha
  have eq (v) : S' v = S v := by
    apply pair_ext
    intro u
    rw [pair_apply,pair_apply,← hs']
    exact hs.1 v u
  exact ⟨T,S,ht.2.2,hs.2.2,ht.1,fun u v => hs.1 v u,fun w v => by rw [h,eq]⟩

omit hU in
theorem pairSub (u v w : TestSpace U) :
    testPairing (u-v : TestSpace U) w = testPairing u w - testPairing v w := by
  rw [← pair_apply,map_sub,pair_apply,pair_apply]

omit hU in
theorem pairSwap (u v : TestSpace U) : testPairing u v = testPairing v u :=
  by simp only [testPairing,mul_comm]

theorem scalarInverse (inv : MicrolocalInverse.Expected.twoSided)
    {m : ℝ} {P : Kernel U} {A} (hp : IsProperPsi m P) (ha : DualAction P A)
    {z : E n × E n} (hz : z ∈ puncturedChart U) (he : KernelEllipticAt m P z) :
    ∃ G, ConicNeighborhood U z G ∧ ∃ B : Kernel U, IsProperPsi (-m) B ∧
      ∀ {AB}, DualAction B AB → ∀ {D : Kernel U} {AD}, IsProperPsi 0 D →
      DualAction D AD → kernelMicrosupport D ⊆ G →
      ∃ L : Kernel U, IsSmoothingKernel L ∧ ProperlySupported L ∧
        DualAction L (AD.comp (AB.comp A) - AD) := by
  obtain ⟨G,hg,hz',B,hb,_,R,_,⟨M,hm,er⟩,_,_,sm,_⟩ :=
    inv (liftProper hp) (elliptic hz he)
  have hb' : IsProperPsi (-m) (lower B) := ⟨hb.2.2 () 0 0,(proper B).mp hb.1⟩
  refine ⟨coneChart (atlas U) G (),⟨hg (),point z hz,hz',trivial,rfl⟩,lower B,hb',?_⟩
  intro AB hab D AD hd had hsub
  obtain ⟨L,hl,hsm⟩ := (sm (F := line U) (l := 0)).1 (lift D) (liftProper hd) (micro hsub)
  obtain ⟨T,S,ct,cs,ht,hs,ea⟩ := both hp ha
  obtain ⟨F,H,cf,ch,hf,hh,eb⟩ := both hb' hab
  obtain ⟨J,I,cj,ci,hj,hi,ed⟩ := both hd had
  have eR (u v : TestSpace U) :
      kernelAction (lower R) u v = testPairing (F (T u) - u : TestSpace U) v := by
    have e := er () () (fun _ => u) (fun _ => v)
    rw [action,action,Fin.sum_univ_one,compTest] at e
    rw [e,product _ _ _ hm u (T u) (ht u),hf,pairSub]
    rfl
  have eL (u v : TestSpace U) :
      kernelAction (lower L) u v = kernelAction D (F (T u) - u) v :=
    product _ _ _ hl u _ (eR u) v
  let X := S.comp (H.comp I) - I
  have ex (u v : TestSpace U) : kernelAction (lower L) u v = testPairing (X v) u := by
    rw [eL,hi,pairSwap,pairSub,← hf,hh,pairSwap (H _),← ht,hs,pairSwap u]
    exact (pairSub _ _ _).symm
  refine ⟨lower L,hsm.2 () 0 0,proper_of_actions
    (controlled_comp cj (subControlled (controlled_comp cf ct)
      (show Controlled (ContinuousLinearMap.id ℂ (TestSpace U)) from
        fun C hu hc => ⟨C,hu,hc,fun _ h => h⟩)))
    (subControlled (controlled_comp cs (controlled_comp ch ci)) ci)
    (fun u v => (eL u v).trans (hj _ _)) ex,X,ex,?_⟩
  intro w v
  change AD (AB (A w)) v - AD w v = w (S (H (I v)) - I v)
  rw [ed,ed,eb,ea,map_sub]
end Scalar

open P102.Specs.U3.TemperedFourier (Induces)
open private transposed extension from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping

theorem inducedMem {s : ℝ} {t : Tempered n} (ht : memSobolev s t)
    {f : E n → ℂ} (hf : Induces (fourierDual t) f) (hc : Continuous f) :
    MemLp (sobolevWeight s f) 2 (euclideanVolume n) := by
  obtain ⟨g,hg,he⟩ := ht
  have hl : LocallyIntegrable g volume := by
    apply locallyIntegrable_iff.mpr
    intro D hD
    obtain ⟨b,hb⟩ := ProperAction.compact_cutoff (U := ⊤) hD (Set.subset_univ _)
    apply (he (testToSchwartz n ℂ b)).1.integrableOn.congr_fun _ hD.measurableSet
    intro x hx
    change g x * b x = g x
    rw [(hb x hx).self_of_nhds,mul_one]
  have eq : g =ᵐ[volume] f := by
    apply ae_eq_of_integral_contDiff_smul_eq hl hc.locallyIntegrable
    intro a ha h
    let φ : SchwartzTests n := (h.comp_left (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ha)
    have e := (he φ).2.symm.trans (hf φ).2
    change (∫ x, g x * (a x : ℂ)) = ∫ x, f x * (a x : ℂ) at e
    simpa only [Complex.real_smul,mul_comm] using e
  apply hg.ae_eq
  filter_upwards [eq] with x hx
  simp [sobolevWeight,hx]

theorem smoothOutput {K : Kernel U} {A} (hk : IsSmoothingKernel K)
    (hp : ProperlySupported K) (ha : DualAction K A) (w : DistributionSpace U) (s : ℝ) :
    memLocalSobolev s (A w) := by
  intro χ
  let D := Prod.snd '' (kernelSupport K ∩ Prod.fst ⁻¹' tsupport χ)
  have hc : IsCompact D := (hp _ χ.tsupport_subset χ.hasCompactSupport).1.image continuous_snd
  have hu : D ⊆ U := by rintro _ ⟨z,hz,rfl⟩; exact hz.1.1.2
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff hc hu
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff (U := U) ψ.hasCompactSupport ψ.tsupport_subset
  obtain ⟨N,t,hit,ht⟩ := CompactOrder.localized w θ
  let r := -(N : ℝ)
  let m := r-s
  let z : SobolevSpace n r := ⟨t,(ht N le_rfl).2⟩
  obtain ⟨p,L,hp',hL,e⟩ := ProperAction.local_rectangle
    (ProperCalculus.psi_of_smooth hk m) χ ψ
  obtain ⟨a,ha',hs,act⟩ := ProperAction.localized_amplitude hp' hL χ ψ
  have he : Exact K χ ψ m a := ⟨ha',hs,fun u v => (e u v).1.trans (act u v)⟩
  obtain ⟨k,C,hC,H⟩ := WeightedMapping.mapping n r m (tsupport χ) χ.hasCompactSupport
  obtain ⟨B,hB,hb⟩ := C01_02.finite_bounds (ha'.2.2 _ (subset_univ _) χ.hasCompactSupport) k
  obtain ⟨T,add,_,bound,hop⟩ := H 0 a ha' (fun x ξ hx => hs x (by simpa using hx) ξ)
  obtain ⟨S,hS,hA⟩ := ha
  obtain ⟨q,hoq,hfq⟩ := extension (A w) χ
  have eq : (T z).val = q := by
    apply ContinuousLinearMap.ext
    intro φ
    refine congrFun ?_ φ
    apply (P102.U4.testToSchwartz_denseRange n ℂ).equalizer (T z).val.continuous q.continuous
    funext v
    obtain ⟨g,hg,hh⟩ := transposed (χ := χ) (fun y hy hx =>
      hψ _ ⟨y,⟨hy,hx⟩,rfl⟩) hθ hS he v
    have tr := transferTest T add (mul_nonneg hC hB)
      (bound B hB (by simpa only [sub_zero] using hb)) v g
      (fun u y hy => ((hop u y hy _).2.trans ((hh u).trans (hy (testToSchwartz n ℂ g)).symm))) z
    simp only [Function.comp_apply,hoq,hA,← hg,tr]
    exact hit _
  rw [← eq] at hfq
  obtain ⟨_,_,_,_,_,_,hcont,_⟩ := CompactTransform.localized (A w) χ
  have hm := inducedMem (T z).property hfq hcont.continuous
  rwa [show r - m = s by unfold m; ring] at hm

theorem detectorOutput (inv : MicrolocalInverse.Expected.twoSided)
    {s : ℝ} {P : Kernel U} {A} {w : DistributionSpace U}
    (hp : IsProperPsi s P) (ha : DualAction P A)
    (hout : ∃ g : Hilbert n, ∀ φ : TestSpace U, A w φ = testPairing g φ)
    {z : E n × E n} (hz : z ∈ puncturedChart U) (he : KernelEllipticAt s P z) :
    ∃ G, ConicNeighborhood U z G ∧
      ∀ {D : Kernel U} {AD}, IsProperPsi 0 D → DualAction D AD →
        kernelMicrosupport D ⊆ G → memLocalSobolev s (AD w) := by
  let _ : Nonempty ↥U := ⟨⟨z.1,hz.1⟩⟩
  obtain ⟨G,hg,B,hb,h⟩ := Scalar.scalarInverse inv hp ha hz he
  obtain ⟨AB,hab⟩ := (LocalMapping.mapping hb).1
  have hu := ((LocalMapping.mapping hb).2 AB hab).1 0 _ (localL2 hout)
  rw [zero_sub,neg_neg] at hu
  refine ⟨G,hg,?_⟩
  intro D AD hd had hm
  obtain ⟨K,hk,hp',ha'⟩ := h hab hd had hm
  have hv := ((LocalMapping.mapping hd).2 AD had).1 s _ hu
  rw [sub_zero] at hv
  intro χ
  have hsub := (hv χ).sub (smoothOutput hk hp' ha' w s χ)
  have e : AD (AB (A w)) - (AD.comp (AB.comp A) - AD) w = AD w :=
    sub_sub_cancel _ _
  rw [← e]
  convert hsub using 1
  funext ξ
  exact smul_sub _ _ _

namespace InnerCut
open DetectorConstruction KernelLimit CompactSymbolTransform AmplitudeReduction
open private local_partials from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
variable {γ : E n → ℂ}

theorem compactSymbol {p : Amplitude n} {X Y : Set (E n)}
    (hx : IsCompact X) (hy : IsCompact Y) (hp : Supported X Y 0 p)
    {K : Kernel U} (hk : IsAmplitudeKernel p K) :
    HasLocalLeftSymbol U 0 K (symbol p) := by
  obtain ⟨_,_,ha,_,act⟩ := reduction hx hy hp
  have hu : IsSymbol U 0 (symbol p) :=
    ⟨U.isOpen,ha.2.1.mono (prod_mono (subset_univ _) (Subset.refl _)),
      fun C _ => ha.2.2 C (subset_univ _)⟩
  obtain ⟨Q,hq,_⟩ := distributionLimit (U := ⊤) hp.1
  obtain ⟨L,hl,_⟩ := distributionLimit (U := U) (leftAmplitude hu)
  have eq : K = L := by
    apply Composition.kernel_ext
    intro u v
    rw [agreement hu hl]
    refine Eq.trans ?_ (act Q hq (allTest u) (allTest v))
    obtain ⟨c,hc⟩ := exists_cutoff n
    exact tendsto_nhds_unique (hk c hc _) (hq c hc _)
  refine ⟨K,⟨le_rfl,fun _ => rfl⟩,hu,L,hl,?_⟩
  rw [eq,sub_self]
  exact ⟨fun _ => 0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩

theorem rapid {p : Amplitude n} {X Y : Set (E n)}
    (hx : IsCompact X) (hy : IsCompact Y) (hp : Supported X Y 0 p)
    {H : Set (E n × E n)} (ho : OpenCone U H)
    (hz : ∀ z ∈ H, ∀ y, p (z.1,y,z.2) = 0) :
    RapidOnCone U H (symbol p) := by
  have ha := (reduction hx hy hp).2.2.1
  refine ⟨⟨0,U.isOpen,ha.2.1.mono (prod_mono (subset_univ _) (Subset.refl _)),
    fun C _ => ha.2.2 C (subset_univ _)⟩,ho,?_⟩
  intro s hs C D hc _ _ hsub α β
  obtain ⟨N,hN⟩ := exists_nat_gt (-s)
  have hn : 0 < N := by exact_mod_cast (neg_pos.mpr hs).trans hN
  have hr := AmplitudeReduction.expansion hx hy hp N hn
  obtain ⟨B,hB,hb⟩ := hr.2.2 C (subset_univ _) hc α β
  refine ⟨B,hB,?_⟩
  intro x hxc dir hw t ht
  have hm := (ho.2 (x,dir) (hsub ⟨hxc,hw⟩)).2.2 t ht
  have eq : symbol p =ᶠ[𝓝 (x,t • dir)] remainder p N := by
    filter_upwards [ho.1.eventually_mem hm] with z h
    have he : p =ᶠ[𝓝 (z.1,z.1,z.2)] 0 := by
      have c : Continuous (fun w : E n × E n × E n => (w.1,w.2.2)) := by fun_prop
      filter_upwards [c.continuousAt.eventually (ho.1.eventually_mem h)] with w hw'
      exact hz _ hw' _
    have ht' (a : MI n) : AmplitudeReduction.term a p z = 0 := by rw [AmplitudeReduction.term,zero_partials he,mul_zero]
    simp [remainder,Finset.sum_apply,ht']
  unfold mixed
  rw [local_partials eq]
  apply (hb x hxc (t • dir)).trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.rpow_le_rpow_of_exponent_le
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖t • dir‖])
  · linarith

theorem cutoffIn {x : E n} {X : Set (E n)} (hx : x ∈ U) (h : X ∈ 𝓝 x) :
    ∃ b : TestSpace U, tsupport b ⊆ X ∧ ∀ᶠ y in 𝓝 x, b y = 1 := by
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp (inter_mem h (U.isOpen.mem_nhds hx))
  obtain ⟨b,hb⟩ := ProperAction.compact_cutoff (U := ⟨V,ho⟩) isCompact_singleton
    (singleton_subset_iff.mpr hm)
  exact ⟨⟨b,b.contDiff,b.hasCompactSupport,fun _ hy => (hv (b.tsupport_subset hy)).2⟩,
    fun _ hy => (hv (b.tsupport_subset hy)).1,hb x rfl⟩

theorem inside {z : E n × E n} {G : Set (E n × E n)} (hg : ConicNeighborhood U z G) :
    ∃ (b σ : TestSpace U) (γ : E n → ℂ) (Γ : Set (E n)) (K : Kernel U),
      (∀ᶠ x in 𝓝 z.1, σ x = 1) ∧ (∀ x ∈ tsupport σ, ∀ᶠ y in 𝓝 x, b y = 1) ∧
      Multiplier γ ∧ JointAnalysis.AN11.IsOpenCone Γ ∧ z.2 ∈ Γ ∧
      (∀ ξ ∈ Γ, 2 ≤ ‖ξ‖ → γ ξ = 1) ∧ IsAmplitudeKernel (amp b σ γ) K ∧
      IsProperPsi 0 K ∧ kernelMicrosupport K ⊆ G := by
  obtain ⟨hu,hn,hd⟩ := hg.1.2 z hg.2
  have hr : (z.1,ray z.2) ∈ G := hd _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  obtain ⟨X,hx,V,hv,hs⟩ := mem_nhds_prod_iff.mp (hg.1.1.mem_nhds hr)
  obtain ⟨b,hb,hb1⟩ := cutoffIn hu hx
  obtain ⟨σ,hσ,hσ1⟩ := cutoffIn hu hb1.eventually_nhds
  obtain ⟨a,ha⟩ := choose_bump hv
  obtain ⟨γ,hγ,hdir,h1⟩ := angular a
  have hpu := amp_good b σ hγ
  have hp : Supported (tsupport b) (tsupport σ) 0 (amp b σ γ) := by
    refine ⟨amp_good (allTest b) (allTest σ) hγ,?_⟩
    intro x y ξ h
    have h' : b x * σ y ≠ 0 := left_ne_zero_of_mul h
    exact ⟨subset_tsupport b (left_ne_zero_of_mul h'),subset_tsupport σ (right_ne_zero_of_mul h')⟩
  obtain ⟨K,hk,_⟩ := distributionLimit (U := U) hpu
  obtain ⟨f,hf,he,_⟩ := regular hpu hk
  refine ⟨b,σ,γ,_,K,hσ1,fun _ h => hσ h,hγ,rays_open Metric.isOpen_ball,
    ⟨hn,Metric.mem_ball_self a.rIn_pos⟩,h1,hk,⟨⟨⟨f,hf,he⟩,
    fun _ h => ⟨U,h,K,⟨le_rfl,fun _ => rfl⟩,_,hpu,hk⟩⟩,
    DetectorConstruction.proper b σ (support_bound b σ hk)⟩,?_⟩
  intro w hw
  by_contra h
  apply hw.2.2
  have aux (H) (ho : OpenCone U H) (hm : w ∈ H)
      (e : ∀ q ∈ H, ∀ y, amp b σ γ (q.1,y,q.2) = 0) : KernelRapidAt K w :=
    ⟨U,0,_,H,compactSymbol b.hasCompactSupport σ.hasCompactSupport hp hk,hm,
      rapid b.hasCompactSupport σ.hasCompactSupport hp ho e⟩
  by_cases hwb : w.1 ∈ tsupport b
  · have hn' := hw.2.1
    have hd' : ray w.2 ∉ tsupport a := by
      intro hm
      have hg' := hg.1.2 (w.1,ray w.2) (hs ⟨hb hwb,ha hm⟩)
      have e : (w.1,‖w.2‖ • ray w.2) ∈ G := hg'.2.2 _ (norm_pos_iff.mpr hn')
      rw [ray,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn')] at e
      exact h e
    apply aux _ (product_cone U.isOpen (Subset.refl _) (rays_open
      (isClosed_tsupport a).isOpen_compl)) ⟨hw.1,hn',hd'⟩
    intro q hq y
    have eq : γ q.2 = 0 := by_contra fun ne => hq.2.2 (hdir _ ne).2
    simp [amp,eq]
  · apply aux _ (product_cone (U.isOpen.inter (isClosed_tsupport b).isOpen_compl)
      inter_subset_left (rays_open isOpen_univ)) ⟨⟨hw.1,hwb⟩,hw.2.1,trivial⟩
    intro q hq y
    simp [amp,image_eq_zero_of_notMem_tsupport (show q.1 ∉ tsupport b from hq.1.2)]

lemma memAdd {s : ℝ} {q r : Tempered n} (hq : memSobolev s q) (hr : memSobolev s r) :
    memSobolev s (q + r) := by
  let u : SobolevSpace n s := ⟨q,hq⟩
  let v : SobolevSpace n s := ⟨r,hr⟩
  let a := (coord s).symm u
  let b := (coord s).symm v
  have e : (coord s (a+b)).val = q + r := by
    rw [coord_add]
    simp only [a,b,Equiv.apply_symm_apply]
    rfl
  rw [← e]
  exact (coord s (a+b)).property

theorem frequency {s : ℝ} {b σ : TestSpace U}
    (hb : ∀ x ∈ tsupport σ, ∀ᶠ y in 𝓝 x, b y = 1) (hγ : Multiplier γ)
    {K : Kernel U} (hk : IsAmplitudeKernel (amp b σ γ) K)
    {A} (ha : DualAction K A) {w : DistributionSpace U} (hm : memLocalSobolev s (A w)) :
    MemLp (sobolevWeight s (fun ξ => γ ξ * localizedFourier w σ ξ)) 2 volume := by
  obtain ⟨T,hT,f,hf⟩ := DetectorConstruction.tail w σ (allTest b) γ hb hγ
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff (U := U) b.hasCompactSupport b.tsupport_subset
  obtain ⟨_,_,q,hq,hF,_⟩ := CompactTransform.localized (A w) θ
  obtain ⟨r,hr,hr'⟩ := SobolevDensity.inclusion n s f
  have eq : T = q + r := by
    apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨ψ,hψ,ht⟩ := hf φ
    let v := coefficientTestProduct ⟨φ,φ.smooth'.contDiffOn⟩ θ
    have e : φ = sch (DetectorConstruction.times b v) + ψ := by
      ext x
      change φ x = φ x * θ x * b x + ψ x
      rw [hψ]
      change φ x = φ x * θ x * b x + (1 - b x) * φ x
      by_cases hx : x ∈ tsupport b
      · rw [(hθ x hx).self_of_nhds]; ring
      · rw [image_eq_zero_of_notMem_tsupport hx]; ring
    change T φ = q φ + r φ
    conv_lhs => rw [e,map_add,ht]
    rw [hr,hq,dual_formula b σ hγ hk ha]
    congr 1
    have hinv := congrArg (fun t : Tempered n => t (sch (DetectorConstruction.times b v)))
      ((TemperedTransform.dual n).2.2 T).1
    refine Eq.trans hinv.symm ?_
    change fourierDual T (inverseFourierSchwartz n (sch (DetectorConstruction.times b v))) = _
    rw [(hT _).2]
    apply integral_congr_ae
    filter_upwards with ξ
    change γ ξ * localizedFourier w σ ξ * inverseFourierSchwartz n (sch (DetectorConstruction.times b v)) ξ =
      localizedFourier w σ ξ * transFreq b v γ ξ
    rw [trans_apply b v hγ,TemperedTransform.inverse_apply]
    change γ ξ * localizedFourier w σ ξ * inverseFourier (DetectorConstruction.times b v) ξ = _
    ring
  have hs : memSobolev s T := by
    rw [eq]
    exact memAdd ⟨_,hm θ,hF⟩ ⟨_,hr'⟩
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := CompactTransform.localized w σ
  exact inducedMem hs hT (hγ.smooth.continuous.mul hc.continuous)

lemma finite {s : ℝ} {F : E n → ℂ} {Γ : Set (E n)} (ho : IsOpen Γ) (hc : Continuous F)
    (he : ∀ ξ ∈ Γ, 2 ≤ ‖ξ‖ → γ ξ = 1)
    (hm : MemLp (sobolevWeight s (fun ξ => γ ξ * F ξ)) 2 volume) :
    weightedSquareFiniteOn s F Γ := by
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  let B := Metric.closedBall (0 : E n) 2
  have hb : IsCompact B := isCompact_closedBall _ _
  have hw : Continuous (fun ξ : E n => rho ξ ^ (2*s)) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => .inl (by unfold rho; positivity))
  have hl : IntegrableOn (fun ξ => rho ξ ^ (2*s) * ‖F ξ‖ ^ 2) B volume := (hw.mul (hc.norm.pow 2)).continuousOn.integrableOn_compact hb
  have hh : IntegrableOn (fun ξ => rho ξ ^ (2*s) * ‖F ξ‖ ^ 2) (Γ \ B) volume := by
    apply hi.integrableOn.congr_fun _ (ho.measurableSet.diff hb.measurableSet)
    intro ξ hξ
    have h : 2 ≤ ‖ξ‖ := le_of_not_ge (fun h => hξ.2 (Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact h)))
    simp only [norm_weight]
    rw [he _ hξ.1 h,one_mul,mul_pow,mul_comm (2:ℝ) s,
      Real.rpow_mul (show 0 ≤ rho ξ from Real.sqrt_nonneg _),Real.rpow_two]
  exact (hl.union hh).mono_set (fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩)

end InnerCut

theorem ellipticL2_of_inverse (inv : MicrolocalInverse.Expected.twoSided) : EllipticL2 := by
  intro n U P A s w hp _ ha hout z hz he
  obtain ⟨G,hg,h⟩ := detectorOutput inv hp ha hout hz he
  obtain ⟨b,σ,γ,Γ,K,hσ,hb,hγ,ho,hz',he',hk,hp',hs⟩ := InnerCut.inside hg
  obtain ⟨D,hd⟩ := (LocalMapping.mapping hp').1
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := CompactTransform.localized w σ
  exact ⟨σ,hσ,Γ,ho,hz',InnerCut.finite ho.1 hc.continuous he'
    (InnerCut.frequency hb hγ hk hd (h hp' hd hs))⟩

theorem propagate_conditional
    (bound : CommutatorBound.Expected.bound) : Expected.propagate :=
  propagate_of_ellipticL2 bound (ellipticL2_of_inverse MicrolocalInverse.twoSided)
end JointExpansions.AN19.PropagationEstimate

theorem _root_.«JointExpansions».«AN19».«PropagationEstimate».«propagate» : _root_.«JointExpansions».«AN19».«PropagationEstimate».«Expected».«propagate» :=
  @_root_.«JointExpansions».«AN19».«PropagationEstimate».«propagate_conditional» (@_root_.«JointExpansions».«AN19».«CommutatorBound».«bound»)
