import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationCutoff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationInitialEnergy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationGreen
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationLocalEnergy
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZContinuation

open MeasureTheory Topology Filter
open scoped InnerProductSpace ContDiff
open ContinuousLinearMap
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec ZContinuationSpec
open KubSpec (Group level)
open ZContinuationCutoffSpec (cutoffMean cutoffForcing)
open ZContinuationGreenSpec (quotientGradient quotientLaplacian)

noncomputable section

attribute [local instance] ZEnergySpec.orbitBorel ZEnergySpec.torusBorel

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

private theorem parameter_ne_critical {s : ℂ} (hs : s ∈ convergenceDomain) :
    s - criticalParameter ≠ 0 := by
  change 2 < s.re at hs
  intro h
  have h' := congrArg Complex.re (sub_eq_zero.mp h)
  norm_num [criticalParameter, Complex.div_re] at h'
  linarith

private theorem one_height_mean (hcont : CuspSpec.continuationStatement)
    (hfac : CuspSpec.factorizationStatement)
    (ν : Character) (f : CuspSpec.Family) (g : Group) :
    ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b continuationDomain ∧
      ∀ y > (0 : ℝ), ∀ s ∈ convergenceDomain,
        CuspSpec.average ν f g y s = CuspSpec.constantCoefficient ν f g * (y : ℂ) ^ s +
          (b s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s) := by
  obtain ⟨N, hN, hagree⟩ := hcont ν f g 1 (by norm_num)
  let c := CuspSpec.constantCoefficient ν f g
  refine ⟨fun s => N s - (s - criticalParameter) * c,
    fun s hs => (hN s hs).sub ((analyticAt_id.sub analyticAt_const).mul analyticAt_const),
    ?_⟩
  intro y hy s hs
  have hre : 2 < s.re := hs
  have hone := hfac ν f g 1 s (by norm_num) hre
  have hheight := hfac ν f g y s hy hre
  have hdiff := parameter_ne_critical hs
  dsimp only
  rw [hagree s hre, hone]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  have hcoeff :
      ((s - criticalParameter) *
        (c * 1 + CuspSpec.planeFactor 1 s *
          (CuspSpec.deletedZeta f (3 * s - 3) / CuspSpec.deletedZeta f (3 * s - 2)) *
          CuspSpec.localSeries ν f g s) - (s - criticalParameter) * c) /
        (s - criticalParameter) =
        CuspSpec.planeFactor 1 s *
          (CuspSpec.deletedZeta f (3 * s - 3) / CuspSpec.deletedZeta f (3 * s - 2)) *
          CuspSpec.localSeries ν f g s := by
    field_simp [hdiff]
    ring
  change CuspSpec.average ν f g y s = c * (y : ℂ) ^ s + _ * (y : ℂ) ^ (2 - s)
  rw [hcoeff, hheight]
  simp only [CuspSpec.planeFactor, Complex.ofReal_one, Complex.one_cpow]
  ring

private theorem height_means_of_factorization (hcont : CuspSpec.continuationStatement)
    (hfac : CuspSpec.factorizationStatement) : heightMeanStatement := by
  intro ν π a g
  obtain ⟨bE, hE, hEqE⟩ := one_height_mean hcont hfac ν .base g
  obtain ⟨bU, hU, hEqU⟩ := one_height_mean hcont hfac ν (.u π) g
  obtain ⟨bV, hV, hEqV⟩ := one_height_mean hcont hfac ν (.v π) g
  refine ⟨fun s => a 0 * bE s + a 1 * bU s + a 2 * bV s, fun s hs => ?_, ?_⟩
  · exact ((analyticAt_const.mul (hE s hs)).add (analyticAt_const.mul (hU s hs))).add
      (analyticAt_const.mul (hV s hs))
  · intro y hy s hs
    unfold combinationMean ZContinuationInitialEnergySpec.combinationMean
      meanLeading ZContinuationInitialEnergySpec.meanLeading
    rw [hEqE y hy s hs, hEqU y hy s hs, hEqV y hy s hs]
    ring

theorem height_means : heightMeanStatement :=
  height_means_of_factorization Cusp.continuation Cusp.factorization

open private meromorphic_map from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationCutoff

private theorem meromorphic_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {s : ℂ} {A : ℂ → X →L[ℂ] Y}
    {u : ℂ → X} (hA : MeromorphicAt A s) (hu : MeromorphicAt u s) :
    MeromorphicAt (fun z => A z (u z)) s := by
  obtain ⟨m, hm⟩ := hA
  obtain ⟨n, hn⟩ := hu
  refine ⟨n + m, ?_⟩
  have h := ((ContinuousLinearMap.apply ℂ Y (E' := X)).flip.analyticAt_bilinear
      ((s - s) ^ m • A s, (s - s) ^ n • u s)).comp₂ hm hn
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
    smul_apply, map_smul, smul_smul, ← pow_add] using h

private theorem weight_analytic (s : ℂ) :
    AnalyticAt ℂ (fun z => 1 + eigenvalue z) s := by
  change AnalyticAt ℂ (fun z : ℂ => 1 + z * (2 - z)) s
  fun_prop

private theorem weight_punctured (s : ℂ) :
    Tendsto (fun z => 1 + eigenvalue z) (𝓝[≠] s) (𝓝[≠] (1 + eigenvalue s)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(weight_analytic s).continuousAt.continuousWithinAt, ?_⟩
  have h₁ : ∀ᶠ z in 𝓝[≠] s, z ≠ s := self_mem_nhdsWithin
  have h₂ : ∀ᶠ z in 𝓝[≠] s, z ≠ 2 - s := by
    by_cases h : s = 2 - s
    · rwa [← h]
    · exact eventually_ne_nhdsWithin h
  filter_upwards [h₁, h₂] with z hz hz'
  apply Set.mem_compl_singleton_iff.mpr
  intro h
  have hf : (z - s) * (2 - s - z) = 0 := by
    calc
      _ = (1 + eigenvalue z) - (1 + eigenvalue s) := by
        change _ = (1 + z * (2 - z)) - (1 + s * (2 - s))
        ring
      _ = 0 := sub_eq_zero.mpr h
  exact (mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr (Ne.symm hz'))) hf

private theorem halfPlaneOpen (c : ℝ) : IsOpen (ZZetaSpec.halfPlane c) :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem continuationPreconnected : IsPreconnected continuationDomain :=
  (convex_halfSpace_gt (𝕜 := ℝ) Complex.reCLM.toLinearMap.isLinear (7 / 6)).isPreconnected

private theorem initial_mem_domain {s : ℂ} (h : s ∈ convergenceDomain) :
    s ∈ continuationDomain := by
  change 2 < s.re at h
  change (7 / 6 : ℝ) < s.re
  linarith

private theorem pencil_eq_of_inner {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (i : X →L[ℂ] Y) (w : ℂ) (u : X) (B : Y)
    (h : ∀ v : X, ⟪v, u⟫_ℂ - w * ⟪i v, i u⟫_ℂ = ⟪i v, B⟫_ℂ) :
    (1 - w • i.adjoint.comp i : X →L[ℂ] X) u = i.adjoint B := by
  apply ext_inner_left ℂ
  intro v
  change ⟪v, u - w • i.adjoint (i u)⟫_ℂ = ⟪v, i.adjoint B⟫_ℂ
  rw [inner_sub_right, inner_smul_right, adjoint_inner_right, adjoint_inner_right]
  exact h v

private theorem resolvent_of_approximable_inclusion
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (P : X →L[ℂ] Y) (S : Submodule ℂ X) [CompleteSpace S]
    (approx : ∀ ε : ℝ, 0 < ε → ∃ j : S →L[ℂ] Y,
      FiniteDimensional ℂ (LinearMap.range j.toLinearMap) ∧ ‖P.comp S.subtypeL - j‖ < ε)
    (B : ℂ → Y) (hB : MeromorphicOn B continuationDomain)
    (u : ℂ → S)
    (hu : ∀ s ∈ convergenceDomain, ∀ v : X,
      ⟪v, (u s).val⟫_ℂ - (1 + eigenvalue s) * ⟪P v, P (u s).val⟫_ℂ = ⟪P v, B s⟫_ℂ) :
    let i := P.comp S.subtypeL
    let K := i.adjoint.comp i
    let A : ℂ → S →L[ℂ] S := fun s => 1 - (1 + eigenvalue s) • K
    let U₀ := fun s => Ring.inverse (A s) (i.adjoint (B s))
    ZInverseSpec.Approximable K ∧
    (∀ u v : S, ⟪v, K u⟫_ℂ = ⟪i v, i u⟫_ℂ) ∧
    (∀ s (v : S), ⟪v, i.adjoint (B s)⟫_ℂ = ⟪i v, B s⟫_ℂ) ∧
    MeromorphicOn U₀ continuationDomain ∧
      (∀ s ∈ convergenceDomain, IsUnit (A s) → U₀ s = u s) ∧
      ∀ v : X, ∀ s ∈ continuationDomain, ∀ᶠ z in 𝓝[≠] s,
        ⟪v, (U₀ z).val⟫_ℂ - (1 + eigenvalue z) * ⟪P v, P (U₀ z).val⟫_ℂ =
          ⟪P v, B z⟫_ℂ := by
  let i := P.comp S.subtypeL
  let iAdj := i.adjoint
  let K := iAdj.comp i
  let b := fun s => iAdj (B s)
  let A : ℂ → S →L[ℂ] S := fun s => 1 - (1 + eigenvalue s) • K
  let U₀ : ℂ → S := fun s => Ring.inverse (A s) (b s)
  change ZInverseSpec.Approximable K ∧
    (∀ u v : S, ⟪v, K u⟫_ℂ = ⟪i v, i u⟫_ℂ) ∧
    (∀ s (v : S), ⟪v, iAdj (B s)⟫_ℂ = ⟪i v, B s⟫_ℂ) ∧
    MeromorphicOn U₀ continuationDomain ∧
    (∀ s ∈ convergenceDomain, IsUnit (A s) → U₀ s = u s) ∧
    ∀ v : X, ∀ s ∈ continuationDomain, ∀ᶠ z in 𝓝[≠] s,
      ⟪v, (U₀ z).val⟫_ℂ - (1 + eigenvalue z) * ⟪P v, P (U₀ z).val⟫_ℂ = ⟪P v, B z⟫_ℂ
  have hK : ZInverseSpec.Approximable K := by
    intro ε hε
    let M := max 1 ‖iAdj‖
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨j, hj, hclose⟩ := approx (ε / M) (div_pos hε hM)
    refine ⟨iAdj.comp j, ?_, ?_⟩
    · change FiniteDimensional ℂ (LinearMap.range (iAdj.toLinearMap.comp j.toLinearMap))
      rw [LinearMap.range_comp]
      let _ := hj
      infer_instance
    · change ‖iAdj.comp i - iAdj.comp j‖ < ε
      rw [← ContinuousLinearMap.comp_sub]
      calc
        _ ≤ ‖iAdj‖ * ‖i - j‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * ‖i - j‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg (i - j))
        _ < ε := by
          change ‖i - j‖ < ε / M at hclose
          have := (lt_div_iff₀ hM).mp hclose
          rwa [mul_comm] at this
  obtain ⟨hR, hunit, hinverse⟩ := LocalUniformity.meromorphic_inverse S K hK
  have hU : MeromorphicOn U₀ continuationDomain := by
    intro s hs
    exact meromorphic_apply ((hR _).comp_analyticAt (weight_analytic s))
      (meromorphic_map iAdj (hB s hs))
  have unit_near (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, IsUnit (A z) :=
    (weight_punctured s).eventually (hunit (1 + eigenvalue s))
  have heq (s : ℂ) (hs : s ∈ convergenceDomain) : A s (u s) = b s := by
    exact pencil_eq_of_inner i (1 + eigenvalue s) (u s) (B s) (fun v => hu s hs v.val)
  have hagree (s : ℂ) (hs : s ∈ convergenceDomain) (h : IsUnit (A s)) : U₀ s = u s := by
    have hl := (hinverse (1 + eigenvalue s) h).2.1
    change Ring.inverse (A s) * A s = 1 at hl
    calc
      U₀ s = (Ring.inverse (A s) * A s) (u s) := by
        change U₀ s = Ring.inverse (A s) (A s (u s))
        rw [heq s hs]
      _ = u s := by simp [hl]
  refine ⟨hK, fun u v => adjoint_inner_right i v (i u),
    fun s v => adjoint_inner_right i v (B s), hU, hagree, ?_⟩
  intro v s hs
  let J := (innerSL ℂ v).comp S.subtypeL
  let L := (innerSL ℂ (P v)).comp i
  let R := innerSL ℂ (P v)
  let err := fun z => J (U₀ z) - (1 + eigenvalue z) * L (U₀ z) - R (B z)
  have herr : MeromorphicOn err continuationDomain := by
    intro z hz
    exact ((meromorphic_map J (hU z hz)).sub
      ((weight_analytic z).meromorphicAt.mul (meromorphic_map L (hU z hz)))).sub
      (meromorphic_map R (hB z hz))
  have hre : (3 : ℂ) ∈ convergenceDomain := by change 2 < (3 : ℂ).re; norm_num
  have hre_near : ∀ᶠ z in 𝓝[≠] (3 : ℂ), z ∈ convergenceDomain :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds ((halfPlaneOpen 2).mem_nhds hre)
  have hz0 : err =ᶠ[𝓝[≠] (3 : ℂ)] 0 := by
    filter_upwards [unit_near 3, hre_near]
      with z hunitz hz
    change J (U₀ z) - (1 + eigenvalue z) * L (U₀ z) - R (B z) = 0
    rw [hagree z hz hunitz, sub_eq_zero]
    exact hu z hz v
  have hzero := herr.meromorphicOrderAt_eq_top_of_isPreconnected continuationPreconnected
    (initial_mem_domain hre) hs (meromorphicOrderAt_eq_top_iff.mpr hz0)
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hzero] with z hz
  exact sub_eq_zero.mp hz

set_option backward.isDefEq.respectTransparency false in
theorem resolvent : resolventStatement := by
  intro H d S hS hfinite B hB u hu
  let instD : CompleteSpace (EnergySpace d) :=
    (Submodule.span ℂ {a | SmoothGraph d a}).isClosed_topologicalClosure.completeSpace_coe
  let instS : CompleteSpace S := hS.completeSpace_coe
  exact resolvent_of_approximable_inclusion (scalarMap d) S hfinite B hB u hu

theorem decay : decayStatement := ZContinuationInitialEnergy.decay

private theorem cutoff_from_cusp_means
    (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (H : Subgroup Group)
    {T : ℝ} (hc : QuotientCharts H) (hT : 2 ≤ T)
    (d : VolumeFrame H) (e : Ends H (level * π.val) T) :
    ∃ (χ : ℝ → ℝ) (b : Fin e.count → ℂ → ℂ) (B : ℂ → ScalarL2 d),
      IsHeightCutoff T χ ∧ (∀ i, AnalyticOnNhd ℂ (b i) continuationDomain) ∧
      cutoffData d e ν π a
        (cutoffMean e χ (fun i => meanLeading ν π a (e.endAt i).representative) b) B := by
  choose b hb hm using fun i : Fin e.count => height_means ν π a (e.endAt i).representative
  obtain ⟨χ, B, hχ, hB, hdata⟩ :=
    ZContinuationCutoff.cutoff hc hT d e
      (fun i => meanLeading ν π a (e.endAt i).representative) b hb
  refine ⟨χ, b, B, hχ, hb, fun _ => χ, b, fun i => ⟨hχ, hb i, hm i⟩, hB, ?_⟩
  intro s hs hs'
  obtain ⟨hcoord, hcore, hsmooth, hrep, hsupp, _, hEq⟩ := hdata s hs hs'
  exact ⟨hcoord, hcore, hsmooth, _, hrep, hsupp, hEq⟩

theorem cutoff : cutoffStatement := by
  intro ν π a H m geom _ T hT d e
  obtain ⟨χ, b, B, _, _, h⟩ := cutoff_from_cusp_means ν π a H geom.2.2.1 hT d e
  exact ⟨_, B, h⟩

open private isOpen_upper smoothGradient_component from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
open private laplacian_linear from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationCutoff
open private cutoff_mean_properties zero_means_of_representative horizontal_mean_combination
  smooth_truncations_converge from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationInitialEnergy

private theorem lift_sub {H : Subgroup Group} (f g : OrbitSpace H → ℂ) :
    liftScalar (f - g) = liftScalar f - liftScalar g := by
  funext p
  by_cases hp : p ∈ upper <;> simp [liftScalar, hp]

private theorem smooth_gradient_sub {H : Subgroup Group} (d : VolumeFrame H)
    {f g : OrbitSpace H → ℂ}
    (hf : ContDiffOn ℝ ∞ (liftScalar f) upper)
    (hg : ContDiffOn ℝ ∞ (liftScalar g) upper) (p : Upper) :
    smoothGradient d (f - g) p = smoothGradient d f p - smoothGradient d g p := by
  have hp := isOpen_upper.mem_nhds p.property
  have hf' := (hf.contDiffAt hp).differentiableAt (by simp)
  have hg' := (hg.contDiffAt hp).differentiableAt (by simp)
  apply PiLp.ext
  intro j
  rw [PiLp.sub_apply, smoothGradient_component, smoothGradient_component, smoothGradient_component,
    lift_sub, fderiv_sub hf' hg']
  rfl

private theorem laplacian_sub {H : Subgroup Group} {f g : OrbitSpace H → ℂ}
    (hf : ContDiffOn ℝ ∞ (liftScalar f) upper)
    (hg : ContDiffOn ℝ ∞ (liftScalar g) upper) (p : Upper) :
    laplacian (liftScalar (f - g)) p.val =
      laplacian (liftScalar f) p.val - laplacian (liftScalar g) p.val := by
  rw [lift_sub]
  have he : liftScalar f - liftScalar g = fun q => (-1 : ℂ) * liftScalar g q + liftScalar f q := by
    funext q
    change liftScalar f q - liftScalar g q = _
    ring
  rw [he, laplacian_linear (-1) p.property hg hf]
  ring

private theorem cutoff_agrees_high
    {H : Subgroup Group} {m : Integer} {T : ℝ} (hT : 0 < T) (e : Ends H m T)
    (W V : OrbitSpace H → ℂ) {P : Fin e.count → ℝ → ℂ}
    (hW : ∀ i z (y : Set.Ioi T), 2 * T < y.val → W ((e.endAt i).coord (z,y)).val = P i y.val)
    (hV : ∀ i z (y : Set.Ioi T), 2 * T < y.val → V ((e.endAt i).coord (z,y)).val = P i y.val) :
    Set.EqOn W V (tail e (2 * T)) := by
  intro x hx
  obtain ⟨i, p, hp, q, hq, rfl⟩ := Set.mem_iUnion.mp hx
  have hp' : T < p.val 2 := (by linarith : T ≤ 2 * T).trans_lt hp
  let z : ℂ ⧸ (e.endAt i).lattice := QuotientAddGroup.mk (horizontal p.val)
  let y : Set.Ioi T := ⟨p.val 2, hp'⟩
  have he : ((e.endAt i).coord (z,y)).val = project H q :=
    (e.endAt i).coord_lift p hp' q hq
  rw [← he, hW i z y hp, hV i z y hp]

/-- The remainder for any allowed end cutoffs differs from the reference
remainder by a smooth function supported in a compact truncation. -/
private theorem remainder_membership
    {H : Subgroup Group} {m : Integer} {T : ℝ} (geom : Geometry H m) (hT : 2 ≤ T)
    (d : VolumeFrame H) (e : Ends H m T)
    {f W V : OrbitSpace H → ℂ}
    (hRef : ContDiffOn ℝ ∞ (liftScalar (f - W)) upper)
    (hV : ContDiffOn ℝ ∞ (liftScalar V) upper)
    (hW : ContDiffOn ℝ ∞ (liftScalar W) upper)
    (hWV : Set.EqOn W V (tail e (2 * T)))
    (u₀ : EnergySpace d) (G₀ : OrbitSpace H → Gradient)
    (hu₀ : Represents u₀ (f - W))
    (hG₀ : ∀ p : Upper, G₀ (project H p) = smoothGradient d (f - W) p)
    (huG₀ : (fun x => gradientMap d u₀ x) =ᵐ[d.measure] G₀) :
    ∃ (u : EnergySpace d) (G : OrbitSpace H → Gradient),
      ContDiffOn ℝ ∞ (liftScalar (f - V)) upper ∧
      Represents u (f - V) ∧
      (∀ p : Upper, G (project H p) = smoothGradient d (f - V) p) ∧
      (fun x => gradientMap d u x) =ᵐ[d.measure] G ∧ TruncatedInEnergy e (f - V) u := by
  have hT' : 0 < T := by linarith
  let correction := V - W
  have hcs : ContDiffOn ℝ ∞ (liftScalar correction) upper := by
    rw [show correction = V - W from rfl, lift_sub]
    exact hV.sub hW
  have hc : SmoothTest correction := by
    refine ⟨?_, hcs⟩
    have hcomp : IsCompact (tail e (2 * T))ᶜ :=
      ZEnergy.compact_truncation e hT' (by linarith)
    have hsub : Function.support correction ⊆ (tail e (2 * T))ᶜ := by
      intro x hx hx'
      exact hx (sub_eq_zero.mpr (hWV hx').symm)
    refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub ?_)
    exact (ZEnergy.isOpen_tail e hT'.le (by linarith)).isClosed_compl
  obtain ⟨Gcorrection, hcorrection, hGcorrection, hGpoint⟩ :=
    ZEnergy.smooth_graph H m geom d correction hc
  have hform : f - V = (f - W) - correction := by
    dsimp [correction]
    abel
  have hs : ContDiffOn ℝ ∞ (liftScalar (f - V)) upper := by
    rw [hform, lift_sub]
    exact hRef.sub hcs
  have huLp : MemLp (f - V) 2 d.measure := by
    rw [hform]
    exact (MemLp.ae_eq hu₀ (Lp.memLp (scalarMap d u₀))).sub hcorrection
  let G := G₀ - Gcorrection
  have hGLp : MemLp G 2 d.measure := (MemLp.ae_eq huG₀ (Lp.memLp (gradientMap d u₀))).sub hGcorrection
  have hGp (p : Upper) : G (project H p) = smoothGradient d (f - V) p := by
    change G₀ (project H p) - Gcorrection (project H p) = _
    rw [hG₀, hGpoint, hform, smooth_gradient_sub d hRef hcs]
  obtain ⟨u, hu, huG, ht⟩ :=
    smooth_truncations_converge ZContinuationCutoff.endHeightFunction_coord
      ZContinuationCutoff.endHeightFunction_smooth ZContinuationCutoff.endHeightFunction_local_zero
      geom hT' d e hs huLp hGLp hGp
  exact ⟨u, G, hs, hu, hGp, huG, ht⟩

set_option backward.isDefEq.respectTransparency false in
theorem initial_weak_equation : initialStatement := by
  intro ν π a H m geom hInv T hT d e V B hData s hs
  obtain ⟨χ, b, hprofile, _, hVdata⟩ := hData
  obtain ⟨hVcoord, _, hVs, Bpoint, hBrep, _, hBpoint⟩ :=
    hVdata s (initial_mem_domain hs) (sub_ne_zero.mp (parameter_ne_critical hs))
  have hT' : 0 < T := by linarith
  obtain ⟨χ₀, hχ₀⟩ := ZContinuationCutoff.exists_height_cutoff hT'
  let c (i : Fin e.count) := meanLeading ν π a (e.endAt i).representative
  let W := cutoffMean e χ₀ c b s
  obtain ⟨hWcoord, hWs⟩ := cutoff_mean_properties ZContinuationCutoff.endHeightFunction_coord
    ZContinuationCutoff.endHeightFunction_smooth e geom.2.2.1 hT' hχ₀ c b s
  have hmean (i : Fin e.count) (y : ℝ) (hy : 0 < y) :=
    (hprofile i).2.2 y hy s hs
  obtain ⟨u₀, f, G₀, hf, hfs, hEigen, hRef, hu₀, hG₀, huG₀, _, _⟩ :=
    ZContinuationInitialEnergy.initial_energy ν π a H geom hInv T hT d e χ₀ b hχ₀ s hs hmean
  let P (i : Fin e.count) (y : ℝ) :=
    c i * (y : ℂ) ^ s + (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s)
  have hvhigh (i : Fin e.count) (z : ℂ ⧸ (e.endAt i).lattice) (y : Set.Ioi T)
      (hy : 2 * T < y.val) : V s ((e.endAt i).coord (z,y)).val = P i y.val := by
    rw [hVcoord, (hprofile i).1.2.2.2 _ hy.le, Complex.ofReal_one, one_mul]
  have hwhigh (i : Fin e.count) (z : ℂ ⧸ (e.endAt i).lattice) (y : Set.Ioi T)
      (hy : 2 * T < y.val) : W ((e.endAt i).coord (z,y)).val = P i y.val := by
    change cutoffMean e χ₀ c b s _ = _
    rw [hWcoord, hχ₀.2.2.2 _ hy.le, Complex.ofReal_one, one_mul]
  have hWV := cutoff_agrees_high hT' e W (V s) hwhigh hvhigh
  obtain ⟨u, G, hgs, hrep, hGp, hGrep, htrunc⟩ :=
    remainder_membership geom hT d e hRef hVs hWs hWV u₀ G₀ hu₀ hG₀ huG₀
  refine ⟨u, f, hf, hrep, ?_, htrunc, ?_⟩
  · apply zero_means_of_representative d e geom hT u _ hrep
    intro i y hy
    let E' := e.endAt i
    have hFcont : Continuous f := (isQuotientMap_quot_mk.continuous_iff).mpr
      ((continuousOn_iff_continuous_domRestrict.mp hfs.continuousOn).congr
        (fun p => by simp [liftScalar, p.property]))
    let : CompactSpace (ℂ ⧸ E'.lattice) := E'.lattice_at.2.1
    let : IsProbabilityMeasure E'.horizontalMeasure := ⟨E'.probability⟩
    let : BorelSpace (ℂ ⧸ E'.lattice) := ⟨rfl⟩
    have hFc : Continuous (fun z => f (E'.coord (z, y)).val) :=
      hFcont.comp (continuous_subtype_val.comp
        (E'.coord.continuous.comp (continuous_id.prodMk continuous_const)))
    have hFi : Integrable (fun z => f (E'.coord (z, y)).val) E'.horizontalMeasure :=
      hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hvFiber (z : ℂ ⧸ E'.lattice) : V s (E'.coord (z, y)).val = P i y.val :=
      hvhigh i z y hy
    have hsplit : horizontalMean E' (f - V s) y =
        horizontalMean E' f y - P i y.val := by
      unfold horizontalMean
      simp_rw [Pi.sub_apply, hvFiber]
      rw [integral_sub hFi (integrable_const _), integral_const]
      simp
    rw [hsplit, horizontal_mean_combination hT' E' hInv s hs hf y]
    exact sub_eq_zero.mpr (hmean i _ (hT'.trans y.property))
  · have hGrep' : ∀ᵐ x ∂d.measure, gradientMap d u x = quotientGradient d (f - V s) x := by
      filter_upwards [hGrep] with x hx
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      exact hx.trans ((hGp p).trans
        ((ZContinuationGreen.quotient_coordinates geom.2.2.1 d _ hgs p).1.symm))
    have hLap : ∀ᵐ x ∂d.measure, quotientLaplacian (f - V s) x =
        s * (2 - s) * (f - V s) x + B s x := by
      filter_upwards [hBrep] with x hx
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      rw [hx, (ZContinuationGreen.quotient_coordinates geom.2.2.1 d _ hgs p).2,
        laplacian_sub hfs hVs p, hEigen p, hBpoint p]
      change _ = eigenvalue s * (f (project H p) - V s (project H p)) + _
      ring
    exact ZContinuationGreen.weak_equation geom d _ hgs u s (B s) hrep hGrep' hLap

set_option backward.isDefEq.respectTransparency false in
/-- Once the initial remainder and its forcing are realized in the
quotient energy space, the Hilbert-space construction continues the
equation against every element of that space. -/
theorem continue_remainder
    (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (H : Subgroup Group)
    {T : ℝ} (hT : 2 ≤ T) (hG : Geometry H (level * π.val))
    (d : VolumeFrame H) (e : Ends H (level * π.val) T)
    (V₀ : ℂ → OrbitSpace H → ℂ) (B : ℂ → ScalarL2 d)
    (hB : MeromorphicOn B continuationDomain)
    (hinit : ∀ s ∈ convergenceDomain, ∃ (u : EnergySpace d) (f : OrbitSpace H → ℂ),
      (∀ p : Upper, f (project H p) = combination ν π a p.val s) ∧
      Represents u (f - V₀ s) ∧ HasZeroMeans e u ∧ ∀ v, WeakEquation s u v (B s)) :
    ∃ (S : Submodule ℂ (EnergySpace d)) (U₀ : ℂ → S),
      IsClosed (S : Set (EnergySpace d)) ∧ (∀ u, u ∈ S ↔ HasZeroMeans e u) ∧
      MeromorphicOn U₀ continuationDomain ∧
      (∀ s ∈ convergenceDomain, ∀ᶠ z in 𝓝[≠] s,
        ∃ f : OrbitSpace H → ℂ,
          (∀ p : Upper, f (project H p) = combination ν π a p.val z) ∧
          Represents (U₀ z).val (f - V₀ z)) ∧
      ∀ v, ∀ s ∈ continuationDomain, ∀ᶠ z in 𝓝[≠] s, WeakEquation z (U₀ z).val v (B z) := by
  classical
  obtain ⟨S, hS, hmean⟩ := ZEnergy.mean_zero H _ hG T hT d e
  have hfinite : finiteRankApproximation d S :=
    ZEnergy.finite_rank_approximation H _ hG T hT d e S hmean
  have hwitness (s : convergenceDomain) :
      ∃ (u : S) (f : OrbitSpace H → ℂ),
        (∀ p : Upper, f (project H p) = combination ν π a p.val s.val) ∧
        Represents u.val (f - V₀ s.val) ∧ ∀ v, WeakEquation s.val u.val v (B s.val) := by
    obtain ⟨u, f, hEq, hrep, hzero, hw⟩ := hinit s.val s.property
    exact ⟨⟨u, (hmean u).mpr hzero⟩, f, hEq, hrep, hw⟩
  choose u f hEq hrep hweak using hwitness
  let uext : ℂ → S := fun s => if hs : s ∈ convergenceDomain then u ⟨s, hs⟩ else 0
  have huext : ∀ s ∈ convergenceDomain, ∀ v, WeakEquation s (uext s).val v (B s) := by
    intro s hs v
    simpa only [uext, dite_eq_left hs] using hweak ⟨s, hs⟩ v
  let instD : CompleteSpace (EnergySpace d) :=
    (Submodule.span ℂ {a | SmoothGraph d a}).isClosed_topologicalClosure.completeSpace_coe
  let instS : CompleteSpace S := completeSpace_coe_iff_isComplete.mpr hS.isComplete
  let i := inclusion d S
  let iAdj := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := S) (F := ScalarL2 d) i
  let K : S →L[ℂ] S := iAdj.comp i
  let U₀ : ℂ → S := fun s => Ring.inverse (1 - (1 + eigenvalue s) • K) (iAdj (B s))
  obtain ⟨hK, _, _, hmero, hagree, hall⟩ := resolvent H d S hS hfinite B hB uext huext
  refine ⟨S, U₀, hS, hmean, hmero, ?_, hall⟩
  intro s hs
  have hnear : ∀ᶠ z in 𝓝[≠] s, z ∈ convergenceDomain :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds ((halfPlaneOpen 2).mem_nhds hs)
  have hunit := (LocalUniformity.meromorphic_inverse S K hK).2.1
  filter_upwards [hnear, (weight_punctured s).eventually (hunit (1 + eigenvalue s))] with z hz hzunit
  refine ⟨f ⟨z, hz⟩, hEq ⟨z, hz⟩, ?_⟩
  change Represents (U₀ z).val _
  have he : U₀ z = uext z := hagree z hz hzunit
  rw [he]
  simpa only [uext, dite_eq_left hz] using hrep ⟨z, hz⟩


open private normalized_cutoff_cover quotientBump quotientBump_compactSupport liftReal
  lift_quotientBump_smooth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCore
open private smoothTest_representation from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationLocalEnergy

/-- Each compact smooth test has an energy representative and a smooth
compact cutoff that equals one on a neighborhood of its support. -/
private theorem test_localization {H : Subgroup Group} {m : Integer}
    (geom : Geometry H m) (d : VolumeFrame H)
    (φ : OrbitSpace H → ℂ) (hφ : SmoothTest φ) :
    ∃ (χ : OrbitSpace H → ℂ) (O : Set (OrbitSpace H)) (v : EnergySpace d),
      SmoothTest χ ∧ IsOpen O ∧ tsupport φ ⊆ O ∧
        Set.EqOn χ (fun _ => 1) O ∧ Represents v φ := by
  classical
  let : T2Space (OrbitSpace H) := geom.2.2.1.1
  obtain ⟨n, c, b, hb, O, hO, hsub, hsum⟩ := normalized_cutoff_cover geom hφ.1
  let w (j : Fin n) (x : OrbitSpace H) : ℂ := (quotientBump (c j) (b j) x : ℂ)
  let χ (x : OrbitSpace H) : ℂ := ∑ j, w j x
  have hwcompact (j : Fin n) : HasCompactSupport (w j) :=
    (quotientBump_compactSupport (c j) (hb j).2.1 (hb j).2.2).comp_left Complex.ofReal_zero
  have hχc (I : Finset (Fin n)) : HasCompactSupport (fun x => ∑ j ∈ I, w j x) := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero
    | insert j I hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hwcompact j).add ih
  have hws (j : Fin n) : ContDiffOn ℝ ∞ (liftScalar (w j)) upper := by
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (lift_quotientBump_smooth geom.2.2.1 (c j) (hb j).1 (hb j).2.1 (hb j).2.2)).congr ?_
    intro x hx
    simp only [liftScalar, liftReal, dite_eq_left hx, w, Function.comp_apply, Complex.ofRealCLM_apply]
  have hχs : ContDiffOn ℝ ∞ (liftScalar χ) upper := by
    refine (ContDiffOn.sum (s := Finset.univ) fun j _ => hws j).congr ?_
    intro x hx
    simp only [liftScalar, dite_eq_left hx, χ]
  obtain ⟨v, hv, _⟩ := smoothTest_representation geom d φ hφ
  refine ⟨χ, O, v, ⟨hχc Finset.univ, hχs⟩, hO, hsub, ?_, hv⟩
  intro x hx
  change (∑ j, (quotientBump (c j) (b j) x : ℂ)) = 1
  rw [← Complex.ofReal_sum, hsum x hx, Complex.ofReal_one]


set_option backward.isDefEq.respectTransparency false in
theorem local_continuation : localContinuationStatement := by
  intro ν π a H m geom hInv T hT d e
  obtain ⟨χ₀, b, B, hχ₀, hb, hData⟩ := cutoff_from_cusp_means ν π a H geom.2.2.1 hT d e
  let V₀ := cutoffMean e χ₀ (fun i => meanLeading ν π a (e.endAt i).representative) b
  have hB : MeromorphicOn B continuationDomain := by
    obtain ⟨_, _, _, hB, _⟩ := hData
    exact hB
  have hInit (s : ℂ) (hs : s ∈ convergenceDomain) :
      ∃ (u : EnergySpace d) (f : OrbitSpace H → ℂ),
        (∀ p : Upper, f (project H p) = combination ν π a p.val s) ∧
        Represents u (f - V₀ s) ∧ HasZeroMeans e u ∧ ∀ v, WeakEquation s u v (B s) := by
    obtain ⟨u, f, hval, hrep, hzero, _, hweak⟩ :=
      initial_weak_equation ν π a H geom hInv T hT d e V₀ B hData s hs
    exact ⟨u, f, hval, hrep, hzero, hweak⟩
  obtain ⟨S, U₀, hS, hmean, hU, hagree, hweak⟩ :=
    continue_remainder ν π a H hT geom d e V₀ B hB hInit
  have hUD : MeromorphicOn (fun s => (U₀ s).val) continuationDomain :=
    fun s hs => meromorphic_map S.subtypeL (hU s hs)
  have hlocal :=
    ZContinuationLocalEnergy.local_continuation ν π a H geom hInv T hT d e χ₀ b hχ₀ hb
      (fun s => (U₀ s).val) hUD hagree
  refine ⟨V₀, B, S, U₀, hData, hS, hmean, hU, hagree, hweak, test_localization geom d, ?_⟩
  intro χ hχ
  obtain ⟨Fχ, hFχ, hrep, htest⟩ := hlocal χ hχ
  refine ⟨Fχ, hFχ, hrep, ?_⟩
  intro φ hφ hsupport v hv s hs
  simpa only [WeakEquation, l2Pair, inner_zero_right] using htest φ hφ hsupport v hv s hs

end
end LocalUniformity.Eisenstein.ZContinuation
