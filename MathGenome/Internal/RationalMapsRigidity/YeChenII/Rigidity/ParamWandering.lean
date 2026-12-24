import Mathlib.Algebra.Polynomial.Roots
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ParamWandering
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClBall
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWandertail
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWanderOperator
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWanderKernel
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWanderMoments
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDimension
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

local instance paramWanderingPlaneAreaFiniteOnCompacts :
    IsFiniteMeasureOnCompacts DiskSpec.planeArea :=
  inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℂ))
local instance paramWanderingPlaneAreaNullSingletons : NullSingletonClass DiskSpec.planeArea :=
  inferInstanceAs (NullSingletonClass (volume : Measure ℂ))
local instance paramWanderingPlaneAreaOpenPositive :
    Measure.IsOpenPosMeasure DiskSpec.planeArea :=
  inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure ℂ))

open DiskSpec (S sphereFinite sphereInfty unitDisk planeArea)
open DynSpec (fatouSet fatouComponent juliaSet)
open RatdefsSpec (Rat ratIterate)
open ClWandertailSpec (orbitComponent)
open ClTransportWanderSpec (BoundedDiskCoefficients DiskChart WanderingTail)
open ClSectionSpec (holomorphicSections infinitesimalConjugacy vectorFieldSection)

open private iterate_mem_fatou from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWandertail

/-- Start the tail away from infinity so that on the disk interior the weak
equation can be pulled back in the standard finite coordinate. -/
private theorem tail_avoiding_infinity {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {x : S} (hx : x ∈ fatouSet f)
    (hw : Pairwise (Disjoint on orbitComponent f x)) :
    ∃ U : ℕ → Set S, WanderingTail f U ∧ sphereInfty ∉ U 0 := by
  obtain ⟨N, hN⟩ := wandering_tail f hd hx hw
  have makeTail (k : ℕ) (hk : N ≤ k) :
      WanderingTail f (fun n => orbitComponent f x (k + n)) := by
    constructor
    · exact fun n => ⟨ratIterate f (k + n) x, iterate_mem_fatou f hx _, rfl⟩
    · exact fun n => (hN (k + n) (by omega)).2.2.2.1
    · intro i j hij
      exact hw (show k + i ≠ k + j by omega)
    · intro n
      obtain ⟨b, hb, hmap, hinv, hleft, hright⟩ := (hN (k + n) (by omega)).2.2.2.2
      exact ⟨b, hb, hmap, hinv, hleft, hright⟩
  by_cases h : sphereInfty ∈ orbitComponent f x N
  · refine ⟨fun n => orbitComponent f x (N + 1 + n), makeTail (N + 1) (by omega), ?_⟩
    intro hn
    exact Set.disjoint_left.mp (hw (show N ≠ N + 1 + 0 by omega)) h hn
  · exact ⟨fun n => orbitComponent f x (N + n), makeTail N le_rfl, by simpa using h⟩

open GermSpec (Model Holomorphic chart chosenChart coordinateMap ConformalChartAt)
open QcweakSpec (ConformalPlaneCoordinate)
open private homeChart homeChart_equiv holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private standard_conformal from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
open private mobiusHomeomorph from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar

private def diskHomeomorph {U : Set S} {g : ℂ → S} {h : S → ℂ}
    (hc : DiskChart U g h) : OpenPartialHomeomorph ℂ S := by
  obtain ⟨hg, hh, hgm, hhm, hl, hr⟩ := hc
  have hh' := (Germs.holomorphic_iff (M := .sphere) (N := .plane) U h).mp hh
  exact ⟨⟨⟨g, h, unitDisk, U, hgm, hhm, hl, hr⟩,
    fun z hz => (hg.2 z hz).1.continuousWithinAt,
    fun p hp => (hh'.2 p hp).1.continuousWithinAt⟩, hg.1, hh'.1⟩

private theorem diskHomeomorph_conformal {U : Set S} {g : ℂ → S} {h : S → ℂ}
    (hc : DiskChart U g h) {z : ℂ} (hz : z ∈ unitDisk) :
    ConformalChartAt (M := .sphere) (diskHomeomorph hc).symm (g z) := by
  have hp := hc.2.2.1 hz
  let c := chosenChart .sphere (g z)
  have hcg : g z ∈ (chart c).source := Germs.chart_valid .sphere _
  have hg := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) unitDisk g).mp
    hc.1).2 z hz |>.2 () c (by trivial) hcg
  have hh := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) U h).mp
    hc.2.1).2 (g z) hp |>.2 c () hcg (by trivial)
  refine ⟨hp, ?_, hh⟩
  change D12Complex.HolomorphicGermAt (fun w => chart c (g w)) (h (g z))
  rw [hc.2.2.2.2.1 hz]
  exact hg

private def mobiusCoordinate (M : D12Complex.Mobius.Coefficients)
    (hM : D12Complex.Mobius.Regular M) : OpenPartialHomeomorph S ℂ :=
  (mobiusHomeomorph M hM).transOpenPartialHomeomorph (homeChart (M := .sphere) .finite)

private theorem mobiusCoordinate_conformal (M : D12Complex.Mobius.Coefficients)
    (hM : D12Complex.Mobius.Regular M) {x : S} (hx : x ∈ (mobiusCoordinate M hM).source) :
    ConformalChartAt (M := .sphere) (mobiusCoordinate M hM) x := by
  let k := homeChart (M := .sphere) .finite
  let c := homeChart (M := .sphere) (chosenChart .sphere x)
  let m := mobiusHomeomorph M hM
  have hx' : m x ∈ k.source := hx
  have hc : x ∈ c.source := by
    rw [show c.source = (chart (chosenChart .sphere x)).source by
      exact congrArg PartialEquiv.source (homeChart_equiv _)]
    exact Germs.chart_valid .sphere x
  obtain ⟨hf, hg, _, _⟩ := D12Complex.Mobius.mobiusMap_biholomorphic M hM
  have hh := (Germs.conformal_chart_change c k hf (mem_univ x)
    (standard_conformal _ hc) (standard_conformal _ hx')).1
  change Holomorphic (M := .sphere) (N := .sphere) univ m.symm at hg
  have hc' : ConformalChartAt (M := .sphere) c (m.symm (m x)) := by
    rw [m.symm_apply_apply]
    exact standard_conformal _ hc
  have hh' := (Germs.conformal_chart_change k c hg (mem_univ (m x))
    (standard_conformal _ hx') hc').1
  refine ⟨hx, ?_, ?_⟩
  · rw [← homeChart_equiv (chosenChart .sphere x)]
    exact hh'
  · rw [← homeChart_equiv (chosenChart .sphere x)]
    exact hh

private theorem project_disk {U : Set S} {g : ℂ → S} {h : S → ℂ}
    (hc : DiskChart U g h) (e : OpenPartialHomeomorph S ℂ) (hU : U ⊆ e.source)
    (he : ∀ x ∈ e.source, ConformalChartAt (M := .sphere) e x) :
    let G := (diskHomeomorph hc).trans e
    G.source = unitDisk ∧ ConformalPlaneCoordinate G ∧ G.target = e '' U := by
  let D := diskHomeomorph hc
  let G := D.trans e
  have hsrc : G.source = unitDisk := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.mpr (fun z hz => hU (hc.2.2.1 hz))
  have htgt : G.target = e '' U := by
    rw [OpenPartialHomeomorph.trans_target'']
    exact congrArg (e '' ·) (inter_eq_right.mpr hU)
  refine ⟨hsrc, ⟨?_, ?_⟩, htgt⟩
  · intro z hz
    have hz' : z ∈ unitDisk := hsrc ▸ hz
    have hp : g z ∈ U := hc.2.2.1 hz'
    have H := (Germs.conformal_chart_change (M := .sphere) (N := .sphere) D.symm e
      (f := id) (U := univ) (holomorphic_id (M := .sphere))
      (mem_univ (g z)) (diskHomeomorph_conformal hc hz') (he _ (hU hp))).1
    have eq : D.symm (g z) = z := hc.2.2.2.2.1 hz'
    rw [eq] at H
    exact H.differentiableAt.differentiableWithinAt
  · intro w hw
    have hw' : w ∈ e.target ∩ e.symm ⁻¹' D.target :=
      OpenPartialHomeomorph.trans_target D e ▸ hw
    have hp : e.symm w ∈ U := hw'.2
    have hhz := hc.2.2.2.1 hp
    have heq := hc.2.2.2.2.2 hp
    have hd := diskHomeomorph_conformal hc hhz
    rw [heq] at hd
    have he' : e.symm w ∈ e.source := e.map_target hw'.1
    have H := (Germs.conformal_chart_change (M := .sphere) (N := .sphere) e D.symm
      (f := id) (U := univ) (holomorphic_id (M := .sphere))
      (mem_univ (e.symm w)) (he _ he') hd).1
    rw [e.right_inv hw'.1] at H
    exact H.differentiableAt.differentiableWithinAt

private def momentPolynomial {n : ℕ} (a : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ i, a i * star z ^ i.val

private theorem momentPolynomial_memLp {n : ℕ} (a : Fin n → ℂ) :
    MemLp (momentPolynomial a) ∞ (planeArea.restrict unitDisk) := by
  have hcont : Continuous (momentPolynomial a) := by
    unfold momentPolynomial
    fun_prop
  let : IsFiniteMeasure (planeArea.restrict unitDisk) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_ball_lt_top (μ := planeArea) (x := (0 : ℂ)) (r := 1)⟩
  apply MemLp.of_bound hcont.aestronglyMeasurable (∑ i, ‖a i‖)
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet unitDisk)]
    with z hz
  have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  calc
    ‖momentPolynomial a z‖ ≤ ∑ i, ‖a i * star z ^ i.val‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow, norm_star]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz')

private def momentCoefficients (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] BoundedDiskCoefficients where
  toFun a := (momentPolynomial_memLp a).toLp (momentPolynomial a)
  map_add' a b := by
    have h : momentPolynomial (a + b) = momentPolynomial a + momentPolynomial b := by
      funext z
      simp [momentPolynomial, add_mul, Finset.sum_add_distrib]
    simp only [h]
    exact MemLp.toLp_add (momentPolynomial_memLp a) (momentPolynomial_memLp b)
  map_smul' c a := by
    have h : momentPolynomial (c • a) = c • momentPolynomial a := by
      funext z
      simp [momentPolynomial, Finset.mul_sum, mul_assoc]
    simp only [RingHom.id_apply, h]
    exact MemLp.toLp_const_smul c (momentPolynomial_memLp a)

/-- Pair the antiholomorphic polynomial with its conjugate using the moments. -/
private theorem momentPolynomial_eq_zero {n : ℕ} (a : Fin n → ℂ)
    (hm : ∀ j : ℕ, (∫ z in unitDisk, momentPolynomial a z * z ^ j ∂planeArea) = 0) :
    a = 0 := by
  classical
  let μ := planeArea.restrict unitDisk
  have mem {E : Type} [NormedAddCommGroup E] (f : ℂ → E)
      (hf : Continuous f) : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact (μ := planeArea)
      (isCompact_closedBall (0 : ℂ) 1)).mono_set Metric.ball_subset_closedBall
  have hi : (∫ z, momentPolynomial a z * star (momentPolynomial a z) ∂μ) = 0 := by
    have he : (fun z => momentPolynomial a z * star (momentPolynomial a z)) =
        fun z => ∑ i : Fin n, star (a i) * (momentPolynomial a z * z ^ i.val) := by
      funext z
      conv_lhs => rhs; unfold momentPolynomial
      simp only [star_sum, star_mul, star_pow, star_star, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he, integral_finsetSum]
    · simp [integral_const_mul, hm, μ]
    · intro i _
      apply mem
      unfold momentPolynomial
      fun_prop
  have hnonneg : ∀ z, 0 ≤ ‖momentPolynomial a z‖ ^ 2 := fun _ => sq_nonneg _
  have hreal : (∫ z, ‖momentPolynomial a z‖ ^ 2 ∂μ) = 0 := by
    let F := fun z => momentPolynomial a z * star (momentPolynomial a z)
    have hf : Integrable F μ := mem F (by unfold F momentPolynomial; fun_prop)
    have h := congrArg (RCLike.re (K := ℂ)) hi
    rw [← integral_re hf] at h
    change (∫ z, (F z).re ∂μ) = 0 at h
    have heq (z : ℂ) : (F z).re = ‖momentPolynomial a z‖ ^ 2 := by
      change (momentPolynomial a z * (starRingEnd ℂ) (momentPolynomial a z)).re = _
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [heq] using h
  have hint : Integrable (fun z => ‖momentPolynomial a z‖ ^ 2) μ := by
    exact mem _ (by unfold momentPolynomial; fun_prop)
  have haz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hint).mp hreal
  have hae : momentPolynomial a =ᵐ[μ] 0 := haz.mono fun z hz => by
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)
  let P : Polynomial ℂ := ∑ i : Fin n, Polynomial.monomial i.val (star (a i))
  have hP (z : ℂ) : P.eval z = star (momentPolynomial a z) := by
    simp [P, momentPolynomial, Polynomial.eval_finsetSum, star_mul, star_pow, mul_comm]
  have hPzero : P = 0 := by
    by_contra hp
    have hnull := (Polynomial.finite_setOfPred_isRoot hp).measure_zero (μ := μ)
    have hfull : ∀ᵐ z ∂μ, z ∈ {z | P.IsRoot z} := hae.mono fun z hz => by
      change P.eval z = 0
      rw [hP]
      simp [hz]
    have hμ : μ univ = 0 := by
      have hcompl : μ {z | P.IsRoot z}ᶜ = 0 := ae_iff.mp hfull
      apply le_antisymm _ zero_le
      simpa only [union_compl_self, hnull, hcompl, add_zero] using
        measure_union_le (μ := μ) {z | P.IsRoot z} {z | P.IsRoot z}ᶜ
    have hpos : 0 < μ univ := by
      dsimp [μ]
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact IsOpen.measure_pos planeArea Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact hpos.ne' hμ
  ext i
  have h := congrArg (fun p : Polynomial ℂ => p.coeff i.val) hPzero
  have he (j : Fin n) : j.val = i.val ↔ j = i := Fin.ext_iff.symm
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he] using h

private theorem dimension_contradiction {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (A : BoundedDiskCoefficients →ₗ[ℂ] holomorphicSections f.val)
    (hm : ∀ ω, A ω = 0 → ∀ j : ℕ, (∫ z in unitDisk, ω z * z ^ j ∂planeArea) = 0) :
    False := by
  let L := A.comp (momentCoefficients (2 * d + 2))
  have hL : Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    apply momentPolynomial_eq_zero a
    intro j
    rw [← hm _ ha j]
    apply integral_congr_ae
    exact ((momentPolynomial_memLp a).coeFn_toLp).symm.mono fun z hz => congrArg (fun w : ℂ => w * z ^ j) hz
  obtain ⟨hfinite, hdim, _⟩ := holomorphic_sections_finrank hd f
  let := hfinite
  have hc := LinearMap.finrank_le_finrank_of_injective hL
  simp only [hdim, Module.finrank_pi_fintype, CommSemiring.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hc
  omega

open QcSpec (HasWeakDbar HasSphereVectorDbar sourceCoordinateDomain)
open CoefficientSpec (SphereVectorField SphereCoefficient sphereVectorIn sphereCoefficientIn
  planeSphereBeltramiPull planeVectorPull)
open QcvariationSpec (solution vectorInChart)
open private weakDbar_mono weakDbar_congr from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClChain
open private conformal_deriv_ne_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private boundary_point log_modulus_on_convex_set logarithm_boundary_bound
  closure_component_mem from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWanderKernel
open private chartOverlap transition_germ vector_pull_standard_agrees
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcvariation
open private coordinate_target from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection

private theorem disk_decay (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : ConformalPlaneCoordinate G) (hs : G.source = unitDisk)
    (hb : Bornology.IsBounded G.target) (v : ℂ → ℂ)
    (hv : ∀ b ∈ frontier G.target, v b = 0)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hmod : ∀ z ∈ closure G.target, ∀ w ∈ closure G.target,
      0 < dist z w → dist z w < δ →
      ‖v z - v w‖ ≤ C * dist z w * (1 + |Real.log (dist z w)|)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ unitDisk,
      ‖planeVectorPull G v z‖ ≤ B * (1 - ‖z‖) * (1 + |Real.log (1 - ‖z‖)|) := by
  let R := Metric.diam (closure G.target)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / δ) (one_lt_two : (1 : ℝ) < 2)
  have hR : R < 2 ^ n * δ := (div_lt_iff₀ hδ).mp hn
  let a := ‖deriv G 0‖ / 32
  have ha : 0 < a :=
    div_pos (norm_pos_iff.mpr (conformal_deriv_ne_zero hG
      (hs.symm ▸ Metric.mem_ball_self (x := (0 : ℂ)) zero_lt_one))) (by norm_num)
  let L := 3 + |Real.log a| + |Real.log R|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨2 * C * 2 ^ n * L, by positivity, ?_⟩
  intro z hz
  let τ := 1 - ‖z‖
  have ht : 0 < τ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hzs : z ∈ G.source := hs.symm ▸ hz
  let r := Metric.infDist (G z) (frontier G.target)
  obtain ⟨b, hbf, hd, hd'⟩ := boundary_point G hb hzs
  have hcl : G z ∈ closure G.target := subset_closure (G.map_source hzs)
  have hrR : r ≤ R := hd.trans_le (Metric.dist_le_diam_of_mem hb.closure hcl hbf.1)
  obtain ⟨_, hup, hlo⟩ := disk_boundary_distance G hG hs hb z hz
  have hr : 0 < r := lt_of_lt_of_le (show 0 < a * τ ^ 2 by positivity) hlo
  have hlog := logarithm_boundary_bound ha ht hlo hrR
  have hball : Metric.ball (G z) r ⊆ G.target := by
    simpa only [r, hd'] using (Metric.ball_infDist_compl_subset (x := G z) (s := G.target))
  have hclosed : Metric.closedBall (G z) r ⊆ closure G.target := by
    rw [← closure_ball _ hr.ne']
    exact closure_mono hball
  have hbball : b ∈ Metric.closedBall (G z) r := by
    rw [Metric.mem_closedBall, dist_comm, ← hd]
  have hval := log_modulus_on_convex_set (convex_closedBall (G z) r) v hC
    (fun _ hx _ hy => hmod _ (hclosed hx) _ (hclosed hy)) n
    (G z) (Metric.mem_closedBall_self hr.le) b hbball (hd ▸ hr) (hd ▸ hrR.trans_lt hR)
  rw [hv b hbf, sub_zero, ← hd] at hval
  change ‖v (G z) / deriv G z‖ ≤ 2 * C * 2 ^ n * L * τ * (1 + |Real.log τ|)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (conformal_deriv_ne_zero hG hzs))]
  calc
    ‖v (G z)‖ ≤ C * 2 ^ n * r * (1 + |Real.log r|) := hval
    _ ≤ C * 2 ^ n * (2 * τ * ‖deriv G z‖) * (L * (1 + |Real.log τ|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hup (by positivity)) hlog (by positivity)
        (by positivity)
    _ = _ := by ring

private theorem disk_weak_equation {U : Set S} {g : ℂ → S} {h : S → ℂ}
    (hc : DiskChart U g h) (hInfinity : sphereInfty ∉ U)
    (V : SphereVectorField) (ν : SphereCoefficient univ)
    (hV : Continuous (CoefficientSpec.SphereVectorField.finite V)) (hw : HasSphereVectorDbar univ V ν)
    (ω : BoundedDiskCoefficients)
    (hae : planeSphereBeltramiPull g ν =ᵐ[planeArea.restrict unitDisk] ω) :
    let T := planeVectorPull (DiskSpec.finiteChart ∘ g) (CoefficientSpec.SphereVectorField.finite V)
    ContinuousOn T unitDisk ∧ HasWeakDbar unitDisk T ω := by
  let e := homeChart (M := .sphere) .finite
  let G := (diskHomeomorph hc).trans e
  have hU : U ⊆ e.source := fun x hx => show x ≠ sphereInfty from fun eq => hInfinity (eq ▸ hx)
  obtain ⟨hs, hG, _⟩ := project_disk hc e hU (fun _ hx => standard_conformal _ hx)
  have hdom : sourceCoordinateDomain univ .finite = univ := by
    have ht := eq_univ_of_forall (coordinate_target .finite)
    simp [QcSpec.sourceCoordinateDomain, ht]
  have hfin : HasWeakDbar univ (CoefficientSpec.SphereVectorField.finite V) (sphereCoefficientIn .finite ν) := by
    have hh := hw.2 SphereCoordinate.finite
    change HasWeakDbar (sourceCoordinateDomain univ .finite) (CoefficientSpec.SphereVectorField.finite V)
      (sphereCoefficientIn .finite ν) at hh
    rwa [hdom] at hh
  have hd := conformal_vector_dbar G hG (weakDbar_mono hfin G.open_target (subset_univ _))
  change HasWeakDbar G.source (planeVectorPull G (CoefficientSpec.SphereVectorField.finite V))
    (fun z => sphereCoefficientIn .finite ν (G z) * (star (deriv G z) / deriv G z)) at hd
  rw [hs] at hd
  refine ⟨?_, weakDbar_congr hd EventuallyEq.rfl (EventuallyEq.trans ?_ hae)⟩
  · change ContinuousOn (planeVectorPull G (CoefficientSpec.SphereVectorField.finite V)) unitDisk
    rw [← hs]
    intro z hz
    have hz' := G.open_source.mem_nhds hz
    have hg' := (hG.1 z hz).differentiableAt hz'
    have hder := ((hG.1.analyticOnNhd G.open_source) z hz).deriv.continuousAt
    exact ((hV.continuousAt.comp hg'.continuousAt).div hder
      (conformal_deriv_ne_zero hG hz)).continuousWithinAt
  · filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet unitDisk)]
      with z hz
    have hp := hU (hc.2.2.1 hz)
    have eq : sphereFinite (G z) = g z := e.left_inv hp
    change ν (sphereFinite (G z)) * (star (deriv G z) / deriv G z) =
      planeSphereBeltramiPull g ν z
    rw [eq]
    change _ = CoefficientSpec.planeSphereBeltramiPull g ν z
    unfold CoefficientSpec.planeSphereBeltramiPull CoefficientSpec.planeSphereBeltramiFactor
    rw [ite_eq_right (show g z ≠ sphereInfty from hp), CoefficientSpec.beltramiPullValue, one_mul]
    rfl

/-- Use the finite chart for the weak equation and the bounded chart for the
boundary estimate. The chain rule identifies the two disk coefficients. -/
private theorem disk_moments_in_mobius_chart {d : ℕ} (f : Rat d) {x : S} {U : Set S}
    (hcomp : U = fatouComponent f x) {g : ℂ → S} {h : S → ℂ}
    (hc : DiskChart U g h) (hInfinity : sphereInfty ∉ U)
    (e : OpenPartialHomeomorph S ℂ) (he : ∀ p ∈ e.source, ConformalChartAt (M := .sphere) e p)
    (hU : U ⊆ e.source) (hb : Bornology.IsBounded (e '' U))
    (hclos : closure (e '' U) ⊆ e.target)
    (V : SphereVectorField) (ν : SphereCoefficient univ) (ω : BoundedDiskCoefficients)
    (hV : ∀ c, Continuous (sphereVectorIn c V)) (hw : HasSphereVectorDbar univ V ν)
    (hk : infinitesimalConjugacy f.val (vectorFieldSection V) = 0)
    (hae : planeSphereBeltramiPull g ν =ᵐ[planeArea.restrict unitDisk] ω)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hmod : ∀ z ∈ closure (e '' U), ∀ w ∈ closure (e '' U),
      0 < dist z w → dist z w < δ →
      ‖vectorInChart e V z - vectorInChart e V w‖ ≤
        C * dist z w * (1 + |Real.log (dist z w)|)) :
    ∀ j : ℕ, (∫ z in unitDisk, ω z * z ^ j ∂planeArea) = 0 := by
  let G := (diskHomeomorph hc).trans e
  obtain ⟨hs, hG, ht⟩ := project_disk hc e hU he
  have hzV := kernel_zero_on_julia f V (fun c => (hV c).continuousOn) hk
  have hv (b : ℂ) (hbf : b ∈ frontier G.target) : vectorInChart e V b = 0 := by
    have hbt : b ∈ e.target := hclos (ht ▸ hbf.1)
    have hpb : e.symm b ∈ closure U := by
      refine closure_mono ?_ (mem_closure_image (e.continuousAt_symm hbt) (ht ▸ hbf.1))
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      simpa only [e.left_inv (hU hp)] using hp
    have hpj : e.symm b ∈ juliaSet f := by
      intro hF
      have hh := closure_component_mem (hcomp ▸ hpb) hF
      apply hbf.2
      rw [G.open_target.interior_eq, ht]
      exact ⟨e.symm b, hcomp.symm ▸ hh, e.right_inv hbt⟩
    let c := chosenChart .sphere (e.symm b)
    have hcs : e.symm b ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere _
    have hvz := vectorFieldSection_in V c (sphereCoordinate c (e.symm b))
    change ClSectionSpec.sectionValueIn id c (vectorFieldSection V)
      ((sphereCoordinate c).symm (sphereCoordinate c (e.symm b))) =
        sphereVectorIn c V (sphereCoordinate c (e.symm b)) at hvz
    rw [(sphereCoordinate c).left_inv hcs] at hvz
    have hzero := hzV _ hpj
    change sphereVectorIn c V (sphereCoordinate c (e.symm b)) /
      deriv (GermSpec.chart c ∘ e.symm) b = 0
    rw [← hvz]
    simp [ClSectionSpec.sectionValueIn, hzero]
  obtain ⟨B, hB, hbound⟩ := disk_decay G hG hs (ht.symm ▸ hb)
    (vectorInChart e V) hv C δ hC hδ (ht.symm ▸ hmod)
  obtain ⟨hT, hd⟩ := disk_weak_equation hc hInfinity V ν (hV .finite) hw ω hae
  apply wander_moments hT hd (Lp.memLp ω)
  refine ⟨B, hB, fun z hz => ?_⟩
  convert hbound z hz using 2
  have hzG : z ∈ G.source := hs.symm ▸ hz
  have hp : g z ∈ e.source := hU (hc.2.2.1 hz)
  have hq : e.symm (G z) = g z := e.left_inv hp
  have hGz : G z ∈ e.target := e.map_source hp
  let F := (homeChart (M := .sphere) .finite) ∘ e.symm
  have hOv : G z ∈ chartOverlap e .finite := by
    refine ⟨hGz, ?_⟩
    change e.symm (G z) ≠ sphereInfty
    rw [hq]
    exact fun eq => hInfinity (eq ▸ hc.2.2.1 hz)
  have hF := transition_germ e he .finite hOv
  change D12Complex.HolomorphicGermAt F (G z) ∧ deriv F (G z) ≠ 0 at hF
  have hGd := (hG.1 z hzG).differentiableAt (G.open_source.mem_nhds hzG)
  have hEq : F ∘ G =ᶠ[𝓝 z] DiskSpec.finiteChart ∘ g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw'
    exact congrArg (homeChart (M := .sphere) .finite)
      (e.left_inv (hU (hc.2.2.1 hw')))
  have hdEq := hEq.deriv_eq
  rw [deriv_comp z hF.1.differentiableAt hGd] at hdEq
  change (CoefficientSpec.SphereVectorField.finite V) (DiskSpec.finiteChart (g z)) / deriv (DiskSpec.finiteChart ∘ g) z =
    vectorInChart e V (G z) / deriv G z
  rw [vector_pull_standard_agrees e he .finite hOv V]
  change (CoefficientSpec.SphereVectorField.finite V) (DiskSpec.finiteChart (g z)) / deriv (DiskSpec.finiteChart ∘ g) z =
    ((CoefficientSpec.SphereVectorField.finite V) (DiskSpec.finiteChart (e.symm (G z))) / deriv F (G z)) / deriv G z
  rw [hq, ← hdEq, div_div]

theorem param_wandering : ParamWanderingSpec.param_wandering_type := by
  intro d B t x hx hw
  let f := B.rat t
  obtain ⟨U, hU, hInfinity⟩ := tail_avoiding_infinity f B.degree_ge_two hx hw
  obtain ⟨p, M, hp, hM, hMp, hb, g, h, hc⟩ := wandering_disk_chart f U hU
  let e := mobiusCoordinate M hM
  have hsub : U 0 ⊆ e.source := by
    intro y hy
    change D12Complex.Mobius.mobiusMap M y ≠ sphereInfty
    intro heq
    have he := (D12Complex.Mobius.mobiusMap_bijective M hM).1 (heq.trans hMp.symm)
    exact Set.disjoint_left.mp (hU.disjoint (by decide : (0 : ℕ) ≠ 1)) hy (he.symm ▸ hp)
  have he : ∀ y ∈ e.source, ConformalChartAt (M := .sphere) e y := fun _ hy =>
    mobiusCoordinate_conformal M hM hy
  have ht : e.target = univ := rfl
  have hΩ : e '' U 0 = PlanarSpec.chartDomain M (U 0) := by
    ext z
    change z ∈ e '' U 0 ↔ e.symm z ∈ U 0
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [e.left_inv (hsub hy)] using hy
    · intro hz
      exact ⟨e.symm z, hz, e.right_inv (ht.symm ▸ mem_univ z)⟩
  have hK : IsCompact (closure (e '' U 0)) :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, (hΩ.symm ▸ hb).closure⟩)
  have hclos : closure (e '' U 0) ⊆ e.target := by rw [ht]; exact subset_univ _
  obtain ⟨L, A, hA, hmod⟩ := wandering_operator f U hU g h hc
  obtain ⟨C, hC, δ, hδ, hmod⟩ := hmod e he _ hK hclos
  obtain ⟨y, _, hy⟩ := hU.component 0
  apply dimension_contradiction f B.degree_ge_two A
  intro ω hk
  obtain ⟨_, _, _, hpull, _, hV, hweak, hval⟩ := hA ω
  have hker : infinitesimalConjugacy f.val (vectorFieldSection (solution (L ω))) = 0 :=
    hval.symm.trans (congrArg Subtype.val hk)
  exact disk_moments_in_mobius_chart f hy hc hInfinity e he hsub (hΩ.symm ▸ hb) hclos
    (solution (L ω)) (L ω).val ω hV hweak hker hpull (C * ‖ω‖) δ
    (by positivity) hδ (fun z hz w hw => hmod ω z w hz hw)


end YeChenII
