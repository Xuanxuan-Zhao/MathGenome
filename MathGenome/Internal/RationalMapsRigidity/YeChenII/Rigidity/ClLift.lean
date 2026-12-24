import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClCover
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc
import Batteries.Tactic.OpenPrivate

open Set Function Filter Topology
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.ClLift

open ClCurveSpec ClQuadSpec ClLiftSpec
open DiskSpec (S sphereFinite sphereInfty finiteChart infinityChart)
open RatdefsSpec (Rat)

open private sphereQuadraticPull_in_charts from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc
open private analytic_germ chart_open chart_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private projection_patch baseChart usesReciprocal
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClCover
open private finite_derivative quartic_analytic reciprocal_analytic recip_leftInverse recip_ne
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClCurve
open private quartic_zero_iff recipProjection
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClCover

abbrev quarticDifferential : quarticDifferential_type := ClLiftSpec.quarticDifferential

private abbrev poly (s : Roots) : SphereCoordinate → ℂ → ℂ
  | .finite => quartic s
  | .reciprocal => reciprocalQuartic s

private abbrev baseKind : ChartKind → SphereCoordinate
  | .finite | .branch => .finite
  | .reciprocal => .reciprocal

private abbrev sign : SphereCoordinate → ℂ
  | .finite => 1
  | .reciprocal => -1

private def magnitude (d : ℕ) : ℂ := (Real.sqrt (d : ℝ) : ℂ)

private theorem magnitude_sq {d : ℕ} : magnitude d ^ 2 = (d : ℂ) := by
  unfold magnitude
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))

private theorem magnitude_ne {d : ℕ} (hd : 2 ≤ d) : magnitude d ≠ 0 := by
  intro he
  have h := magnitude_sq (d := d)
  rw [he, zero_pow (by decide)] at h
  exact (Nat.cast_ne_zero.mpr (by omega : d ≠ 0)) h.symm

private theorem poly_analytic (s : Roots) (a : SphereCoordinate) (z : ℂ) :
    AnalyticAt ℂ (poly s a) z := by
  cases a
  · exact quartic_analytic s z
  · exact reciprocal_analytic s z

private theorem coefficient_poly (s : Roots) (m : ℂ) (a : SphereCoordinate) (z : ℂ) :
    ClQuadSpec.sphereDifferentialIn a
      (⟨fun p => m * (quarticDifferential s).coefficient p⟩ :
        SphereQuadraticDifferential (univ : Set S)) z = m * (1 / poly s a z) := by
  unfold ClQuadSpec.sphereDifferentialIn
  rw [dite_eq_left (mem_univ _)]
  cases a
  · change (m * (1 / quartic s z)) * 1 ^ 2 = _
    simp
  · change (m * OnePoint.elim (D12Complex.infinityParametrization z) 1
      (fun w => 1 / quartic s w)) * (if z = 0 then 1 else -(z ^ 2)⁻¹) ^ 2 =
      m * (1 / reciprocalQuartic s z)
    by_cases hz : z = 0
    · simp [hz, D12Complex.infinityParametrization_zero, reciprocalQuartic, OnePoint.elim, D12Complex.sphereInfty, OnePoint.infty]
    · have hr := ClCover.quadratic_reciprocal s z hz
      rw [(hasDerivAt_inv hz).deriv] at hr
      rw [D12Complex.infinityParametrization_ne_zero z hz, ite_eq_right hz]
      change (m * (1 / quartic s z⁻¹)) * (-(z ^ 2)⁻¹) ^ 2 =
        m * (1 / reciprocalQuartic s z)
      rw [← hr]
      ring

private theorem coefficient_q (s : Roots) (a : SphereCoordinate) (z : ℂ) :
    ClQuadSpec.sphereDifferentialIn a (quarticDifferential s) z = 1 / poly s a z := by
  simpa only [one_mul] using coefficient_poly s 1 a z

private theorem chart_target (a : SphereCoordinate) : (sphereCoordinate a).target = univ := by
  cases a <;> rfl

private theorem chart_parameter_inj (a : SphereCoordinate) :
    Injective (sphereCoordinate a).symm :=
  fun _ _ h => (sphereCoordinate a).symm.injOn (by change _ ∈ (sphereCoordinate a).target; rw [chart_target]; trivial)
    (by change _ ∈ (sphereCoordinate a).target; rw [chart_target]; trivial) h

private theorem base_analytic {d : ℕ} (f : Rat d) (a b : SphereCoordinate) {z : ℂ}
    (hz : f.val ((sphereCoordinate a).symm z) ∈ (sphereCoordinate b).source) :
    AnalyticAt ℂ (sphereCoordinate b ∘ f.val ∘ (sphereCoordinate a).symm) z := by
  have hx : z ∈ (sphereCoordinate a).target := by rw [chart_target]; trivial
  have h := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp
    (rat_holomorphic f)).2 ((sphereCoordinate a).symm z) (mem_univ _)
  have h' := analytic_germ.mp (h.2 a b ((sphereCoordinate a).map_target hx) hz)
  change AnalyticAt ℂ (sphereCoordinate b ∘ f.val ∘ (sphereCoordinate a).symm)
    (sphereCoordinate a ((sphereCoordinate a).symm z)) at h'
  rwa [(sphereCoordinate a).right_inv hx] at h'

private theorem rat_continuous {d : ℕ} (f : Rat d) : Continuous f.val :=
  continuous_iff_continuousAt.mpr fun p => (((Germs.holomorphic_iff
    (M := .sphere) (N := .sphere) _ _).mp (rat_holomorphic f)).2 p (mem_univ _)).1

private theorem finite_preimage_of_fibers {A B : Type*} (g : A → B)
    (hg : ∀ b : B, {a | g a = b}.Finite) {V : Set B} (hV : V.Finite) :
    (g ⁻¹' V).Finite := by
  have he : g ⁻¹' V = ⋃ b ∈ V, {a | g a = b} := by ext a; simp
  rw [he]
  exact hV.biUnion fun b _ => hg b

private theorem avoids_finite (A : Set ℂ) (hA : A.Finite) (u : ℂ) :
    ∀ᶠ v in 𝓝[≠] u, v ∉ A := by
  have h : u ∈ (A \ {u})ᶜ := by simp
  have hN : ∀ᶠ v in 𝓝[≠] u, v ∈ (A \ {u})ᶜ :=
    nhdsWithin_le_nhds (hA.sdiff.isClosed.isOpen_compl.mem_nhds h)
  filter_upwards [hN, self_mem_nhdsWithin (s := {u}ᶜ) (a := u)] with v hv hv'
  exact fun H => hv ⟨H, hv'⟩

private theorem poly_ne_of_avoids (s : Roots) (a : SphereCoordinate) {z : ℂ}
    (h : (sphereCoordinate a).symm z ∉ ClCover.branchValues s) : poly s a z ≠ 0 := by
  cases a
  · intro hq
    obtain ⟨i, hi⟩ := (quartic_zero_iff s z).mp hq
    exact h ⟨i, congrArg sphereFinite hi⟩
  · by_cases hz : z = 0
    · simp [hz, reciprocalQuartic]
    · rw [show poly s .reciprocal z = quartic s z⁻¹ * z ^ 4 by
        have hf (i : Fin 4) : 1 - s i * z = (z⁻¹ - s i) * z := by
          rw [sub_mul, inv_mul_cancel₀ hz]
        simp only [poly, reciprocalQuartic, quartic, hf, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      refine mul_ne_zero (fun hq => ?_) (pow_ne_zero 4 hz)
      obtain ⟨i, hi⟩ := (quartic_zero_iff s z⁻¹).mp hq
      exact h ⟨i, (congrArg sphereFinite hi).trans
        (D12Complex.infinityParametrization_ne_zero z hz).symm⟩

private def Multiplier (s : Roots) {d : ℕ} (f : Rat d) : Prop :=
  sphereQuadraticGermEq (sphereQuadraticPull f.val (quarticDifferential s))
    ⟨fun p => (d : ℂ) * (quarticDifferential s).coefficient p⟩

/-- Clear the poles of the pullback identity in the chosen sphere coordinates. -/
private theorem cleared_identity (s : Roots) {d : ℕ} (f : Rat d) (hf : Multiplier s f)
    (a b : SphereCoordinate) {z : ℂ}
    (hz : f.val ((sphereCoordinate a).symm z) ∈ (sphereCoordinate b).source) :
    let g := sphereCoordinate b ∘ f.val ∘ (sphereCoordinate a).symm
    poly s a z * deriv g z ^ 2 = (d : ℂ) * poly s b (g z) := by
  let g := sphereCoordinate b ∘ f.val ∘ (sphereCoordinate a).symm
  have hb : ∀ᶠ v in 𝓝 z, f.val ((sphereCoordinate a).symm v) ∈ (sphereCoordinate b).source := by
    exact ((rat_continuous f).continuousAt.comp (chart_inverse_continuous (M := .sphere) a
      (show z ∈ (sphereCoordinate a).target by rw [chart_target]; trivial)))
      ((chart_open (M := .sphere) b).mem_nhds hz)
  have hbranch : (ClCover.branchValues s).Finite := finite_range _
  have hsrc := avoids_finite _ (hbranch.preimage (chart_parameter_inj a).injOn) z
  have htgt := avoids_finite _
    ((finite_preimage_of_fibers f.val (rat_fibers_finite f) hbranch).preimage
      (chart_parameter_inj a).injOn) z
  have hEq := hf a z (mem_univ _)
  have hE : (fun v => poly s a v * deriv g v ^ 2) =ᶠ[𝓝[≠] z]
      (fun v => (d : ℂ) * poly s b (g v)) := by
    filter_upwards [hEq, hsrc, htgt, hb.filter_mono nhdsWithin_le_nhds] with v he hs ht hchart
    have hP := sphereQuadraticPull_in_charts (rat_holomorphic f)
      (quarticDifferential s) a b v (mem_univ _) hchart
    have he' := hP.symm.trans (he.trans (coefficient_poly s (d : ℂ) a v))
    clear he
    have he := he'
    change ClQuadSpec.sphereDifferentialIn b (quarticDifferential s) (g v) *
      deriv g v ^ 2 = _ at he
    rw [coefficient_q] at he
    change (1 / poly s b (g v)) * deriv g v ^ 2 = _ at he
    have hA := poly_ne_of_avoids s a hs
    have hB := poly_ne_of_avoids s b (z := g v) (by
      change (sphereCoordinate b).symm (sphereCoordinate b (f.val ((sphereCoordinate a).symm v))) ∉ _
      rwa [(sphereCoordinate b).left_inv hchart])
    field_simp at he
    linear_combination he
  have hG := base_analytic f a b hz
  have hL := ((poly_analytic s a z).mul (hG.deriv.pow 2)).continuousAt
  have hR := ((analyticAt_const (v := (d : ℂ))).mul
    ((poly_analytic s b (g z)).comp hG)).continuousAt
  exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' hE.symm)


private theorem base_parameter {s : Roots} (c : Chart s) {x : Curve s}
    (hx : x ∈ c.chart.source) :
    projection s x = (sphereCoordinate (baseKind c.kind)).symm
      (coordinates s c.kind x).1 := by
  have h := projection_patch s c hx
  have hchart : (baseChart (usesReciprocal c.kind)).toPartialEquiv =
      sphereCoordinate (baseKind c.kind) := by cases c.kind <;> rfl
  change projection s x = (baseChart (usesReciprocal c.kind)).toPartialEquiv.symm
    (coordinates s c.kind x).1 at h
  rwa [hchart] at h

private def mapped {s : Roots} {d : ℕ} (f : Rat d) (c : Chart s)
    (b : SphereCoordinate) : ℂ → ℂ :=
  sphereCoordinate b ∘ f.val ∘ projection s ∘ c.chart.symm

private def coordinateDomain {s : Roots} {d : ℕ} (f : Rat d) (c : Chart s)
    (b : SphereCoordinate) : Set ℂ :=
  c.chart.target ∩ c.chart.symm ⁻¹' ((f.val ∘ projection s) ⁻¹' (sphereCoordinate b).source)

private theorem coordinateDomain_open {s : Roots} {d : ℕ} (f : Rat d)
    (c : Chart s) (b : SphereCoordinate) : IsOpen (coordinateDomain f c b) :=
  c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target
    (((rat_continuous f).comp (ClCover.projection_continuous s)).isOpen_preimage _
      (chart_open (M := .sphere) b))

private theorem mapped_analytic {s : Roots} {d : ℕ} (f : Rat d) (c : Chart s)
    (b : SphereCoordinate) {u : ℂ} (hu : u ∈ coordinateDomain f c b) :
    AnalyticAt ℂ (mapped f c b) u := by
  let z (v : ℂ) := (coordinates s c.kind (c.chart.symm v)).1
  let g := sphereCoordinate b ∘ f.val ∘ (sphereCoordinate (baseKind c.kind)).symm
  have he : mapped f c b =ᶠ[𝓝 u] g ∘ z := by
    filter_upwards [c.chart.open_target.mem_nhds hu.1] with v hv
    exact congrArg (sphereCoordinate b ∘ f.val) (base_parameter c (c.chart.map_target hv))
  have htarget : f.val ((sphereCoordinate (baseKind c.kind)).symm (z u)) ∈
      (sphereCoordinate b).source := by
    rw [← base_parameter c (c.chart.map_target hu.1)]
    exact hu.2
  exact ((base_analytic f (baseKind c.kind) b htarget).comp
    (c.first_analytic u hu.1)).congr he.symm

/-- Pull the cleared equation to the source curve using the square of its form. -/
private theorem mapped_sq {s : Roots} {d : ℕ} (f : Rat d) (hf : Multiplier s f)
    (c : Chart s) (b : SphereCoordinate) {u : ℂ} (hu : u ∈ coordinateDomain f c b) :
    deriv (mapped f c b) u ^ 2 =
      (d : ℂ) * poly s b (mapped f c b u) * omega c u ^ 2 := by
  let z (v : ℂ) := (coordinates s c.kind (c.chart.symm v)).1
  let g := sphereCoordinate b ∘ f.val ∘ (sphereCoordinate (baseKind c.kind)).symm
  have he : mapped f c b =ᶠ[𝓝 u] g ∘ z := by
    filter_upwards [c.chart.open_target.mem_nhds hu.1] with v hv
    exact congrArg (sphereCoordinate b ∘ f.val) (base_parameter c (c.chart.map_target hv))
  have htarget : f.val ((sphereCoordinate (baseKind c.kind)).symm (z u)) ∈
      (sphereCoordinate b).source := by
    rw [← base_parameter c (c.chart.map_target hu.1)]
    exact hu.2
  have hq := cleared_identity s f hf (baseKind c.kind) b htarget
  change poly s (baseKind c.kind) (z u) * deriv g (z u) ^ 2 = _ at hq
  have hω : deriv z u ^ 2 = poly s (baseKind c.kind) (z u) * omega c u ^ 2 := by
    have h := ClCover.omega_square s c u hu.1
    dsimp only at h
    cases hc : c.kind <;> simpa only [z, hc, baseKind, poly] using h
  rw [he.deriv_eq, he.self_of_nhds, deriv_comp u (base_analytic f _ _ htarget).differentiableAt
    (c.first_analytic u hu.1).differentiableAt]
  change (deriv g (z u) * deriv z u) ^ 2 = _
  rw [mul_pow, hω, ← mul_assoc, mul_comm (deriv g (z u) ^ 2), hq]
  rfl

/-- This quotient is the affine second coordinate or the reciprocal second coordinate
according to the target chart. The source denominator is nowhere zero. -/
private def second {s : Roots} {d : ℕ} (f : Rat d) (c : Chart s)
    (b : SphereCoordinate) (u : ℂ) : ℂ :=
  sign b * (deriv (mapped f c b) u / (magnitude d * omega c u))

private theorem second_analytic {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (c : Chart s)
    (b : SphereCoordinate) {u : ℂ} (hu : u ∈ coordinateDomain f c b) :
    AnalyticAt ℂ (second f c b) u := by
  have hω := ClCover.omega_holomorphic_nonzero s c
  exact analyticAt_const.mul ((mapped_analytic f c b hu).deriv.div
    (analyticAt_const.mul (hω.1 u hu.1)) (mul_ne_zero (magnitude_ne hd) (hω.2 u hu.1)))

private theorem second_sq {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (c : Chart s) (b : SphereCoordinate) {u : ℂ}
    (hu : u ∈ coordinateDomain f c b) :
    (second f c b u) ^ 2 = poly s b (mapped f c b u) := by
  have hs : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
  have h₁ := pow_ne_zero 2 (magnitude_ne hd)
  have h₂ := pow_ne_zero 2 ((ClCover.omega_holomorphic_nonzero s c).2 u hu.1)
  have hm : (d : ℂ) = magnitude d ^ 2 := magnitude_sq.symm
  rw [second, mul_pow, hs, one_mul, div_pow, mul_pow, mapped_sq f hf c b hu, hm]
  rw [mul_comm (magnitude d ^ 2), mul_assoc]
  exact mul_div_cancel_right₀ _ (mul_ne_zero h₁ h₂)

private theorem second_change_source {s : Roots} {d : ℕ} (f : Rat d)
    (c e : Chart s) (b : SphereCoordinate) {u : ℂ} (hu : u ∈ coordinateDomain f c b)
    (he : c.chart.symm u ∈ e.chart.source) :
    second f c b u = second f e b (e.chart (c.chart.symm u)) := by
  let v := e.chart (c.chart.symm u)
  have hv : v ∈ coordinateDomain f e b := by
    refine ⟨e.chart.map_source he, ?_⟩
    change f.val (projection s (e.chart.symm v)) ∈ (sphereCoordinate b).source
    rw [e.chart.left_inv he]
    exact hu.2
  have htrans : u ∈ transitionDomain c e := ⟨hu.1, he⟩
  have hN : ∀ᶠ w in 𝓝 u, w ∈ transitionDomain c e :=
    (c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target
      e.chart.open_source).mem_nhds htrans
  have hEq : mapped f c b =ᶠ[𝓝 u] mapped f e b ∘ transition c e := by
    filter_upwards [hN] with w hw
    change sphereCoordinate b (f.val (projection s (c.chart.symm w))) =
      sphereCoordinate b (f.val (projection s (e.chart.symm (e.chart (c.chart.symm w)))))
    rw [e.chart.left_inv hw.2]
  have hD := (ClCurve.transition_analytic s c e u htrans).differentiableAt
  have hω := ClCurve.omega_compatible s c e htrans
  change omega c u = omega e v * deriv (transition c e) u at hω
  have hne : deriv (transition c e) u ≠ 0 := by
    intro hh
    exact (ClCover.omega_holomorphic_nonzero s c).2 u hu.1
      (by rw [hω, hh, mul_zero])
  unfold second
  rw [hEq.deriv_eq, deriv_comp u (mapped_analytic f e b hv).differentiableAt hD, hω]
  change _ * (deriv (mapped f e b) v * deriv (transition c e) u /
    (magnitude d * (omega e v * deriv (transition c e) u))) = _
  rw [← mul_assoc, mul_div_mul_right _ _ hne]


private theorem reciprocal_transition {p : S} (hf : p ∈ (sphereCoordinate .finite).source)
    (hr : p ∈ (sphereCoordinate .reciprocal).source) :
    let z := sphereCoordinate .finite p
    z ≠ 0 ∧ sphereCoordinate .reciprocal p = z⁻¹ := by
  rcases D12Complex.sphere_eq_infty_or_finite p with h | ⟨z, rfl⟩
  · exact False.elim (hf h)
  · change z ≠ 0 ∧ z⁻¹ = z⁻¹
    exact ⟨fun hz => hr (congrArg sphereFinite hz), rfl⟩

private theorem second_change_target {s : Roots} {d : ℕ} (f : Rat d) (c : Chart s) {u : ℂ}
    (hf : u ∈ coordinateDomain f c .finite) (hr : u ∈ coordinateDomain f c .reciprocal) :
    mapped f c .reciprocal u = (mapped f c .finite u)⁻¹ ∧
    mapped f c .finite u ≠ 0 ∧
    second f c .reciprocal u = second f c .finite u / mapped f c .finite u ^ 2 := by
  have H := reciprocal_transition hf.2 hr.2
  have hE : mapped f c .reciprocal =ᶠ[𝓝 u] fun v => (mapped f c .finite v)⁻¹ := by
    filter_upwards [(coordinateDomain_open f c .finite).mem_nhds hf,
      (coordinateDomain_open f c .reciprocal).mem_nhds hr] with v hvf hvr
    exact (reciprocal_transition hvf.2 hvr.2).2
  have hz : mapped f c .finite u ≠ 0 := H.1
  refine ⟨H.2, hz, ?_⟩
  have ht := ((mapped_analytic f c .finite hf).differentiableAt.hasDerivAt.inv hz).deriv
  change deriv (fun v => (mapped f c .finite v)⁻¹) u = _ at ht
  rw [second, second, hE.deriv_eq, ht]
  simp only [sign, one_mul, neg_mul]
  ring

private def patchCoordinate (s : Roots) : SphereCoordinate → Curve s → ℂ × ℂ
  | .finite => finiteCoordinates s
  | .reciprocal => reciprocalCoordinates s

private def patchInclusion (s : Roots) (b : SphereCoordinate) : Locus (poly s b) → Curve s :=
  match b with
  | .finite => finiteInclusion s
  | .reciprocal => reciprocalInclusion s

private theorem patchCoordinate_inclusion (s : Roots) (b : SphereCoordinate)
    (p : Locus (poly s b)) : patchCoordinate s b (patchInclusion s b p) = p.val := by
  cases b
  · rfl
  · exact recip_leftInverse s p

private theorem patchInclusion_continuous (s : Roots) (b : SphereCoordinate) :
    Continuous (patchInclusion s b) := by
  cases b
  · exact (ClCurve.finiteInclusion_openEmbedding s).continuous
  · exact (ClCurve.reciprocalInclusion_openEmbedding s).continuous

private theorem patchInclusion_projection (s : Roots) (b : SphereCoordinate)
    (p : Locus (poly s b)) :
    projection s (patchInclusion s b p) = (sphereCoordinate b).symm p.val.1 := by
  cases b
  · rfl
  · exact recipProjection s p

private def localLift {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (hf : Multiplier s f)
    (c : Chart s) (b : SphereCoordinate) (u : coordinateDomain f c b) : Curve s :=
  patchInclusion s b ⟨(mapped f c b u, second f c b u), second_sq hd f hf c b u.property⟩

private theorem localLift_change_target {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (c : Chart s) {u : ℂ}
    (hf' : u ∈ coordinateDomain f c .finite) (hr : u ∈ coordinateDomain f c .reciprocal) :
    localLift hd f hf c .finite ⟨u, hf'⟩ = localLift hd f hf c .reciprocal ⟨u, hr⟩ := by
  obtain ⟨hcoord, hn, hsecond⟩ := second_change_target f c hf' hr
  let p : ReciprocalPatch s :=
    ⟨(mapped f c .reciprocal u, second f c .reciprocal u), second_sq hd f hf c .reciprocal hr⟩
  change finiteInclusion s _ = reciprocalInclusion s p
  have hp0 : p.val.1 ≠ 0 := by
    change mapped f c .reciprocal u ≠ 0
    rw [hcoord]
    exact inv_ne_zero hn
  rw [show reciprocalInclusion s p = _ from recip_ne s p hp0]
  apply congrArg (finiteInclusion s)
  apply Subtype.ext
  change (mapped f c .finite u, second f c .finite u) =
    ((mapped f c .reciprocal u)⁻¹, second f c .reciprocal u / mapped f c .reciprocal u ^ 2)
  rw [hcoord, hsecond, inv_inv, inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero _ hn)]

private theorem localLift_change_source {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (c e : Chart s) (b : SphereCoordinate) {u : ℂ}
    (hu : u ∈ coordinateDomain f c b) (he : c.chart.symm u ∈ e.chart.source)
    (hv : e.chart (c.chart.symm u) ∈ coordinateDomain f e b) :
    localLift hd f hf c b ⟨u, hu⟩ =
      localLift hd f hf e b ⟨e.chart (c.chart.symm u), hv⟩ := by
  apply congrArg (patchInclusion s b)
  apply Subtype.ext
  apply Prod.ext
  · change mapped f c b u = mapped f e b (e.chart (c.chart.symm u))
    unfold mapped
    simp only [Function.comp_apply, e.chart.left_inv he]
  · exact second_change_source f c e b hu he

private theorem localLift_any_target {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (c : Chart s) (a b : SphereCoordinate) {u : ℂ}
    (ha : u ∈ coordinateDomain f c a) (hb : u ∈ coordinateDomain f c b) :
    localLift hd f hf c a ⟨u, ha⟩ = localLift hd f hf c b ⟨u, hb⟩ := by
  cases a <;> cases b
  · rfl
  · exact localLift_change_target hd f hf c ha hb
  · exact (localLift_change_target hd f hf c hb ha).symm
  · rfl

private def chosen {s : Roots} (x : Curve s) : Chart s :=
  (ClCurve.chart_covers s x).choose

private theorem chosen_mem {s : Roots} (x : Curve s) : x ∈ (chosen x).chart.source :=
  (ClCurve.chart_covers s x).choose_spec

private def selectedTarget (y : S) : SphereCoordinate := by
  classical
  exact if y = sphereInfty then .reciprocal else .finite

private theorem selectedTarget_mem (y : S) : y ∈ (sphereCoordinate (selectedTarget y)).source := by
  unfold selectedTarget
  split
  · next h => rw [h]; exact OnePoint.infty_ne_coe (0 : ℂ)
  · next h => exact h

private def globalLift {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (hf : Multiplier s f)
    (x : Curve s) : Curve s :=
  let c := chosen x
  let b := selectedTarget (f.val (projection s x))
  localLift hd f hf c b ⟨c.chart x, c.chart.map_source (chosen_mem x), by
    change f.val (projection s (c.chart.symm (c.chart x))) ∈ (sphereCoordinate b).source
    rw [c.chart.left_inv (chosen_mem x)]
    exact selectedTarget_mem _⟩

private theorem globalLift_model {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (c : Chart s) (b : SphereCoordinate) {u : ℂ}
    (hu : u ∈ coordinateDomain f c b) :
    globalLift hd f hf (c.chart.symm u) = localLift hd f hf c b ⟨u, hu⟩ := by
  let x := c.chart.symm u
  let e := chosen x
  let a := selectedTarget (f.val (projection s x))
  have ha : u ∈ coordinateDomain f c a := ⟨hu.1, selectedTarget_mem _⟩
  have he : e.chart x ∈ coordinateDomain f e a := by
    refine ⟨e.chart.map_source (chosen_mem x), ?_⟩
    change f.val (projection s (e.chart.symm (e.chart x))) ∈ (sphereCoordinate a).source
    rw [e.chart.left_inv (chosen_mem x)]
    exact selectedTarget_mem _
  change localLift hd f hf e a ⟨e.chart x, he⟩ = _
  rw [← localLift_change_source hd f hf c e a ha (chosen_mem x) he]
  exact localLift_any_target hd f hf c a b ha hu

private theorem globalLift_projection {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (x : Curve s) :
    projection s (globalLift hd f hf x) = f.val (projection s x) := by
  let c := chosen x
  let b := selectedTarget (f.val (projection s x))
  unfold globalLift localLift
  rw [patchInclusion_projection]
  change (sphereCoordinate b).symm
    (sphereCoordinate b (f.val (projection s (c.chart.symm (c.chart x))))) = _
  rw [c.chart.left_inv (chosen_mem x), (sphereCoordinate b).left_inv (selectedTarget_mem _)]

private theorem globalLift_coordinates {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (c : Chart s) (b : SphereCoordinate) {u : ℂ}
    (hu : u ∈ coordinateDomain f c b) :
    patchCoordinate s b (globalLift hd f hf (c.chart.symm u)) =
      (mapped f c b u, second f c b u) := by
  rw [globalLift_model hd f hf c b hu]
  exact patchCoordinate_inclusion s b _


private theorem globalLift_continuous {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) : Continuous (globalLift hd f hf) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let c := chosen x
  let b := selectedTarget (f.val (projection s x))
  let U := coordinateDomain f c b
  have hx := chosen_mem x
  have hu : c.chart x ∈ U := by
    refine ⟨c.chart.map_source hx, ?_⟩
    change f.val (projection s (c.chart.symm (c.chart x))) ∈ (sphereCoordinate b).source
    rw [c.chart.left_inv hx]
    exact selectedTarget_mem _
  have hlocal : ContinuousOn (globalLift hd f hf ∘ c.chart.symm) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hPair : Continuous fun u : U => (mapped f c b u, second f c b u) := by
      change Continuous (U.domRestrict (fun u => (mapped f c b u, second f c b u)))
      rw [← continuousOn_iff_continuous_domRestrict]
      exact (fun u hu => (((mapped_analytic f c b hu).prod
        (second_analytic hd f c b hu)).continuousAt).continuousWithinAt)
    have h := (patchInclusion_continuous s b).comp
      (hPair.subtype_mk fun u => second_sq hd f hf c b u.property)
    have hEq : U.domRestrict (globalLift hd f hf ∘ c.chart.symm) = localLift hd f hf c b := by
      funext u
      exact globalLift_model hd f hf c b u.property
    rw [hEq]
    exact h
  have h₁ := (hlocal _ hu).continuousAt ((coordinateDomain_open f c b).mem_nhds hu)
  have h₂ := c.chart.continuousAt hx
  have hEq : (globalLift hd f hf ∘ c.chart.symm) ∘ c.chart =ᶠ[𝓝 x] globalLift hd f hf := by
    filter_upwards [c.chart.open_source.mem_nhds hx] with y hy
    change globalLift hd f hf (c.chart.symm (c.chart y)) = _
    rw [c.chart.left_inv hy]
  exact (h₁.comp h₂).congr hEq

private theorem coordinates_patch (s : Roots) (k : ChartKind) :
    coordinates s k = patchCoordinate s (baseKind k) := by cases k <;> rfl

private theorem chart_base_mem {s : Roots} (e : Chart s) {x : Curve s}
    (hx : x ∈ e.chart.source) :
    projection s x ∈ (sphereCoordinate (baseKind e.kind)).source := by
  rw [base_parameter e hx]
  exact (sphereCoordinate _).map_target (by rw [chart_target]; trivial)

private theorem globalLift_holomorphic {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) : holomorphicOn univ (globalLift hd f hf) := by
  let T := globalLift hd f hf
  refine ⟨isOpen_univ, (globalLift_continuous hd f hf).continuousOn, ?_⟩
  intro c e u hu
  let b := baseKind e.kind
  have hU : u ∈ coordinateDomain f c b := ⟨hu.1, by
    change f.val (projection s (c.chart.symm u)) ∈ (sphereCoordinate b).source
    rw [← globalLift_projection hd f hf]
    exact chart_base_mem e hu.2.2⟩
  have hOpen := c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target
    ((globalLift_continuous hd f hf).isOpen_preimage _ e.chart.open_source)
  have hN : ∀ᶠ v in 𝓝 u, v ∈ c.chart.target ∩ c.chart.symm ⁻¹' (T ⁻¹' e.chart.source) :=
    hOpen.mem_nhds ⟨hu.1, hu.2.2⟩
  let g : ℂ → ℂ :=
    match e.kind with
    | .finite | .reciprocal => mapped f c b
    | .branch => second f c b
  have hg : AnalyticAt ℂ g u := by
    cases hk : e.kind
    · simpa only [g, hk] using mapped_analytic f c b hU
    · simpa only [g, hk] using second_analytic hd f c b hU
    · simpa only [g, hk] using mapped_analytic f c b hU
  apply hg.congr
  filter_upwards [hN, (coordinateDomain_open f c b).mem_nhds hU] with v hv hv'
  have h := globalLift_coordinates hd f hf c b hv'
  have he := e.coordinate_eq hv.2
  change g v = e.chart (T (c.chart.symm v))
  rw [he]
  have h' : coordinates s e.kind (T (c.chart.symm v)) =
      (mapped f c b v, second f c b v) := by rw [coordinates_patch]; exact h
  cases hk : e.kind
  · simpa only [g, hk, chartCoordinate, coordinates] using (congrArg Prod.fst h').symm
  · simpa only [g, hk, chartCoordinate, coordinates] using (congrArg Prod.snd h').symm
  · simpa only [g, hk, chartCoordinate, coordinates] using (congrArg Prod.fst h').symm

private theorem finite_projection_deriv {s : Roots} (c : Chart s) {u : ℂ}
    (hu : u ∈ c.chart.target) (p : FinitePatch s) (hp : c.chart.symm u = finiteInclusion s p) :
    HasDerivAt (fun v => (finiteCoordinates s (c.chart.symm v)).1) (omega c u * p.val.2) u := by
  by_cases hw : p.val.2 = 0
  · have hD := c.source_subset (c.chart.map_target hu)
    have hk : c.kind = .branch := by
      cases hc : c.kind
      · rw [hc, hp] at hD
        exact (hD.2 hw).elim
      · rfl
      · rw [hc, hp] at hD
        exact (hD.2 (by change p.val.2 / p.val.1 ^ 2 = 0; rw [hw, zero_div])).elim
    have h := ClCover.omega_square s c u hu
    dsimp only at h
    rw [hk] at h
    change deriv (fun v => (finiteCoordinates s (c.chart.symm v)).1) u ^ 2 =
      quartic s (finiteCoordinates s (c.chart.symm u)).1 * omega c u ^ 2 at h
    rw [hp] at h
    change _ = quartic s p.val.1 * _ at h
    rw [← p.property, hw, zero_pow (by decide), zero_mul] at h
    have hA := c.first_analytic u hu
    rw [hk] at hA
    have hder := hA.differentiableAt.hasDerivAt
    change HasDerivAt (fun v => (finiteCoordinates s (c.chart.symm v)).1)
      (deriv (fun v => (finiteCoordinates s (c.chart.symm v)).1) u) u at hder
    have hz : deriv (fun v => (finiteCoordinates s (c.chart.symm v)).1) u = 0 :=
      by_contra fun hne => (pow_ne_zero _ hne) h
    rw [hw, mul_zero]
    rwa [hz] at hder
  · have h := finite_derivative c hu ⟨p, hp.symm⟩ (by rw [hp]; exact hw)
    rw [hp] at h
    exact h

private theorem globalLift_finite {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (p : FinitePatch s) (hp : f.val (sphereFinite p.val.1) ≠ sphereInfty) :
    let F : ℂ → ℂ := finiteChart ∘ f.val ∘ sphereFinite
    let B := deriv F p.val.1 * p.val.2 / magnitude d
    B ^ 2 = quartic s (F p.val.1) ∧
      finiteCoordinates s (globalLift hd f hf (finiteInclusion s p)) = (F p.val.1, B) := by
  let x := finiteInclusion s p
  let c := chosen x
  let u := c.chart x
  let F : ℂ → ℂ := finiteChart ∘ f.val ∘ sphereFinite
  let Z (v : ℂ) := (finiteCoordinates s (c.chart.symm v)).1
  have hx := chosen_mem x
  have hxu : c.chart.symm u = x := c.chart.left_inv hx
  have hu : u ∈ coordinateDomain f c .finite := by
    refine ⟨c.chart.map_source hx, ?_⟩
    change f.val (projection s (c.chart.symm u)) ≠ sphereInfty
    rwa [hxu]
  have hE : mapped f c .finite =ᶠ[𝓝 u] F ∘ Z := by
    have hopen : IsOpen (c.chart.target ∩ c.chart.symm ⁻¹' range (finiteInclusion s)) :=
      c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target
        (ClCurve.finiteInclusion_openEmbedding s).isOpen_range
    filter_upwards [hopen.mem_nhds ⟨hu.1, by rw [mem_preimage, hxu]; exact mem_range_self p⟩] with v hv
    obtain ⟨q, hq⟩ := hv.2
    change sphereCoordinate .finite (f.val (projection s (c.chart.symm v))) =
      finiteChart (f.val (sphereFinite (finiteCoordinates s (c.chart.symm v)).1))
    rw [← hq]
    rfl
  have hZ : Z u = p.val.1 := by unfold Z; rw [hxu]; rfl
  have hF : DifferentiableAt ℂ F (Z u) := by
    rw [hZ]
    exact (base_analytic f .finite .finite hp).differentiableAt
  have hder := (finite_projection_deriv c hu.1 p hxu).deriv
  have hsecond : second f c .finite u = deriv F p.val.1 * p.val.2 / magnitude d := by
    rw [second, hE.deriv_eq, deriv_comp u hF
      (finite_projection_deriv c hu.1 p hxu).differentiableAt]
    change 1 * (deriv F (Z u) * deriv Z u / (magnitude d * omega c u)) = _
    rw [one_mul, hZ, hder]
    have hw := (ClCover.omega_holomorphic_nonzero s c).2 u hu.1
    field_simp [hw]
  have hvalue : mapped f c .finite u = F p.val.1 := hE.self_of_nhds.trans (congrArg F hZ)
  have hcoords := globalLift_coordinates hd f hf c .finite hu
  rw [hxu, hvalue, hsecond] at hcoords
  change (deriv F p.val.1 * p.val.2 / magnitude d) ^ 2 = quartic s (F p.val.1) ∧ _
  exact ⟨by rw [← hsecond, ← hvalue]; exact second_sq hd f hf c .finite hu, hcoords⟩


private theorem projection_finite_patch {s : Roots} {x : Curve s}
    (hx : projection s x ≠ sphereInfty) : ∃ p : FinitePatch s, finiteInclusion s p = x := by
  change FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} at x
  cases x with
  | inl p => exact ⟨p, rfl⟩
  | inr v => exact (hx rfl).elim

private theorem projection_finite_fibers (s : Roots) (y : S) :
    {x | projection s x = y}.Finite := by
  obtain ⟨x, rfl⟩ := ClCover.projection_surjective s y
  change (projection s ⁻¹' {projection s x}).Finite
  rw [ClCover.projection_fiber s x]
  exact (finite_singleton _).insert _

private theorem chart_avoids {s : Roots} (c : Chart s) (A : Set S) (hA : A.Finite) (u : ℂ) :
    ∀ᶠ v in 𝓝[≠] u, v ∈ c.chart.target → projection s (c.chart.symm v) ∉ A := by
  let V := projection s ⁻¹' A
  have hV : V.Finite := finite_preimage_of_fibers _ (projection_finite_fibers s) hA
  let W := c.chart.target ∩ c.chart.symm ⁻¹' V
  have himage : (c.chart.symm '' W).Finite :=
    hV.subset (fun _ ⟨_, hv, he⟩ => he ▸ hv.2)
  have hW : W.Finite := himage.of_finite_image (c.chart.symm.injOn.mono inter_subset_left)
  filter_upwards [avoids_finite W hW u] with v hv hchart hp
  exact hv ⟨hchart, hp⟩

open private involution_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClCover

private theorem globalLift_involution {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (x : Curve s) :
    globalLift hd f hf (involution s x) = involution s (globalLift hd f hf x) := by
  let T := globalLift hd f hf
  have hgood (y : Curve s) (hy : projection s y ≠ sphereInfty)
      (hfy : f.val (projection s y) ≠ sphereInfty) : T (involution s y) = involution s (T y) := by
    obtain ⟨p, rfl⟩ := projection_finite_patch hy
    let p' : FinitePatch s := ⟨(p.val.1, -p.val.2), by simpa using p.property⟩
    change T (finiteInclusion s p') = involution s (T (finiteInclusion s p))
    obtain ⟨q, hq⟩ := projection_finite_patch
      (by rw [globalLift_projection hd f hf]; exact hfy :
        projection s (T (finiteInclusion s p)) ≠ sphereInfty)
    obtain ⟨q', hq'⟩ := projection_finite_patch
      (by rw [globalLift_projection hd f hf]; exact hfy :
        projection s (T (finiteInclusion s p')) ≠ sphereInfty)
    have H := (globalLift_finite hd f hf p hfy).2
    have H' := (globalLift_finite hd f hf p' hfy).2
    change finiteCoordinates s (T (finiteInclusion s p)) = _ at H
    change finiteCoordinates s (T (finiteInclusion s p')) = _ at H'
    rw [← hq] at H
    rw [← hq'] at H'
    rw [← hq, ← hq']
    apply congrArg (finiteInclusion s)
    apply Subtype.ext
    change q'.val = (q.val.1, -q.val.2)
    change q.val = _ at H
    change q'.val = _ at H'
    rw [H, H']
    simp [p', neg_div]
  let c := chosen x
  let u := c.chart x
  have hx := chosen_mem x
  have hu := c.chart.map_source hx
  have hN : ∀ᶠ v in 𝓝[≠] u, v ∈ c.chart.target :=
    nhdsWithin_le_nhds (c.chart.open_target.mem_nhds hu)
  have hA : (({sphereInfty} : Set S) ∪ f.val ⁻¹' {sphereInfty}).Finite :=
    (finite_singleton _).union (rat_fibers_finite f _)
  have hE : (T ∘ involution s ∘ c.chart.symm) =ᶠ[𝓝[≠] u]
      (involution s ∘ T ∘ c.chart.symm) := by
    filter_upwards [chart_avoids c _ hA u, hN] with v hv hv'
    have he := hv hv'
    exact hgood _ (fun h => he (Or.inl h)) (fun h => he (Or.inr h))
  have hc := c.chart.continuousAt_symm hu
  have hT := globalLift_continuous hd f hf
  have hI := involution_continuous s
  have hL := ((hT.comp hI).continuousAt.comp hc).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {u}ᶜ))
  have hR := ((hI.comp hT).continuousAt.comp hc).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {u}ᶜ))
  let : T2Space (Curve s) := ClCover.hausdorff s
  have H := tendsto_nhds_unique_of_eventuallyEq hL hR hE
  change T (involution s (c.chart.symm u)) = involution s (T (c.chart.symm u)) at H
  rwa [c.chart.left_inv hx] at H

/-- Cancel the target second coordinate at regular points and extend by continuity. -/
private theorem globalLift_pull {s : Roots} {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Multiplier s f) (c e : Chart s) :
    let T := globalLift hd f hf
    EqOn (pullCoefficient (e.chart ∘ T ∘ c.chart.symm) (omega e))
      (fun u => magnitude d * omega c u)
      (c.chart.target ∩ c.chart.symm ⁻¹' (T ⁻¹' e.chart.source)) := by
  let T := globalLift hd f hf
  let g := e.chart ∘ T ∘ c.chart.symm
  let U := c.chart.target ∩ c.chart.symm ⁻¹' (T ⁻¹' e.chart.source)
  change EqOn (pullCoefficient g (omega e)) (fun u => magnitude d * omega c u) U
  have hU : IsOpen U := c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target
    ((globalLift_continuous hd f hf).isOpen_preimage _ e.chart.open_source)
  have hg (u : ℂ) (hu : u ∈ U) : AnalyticAt ℂ g u :=
    (globalLift_holomorphic hd f hf).2.2 c e u ⟨hu.1, mem_univ _, hu.2⟩
  have hreg (u : ℂ) (hu : u ∈ U)
      (hfin : f.val (projection s (c.chart.symm u)) ≠ sphereInfty)
      (hbr : f.val (projection s (c.chart.symm u)) ∉ ClCover.branchValues s) :
      pullCoefficient g (omega e) u = magnitude d * omega c u := by
    let y := T (c.chart.symm u)
    obtain ⟨p, hp⟩ := projection_finite_patch
      (show projection s y ≠ sphereInfty by rw [globalLift_projection hd f hf]; exact hfin)
    have hy : y ∈ e.chart.source := hu.2
    have hv : g u ∈ e.chart.target := e.chart.map_source hy
    have hpre : e.chart.symm (g u) = finiteInclusion s p := (e.chart.left_inv hy).trans hp.symm
    have htarget : u ∈ coordinateDomain f c .finite := ⟨hu.1, hfin⟩
    have hN := (hU.inter (coordinateDomain_open f c .finite)).mem_nhds ⟨hu, htarget⟩
    let Z (v : ℂ) := (finiteCoordinates s (e.chart.symm v)).1
    have hEq : mapped f c .finite =ᶠ[𝓝 u] Z ∘ g := by
      filter_upwards [hN] with v hv
      have h := congrArg Prod.fst (globalLift_coordinates hd f hf c .finite hv.2)
      change mapped f c .finite v = (finiteCoordinates s (e.chart.symm (e.chart (T (c.chart.symm v))))).1
      rw [e.chart.left_inv hv.1.2]
      exact h.symm
    have hDZ := finite_projection_deriv e hv p hpre
    have hder : deriv (mapped f c .finite) u =
        (omega e (g u) * p.val.2) * deriv g u := hEq.deriv_eq.trans
      ((hDZ.comp u (hg u hu).differentiableAt.hasDerivAt).deriv)
    have hW := congrArg Prod.snd (globalLift_coordinates hd f hf c .finite htarget)
    change (finiteCoordinates s y).2 = second f c .finite u at hW
    rw [← hp] at hW
    change p.val.2 = second f c .finite u at hW
    have hpne : p.val.2 ≠ 0 := by
      intro h0
      have hq := p.property
      rw [h0, zero_pow (by decide)] at hq
      obtain ⟨i, hi⟩ := (quartic_zero_iff s _).mp hq.symm
      apply hbr
      rw [← globalLift_projection hd f hf]
      change projection s y ∈ ClCover.branchValues s
      rw [← hp]
      exact ⟨i, congrArg sphereFinite hi⟩
    change omega e (g u) * deriv g u = _
    have hW' : p.val.2 * (magnitude d * omega c u) = deriv (mapped f c .finite) u := by
      rw [hW, second, sign, one_mul, div_mul_cancel₀ _
        (mul_ne_zero (magnitude_ne hd) ((ClCover.omega_holomorphic_nonzero s c).2 u hu.1))]
    apply (mul_left_inj' hpne).mp
    calc
      omega e (g u) * deriv g u * p.val.2 =
          (omega e (g u) * p.val.2) * deriv g u := by ring
      _ = _ := by rw [← hder, ← hW', mul_comm]
  intro u hu
  have hA : ({sphereInfty} ∪ ClCover.branchValues s : Set S).Finite :=
    (finite_singleton _).union (finite_range _)
  have hF := finite_preimage_of_fibers f.val (rat_fibers_finite f) hA
  have hN : ∀ᶠ v in 𝓝[≠] u, v ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hu)
  have hEq : pullCoefficient g (omega e) =ᶠ[𝓝[≠] u] fun v => magnitude d * omega c v := by
    filter_upwards [chart_avoids c _ hF u, hN] with v hv hv'
    have H := hv hv'.1
    exact hreg v hv' (fun h => H (Or.inl h)) (fun h => H (Or.inr h))
  have hL : ContinuousAt (pullCoefficient g (omega e)) u := by
    have hω : ContinuousAt (omega e) (g u) :=
      ((ClCover.omega_holomorphic_nonzero s e).1 _ (e.chart.map_source hu.2)).continuousAt
    exact (hω.comp (hg u hu).continuousAt).mul (hg u hu).deriv.continuousAt
  have hR : ContinuousAt (fun v => magnitude d * omega c v) u :=
    continuousAt_const.mul ((ClCover.omega_holomorphic_nonzero s c).1 u hu.1).continuousAt
  exact tendsto_nhds_unique_of_eventuallyEq (hL.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.tendsto.mono_left nhdsWithin_le_nhds) hEq


theorem lift : lift_type := by
  intro s d hd f
  dsimp only
  intro hf
  let T := globalLift hd f hf
  refine ⟨T, globalLift_holomorphic hd f hf, globalLift_projection hd f hf,
    globalLift_involution hd f hf, globalLift_finite hd f hf, ?_, ?_, ?_, globalLift_pull hd f hf⟩
  · intro c a
    have hU : c.chart.target ∩ c.chart.symm ⁻¹' (projection s ∘ T) ⁻¹' (sphereCoordinate a).source =
        coordinateDomain f c a := by
      ext v
      change (_ ∧ projection s (T (c.chart.symm v)) ∈ (sphereCoordinate a).source) ↔
        (_ ∧ f.val (projection s (c.chart.symm v)) ∈ (sphereCoordinate a).source)
      rw [globalLift_projection hd f hf]
    rw [hU]
    constructor
    · intro u hu
      apply (second_analytic hd f c a hu).congr
      filter_upwards [(coordinateDomain_open f c a).mem_nhds hu] with v hv
      cases a
      · exact (congrArg Prod.snd (globalLift_coordinates hd f hf c .finite hv)).symm
      · exact (congrArg Prod.snd (globalLift_coordinates hd f hf c .reciprocal hv)).symm
    · intro u hu
      have h := (congrArg (fun pair : ℂ × ℂ => pair.2 ^ 2)
        (globalLift_coordinates hd f hf c a hu)).trans (second_sq hd f hf c a hu)
      cases a
      · exact h
      · exact h
  · intro p _ hp
    obtain ⟨q, hq⟩ := projection_finite_patch
      (by rw [globalLift_projection hd f hf]; exact hp :
        projection s (T (finiteInclusion s p)) ≠ sphereInfty)
    have he := (globalLift_finite hd f hf p hp).2
    change finiteCoordinates s (T (finiteInclusion s p)) = _ at he
    rw [← hq] at he ⊢
    change q.val = _ at he
    change q.val.2 / q.val.1 ^ 2 = _
    rw [he]
    rfl
  · intro x hx
    let c := chosen x
    let u := c.chart x
    have hmem := chosen_mem x
    have hxu : c.chart.symm u = x := c.chart.left_inv hmem
    have hu : u ∈ coordinateDomain f c .reciprocal := by
      refine ⟨c.chart.map_source hmem, ?_⟩
      change f.val (projection s (c.chart.symm u)) ∈ (sphereCoordinate .reciprocal).source
      rw [hxu, hx]
      exact OnePoint.infty_ne_coe (0 : ℂ)
    have he := congrArg Prod.snd (globalLift_coordinates hd f hf c .reciprocal hu)
    change (reciprocalCoordinates s (T (c.chart.symm u))).2 = second f c .reciprocal u at he
    rw [hxu] at he
    change (reciprocalCoordinates s (T x)).2 = 1 ∨ (reciprocalCoordinates s (T x)).2 = -1
    rw [he]
    have hsq := second_sq hd f hf c .reciprocal hu
    have hzero : mapped f c .reciprocal u = 0 := by
      unfold mapped
      simp only [Function.comp_apply, hxu, hx]
      rfl
    rw [hzero] at hsq
    have h1 : second f c .reciprocal u ^ 2 = (1 : ℂ) := by
      simpa [reciprocalQuartic] using hsq
    exact sq_eq_one_iff.mp h1

end YeChenII.ClLift
