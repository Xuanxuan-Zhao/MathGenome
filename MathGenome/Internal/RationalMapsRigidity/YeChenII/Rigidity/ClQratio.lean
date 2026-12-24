import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQratio
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Function
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped ENNReal Topology

noncomputable section

namespace YeChenII

abbrev branchPolynomial := ClQratioSpec.branchPolynomial
abbrev branchQuadratic := ClQratioSpec.branchQuadratic
abbrev branchIndex := ClQratioSpec.branchIndex

private theorem branchPolynomial_analytic (B : Finset ℂ) (z : ℂ) :
    AnalyticAt ℂ (branchPolynomial B) z := by
  change AnalyticAt ℂ (fun w => ∏ s ∈ B, (w - s)) z
  convert Finset.analyticAt_prod B (f := fun s w : ℂ => w - s)
    (fun _ _ => analyticAt_id.sub analyticAt_const) using 1
  funext w
  rw [Finset.prod_apply]

private theorem branchPolynomial_ne_zero {B : Finset ℂ} {z : ℂ} (hz : z ∉ B) :
    branchPolynomial B z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ hs => sub_ne_zero.mpr (fun e => hz (e ▸ hs)))

private theorem branch_finite (B : Finset ℂ) (z : ℂ) :
    sphereDifferentialIn .finite (branchQuadratic B) z = (branchPolynomial B z)⁻¹ := by
  simp [ClQuadSpec.sphereDifferentialIn, ClQratioSpec.branchQuadratic,
    ClQuadSpec.sphereDifferentialOfCharts, D12Complex.sphereFinite]

private def reciprocalPolynomial (B : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ s ∈ B, (1 - s * z)

private theorem reciprocalPolynomial_analytic (B : Finset ℂ) (z : ℂ) :
    AnalyticAt ℂ (reciprocalPolynomial B) z := by
  change AnalyticAt ℂ (fun w => ∏ s ∈ B, (1 - s * w)) z
  convert Finset.analyticAt_prod B (f := fun s w : ℂ => 1 - s * w)
    (fun _ _ => analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) using 1
  funext w
  rw [Finset.prod_apply]

private theorem branch_reciprocal (B : Finset ℂ) (hB : B.card = 4) :
    sphereDifferentialIn .reciprocal (branchQuadratic B) =
      fun z => (reciprocalPolynomial B z)⁻¹ := by
  funext z
  by_cases hz : z = 0
  · subst z
    simp [ClQuadSpec.sphereDifferentialIn, ClQratioSpec.branchQuadratic,
      ClQuadSpec.sphereDifferentialOfCharts, D12Complex.sphereInfty, reciprocalPolynomial]
  change ClQuadSpec.sphereDifferentialIn .reciprocal (branchQuadratic B) z = _
  rw [sphereQuadratic_reciprocal _ hz]
  change sphereDifferentialIn .finite (branchQuadratic B) z⁻¹ *
    deriv (fun w : ℂ => w⁻¹) z ^ 2 = _
  rw [branch_finite, (hasDerivAt_inv hz).deriv]
  have hprod : branchPolynomial B z⁻¹ = (z⁻¹)^4 * reciprocalPolynomial B z := by
    change (∏ s ∈ B, (z⁻¹ - s)) = (z⁻¹)^4 * ∏ s ∈ B, (1 - s * z)
    rw [← hB, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro s _
    field_simp
  rw [hprod, mul_inv_rev]
  rw [neg_sq, inv_pow, inv_inv, mul_assoc, ← inv_pow, ← pow_mul]
  norm_num [hz]

private theorem branch_meromorphic (B : Finset ℂ) (hB : B.card = 4) :
    sphereQuadraticMeromorphic (branchQuadratic B) := by
  refine ⟨isOpen_univ, ?_⟩
  intro c z _
  change MeromorphicAt (sphereDifferentialIn c (branchQuadratic B)) z
  cases c
  · rw [funext (branch_finite B)]
    exact (branchPolynomial_analytic B z).meromorphicAt.inv
  · rw [branch_reciprocal B hB]
    exact (reciprocalPolynomial_analytic B z).meromorphicAt.inv

private theorem branch_finite_order (B : Finset ℂ) (z : ℂ) :
    quadraticOrderAt (sphereDifferentialIn .finite (branchQuadratic B)) z =
      if z ∈ B then (-1 : WithTop ℤ) else 0 := by
  classical
  change meromorphicOrderAt (sphereDifferentialIn .finite (branchQuadratic B)) z = _
  rw [funext (branch_finite B), ← Pi.inv_def, meromorphicOrderAt_inv]
  split_ifs with hz
  · have hfactor : branchPolynomial B = fun w => (w - z) * branchPolynomial (B.erase z) w := by
      funext w
      exact (Finset.mul_prod_erase B (fun s => w - s) hz).symm
    rw [hfactor, ← Pi.mul_def, meromorphicOrderAt_mul (f := fun w : ℂ => w - z)
      ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      ((branchPolynomial_analytic _ _).meromorphicAt), meromorphicOrderAt_id_sub_const,
      (branchPolynomial_analytic _ _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        (branchPolynomial_ne_zero (Finset.notMem_erase _ _))]
    simp
  · rw [(branchPolynomial_analytic _ _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (branchPolynomial_ne_zero hz), neg_zero]

private theorem branch_at_infty (B : Finset ℂ) (hB : B.card = 4) :
    AnalyticAt ℂ (sphereDifferentialIn .reciprocal (branchQuadratic B)) 0 ∧
      sphereDifferentialIn .reciprocal (branchQuadratic B) 0 = 1 := by
  rw [branch_reciprocal B hB]
  have h : reciprocalPolynomial B 0 = 1 := by simp [reciprocalPolynomial]
  exact ⟨(reciprocalPolynomial_analytic B 0).inv (by simp [h]), by simp [h]⟩

private theorem branch_order (B : Finset ℂ) (hB : B.card = 4) (p : (univ : Set S)) :
    letI := Classical.propDecidable
    sphereQuadraticOrderAt (branchQuadratic B) p =
      if p.val ∈ sphereFinite '' (↑B : Set ℂ) then (-1 : WithTop ℤ) else 0 := by
  classical
  obtain ⟨p, hp⟩ := p
  rcases D12Complex.sphere_eq_infty_or_finite p with h | ⟨z, h⟩
  · subst p
    have ho := sphereQuadraticOrder_in_chart (branchQuadratic B) ⟨sphereInfty, hp⟩ .reciprocal
      (branch_meromorphic B hB) (by exact OnePoint.infty_ne_coe 0)
    change ClQuadSpec.sphereQuadraticOrderAt _ _ = _
    rw [← ho]
    have hinf := branch_at_infty B hB
    change meromorphicOrderAt (sphereDifferentialIn .reciprocal (branchQuadratic B)) 0 = _
    rw [hinf.1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (by simp [hinf.2])]
    have hn : sphereInfty ∉ sphereFinite '' (↑B : Set ℂ) := by
      rintro ⟨w, _, hw⟩
      exact OnePoint.coe_ne_infty w hw
    exact (ite_eq_right hn).symm
  · subst p
    have ho := sphereQuadraticOrder_in_chart (branchQuadratic B) ⟨sphereFinite z, hp⟩ .finite
      (branch_meromorphic B hB) (OnePoint.coe_ne_infty z)
    change ClQuadSpec.sphereQuadraticOrderAt _ _ = _
    rw [← ho]
    change quadraticOrderAt (sphereDifferentialIn .finite (branchQuadratic B)) z = _
    rw [branch_finite_order]
    have hi : sphereFinite z ∈ sphereFinite '' (↑B : Set ℂ) ↔ z ∈ B :=
      D12Complex.sphereFinite_injective.mem_set_image
    simp [hi]

private theorem branch_finite_measurable (B : Finset ℂ) :
    Measurable (sphereDifferentialIn .finite (branchQuadratic B)) := by
  rw [funext (branch_finite B)]
  exact (continuous_iff_continuousAt.mpr fun z =>
    (branchPolynomial_analytic B z).continuousAt).measurable.inv

private theorem locallyIntegrable_complex_inv :
    LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  exact locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by simp [Complex.finrank_real_complex]) (by simp [Complex.finrank_real_complex])
    (ae_of_all _ (fun z => by simp [norm_inv, Real.rpow_neg_one]))
    measurable_inv.aestronglyMeasurable

private theorem branch_finite_locallyIntegrable (B : Finset ℂ) :
    LocallyIntegrable (sphereDifferentialIn .finite (branchQuadratic B)) planeArea := by
  intro z
  by_cases h : z ∈ B
  · let e := Homeomorph.addRight (-z)
    have he : Measure.map e (volume : Measure ℂ) = volume :=
      (measurePreserving_add_right volume (-z)).map_eq
    have hi := (locallyIntegrable_map_homeomorph (f := fun w : ℂ => w⁻¹)
      (μ := volume) e).mp (he.symm ▸ locallyIntegrable_complex_inv) z
    change IntegrableAtFilter (fun w : ℂ => (w + -z)⁻¹) (𝓝 z) volume at hi
    let g := fun w => (branchPolynomial (B.erase z) w)⁻¹
    have hg : ContinuousAt g z :=
      ((branchPolynomial_analytic _ _).inv (branchPolynomial_ne_zero
        (Finset.notMem_erase z B))).continuousAt
    have hbound : ∀ᶠ w in 𝓝 z, ‖g w‖ < ‖g z‖ + 1 :=
      (hg.norm).eventually_lt continuousAt_const (by linarith)
    have ho : sphereDifferentialIn .finite (branchQuadratic B) =O[𝓝 z]
        (fun w : ℂ => (w + -z)⁻¹) := by
      refine Asymptotics.isBigO_iff.mpr ⟨‖g z‖ + 1, ?_⟩
      filter_upwards [hbound] with w hw
      rw [branch_finite, show branchPolynomial B w =
        (w - z) * branchPolynomial (B.erase z) w from
        (Finset.mul_prod_erase B (fun s => w - s) h).symm, mul_inv_rev, norm_mul]
      exact mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)
    exact ho.integrableAtFilter (branch_finite_measurable B).aestronglyMeasurable.stronglyMeasurableAtFilter hi
  · have hc := ((branchPolynomial_analytic B z).inv (branchPolynomial_ne_zero h)).continuousAt
    have hm := (branch_finite_measurable B).aestronglyMeasurable.stronglyMeasurableAtFilter
      (l := 𝓝 z) (μ := volume)
    change IntegrableAtFilter _ _ volume
    rw [funext (branch_finite B)] at hm ⊢
    exact hc.tendsto.integrableAtFilter hm ((volume : Measure ℂ).finiteAt_nhds z)

open private homeChart homeChart_equiv chart_open chart_inverse_continuous analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private finiteQuadraticMeasure_apply from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

private theorem branch_area_lt_top (B : Finset ℂ) (hB : B.card = 4) :
    sphereQuadraticMeasure (branchQuadratic B) univ < ⊤ := by
  apply isCompact_univ.measure_lt_top_of_nhdsWithin
  intro x _
  rw [nhdsWithin_univ]
  let c := sphereDifferentialChart x
  let e := homeChart (M := GermSpec.Model.sphere) c
  have he : e.toPartialEquiv = sphereCoordinate c := homeChart_equiv (M := .sphere) c
  have hx : x ∈ e.source := by
    rw [he]
    exact Germs.chart_valid .sphere x
  let z := e x
  have hi : IntegrableAtFilter (sphereDifferentialIn c (branchQuadratic B)) (𝓝 z) planeArea := by
    rcases D12Complex.sphere_eq_infty_or_finite x with h | ⟨w, h⟩
    · subst x
      have hc : c = .reciprocal := by simp [c]
      have hz : z = 0 := by
        change e.toPartialEquiv sphereInfty = 0
        rw [he, hc]
        rfl
      rw [hc, hz]
      have hm : Measurable (sphereDifferentialIn .reciprocal (branchQuadratic B)) := by
        rw [branch_reciprocal B hB]
        exact (continuous_iff_continuousAt.mpr fun w =>
          (reciprocalPolynomial_analytic B w).continuousAt).measurable.inv
      change IntegrableAtFilter _ _ volume
      exact (branch_at_infty B hB).1.continuousAt.tendsto.integrableAtFilter
        hm.aestronglyMeasurable.stronglyMeasurableAtFilter ((volume : Measure ℂ).finiteAt_nhds _)
    · subst x
      have hc : c = .finite := by
        simp [c]
      rw [hc]
      exact branch_finite_locallyIntegrable B z
  obtain ⟨V, hV, hI⟩ := hi
  obtain ⟨W, hWV, hWo, hzW⟩ := mem_nhds_iff.mp hV
  let U := e.source ∩ e ⁻¹' W
  have hUo : IsOpen U := e.isOpen_inter_preimage hWo
  have hU : U ⊆ e.source := inter_subset_left
  refine ⟨U, hUo.mem_nhds ⟨hx, hzW⟩, ?_⟩
  have hmeasure := congrArg (fun m : Measure S => m U)
    (sphereQuadraticMeasure_in_chart (branchQuadratic B) c MeasurableSet.univ)
  have hm : Measurable e.symm := by
    change Measurable e.toPartialEquiv.symm
    rw [he]
    cases c
    · exact OnePoint.continuous_coe.measurable
    · exact D12Complex.continuous_infinityParametrization.measurable
  rw [← he] at hmeasure
  change (Measure.map e.symm (quadraticMeasure univ
    (sphereDifferentialIn c (branchQuadratic B)))) U =
      ((sphereQuadraticMeasure (branchQuadratic B)).restrict e.source) U at hmeasure
  rw [Measure.map_apply hm hUo.measurableSet, Measure.restrict_apply hUo.measurableSet,
    inter_eq_left.mpr hU] at hmeasure
  rw [← hmeasure]
  have hpre : e.symm ⁻¹' U ⊆ W := by
    intro w hw
    have ht : w ∈ e.target := by
      rw [he]
      cases c <;> trivial
    exact (e.right_inv ht) ▸ hw.2
  apply (measure_mono hpre).trans_lt
  change ((planeArea.restrict univ).withDensity _) W < ⊤
  rw [Measure.restrict_univ, withDensity_apply _ hWo.measurableSet]
  exact (hI.mono_set hWV).hasFiniteIntegral

private theorem branch_area_pos (B : Finset ℂ) :
    0 < sphereQuadraticMeasure (branchQuadratic B) univ := by
  rw [finiteQuadraticMeasure_apply MeasurableSet.univ, preimage_univ, Measure.restrict_univ,
    pos_iff_ne_zero, ne_eq, lintegral_eq_zero_iff]
  · intro he
    have hf : ∀ᵐ z ∂planeArea, z ∉ B :=
      by
        change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ B
        rw [ae_iff]
        simpa using B.finite_toSet.measure_zero (volume : Measure ℂ)
    have hfalse : ∀ᵐ z ∂planeArea, False := by
      filter_upwards [he, hf] with z hz hn
      have hz' : sphereDifferentialIn .finite (branchQuadratic B) z = 0 := by simpa using hz
      exact (inv_ne_zero (branchPolynomial_ne_zero hn)) ((branch_finite B z).symm.trans hz')
    have hz : (volume : Measure ℂ) univ = 0 := by
      change ∀ᵐ _ ∂(volume : Measure ℂ), False at hfalse
      simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
    exact (isOpen_univ.measure_pos volume (univ_nonempty (α := ℂ))).ne' hz
  · exact (branch_finite_measurable B).nnnorm.coe_nnreal_ennreal

theorem branchQuadratic_properties : ClQratioSpec.branchQuadratic_properties_type := by
  intro B hB
  exact ⟨branch_meromorphic B hB, branch_order B hB, (branch_at_infty B hB).1,
    (branch_at_infty B hB).2, branch_area_pos B, branch_area_lt_top B hB⟩

open private sphereQuadraticPull_in_charts rat_nonconstant_component rat_continuous
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

private theorem pull_meromorphic {d : ℕ} (f : Rat d)
    {q : SphereQuadraticDifferential (univ : Set S)} (hq : sphereQuadraticMeromorphic q) :
    sphereQuadraticMeromorphic (sphereQuadraticPull (U := univ) f.val q) := by
  refine ⟨isOpen_univ, ?_⟩
  intro c z _
  let F := f.val ∘ (sphereCoordinate c).symm
  let b := sphereDifferentialChart (F z)
  let g := sphereCoordinate b ∘ F
  have ht : z ∈ (sphereCoordinate c).target := by cases c <;> trivial
  have hb : F z ∈ (sphereCoordinate b).source := Germs.chart_valid .sphere _
  have ha : AnalyticAt ℂ g z := by
    have H := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp
      (rat_holomorphic f)).2 ((sphereCoordinate c).symm z) (mem_univ _)
    have H' := analytic_germ.mp (H.2 c b ((sphereCoordinate c).map_target ht) hb)
    change AnalyticAt ℂ g (sphereCoordinate c ((sphereCoordinate c).symm z)) at H'
    rwa [show sphereCoordinate c ((sphereCoordinate c).symm z) = z from
      (sphereCoordinate c).right_inv ht] at H'
  have hg : MeromorphicAt (sphereDifferentialIn b q) (g z) := hq.2 b _ (mem_univ _)
  change MeromorphicAt (sphereDifferentialIn c (sphereQuadraticPull (U := univ) f.val q)) z
  have he : sphereDifferentialIn c (sphereQuadraticPull (U := univ) f.val q) =ᶠ[𝓝 z]
      quadraticPull g (sphereDifferentialIn b q) := by
    have hF : ContinuousAt F z :=
      (rat_continuous f).continuousAt.comp (chart_inverse_continuous (M := .sphere) c ht)
    filter_upwards [hF ((chart_open (M := .sphere) b).mem_nhds hb)] with w hw
    exact sphereQuadraticPull_in_charts (rat_holomorphic f) q c b w (mem_univ _) hw
  exact ((hg.comp_analyticAt ha).mul (ha.deriv.pow 2).meromorphicAt).congr
    (he.symm.filter_mono nhdsWithin_le_nhds)

private theorem branch_pull_order {d : ℕ} (f : Rat d) (B : Finset ℂ) (hB : B.card = 4)
    (hidx : ∀ x : S, branchIndex B (f.val x) = localDegree f.val x * branchIndex B x)
    (x : (univ : Set S)) :
    sphereQuadraticOrderAt (sphereQuadraticPull (U := univ) f.val (branchQuadratic B)) x =
      sphereQuadraticOrderAt (branchQuadratic B) x := by
  classical
  let y : (univ : Set S) := ⟨f.val x, mem_univ _⟩
  have hny : sphereQuadraticOrderAt (branchQuadratic B) y ≠ ⊤ := by
    rw [branch_order B hB]
    split <;> simp
  have H := sphereQuadraticPull_order f.val (branchQuadratic B) x (mapsTo_univ _ _)
    (rat_holomorphic f) (rat_nonconstant_component f) (branch_meromorphic B hB) hny
  change sphereQuadraticOrderAt _ x = (localDegree f.val x : WithTop ℤ) *
    sphereQuadraticOrderAt (branchQuadratic B) y +
    2 * (((localDegree f.val x : ℤ) - 1 : ℤ) : WithTop ℤ) at H
  rw [H, branch_order B hB x, branch_order B hB y]
  have hi := hidx x.val
  change branchIndex B y.val = localDegree f.val x * branchIndex B x.val at hi
  unfold branchIndex ClQratioSpec.branchIndex at hi
  by_cases hx : x.val ∈ sphereFinite '' (↑B : Set ℂ) <;>
    by_cases hy : y.val ∈ sphereFinite '' (↑B : Set ℂ) <;>
    simp only [hx, hy, ite_true, ite_false] at hi ⊢
  · have he : localDegree f.val x = 1 := by omega
    simp [he]
  · omega
  · have he : localDegree f.val x = 2 := by omega
    rw [he]
    change ((2 : ℤ) : WithTop ℤ) * ((-1 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) =
      ((0 : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_mul, ← WithTop.coe_add]
    decide
  · have he : localDegree f.val x = 1 := by omega
    simp [he]

private theorem differentialIn_smul {q : SphereQuadraticDifferential (univ : Set S)}
    (a : ℂ) (c : SphereCoordinate) (z : ℂ) :
    sphereDifferentialIn (k := 2) c ⟨fun x => a * q.coefficient x⟩ z =
      a * sphereDifferentialIn c q z := by
  simp [ClQuadSpec.sphereDifferentialIn, mul_assoc]

/-- The normal forms of the quotient agree on the overlap and hence define a
holomorphic function on the sphere. Liouville's theorem gives its constant value. -/
private theorem proportional_of_same_order
    {p q : SphereQuadraticDifferential (univ : Set S)}
    (hp : sphereQuadraticMeromorphic p) (hq : sphereQuadraticMeromorphic q)
    (ho : ∀ x : (univ : Set S), sphereQuadraticOrderAt p x = sphereQuadraticOrderAt q x)
    (hn : ∀ x : (univ : Set S), sphereQuadraticOrderAt q x ≠ ⊤) :
    ∃ a : ℂ, a ≠ 0 ∧ sphereQuadraticGermEq p ⟨fun x => a * q.coefficient x⟩ := by
  let r : SphereCoordinate → ℂ → ℂ := fun c z =>
    sphereDifferentialIn c p z / sphereDifferentialIn c q z
  let R := fun c => toMeromorphicNFOn (r c) univ
  have hmer : ∀ c, MeromorphicOn (r c) univ := fun c z _ =>
    (hp.2 c z (mem_univ _)).div (hq.2 c z (mem_univ _))
  have hord : ∀ c z,
      meromorphicOrderAt (sphereDifferentialIn c p) z =
        meromorphicOrderAt (sphereDifferentialIn c q) z ∧
      meromorphicOrderAt (sphereDifferentialIn c q) z ≠ ⊤ := by
    intro c z
    have ht : z ∈ (sphereCoordinate c).target := by cases c <;> trivial
    let x : (univ : Set S) := ⟨(sphereCoordinate c).symm z, mem_univ _⟩
    have hx := (sphereCoordinate c).map_target ht
    have hp' := sphereQuadraticOrder_in_chart p x c hp hx
    have hq' := sphereQuadraticOrder_in_chart q x c hq hx
    change meromorphicOrderAt _ (sphereCoordinate c ((sphereCoordinate c).symm z)) = _ at hp' hq'
    rw [(sphereCoordinate c).right_inv ht] at hp' hq'
    exact ⟨hp'.trans ((ho x).trans hq'.symm), fun h => hn x (hq'.symm.trans h)⟩
  have hr : ∀ c z, meromorphicOrderAt (r c) z = 0 := by
    intro c z
    change meromorphicOrderAt (sphereDifferentialIn c p / sphereDifferentialIn c q) z = 0
    rw [meromorphicOrderAt_div (hp.2 c z (mem_univ _)) (hq.2 c z (mem_univ _)), (hord c z).1]
    lift meromorphicOrderAt (sphereDifferentialIn c q) z to ℤ using (hord c z).2 with n hn'
    simp
  have hRord : ∀ c z, meromorphicOrderAt (R c) z = 0 := by
    intro c z
    exact (meromorphicOrderAt_toMeromorphicNFOn (hmer c) (mem_univ z)).trans (hr c z)
  have hRnf : ∀ c z, MeromorphicNFAt (R c) z :=
    fun c z => (meromorphicNFOn_toMeromorphicNFOn (r c) univ) (mem_univ z)
  have hR : ∀ c z, AnalyticAt ℂ (R c) z := fun c z =>
    (hRnf c z).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hRord c z])
  have hRne : ∀ c z, R c z ≠ 0 := fun c z =>
    (hRnf c z).meromorphicOrderAt_eq_zero_iff.mp (hRord c z)
  have hrgerm : ∀ c z, R c =ᶠ[𝓝[≠] z] r c :=
    fun c z => (hmer c).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hrrel : ∀ z : ℂ, z ≠ 0 → r .reciprocal z = r .finite z⁻¹ := by
    intro z hz
    change ClQuadSpec.sphereDifferentialIn .reciprocal p z /
      ClQuadSpec.sphereDifferentialIn .reciprocal q z = _
    rw [sphereQuadratic_reciprocal p hz, sphereQuadratic_reciprocal q hz]
    change (_ * _) / (_ * _) = r .finite z⁻¹
    apply mul_div_mul_right
    rw [(hasDerivAt_inv hz).deriv]
    exact pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz)))
  have hRrel : ∀ z : ℂ, z ≠ 0 → R .reciprocal z = R .finite z⁻¹ := by
    intro z hz
    have hinv : Tendsto Inv.inv (𝓝[≠] z) (𝓝[≠] z⁻¹) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨(tendsto_inv₀ hz).mono_left nhdsWithin_le_nhds,
        (show ∀ᶠ w in 𝓝[≠] z, w ≠ z from self_mem_nhdsWithin).mono
          (fun w hw he => hw (inv_injective (show w⁻¹ = z⁻¹ from he)))⟩
    have he : R .reciprocal =ᶠ[𝓝[≠] z] fun w => R .finite w⁻¹ := by
      filter_upwards [hrgerm .reciprocal z, hinv (hrgerm .finite z⁻¹),
        nhdsWithin_le_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds hz)] with w h₁ h₂ hw
      exact h₁.trans ((hrrel w hw).trans h₂.symm)
    exact ((hR .reciprocal z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hR .finite z⁻¹).continuousAt.comp (continuousAt_inv₀ hz))).mp he |>.self_of_nhds
  let a := R .reciprocal 0
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have hlim : Tendsto (R .finite) (cocompact ℂ) (𝓝 a) := by
    refine ((hR .reciprocal 0).continuousAt.tendsto.comp
      (hinv.mono_right nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [hinv eventually_mem_nhdsWithin] with z hz
    simpa only [Function.comp_apply, inv_inv] using hRrel z⁻¹ hz
  have hdiff : Differentiable ℂ (R .finite) := fun z => (hR .finite z).differentiableAt
  have hfinite := hdiff.eq_const_of_tendsto_cocompact hlim
  have hrec : R .reciprocal = Function.const ℂ a := by
    apply Continuous.ext_on (s := {0}ᶜ) (dense_compl_singleton (0 : ℂ))
      (continuous_iff_continuousAt.mpr fun z => (hR .reciprocal z).continuousAt) continuous_const
    intro z hz
    exact (hRrel z hz).trans (congrFun hfinite _)
  refine ⟨a, hRne .reciprocal 0, ?_⟩
  intro c z _
  have hc : R c = Function.const ℂ a := by cases c <;> assumption
  filter_upwards [hrgerm c z, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (hq.2 c z (mem_univ _))).mp (hord c z).2] with w hw hqw
  change sphereDifferentialIn c p w = sphereDifferentialIn (k := 2) c ⟨fun x => a * q.coefficient x⟩ w
  rw [differentialIn_smul]
  rw [hc] at hw
  exact (div_eq_iff hqw).mp hw.symm

private theorem quadratic_mass_smul_of_germEq
    {p q : SphereQuadraticDifferential (univ : Set S)} {a : ℂ}
    (hq : Measurable (sphereDifferentialIn .finite q))
    (he : sphereQuadraticGermEq p ⟨fun x => a * q.coefficient x⟩) :
    sphereQuadraticMeasure p univ = (‖a‖₊ : ℝ≥0∞) * sphereQuadraticMeasure q univ := by
  have hcod : sphereDifferentialIn .finite p =ᶠ[codiscreteWithin univ]
      fun z => a * sphereDifferentialIn .finite q z := by
    change {z | sphereDifferentialIn .finite p z = a * sphereDifferentialIn .finite q z} ∈
      codiscreteWithin univ
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro z _
    simp only [compl_univ, union_empty]
    filter_upwards [he .finite z (mem_univ _)] with w hw
    exact hw.trans (differentialIn_smul a .finite w)
  have hae : sphereDifferentialIn .finite p =ᵐ[planeArea]
      fun z => a * sphereDifferentialIn .finite q z :=
    hcod.filter_mono (by
      change ae (volume : Measure ℂ) ≤ codiscreteWithin univ
      simpa using (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ))
  rw [finiteQuadraticMeasure_apply MeasurableSet.univ, finiteQuadraticMeasure_apply MeasurableSet.univ,
    preimage_univ, Measure.restrict_univ, ← lintegral_const_mul _ hq.nnnorm.coe_nnreal_ennreal]
  apply lintegral_congr_ae
  filter_upwards [hae] with z hz
  simp [hz, nnnorm_mul]

theorem branchQuadratic_multiplier : ClQratioSpec.branchQuadratic_multiplier_type := by
  intro d f B hB hidx
  let q := branchQuadratic B
  let p := sphereQuadraticPull (U := univ) f.val q
  have hq : sphereQuadraticMeromorphic q := branch_meromorphic B hB
  have hp : sphereQuadraticMeromorphic p := pull_meromorphic f hq
  have ho : ∀ x, sphereQuadraticOrderAt p x = sphereQuadraticOrderAt q x :=
    branch_pull_order f B hB hidx
  have hn : ∀ x, sphereQuadraticOrderAt q x ≠ ⊤ := by
    intro x
    change sphereQuadraticOrderAt (branchQuadratic B) x ≠ ⊤
    rw [branch_order B hB]
    split <;> simp
  obtain ⟨a, ha, he⟩ := proportional_of_same_order hp hq ho hn
  have hm := branch_finite_measurable B
  have hfin := branch_area_lt_top B hB
  have hpos := branch_area_pos B
  have hdegree := sphereQuadraticPull_mass f q hm.aemeasurable hfin
  have hscalar := quadratic_mass_smul_of_germEq hm he
  change sphereQuadraticMeasure p univ = (d : ℝ≥0∞) * sphereQuadraticMeasure q univ at hdegree
  have h := congrArg ENNReal.toReal (hscalar.symm.trans hdegree)
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast] at h
  exact ⟨a, ha, mul_right_cancel₀ (ENNReal.toReal_pos hpos.ne' hfin.ne).ne' h, he⟩

end YeChenII
