import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClFourExample
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClInduced
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClTorusExists
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClExact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDescend
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Four
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter MeasureTheory Topology
open scoped ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open private two_nsmul_eq_zero_iff_neg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSign

theorem exists_flexible_degree_four : ClFourExampleSpec.exists_flexible_degree_four_type := by
  obtain ⟨Λ, π, _, hΛ, hπ, _⟩ := exists_squareSignQuotient
  obtain ⟨f, hf, _⟩ := flatSign_induced Λ π hπ 2 (by decide) 0 (nsmul_zero _)
  exact ⟨f, ⟨Λ, π, hπ, 2, by decide, 0, nsmul_zero _, hf⟩, rfl, hΛ, rfl⟩

theorem flexible_doubling_branch_dynamics :
    ClFourExampleSpec.flexible_doubling_branch_dynamics_type := by
  classical
  intro d f p hm
  let A := flatTorsion p.lattice 2
  let B := flatSignBranchValues p.lattice p.projection
  let b := p.projection p.beta
  have hd : d = 4 := by
    simpa [hm] using
      flatSign_induced_degree _ _ p.signQuotient p.m p.m_ge_two p.beta
        p.beta_two_torsion f p.semiconj
  have hA : A.ncard = 4 := flatTorsion_card _ 2 (by decide)
  have hB : B.ncard = 4 := (flatSign_branchValues _ _ p.signQuotient).2.2
  have hb : b ∈ B := ⟨p.beta, p.beta_two_torsion, rfl⟩
  have hT (u : FlatTorus p.lattice) : p.m • u + p.beta = (2 : ℕ) • u + p.beta := by
    rw [hm]
    exact congrArg (· + p.beta) (natCast_zsmul u 2)
  have hfix (u : FlatTorus p.lattice) (hu : u ∈ A) : p.m • u + p.beta = p.beta := by
    rw [hT, show (2 : ℕ) • u = 0 from hu, zero_add]
  have hmem (u : FlatTorus p.lattice) : p.projection u ∈ B ↔ u ∈ A := by
    constructor
    · rintro ⟨v, hv, he⟩
      rcases (p.signQuotient.fiber_iff u v).mp he.symm with rfl | rfl
      · exact hv
      · change (2 : ℕ) • (-u) = 0 at hv
        change (2 : ℕ) • u = 0
        have hn := map_neg (nsmulAddMonoidHom (α := FlatTorus p.lattice) 2) u
        change (2 : ℕ) • (-u) = -((2 : ℕ) • u) at hn
        rwa [hn, neg_eq_zero] at hv
    · exact fun hu => ⟨u, hu, rfl⟩
  have hfiber : f.val ⁻¹' {b} = B := by
    ext x
    obtain ⟨u, rfl⟩ := p.signQuotient.surjective x
    change f.val (p.projection u) = p.projection p.beta ↔ p.projection u ∈ B
    rw [← p.semiconj u, hmem]
    change p.projection (p.m • u + p.beta) = p.projection p.beta ↔ u ∈ A
    rw [eq_comm (a := p.projection (p.m • u + p.beta)), p.signQuotient.fiber_iff]
    rw [← (two_nsmul_eq_zero_iff_neg p.beta).mp p.beta_two_torsion, or_self, hT]
    exact ⟨fun h => add_right_cancel (h.trans (zero_add p.beta).symm),
      fun hu => by rw [show (2 : ℕ) • u = 0 from hu, zero_add]⟩
  have hfB (x : S) (hxB : x ∈ B) : f.val x = b := by
    have hx : x ∈ f.val ⁻¹' {b} := hfiber.symm ▸ hxB
    exact hx
  have hdeg (x : S) :
      localDegree f.val x = if f.val x ∈ B \ {b} then 2 else 1 := by
    obtain ⟨u, rfl⟩ := p.signQuotient.surjective x
    let v := p.m • u + p.beta
    have hs : p.projection v = f.val (p.projection u) := p.semiconj u
    have h := flatSign_induced_localDegree _ _ p.signQuotient p.m p.m_ge_two p.beta
      p.beta_two_torsion f p.semiconj u
    change localDegree f.val (p.projection u) * flatSignLocalDegree _ u =
      flatSignLocalDegree _ v at h
    have hev (w : FlatTorus p.lattice) :
        flatSignLocalDegree _ w = if w ∈ A then 2 else 1 := by
      change (if (2 : ℕ) • w = 0 then 2 else 1) = _
      by_cases h : w ∈ A
      · rw [ite_eq_left h, ite_eq_left (show (2 : ℕ) • w = 0 from h)]
      · rw [ite_eq_right h, ite_eq_right (show ¬ (2 : ℕ) • w = 0 from h)]
    by_cases hu : u ∈ A
    · have hvb : v = p.beta := hfix u hu
      have hv : v ∈ A := hvb ▸ p.beta_two_torsion
      have hfx : f.val (p.projection u) = b := hfB _ ((hmem u).mpr hu)
      simp [hev, hu, hv] at h
      simp [hfx, h]
    · have hfne : f.val (p.projection u) ≠ b := by
        intro he
        have hh : p.projection u ∈ f.val ⁻¹' {b} := he
        rw [hfiber, hmem] at hh
        exact hu hh
      have he : f.val (p.projection u) ∈ B \ {b} ↔ v ∈ A := by
        simp [← hs, hmem, Set.mem_sdiff, show p.projection v ≠ b from hs.trans_ne hfne]
      simpa [hev, hu, he] using h
  have hcrit (x : S) :
      x ∈ criticalSet univ f.val ↔ f.val x ∈ B \ {b} := by
    change (x ∈ (univ : Set S) ∧ 1 < localDegree f.val x) ↔ _
    rw [hdeg]
    split <;> simp_all
  have himage : f.val '' criticalSet univ f.val = B \ {b} := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hcrit x).mp hx
    · intro hy
      obtain ⟨v, rfl⟩ := p.signQuotient.surjective y
      obtain ⟨u, hu⟩ := flatAffine_surjective p.lattice 2 (by decide) p.beta v
      have hf : f.val (p.projection u) = p.projection v := by
        rw [← p.semiconj u]
        change p.projection (p.m • u + p.beta) = p.projection v
        rw [hT]
        exact congrArg p.projection hu
      exact ⟨p.projection u, (hcrit _).mpr (hf.symm ▸ hy), hf⟩
  have hproper : B \ {b} ⊂ B :=
    Set.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he =>
      (show b ∉ B \ {b} by simp) (he.symm ▸ hb)⟩
  have hnon : (B \ {b}).Nonempty := by
    by_contra hn
    have hs : B ⊆ {b} := fun y hy => by
      by_contra hne
      exact hn ⟨y, hy, hne⟩
    have hc := Set.ncard_le_ncard hs (Set.finite_singleton b)
    simp [hB] at hc
  have htwo : ratIterate f 2 '' criticalSet univ f.val = {b} := by
    change (fun x => f.val (f.val x)) '' criticalSet univ f.val = {b}
    rw [← image_image f.val f.val, himage]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hfB z hz.1
    · intro hy
      obtain ⟨z, hz⟩ := hnon
      exact ⟨z, hz, (hfB z hz.1).trans hy.symm⟩
  refine ⟨hd, hA, hB, hfix, hfiber, fun x hx => hfB x hx ▸ hb, hdeg,
    himage, himage.symm ▸ hproper, ?_⟩
  change f.val '' criticalSet univ f.val ∪ ratIterate f 2 '' criticalSet univ f.val = B
  rw [himage, htwo]
  exact sdiff_union_of_subset (singleton_subset_iff.mpr hb)

open private sign_coordinate_order sign_coordinate_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSign
open private signOpenQuotient phase_data liftConditions aeEq_of_preimage
  qmp_of_preimage_null from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDescend
open private flatArea_projection_null_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHaar
open private standard_pull from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWinding
open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private inverse_chart_holomorphic inverse_chart_nonconstant standard_conformal
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null

/-- The finite-coordinate phase of the quotient is continuous and nonzero on
its unbranched finite locus. -/
private theorem quotient_phase_regular {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) (a : S → ℂ)
    (ha : ∀ z, a (π (flatProjection Λ z)) =
      planeSphereBeltramiFactor (π ∘ flatProjection Λ) z) :
    let U := (insert sphereInfty (flatSignBranchValues Λ π))ᶜ
    ContinuousOn a U ∧ ∀ y ∈ U, a y ≠ 0 := by
  classical
  dsimp only
  let H := π ∘ flatProjection Λ
  let g := finiteChart ∘ H
  have hH : IsOpenQuotientMap H := (signOpenQuotient hπ).comp
    (show IsOpenQuotientMap (flatProjection Λ) from QuotientAddGroup.isOpenQuotientMap_mk)
  have hlocal (z : ℂ) (hz : H z ∈ (insert sphereInfty (flatSignBranchValues Λ π))ᶜ) :
      ContinuousAt (a ∘ H) z ∧ a (H z) ≠ 0 := by
    have hf : H z ≠ sphereInfty := fun he => hz (he ▸ mem_insert _ _)
    have ht : ¬ (2 : ℕ) • flatProjection Λ z = 0 :=
      fun h => hz (mem_insert_of_mem _ ⟨flatProjection Λ z, h, rfl⟩)
    have hc : H z ∈ (sphereCoordinate .finite).source := hf
    have hg : AnalyticAt ℂ g z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((D12Complex.holomorphicGermAt_iff_eventually _ _).mp
        ((sign_coordinate_data hπ z).2 .finite hc))
    have ho := sign_coordinate_order hπ z .finite hc
    change analyticOrderAt (fun w => g w - g z) z = _ at ho
    have hd := hg.analyticOrderAt_deriv_add_one
    rw [ho, show flatSignLocalDegree Λ (flatProjection Λ z) = 1 by
      simp [flatSignLocalDegree, ClSignSpec.flatSignLocalDegree, ht], Nat.cast_one] at hd
    have hn : deriv g z ≠ 0 := hg.deriv.analyticOrderAt_eq_zero.mp
      (WithTop.add_right_cancel (by decide : (1 : ℕ∞) ≠ ⊤) (hd.trans (zero_add 1).symm))
    have hform (w : ℂ) (hw : H w ≠ sphereInfty) : a (H w) = star (deriv g w) / deriv g w := by
      rw [show a (H w) = planeSphereBeltramiFactor H w from ha w]
      change π (flatProjection Λ w) ≠ DiskSpec.sphereInfty at hw
      simp [g, H, planeSphereBeltramiFactor, CoefficientSpec.planeSphereBeltramiFactor,
        CoefficientSpec.beltramiPullValue, hw]
    refine ⟨?_, by rw [hform z hf]; exact div_ne_zero (star_ne_zero.mpr hn) hn⟩
    have hder := hg.deriv.continuousAt
    refine ((Complex.continuous_conj.continuousAt.comp hder).div hder hn).congr ?_
    filter_upwards [hH.continuous.continuousAt (isOpen_compl_singleton.mem_nhds hf)] with w hw
    exact (hform w hw).symm
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨z, rfl⟩ := hH.surjective y
    exact (hH.continuousAt_comp_iff.mp (hlocal z hy).1).continuousWithinAt
  · intro y hy
    obtain ⟨z, rfl⟩ := hH.surjective y
    exact (hlocal z hy).2

private theorem regular_finite_locus {v : CoefficientSpec.SphereCoefficient univ}
    {a : S → ℂ} {U : Set S} (hU : U ⊆ {sphereInfty}ᶜ)
    (ha : ContinuousOn a U) (han : ∀ y ∈ U, a y ≠ 0)
    (hv : (v : S → ℂ) =ᵐ[sphericalArea.restrict univ] fun y => (a y)⁻¹) :
    ClOntoSpec.HasContinuousNonvanishingRepresentative v U := by
  classical
  intro c
  let e := homeChart (M := .sphere) c
  let W := e.target ∩ e.symm ⁻¹' U
  have hec : e.toPartialEquiv = sphereCoordinate c := by cases c <;> rfl
  dsimp only
  rw [← hec]
  change ∃ g : ℂ → ℂ, ContinuousOn g W ∧ (∀ z ∈ W, g z ≠ 0) ∧
    CoefficientSpec.sphereCoefficientIn c v =ᵐ[planeArea.restrict W] g
  have hh := inverse_chart_holomorphic (M := .sphere) e
    (fun x hx => standard_conformal (M := .sphere) c hx)
  have hn := inverse_chart_nonconstant (M := .sphere) e
  have hae : CoefficientSpec.sphereCoefficientIn c v =ᵐ[planeArea.restrict W]
      CoefficientSpec.sphereCoefficientIn c (fun y => (a y)⁻¹) := by
    have heq := coefficientPull_ae (M := .plane) (N := .sphere)
      hh hn isOpen_univ (mapsTo_univ e.symm e.target) hv
    change coefficientPull (M := .plane) (N := .sphere) (homeChart (M := .sphere) c).symm v
      =ᵐ[planeArea.restrict e.target]
        coefficientPull (M := .plane) (N := .sphere) (homeChart (M := .sphere) c).symm
          (fun y => (a y)⁻¹) at heq
    rw [standard_pull c (v : S → ℂ), standard_pull c (fun y => (a y)⁻¹)] at heq
    exact heq.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
  have hcont : ContinuousOn (fun z => (a (e.symm z))⁻¹) W := by
    apply ContinuousOn.inv₀ (ha.comp (e.continuousOn_symm.mono inter_subset_left) fun z hz => hz.2)
    exact fun z hz => han _ hz.2
  have hne (z : ℂ) (hz : z ∈ W) : (a (e.symm z))⁻¹ ≠ 0 := inv_ne_zero (han _ hz.2)
  refine ⟨_, ?_, ?_, hae⟩
  cases c with
  | finite =>
    exact hcont
  | reciprocal =>
    have hz0 (z : ℂ) (hz : z ∈ W) : z ≠ 0 := by
      intro he
      subst z
      exact hU (show e.symm 0 ∈ U from hz.2) (by
        change D12Complex.infinityParametrization 0 = D12Complex.sphereInfty
        simp [D12Complex.infinityParametrization])
    have hD : ContinuousOn (fun z : ℂ => -(z ^ 2)⁻¹) W :=
      ((continuous_pow 2).continuousOn.inv₀ (fun z hz => pow_ne_zero _ (hz0 z hz))).neg
    have hDn (z : ℂ) (hz : z ∈ W) : -(z ^ 2)⁻¹ ≠ (0 : ℂ) :=
      neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (hz0 z hz)))
    have hEq : EqOn (CoefficientSpec.sphereCoefficientIn .reciprocal (fun y => (a y)⁻¹))
        (fun z => (a (e.symm z))⁻¹ * (star (-(z ^ 2)⁻¹) / (-(z ^ 2)⁻¹))) W := by
      intro z hz
      have he : e.symm z = sphereFinite z⁻¹ := by
        change D12Complex.infinityParametrization z = _
        simp [D12Complex.infinityParametrization, hz0 z hz, sphereFinite, DiskSpec.sphereFinite]
      simp [CoefficientSpec.sphereCoefficientIn, CoefficientSpec.beltramiPullValue, he]
    exact (hcont.mul ((Complex.continuous_conj.comp_continuousOn hD).div hD hDn)).congr hEq
  cases c with
  | finite => exact hne
  | reciprocal =>
    intro z hz
    have hz0 : z ≠ 0 := by
      intro he
      subst z
      exact hU (show e.symm 0 ∈ U from hz.2) (by
        change D12Complex.infinityParametrization 0 = D12Complex.sphereInfty
        simp [D12Complex.infinityParametrization])
    have he : e.symm z = sphereFinite z⁻¹ := by
      change D12Complex.infinityParametrization z = _
      simp [D12Complex.infinityParametrization, hz0, sphereFinite, DiskSpec.sphereFinite]
    have hDn : -(z ^ 2)⁻¹ ≠ (0 : ℂ) :=
      neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz0))
    have hn := hne z hz
    rw [he] at hn
    exact mul_ne_zero hn (div_ne_zero (star_ne_zero.mpr hDn) hDn)

set_option maxHeartbeats 500000 in
theorem flexible_doubling_winding : ClFourExampleSpec.flexible_doubling_winding_type := by
  classical
  intro d f p hm
  have hDyn := flexible_doubling_branch_dynamics (f := f) p hm
  have hd : 2 ≤ d := by rw [hDyn.1]; decide
  let Λ := p.lattice
  let π := p.projection
  let q := flatProjection Λ
  let H := π ∘ q
  let B := flatSignBranchValues Λ π
  let E := insert sphereInfty B
  let U := Eᶜ
  let : DiscreteTopology Λ.carrier.toAddSubgroup := Λ.discrete
  let : BorelSpace (FlatTorus Λ) := QuotientAddGroup.borelSpace
  obtain ⟨b, hb⟩ := exists_flatLatticeBasis Λ
  let ν := flatArea Λ b hb
  obtain ⟨pull, desc, _, hpull, hleft, hinv, _⟩ := flatBeltramiDescent p b hb
  let v := desc 1
  have hqm : Measurable q := QuotientAddGroup.continuous_mk.measurable
  have hq : QuasiMeasurePreserving q planeArea ν :=
    qmp_of_preimage_null hqm fun A hA =>
      (flatArea_projection_null_iff Λ b hb A hA).mp
  have hunit : planeSphereBeltramiPull H v =ᵐ[planeArea] fun _ => 1 :=
    (hpull v).symm.trans (hq.ae (hleft 1))
  obtain ⟨a, ham, _, haUnit, haEval⟩ := phase_data p.signQuotient
  have hHsurj : Surjective H := p.signQuotient.surjective.comp QuotientAddGroup.mk_surjective
  have hH := liftConditions Λ π p.signQuotient
  have hprod : (fun y : S => v y * a y) =ᵐ[sphericalArea] fun _ => 1 := by
    apply aeEq_of_preimage (v.val.measurable.mul ham) measurable_const
      (g := H) (μ := planeArea)
    · intro A _ hnull
      have he := Null.image_null hH.1 hH.2 (subset_univ (H ⁻¹' A)) hnull
      rwa [hHsurj.image_preimage] at he
    · filter_upwards [hunit] with z hz
      change v (H z) * planeSphereBeltramiFactor H z = 1 at hz
      change v (H z) * a (H z) = 1
      rwa [show a (H z) = planeSphereBeltramiFactor H z from haEval z]
  have hv : (v : S → ℂ) =ᵐ[sphericalArea] fun y => (a y)⁻¹ := by
    filter_upwards [hprod, haUnit] with y hy ha
    have hn : a y ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
    exact (eq_div_iff hn).mpr hy |>.trans (one_div _)
  have hnorm : ∀ᵐ y ∂sphericalArea, ‖v y‖ = 1 := by
    filter_upwards [hv, haUnit] with y hy ha
    rw [show v y = (a y)⁻¹ from hy, norm_inv, ha, inv_one]
  have hJ := flexibleLattes_juliaSet_eq_univ (f := f) ⟨p⟩
  have hF : DynSpec.fatouSet f = ∅ := by
    have hj : (DynSpec.fatouSet f)ᶜ = univ := hJ
    rw [← compl_compl (DynSpec.fatouSet f), hj, compl_univ]
  have hfield : FieldsSpec.JuliaField hd f v.val := by
    refine ⟨⟨1, hnorm.mono (fun y hy => hy.le)⟩, hinv 1, ?_⟩
    simp [hF]
  obtain ⟨_, hBf, hBc⟩ := flatSign_branchValues Λ π p.signQuotient
  change B.ncard = 4 at hBc
  have hEf : E.Finite := hBf.insert sphereInfty
  have hUo : IsOpen U := hEf.isClosed.isOpen_compl
  let : Infinite S := Infinite.of_injective sphereFinite OnePoint.coe_injective
  have hUne : U.Nonempty := Set.nonempty_compl.mpr (fun he => Set.infinite_univ (he ▸ hEf))
  obtain ⟨haC, haN⟩ := quotient_phase_regular p.signQuotient a haEval
  have hrep : ClOntoSpec.HasContinuousNonvanishingRepresentative v.val U :=
    regular_finite_locus (fun y hy h => hy (mem_insert_iff.mpr (Or.inl h))) haC haN
      (ae_restrict_of_ae hv)
  obtain ⟨_, _, _, F, k, hk, hFk, hmodel, hregular, _, _, _, _, _, _, _, hFc, hiter⟩ :=
    four hd f v.val U hfield hUo hUne hrep
  have hstep := hDyn.2.2.2.2.2.2.2.2.2
  change f.val '' criticalSet univ f.val ∪ ratIterate f 2 '' criticalSet univ f.val = B at hstep
  have hsub : B ⊆ (F : Set S) := by
    rw [← hstep]
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hiter x hx 1 (by decide)
    · exact hiter x hx 2 (by decide)
  have hFB : B = (F : Set S) := Set.eq_of_subset_of_ncard_le hsub
    (by simp [hBc, hFc]) F.finite_toSet
  refine ⟨hJ, hd, v, hfield, hnorm, hunit, ?_, k, hk, ?_, hmodel⟩
  · change ClOntoSpec.HasContinuousNonvanishingRepresentative v.val Bᶜ
    rwa [hFB]
  · intro x
    change x ∈ B ↔ k x = 1
    rw [hFB]
    exact hFk x

end YeChenII
