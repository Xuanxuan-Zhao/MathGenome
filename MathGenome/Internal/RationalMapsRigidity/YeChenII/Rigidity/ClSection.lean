import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSection

open Filter
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology

noncomputable section

namespace YeChenII

abbrev SphereTangent := ClSectionSpec.SphereTangent
abbrev SectionAlong := ClSectionSpec.SectionAlong
abbrev ClSection.sphereMapIn := ClSectionSpec.sphereMapIn
abbrev tangentChange := ClSectionSpec.tangentChange
abbrev sectionValueIn := ClSectionSpec.sectionValueIn
abbrev sectionIn := ClSectionSpec.sectionIn
abbrev holomorphicSections := ClSectionSpec.holomorphicSections
abbrev vectorFieldSection := ClSectionSpec.vectorFieldSection
abbrev sectionVectorField := ClSectionSpec.sectionVectorField
abbrev sphereVectorFieldEquiv := ClSectionSpec.sphereVectorFieldEquiv
abbrev holomorphicVectorFields := ClSectionSpec.holomorphicVectorFields
abbrev sphereDifferential := ClSectionSpec.sphereDifferential
abbrev infinitesimalConjugacy := ClSectionSpec.infinitesimalConjugacy
abbrev infinitesimalConjugacyDirections := ClSectionSpec.infinitesimalConjugacyDirections
abbrev familyDerivative := ClSectionSpec.familyDerivative

open DiskSpec (S sphereFinite sphereInfty)
open DegreeDefsSpec (degreeCoordinate)
open ClSection (sphereMapIn)

private theorem coordinate_open (c : SphereCoordinate) :
    IsOpen (sphereCoordinate c).source := by
  cases c
  · exact D12Complex.finiteChart_homeomorph.1
  · exact D12Complex.infinityChart_homeomorph.1

private theorem coordinate_inverse_continuous (c : SphereCoordinate) :
    Continuous (sphereCoordinate c).symm := by
  cases c
  · exact D12Complex.continuous_sphereFinite
  · exact D12Complex.continuous_infinityParametrization

private theorem coordinate_target (c : SphereCoordinate) (z : ℂ) :
    z ∈ (sphereCoordinate c).target := by
  cases c <;> exact Set.mem_univ z

private theorem degreeCoordinate_source (p : S) :
    p ∈ (sphereCoordinate (degreeCoordinate p)).source := by
  classical
  by_cases h : p = sphereInfty
  · subst p
    simp [degreeCoordinate, sphereCoordinate, D12Complex.infinityChart,
      D12Complex.sphereInfty, D12Complex.sphereFinite]
  · simp [degreeCoordinate, h, sphereCoordinate, D12Complex.finiteChart]

private theorem tangentChange_self (c : SphereCoordinate) (p : S) :
    tangentChange c c p = 1 := by
  have h : sphereMapIn id c c = (id : ℂ → ℂ) := by
    funext z
    exact (sphereCoordinate c).right_inv (coordinate_target c z)
  simp [ClSectionSpec.tangentChange, h]

private theorem deriv_chart_comp {F : ℂ → S} {g : S → S} {t : ℂ}
    {c d : SphereCoordinate} (hF : ContinuousAt F t)
    (hc : F t ∈ (sphereCoordinate c).source)
    (hi : DifferentiableAt ℂ (fun z => sphereCoordinate c (F z)) t)
    (ho : DifferentiableAt ℂ (sphereMapIn g c d) (sphereCoordinate c (F t))) :
    deriv (fun z => sphereCoordinate d (g (F z))) t =
      deriv (sphereMapIn g c d) (sphereCoordinate c (F t)) *
        deriv (fun z => sphereCoordinate c (F z)) t := by
  have he : (fun z => sphereCoordinate d (g (F z))) =ᶠ[𝓝 t]
      (sphereMapIn g c d ∘ fun z => sphereCoordinate c (F z)) := by
    filter_upwards [hF ((coordinate_open c).mem_nhds hc)] with z hz
    exact (congrArg (fun p => sphereCoordinate d (g p)) ((sphereCoordinate c).left_inv hz)).symm
  exact he.deriv_eq.trans (deriv_comp t ho hi)

private theorem tangentChange_trans {p : S} {a b c : SphereCoordinate}
    (ha : p ∈ (sphereCoordinate a).source) (hb : p ∈ (sphereCoordinate b).source)
    (hc : p ∈ (sphereCoordinate c).source) :
    tangentChange a c p = tangentChange b c p * tangentChange a b p := by
  have hinv := (sphereCoordinate a).left_inv ha
  have h₁ := (D12Complex.sphereCoordinate_transition a b p ha hb).differentiableAt
  have h₂ := (D12Complex.sphereCoordinate_transition b c p hb hc).differentiableAt
  have hF := (coordinate_inverse_continuous a).continuousAt (x := sphereCoordinate a p)
  have h := deriv_chart_comp (g := id) hF (c := b) (d := c)
    (by rwa [hinv]) h₁ (by rwa [hinv])
  rw [hinv] at h
  exact h

theorem sectionValueIn_change : ClSectionSpec.sectionValueIn_change_type := by
  intro f Y p c d hc hd
  simp only [ClSectionSpec.sectionValueIn,
    tangentChange_trans (degreeCoordinate_source (f p)) hc hd, mul_assoc]

theorem familyDerivative_in : ClSectionSpec.familyDerivative_in_type := by
  intro F t p d hF hd
  let c := degreeCoordinate (F t p)
  have hc := degreeCoordinate_source (F t p)
  have h := (D12Complex.planeSphereHolomorphicAt_iff_chart (fun z => F z p) t c hc).mp hF
  exact (deriv_chart_comp (g := id) (d := d) h.1 hc h.2.differentiableAt
    (D12Complex.sphereCoordinate_transition c d (F t p) hc hd).differentiableAt).symm

private theorem chartMap_germ {f : S → S} {p : S} {c d : SphereCoordinate}
    (hf : D12Complex.SphereHolomorphicAt f p) (hc : p ∈ (sphereCoordinate c).source)
    (hd : f p ∈ (sphereCoordinate d).source) :
    D12Complex.HolomorphicGermAt (sphereMapIn f c d) (sphereCoordinate c p) :=
  ((D12Complex.sphereHolomorphicAt_iff_charts f p c d hc hd).mp hf).2

private theorem differential_change {f : S → S} {p : S} {c d : SphereCoordinate}
    (hf : D12Complex.SphereHolomorphicAt f p) (hc : p ∈ (sphereCoordinate c).source)
    (hd : f p ∈ (sphereCoordinate d).source) :
    tangentChange (degreeCoordinate (f p)) d (f p) * sphereDifferential f p =
      deriv (sphereMapIn f c d) (sphereCoordinate c p) *
        tangentChange (degreeCoordinate p) c p := by
  let a := degreeCoordinate p
  let b := degreeCoordinate (f p)
  have ha : p ∈ (sphereCoordinate a).source := degreeCoordinate_source p
  have hb : f p ∈ (sphereCoordinate b).source := degreeCoordinate_source (f p)
  have hinv := (sphereCoordinate a).left_inv ha
  have hF := (coordinate_inverse_continuous a).continuousAt (x := sphereCoordinate a p)
  have ht := deriv_chart_comp (g := id) (c := b) (d := d)
    (hf.1.comp_of_eq hF hinv) (by rwa [Function.comp_apply, hinv])
    (chartMap_germ hf ha hb).differentiableAt
    (by
      rw [Function.comp_apply, hinv]
      exact (D12Complex.sphereCoordinate_transition b d (f p) hb hd).differentiableAt)
  have hs := deriv_chart_comp (g := f) (c := c) (d := d) hF
    (by rwa [hinv]) (D12Complex.sphereCoordinate_transition a c p ha hc).differentiableAt
    (by rw [hinv]; exact (chartMap_germ hf hc hd).differentiableAt)
  -- Both expressions are the derivative of the same map in source chart `a` and target chart `d`.
  have h := ht.symm.trans hs
  rw [Function.comp_apply, hinv] at h
  exact h

theorem infinitesimalConjugacy_in : ClSectionSpec.infinitesimalConjugacy_in_type := by
  intro f hf Z p c d hc hd
  have hp := differential_change (hf.2 p (Set.mem_univ p)) hc hd
  change _ * (Z (f p) - _ * Z p) = _ * Z (f p) - _ * (_ * Z p)
  rw [mul_sub, ← mul_assoc _ _ (Z p), hp, mul_assoc]
  rfl

theorem infinitesimalConjugacyDirections_le :
    ClSectionSpec.infinitesimalConjugacyDirections_le_type := by
  intro f hf Y hY
  obtain ⟨Z, hZ, rfl⟩ := Submodule.mem_map.mp hY
  intro p c d hc hd
  let x := sphereCoordinate c p
  let g := sphereMapIn f c d
  have hinv : (sphereCoordinate c).symm x = p := (sphereCoordinate c).left_inv hc
  have hg : AnalyticAt ℂ g x := by
    apply (Complex.analyticAt_iff_eventually_differentiableAt).mpr
    exact (D12Complex.holomorphicGermAt_iff_eventually g x).mp
      (chartMap_germ (hf.2 p (Set.mem_univ p)) hc hd)
  have hZ₁ : AnalyticAt ℂ (sectionIn id d d Z) (g x) := by
    simpa only [g, ClSectionSpec.sphereMapIn, hinv] using hZ (f p) d d hd hd
  have hZ₂ : AnalyticAt ℂ (sectionIn id c c Z) x := hZ p c c hc hc
  refine ((hZ₁.comp hg).sub (hg.deriv.mul hZ₂)).congr ?_
  have hF := (hf.2 p (Set.mem_univ p)).1.comp_of_eq
    (coordinate_inverse_continuous c).continuousAt hinv
  have hfd : (f ∘ (sphereCoordinate c).symm) x ∈ (sphereCoordinate d).source := by
    rwa [Function.comp_apply, hinv]
  filter_upwards [hF ((coordinate_open d).mem_nhds hfd)] with z hz
  let q := (sphereCoordinate c).symm z
  have hq : q ∈ (sphereCoordinate c).source :=
    (sphereCoordinate c).map_target (coordinate_target c z)
  have hz' : sphereCoordinate c q = z := (sphereCoordinate c).right_inv (coordinate_target c z)
  have hg' : (sphereCoordinate d).symm (g z) = f q := (sphereCoordinate d).left_inv hz
  have h := infinitesimalConjugacy_in f hf Z q c d hq hz
  change sectionValueIn id d Z ((sphereCoordinate d).symm (g z)) -
    deriv g z * sectionValueIn id c Z q =
      sectionValueIn f d (infinitesimalConjugacy f Z) q
  rw [hg', ← hz']
  exact h.symm

theorem vectorFieldSection_in : ClSectionSpec.vectorFieldSection_in_type := by
  intro Z d z
  cases d with
  | finite =>
    have hz : sphereFinite z ≠ sphereInfty := OnePoint.coe_ne_infty z
    change tangentChange (degreeCoordinate (sphereFinite z)) .finite (sphereFinite z) * Z.finite z =
      Z.finite z
    simp [degreeCoordinate, hz, tangentChange_self]
  | reciprocal =>
    change tangentChange (degreeCoordinate (D12Complex.infinityParametrization z))
      .reciprocal (D12Complex.infinityParametrization z) *
        vectorFieldSection Z (D12Complex.infinityParametrization z) =
      if z = 0 then Z.atInfinity else -(z ^ 2) * Z.finite z⁻¹
    by_cases hz : z = 0
    · subst z
      simp [D12Complex.infinityParametrization, degreeCoordinate, tangentChange_self,
        ClSectionSpec.vectorFieldSection, D12Complex.sphereInfty]
    · have hfin : sphereFinite z⁻¹ ≠ sphereInfty := OnePoint.coe_ne_infty z⁻¹
      have hparam : D12Complex.infinityParametrization z = sphereFinite z⁻¹ :=
        D12Complex.infinityParametrization_ne_zero z hz
      rw [hparam, ite_eq_right hz]
      have hcoord : degreeCoordinate (sphereFinite z⁻¹) = .finite := by
        simp only [degreeCoordinate, ite_eq_right hfin]
      rw [hcoord]
      change deriv (fun w : ℂ => w⁻¹) z⁻¹ * Z.finite z⁻¹ = -(z ^ 2) * Z.finite z⁻¹
      simp [deriv_inv, inv_pow]

end YeChenII
