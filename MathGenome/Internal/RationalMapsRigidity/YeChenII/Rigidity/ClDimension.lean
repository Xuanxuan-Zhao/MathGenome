import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDimension
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Dimension.Constructions

open Filter Set
open scoped Topology BigOperators
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open DiskSpec (S sphereFinite sphereInfty)

open ClDimensionSpec (fieldIn)

abbrev ClDimension.ramificationOrder := ClDimensionSpec.ramificationOrder
abbrev fieldsWithPoleBounds := ClDimensionSpec.fieldsWithPoleBounds

open private coordinate_open coordinate_inverse_continuous coordinate_target
  degreeCoordinate_source tangentChange_self tangentChange_trans chartMap_germ
  differential_change from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
open private holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem chartMap_analytic {f : S → S} {p : S} {c d : SphereCoordinate}
    (hf : D12Complex.SphereHolomorphicAt f p)
    (hc : p ∈ (sphereCoordinate c).source) (hd : f p ∈ (sphereCoordinate d).source) :
    AnalyticAt ℂ (ClSection.sphereMapIn f c d) (sphereCoordinate c p) :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
    (D12Complex.holomorphicGermAt_iff_eventually _ _).mp (chartMap_germ hf hc hd)

private theorem transition_analytic {p : S} {c d : SphereCoordinate}
    (hc : p ∈ (sphereCoordinate c).source) (hd : p ∈ (sphereCoordinate d).source) :
    AnalyticAt ℂ (ClSection.sphereMapIn id c d) (sphereCoordinate c p) :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
    (D12Complex.holomorphicGermAt_iff_eventually _ _).mp
      (D12Complex.sphereCoordinate_transition c d p hc hd)

private theorem transition_ne_zero {p : S} {c d : SphereCoordinate}
    (hc : p ∈ (sphereCoordinate c).source) (hd : p ∈ (sphereCoordinate d).source) :
    tangentChange c d p ≠ 0 := by
  have h := tangentChange_trans hc hd hc
  rw [tangentChange_self] at h
  exact fun hz => by simp [hz] at h

private theorem sections_iff_chosen {f : S → S} (hf : DiskSpec.SphereHolomorphicOn univ f)
    (Y : SectionAlong f) :
    Y ∈ holomorphicSections f ↔ ∀ p,
      AnalyticAt ℂ (sectionIn f (DegreeDefsSpec.degreeCoordinate p) (DegreeDefsSpec.degreeCoordinate (f p)) Y)
        (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) := by
  constructor
  · intro h p
    exact h p _ _ (degreeCoordinate_source p) (degreeCoordinate_source (f p))
  · intro h p c d hc hd
    let a := DegreeDefsSpec.degreeCoordinate p
    let b := DegreeDefsSpec.degreeCoordinate (f p)
    let x := sphereCoordinate c p
    have ha : p ∈ (sphereCoordinate a).source := degreeCoordinate_source p
    have hb : f p ∈ (sphereCoordinate b).source := degreeCoordinate_source (f p)
    have hinv : (sphereCoordinate c).symm x = p := (sphereCoordinate c).left_inv hc
    have hF := (hf.2 p (mem_univ p)).1.comp_of_eq
      (coordinate_inverse_continuous c).continuousAt hinv
    have hA := (coordinate_inverse_continuous c).continuousAt (x := x)
    have h₁ := chartMap_analytic (hf.2 p (mem_univ p)) hc hb
    have h₂ := (transition_analytic hb hd).deriv
    have hg : ClSection.sphereMapIn f c b x = sphereCoordinate b (f p) :=
      congrArg (sphereCoordinate b ∘ f) hinv
    have ht : ClSection.sphereMapIn id c a x = sphereCoordinate a p :=
      congrArg (sphereCoordinate a) hinv
    rw [← hg] at h₂
    have hY := h p
    rw [← ht] at hY
    refine ((h₂.comp h₁).mul (hY.comp (transition_analytic hc ha))).congr ?_
    have hA' : (sphereCoordinate c).symm x ∈ (sphereCoordinate a).source := by rwa [hinv]
    filter_upwards [hA ((coordinate_open a).mem_nhds hA'),
      hF ((coordinate_open b).mem_nhds (by rwa [Function.comp_apply, hinv])),
      hF ((coordinate_open d).mem_nhds (by rwa [Function.comp_apply, hinv]))] with z hz hzb hzd
    let q := (sphereCoordinate c).symm z
    have eq := sectionValueIn_change Y q b d hzb hzd
    have hq : (sphereCoordinate a).symm (sphereCoordinate a q) = q :=
      (sphereCoordinate a).left_inv hz
    change tangentChange b d (f q) * sectionValueIn f b Y
      ((sphereCoordinate a).symm (sphereCoordinate a q)) = sectionValueIn f d Y q
    rw [hq]
    exact eq.symm

private theorem derivative_local_factor {d : ℕ} (f : Rat d) (p : S) :
    let c := DegreeDefsSpec.degreeCoordinate p
    let b := DegreeDefsSpec.degreeCoordinate (f.val p)
    let x := sphereCoordinate c p
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U x ∧ U x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, deriv (ClSection.sphereMapIn f.val c b) z =
        (z - x) ^ ClDimension.ramificationOrder f.val p * U z := by
  dsimp only
  let c := DegreeDefsSpec.degreeCoordinate p
  let b := DegreeDefsSpec.degreeCoordinate (f.val p)
  have hc := degreeCoordinate_source p
  have hb := degreeCoordinate_source (f.val p)
  have ha := chartMap_analytic ((rat_holomorphic f).2 p (mem_univ p)) hc hb
  have ho := (Germs.derivative_order (M := .sphere) (N := .sphere) c b (rat_holomorphic f)
    (rat_componentwiseNonconstant f) (mem_univ p) hc hb).1
  change analyticOrderAt (deriv (ClSection.sphereMapIn f.val c b))
    (sphereCoordinate c p) = (ClDimension.ramificationOrder f.val p : ℕ∞) at ho
  obtain ⟨U, hU, hUn, he⟩ := ha.deriv.analyticOrderAt_eq_natCast.mp ho
  exact ⟨U, hU, hUn, he.mono (fun z hz => by simpa only [smul_eq_mul] using hz)⟩

private theorem differential_in_charts {f : S → S} {p : S} {c d : SphereCoordinate}
    (hf : D12Complex.SphereHolomorphicAt f p)
    (hc : p ∈ (sphereCoordinate c).source) (hd : f p ∈ (sphereCoordinate d).source) :
    sphereDifferential f p =
      deriv (ClSection.sphereMapIn f c d) (sphereCoordinate c p) *
        tangentChange (DegreeDefsSpec.degreeCoordinate p) c p /
        tangentChange (DegreeDefsSpec.degreeCoordinate (f p)) d (f p) := by
  apply (eq_div_iff (transition_ne_zero (degreeCoordinate_source (f p)) hd)).mpr
  rw [mul_comm (sphereDifferential f p)]
  exact differential_change hf hc hd

private theorem chosen_chart_near {f : S → S} (hf : DiskSpec.SphereHolomorphicOn univ f)
    (p : S) (c b : SphereCoordinate) (hc : p ∈ (sphereCoordinate c).source)
    (hb : f p ∈ (sphereCoordinate b).source) :
    ∀ᶠ z in 𝓝 (sphereCoordinate c p), f ((sphereCoordinate c).symm z) ∈
      (sphereCoordinate b).source := by
  have h := (hf.2 p (mem_univ p)).1.comp_of_eq
    (coordinate_inverse_continuous c).continuousAt ((sphereCoordinate c).left_inv hc)
  exact h ((coordinate_open b).mem_nhds (by rw [Function.comp_apply, (sphereCoordinate c).left_inv hc]; exact hb))

private theorem regular_iff_differential_ne_zero {d : ℕ} (f : Rat d) (p : S) :
    ClDimension.ramificationOrder f.val p = 0 ↔ sphereDifferential f.val p ≠ 0 := by
  obtain ⟨U, _, hU, h⟩ := derivative_local_factor f p
  change _ ↔ deriv (ClSection.sphereMapIn f.val (DegreeDefsSpec.degreeCoordinate p) (DegreeDefsSpec.degreeCoordinate (f.val p)))
    (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) ≠ 0
  rw [h.self_of_nhds]
  by_cases he : ClDimension.ramificationOrder f.val p = 0 <;> simp [he, hU]


private theorem analytic_eq_at_of_punctured {g h : ℂ → ℂ} {x : ℂ}
    (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) (he : g =ᶠ[𝓝[≠] x] h) :
    g x = h x :=
  tendsto_nhds_unique (hg.continuousAt.mono_left nhdsWithin_le_nhds)
    ((hh.continuousAt.mono_left nhdsWithin_le_nhds).congr' he.symm)

private theorem division_chart_equation {d : ℕ} (f : Rat d) (Y : SectionAlong f.val)
    (p : S) (c b : SphereCoordinate) (hc : p ∈ (sphereCoordinate c).source)
    (hb : f.val p ∈ (sphereCoordinate b).source) (hr : ClDimension.ramificationOrder f.val p = 0)
    (Z : S → ℂ) (hZ : Z p = Y p / sphereDifferential f.val p) :
    sectionValueIn f.val b Y p =
      deriv (ClSection.sphereMapIn f.val c b) (sphereCoordinate c p) *
        sectionValueIn id c Z p := by
  have hD := (regular_iff_differential_ne_zero f p).mp hr
  have he := differential_change ((rat_holomorphic f).2 p (mem_univ p)) hc hb
  change tangentChange (DegreeDefsSpec.degreeCoordinate (f.val p)) b (f.val p) * Y p =
    _ * (tangentChange (DegreeDefsSpec.degreeCoordinate p) c p * Z p)
  rw [hZ, ← mul_assoc, ← he, mul_assoc, mul_div_cancel₀ _ hD]

private theorem division_local_equation {d : ℕ} (f : Rat d) (p : S)
    (Y : SectionAlong f.val) (Z : S → ℂ)
    (hYZ : ∀ q, ClDimension.ramificationOrder f.val q = 0 → Z q = Y q / sphereDifferential f.val q)
    {U : ℂ → ℂ}
    (hU : AnalyticAt ℂ U (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p))
    (hUn : U (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) ≠ 0)
    (he : ∀ᶠ z in 𝓝 (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p),
      deriv (ClSection.sphereMapIn f.val (DegreeDefsSpec.degreeCoordinate p) (DegreeDefsSpec.degreeCoordinate (f.val p))) z =
        (z - sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) ^ ClDimension.ramificationOrder f.val p * U z) :
    let c := DegreeDefsSpec.degreeCoordinate p
    let b := DegreeDefsSpec.degreeCoordinate (f.val p)
    let x := sphereCoordinate c p
    ∀ᶠ z in 𝓝 x, (ClDimension.ramificationOrder f.val p = 0 ∨ z ≠ x) →
      sectionIn f.val c b Y z = U z * ((z - x) ^ ClDimension.ramificationOrder f.val p * fieldIn c Z z) := by
  dsimp only
  let c := DegreeDefsSpec.degreeCoordinate p
  let b := DegreeDefsSpec.degreeCoordinate (f.val p)
  let x := sphereCoordinate c p
  have hf := rat_holomorphic f
  have hn := hU.continuousAt.eventually_ne hUn
  filter_upwards [he, hn, chosen_chart_near hf p c b (degreeCoordinate_source p)
    (degreeCoordinate_source (f.val p))] with z hz hUz hb
  intro hcase
  let q := (sphereCoordinate c).symm z
  have hc : q ∈ (sphereCoordinate c).source := (sphereCoordinate c).map_target (coordinate_target c z)
  have hq : sphereCoordinate c q = z := (sphereCoordinate c).right_inv (coordinate_target c z)
  have hpw : (z - x) ^ ClDimension.ramificationOrder f.val p ≠ 0 := by
    rcases hcase with h | h
    · simp [h]
    · exact pow_ne_zero _ (sub_ne_zero.mpr h)
  have hder : deriv (ClSection.sphereMapIn f.val c b) z ≠ 0 := by rw [hz]; exact mul_ne_zero hpw hUz
  have hr : ClDimension.ramificationOrder f.val q = 0 := by
    apply (regular_iff_differential_ne_zero f q).mpr
    rw [differential_in_charts (hf.2 q (mem_univ q)) hc hb, hq]
    exact div_ne_zero (mul_ne_zero hder (transition_ne_zero (degreeCoordinate_source q) hc))
      (transition_ne_zero (degreeCoordinate_source (f.val q)) hb)
  have h := division_chart_equation f Y q c b hc hb hr Z (hYZ q hr)
  rw [hq, hz] at h
  exact h.trans (by unfold fieldIn ClSectionSpec.sectionIn; ring)

private def divideByDifferential {d : ℕ} (f : Rat d) :
    holomorphicSections f.val →ₗ[ℂ] fieldsWithPoleBounds (ClDimension.ramificationOrder f.val) where
  toFun Y := by
    classical
    let Z : S → ℂ := fun p => if ClDimension.ramificationOrder f.val p = 0 then
      Y.val p / sphereDifferential f.val p else 0
    have hZ (p : S) (hp : ClDimension.ramificationOrder f.val p = 0) :
        Z p = Y.val p / sphereDifferential f.val p := ite_eq_left hp
    refine ⟨Z, ⟨fun p hp => ite_eq_right (Nat.ne_of_gt hp), fun p => ?_⟩⟩
    obtain ⟨U, hU, hUn, he⟩ := derivative_local_factor f p
    let c := DegreeDefsSpec.degreeCoordinate p
    let b := DegreeDefsSpec.degreeCoordinate (f.val p)
    have hY := Y.property p c b (degreeCoordinate_source p) (degreeCoordinate_source (f.val p))
    refine ⟨fun z => sectionIn f.val c b Y.val z / U z, hY.div hU hUn, ?_⟩
    filter_upwards [division_local_equation f p Y.val Z hZ hU hUn he,
      hU.continuousAt.eventually_ne hUn] with z hz hUz using fun hr => by
        rw [hz hr, mul_comm, mul_div_cancel_right₀ _ hUz]
  map_add' X Y := by
    ext p
    by_cases hp : ClDimension.ramificationOrder f.val p = 0
    · change (if _ then (X.val p + Y.val p) / _ else 0) = _ + _
      rw [ite_eq_left hp, add_div]
      congr 1 <;> exact (ite_eq_left hp).symm
    · change (if _ then (X.val p + Y.val p) / _ else 0) =
        (if _ then X.val p / _ else 0) + (if _ then Y.val p / _ else 0)
      simp [hp]
  map_smul' a Y := by
    ext p
    change (if _ then (a * Y.val p) / _ else 0) = a * (if _ then Y.val p / _ else 0)
    by_cases hp : ClDimension.ramificationOrder f.val p = 0 <;> simp [hp, mul_div_assoc]

private theorem divideByDifferential_apply {d : ℕ} (f : Rat d)
    (Y : holomorphicSections f.val) (p : S) (hr : ClDimension.ramificationOrder f.val p = 0) :
    (divideByDifferential f Y).val p = Y.val p / sphereDifferential f.val p := ite_eq_left hr

private theorem divideByDifferential_injective {d : ℕ} (f : Rat d) :
    Function.Injective (divideByDifferential f) := by
  intro X Y he
  apply Subtype.ext
  funext p
  let Z := (divideByDifferential f X).val
  have hX q hq := divideByDifferential_apply f X q hq
  have hY (q : S) (hq : ClDimension.ramificationOrder f.val q = 0) : Z q = Y.val q / sphereDifferential f.val q := by
    change (divideByDifferential f X).val q = _
    rw [he]
    exact divideByDifferential_apply f Y q hq
  obtain ⟨U, hU, hUn, h⟩ := derivative_local_factor f p
  let c := DegreeDefsSpec.degreeCoordinate p
  let b := DegreeDefsSpec.degreeCoordinate (f.val p)
  let x := sphereCoordinate c p
  have hxy : sectionIn f.val c b X.val =ᶠ[𝓝[≠] x] sectionIn f.val c b Y.val := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [division_local_equation f p X.val Z hX hU hUn h,
      division_local_equation f p Y.val Z hY hU hUn h] with z hx hy hne
    exact (hx (Or.inr hne)).trans (hy (Or.inr hne)).symm
  have hc := degreeCoordinate_source p
  have hb := degreeCoordinate_source (f.val p)
  have hAt := analytic_eq_at_of_punctured (X.property p c b hc hb) (Y.property p c b hc hb) hxy
  change sectionValueIn f.val b X.val ((sphereCoordinate c).symm x) =
    sectionValueIn f.val b Y.val ((sphereCoordinate c).symm x) at hAt
  rw [(sphereCoordinate c).left_inv hc] at hAt
  change tangentChange b b (f.val p) * X.val p = tangentChange b b (f.val p) * Y.val p at hAt
  simpa only [tangentChange_self, one_mul] using hAt

private theorem divideByDifferential_surjective {d : ℕ} (f : Rat d) :
    Function.Surjective (divideByDifferential f) := by
  classical
  intro Z
  choose U hU hUn he using derivative_local_factor f
  choose H hH hHloc using Z.property.2
  let x (p : S) := sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p
  let Y : SectionAlong f.val := fun p =>
    if ClDimension.ramificationOrder f.val p = 0 then sphereDifferential f.val p * Z.val p
    else U p (x p) * H p (x p)
  have hYZ (q : S) (hq : ClDimension.ramificationOrder f.val q = 0) :
      Z.val q = Y q / sphereDifferential f.val q := by
    simp only [Y, ite_eq_left hq]
    rw [mul_comm, mul_div_cancel_right₀ _ ((regular_iff_differential_ne_zero f q).mp hq)]
  have hY : Y ∈ holomorphicSections f.val := (sections_iff_chosen (rat_holomorphic f) Y).mpr <| by
    intro p
    let c := DegreeDefsSpec.degreeCoordinate p
    let b := DegreeDefsSpec.degreeCoordinate (f.val p)
    refine ((hU p).mul (hH p)).congr ?_
    filter_upwards [hHloc p, division_local_equation f p Y Z.val hYZ (hU p) (hUn p) (he p)]
      with z hz hz'
    by_cases ha : ClDimension.ramificationOrder f.val p = 0 ∨ z ≠ x p
    · exact (congrArg (U p z * ·) (hz ha)).trans (hz' ha).symm
    · have hn : ClDimension.ramificationOrder f.val p ≠ 0 := fun hh => ha (Or.inl hh)
      have hzx : z = x p := not_ne_iff.mp (fun hh => ha (Or.inr hh))
      subst z
      change U p (x p) * H p (x p) = sectionValueIn f.val b Y ((sphereCoordinate c).symm (x p))
      have hc := degreeCoordinate_source p
      rw [show (sphereCoordinate c).symm (x p) = p from (sphereCoordinate c).left_inv hc]
      change U p (x p) * H p (x p) = tangentChange b b (f.val p) * Y p
      simp only [tangentChange_self, one_mul, Y, ite_eq_right hn]
  refine ⟨⟨Y, hY⟩, ?_⟩
  apply Subtype.ext
  funext p
  by_cases hr : ClDimension.ramificationOrder f.val p = 0
  · exact (divideByDifferential_apply f ⟨Y, hY⟩ p hr).trans (hYZ p hr).symm
  · exact (ite_eq_right hr).trans (Z.property.1 p (Nat.pos_of_ne_zero hr)).symm

theorem sections_divide_differential : ClDimensionSpec.sections_divide_differential_type := by
  intro d _ f
  exact ⟨LinearEquiv.ofBijective (divideByDifferential f)
    ⟨divideByDifferential_injective f, divideByDifferential_surjective f⟩,
    divideByDifferential_apply f⟩


private theorem degreeCoordinate_finite (z : ℂ) :
    DegreeDefsSpec.degreeCoordinate (sphereFinite z) = .finite := by
  exact ite_eq_right (OnePoint.coe_ne_infty z)

private theorem degreeCoordinate_infty :
    DegreeDefsSpec.degreeCoordinate sphereInfty = .reciprocal := by
  simp [DegreeDefsSpec.degreeCoordinate]

private theorem fieldIn_finite (Z : S → ℂ) (z : ℂ) :
    fieldIn .finite Z z = Z (sphereFinite z) := by
  change tangentChange (DegreeDefsSpec.degreeCoordinate (sphereFinite z)) .finite
    (sphereFinite z) * Z (sphereFinite z) = _
  rw [degreeCoordinate_finite, tangentChange_self, one_mul]

private theorem reciprocal_at_infty : sphereCoordinate .reciprocal sphereInfty = 0 :=
  D12Complex.infinityCoordinate_sphereInfty

private theorem fieldIn_reciprocal (Z : S → ℂ) (z : ℂ) :
    fieldIn .reciprocal Z z =
      if z = 0 then Z sphereInfty else -(z ^ 2) * Z (sphereFinite z⁻¹) := by
  let V := sectionVectorField Z
  have hV : vectorFieldSection V = Z := sphereVectorFieldEquiv.apply_symm_apply Z
  have h := vectorFieldSection_in V .reciprocal z
  change fieldIn .reciprocal (vectorFieldSection V) z = _ at h
  rw [hV] at h
  exact h

private theorem entire_reciprocal_polynomial {g H : ℂ → ℂ} (k : ℕ)
    (hg : ∀ z, AnalyticAt ℂ g z) (hH : AnalyticAt ℂ H 0)
    (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), H w = w ^ k * g w⁻¹) :
    ∃ b : Fin (k + 1) → ℂ, (∀ z, g z = ∑ i, b i * z ^ i.val) ∧
      b (Fin.last k) = H 0 := by
  obtain ⟨G, hG, ht⟩ := hH.exists_eventuallyEq_sum_add_pow_mul (k + 1)
  let a (i : Fin (k + 1)) : ℂ := iteratedDeriv i H 0 / (i.val.factorial : ℂ)
  let b (i : Fin (k + 1)) := a i.rev
  have ht' : ∀ᶠ w in 𝓝 (0 : ℂ), H w =
      (∑ i : Fin (k + 1), a i * w ^ i.val) + w ^ (k + 1) * G w := by
    filter_upwards [ht] with w hw
    rw [hw, ← Fin.sum_univ_eq_sum_range]
    simp only [a, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hp (w : ℂ) (hw : w ≠ 0) :
      w ^ k * (∑ i : Fin (k + 1), b i * (w⁻¹) ^ i.val) =
        ∑ i : Fin (k + 1), a i * w ^ i.val := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (k + 1) => b i * (w⁻¹) ^ i.val), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w ^ k * (a i.rev.rev * (w⁻¹) ^ i.rev.val) = a i * w ^ i.val
    rw [Fin.rev_rev, Fin.val_rev, show k + 1 - (i.val + 1) = k - i.val by omega]
    have hki : i.val + (k - i.val) = k := by omega
    nth_rw 1 [← hki]
    rw [pow_add, inv_pow]
    rw [show w ^ i.val * w ^ (k - i.val) * (a i * (w ^ (k - i.val))⁻¹) =
      a i * w ^ i.val * (w ^ (k - i.val) * (w ^ (k - i.val))⁻¹) by ring,
      mul_inv_cancel₀ (pow_ne_zero _ hw), mul_one]
  let R (z : ℂ) := g z - ∑ i : Fin (k + 1), b i * z ^ i.val
  have hR : Differentiable ℂ R := by
    intro z
    apply (hg z).differentiableAt.sub
    exact DifferentiableAt.fun_sum fun i _ => by fun_prop
  have hRw : (fun w : ℂ => R w⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)] (fun w => w * G w) := by
    filter_upwards [he, ht'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw' hwn
    change w ≠ 0 at hwn
    have heq := hw.symm.trans hw'
    apply mul_left_cancel₀ (pow_ne_zero k hwn)
    change w ^ k * (g w⁻¹ - _) = _
    rw [mul_sub, hp w hwn, heq, add_sub_cancel_left, pow_succ, mul_assoc]
  have hInf : Tendsto R (Filter.cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have htend : Tendsto (fun w : ℂ => w * G w) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa using ((continuousAt_id' (0 : ℂ)).fun_mul hG.continuousAt).mono_left nhdsWithin_le_nhds
    have hh := (htend.congr' hRw.symm).comp (Filter.tendsto_inv₀_cobounded' (α := ℂ))
    simpa only [Function.comp_def, inv_inv] using hh
  refine ⟨b, fun z => sub_eq_zero.mp ?_, ?_⟩
  · exact congrFun (hR.eq_const_of_tendsto_cocompact hInf) z
  · simp [b, a]


private def polynomialPart {n : ℕ} (a : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ i, a i * z ^ i.val

private def principalPart {n : ℕ} (a : Fin n → ℂ) (p z : ℂ) : ℂ :=
  ∑ i, a i / (z - p) ^ (i.val + 1)

private theorem polynomialPart_analytic {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    AnalyticAt ℂ (polynomialPart a) z :=
  Finset.analyticAt_fun_sum _ fun i _ => by fun_prop

private theorem principalPart_analytic {n : ℕ} (a : Fin n → ℂ) {p z : ℂ} (hp : z ≠ p) :
    AnalyticAt ℂ (principalPart a p) z :=
  Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hp))

private theorem principalPart_clear {n : ℕ} (a : Fin n → ℂ) {p z : ℂ} (hp : z ≠ p) :
    (z - p) ^ n * principalPart a p z = polynomialPart (fun i => a i.rev) (z - p) := by
  unfold principalPart polynomialPart
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => a i / (z - p) ^ (i.val + 1)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (z - p) ^ n * (a i.rev / (z - p) ^ (i.rev.val + 1)) = a i.rev * (z - p) ^ i.val
  have hi : i.val + (i.rev.val + 1) = n := by have := i.isLt; rw [Fin.val_rev]; omega
  nth_rw 1 [← hi]
  rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hp)), mul_comm]

private theorem expand_finite_pole {n : ℕ} {p : ℂ} {g J : ℂ → ℂ}
    (hJ : AnalyticAt ℂ J p)
    (h : ∀ᶠ z in 𝓝[≠] p, J z = (z - p) ^ n * g z) :
    ∃ (a : Fin n → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G p ∧
      ∀ᶠ z in 𝓝[≠] p, g z = principalPart a p z + G z := by
  let J₀ := fun w : ℂ => J (w + p)
  have hJ₀ : AnalyticAt ℂ J₀ 0 := by
    exact (show AnalyticAt ℂ J ((0 : ℂ) + p) by simpa using hJ).comp (f := fun w : ℂ => w + p) (by fun_prop)
  obtain ⟨R, hR, hTaylor⟩ := hJ₀.exists_eventuallyEq_sum_add_pow_mul n
  let a₀ (i : Fin n) : ℂ := iteratedDeriv i J₀ 0 / (i.val.factorial : ℂ)
  let a (i : Fin n) := a₀ i.rev
  have hTaylor' : ∀ᶠ w in 𝓝 (0 : ℂ), J (w + p) = polynomialPart a₀ w + w ^ n * R w := by
    filter_upwards [hTaylor] with w hw
    change J₀ w = _ 
    rw [hw, polynomialPart, ← Fin.sum_univ_eq_sum_range]
    simp only [a₀, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have ht : Tendsto (fun z : ℂ => z - p) (𝓝 p) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => z - p) p := by fun_prop
    simpa using hc.tendsto
  let G := fun z => R (z - p)
  have hG : AnalyticAt ℂ G p := (show AnalyticAt ℂ R (p - p) by simpa using hR).comp (f := fun z : ℂ => z - p) (by fun_prop)
  refine ⟨a, G, hG, ?_⟩
  filter_upwards [h, (ht.eventually hTaylor').filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hz ht' hzp
  change z ≠ p at hzp
  have he := principalPart_clear a hzp
  have ha : (fun i : Fin n => a i.rev) = a₀ := by funext i; simp [a]
  rw [ha] at he
  apply mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hzp))
  rw [mul_add, he, ← hz]
  simpa [G] using ht'

private theorem principalPart_reciprocal {n : ℕ} (a : Fin n → ℂ) (p : ℂ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ w ≠ 0, G w = principalPart a p w⁻¹ := by
  let G := fun w : ℂ => ∑ i : Fin n, a i * w ^ (i.val + 1) / (1 - p * w) ^ (i.val + 1)
  refine ⟨G, Finset.analyticAt_fun_sum _ fun i _ => AnalyticAt.div
    (by fun_prop) (by fun_prop) (by simp), fun w hw => ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  have h : w⁻¹ - p = (1 - p * w) / w := by field_simp
  rw [h, div_pow, div_div_eq_mul_div]

private theorem analytic_polynomialPart_coeff {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    iteratedDeriv i.val (polynomialPart a) 0 = a i * (i.val.factorial : ℂ) := by
  unfold polynomialPart
  rw [iteratedDeriv_fun_sum (fun j _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [show i.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
  · simp

private theorem polynomialPart_eq_zero_of_order {n : ℕ} {a : Fin n → ℂ}
    (h : (n : ℕ∞) ≤ analyticOrderAt (polynomialPart a) 0) : a = 0 := by
  ext i
  have hi := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (polynomialPart_analytic a 0)).mp h i.val i.isLt
  rw [analytic_polynomialPart_coeff a i] at hi
  exact (mul_eq_zero.mp hi).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))


private theorem eq_germ_of_punctured_and_value {f g : ℂ → ℂ} {p : ℂ}
    (h : f =ᶠ[𝓝[≠] p] g) (hp : f p = g p) : f =ᶠ[𝓝 p] g := by
  filter_upwards [eventually_nhdsWithin_iff.mp (show ∀ᶠ z in 𝓝[≠] p, f z = g z from h)]
    with z hz
  by_cases he : z = p
  · simpa [he] using hp
  · exact hz he

private theorem eventually_not_mem_finset {A : Finset ℂ} {p : ℂ} (hp : p ∉ A) :
    ∀ᶠ z in 𝓝 p, z ∉ A :=
  A.finite_toSet.isClosed.isOpen_compl.mem_nhds hp

private abbrev PartCoefficients (m : S → ℕ) (A : Finset ℂ) :=
  ∀ a : A, Fin (m (sphereFinite a)) → ℂ

private def principalSum {m : S → ℕ} {A : Finset ℂ} (a : PartCoefficients m A) (z : ℂ) :=
  ∑ p : A, principalPart (a p) p z

private def otherParts {m : S → ℕ} {A : Finset ℂ} (a : PartCoefficients m A) (p : A) (z : ℂ) :=
  ∑ q ∈ Finset.univ.erase p, principalPart (a q) q z

private theorem principalSum_split {m : S → ℕ} {A : Finset ℂ}
    (a : PartCoefficients m A) (p : A) (z : ℂ) :
    principalSum a z = principalPart (a p) p z + otherParts a p z := by
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ p)).symm.trans (add_comm _ _)

private theorem otherParts_analytic {m : S → ℕ} {A : Finset ℂ}
    (a : PartCoefficients m A) (p : A) : AnalyticAt ℂ (otherParts a p) p :=
  Finset.analyticAt_fun_sum _ fun q hq => principalPart_analytic (a q)
    (fun h => (Finset.ne_of_mem_erase hq) (Subtype.ext h.symm))

private theorem principalSum_analytic {m : S → ℕ} {A : Finset ℂ}
    (a : PartCoefficients m A) {p : ℂ} (hp : p ∉ A) : AnalyticAt ℂ (principalSum a) p :=
  Finset.analyticAt_fun_sum _ fun q _ => principalPart_analytic (a q)
    (fun h => hp (h ▸ q.property))

private theorem principalSum_reciprocal {m : S → ℕ} {A : Finset ℂ} (a : PartCoefficients m A) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ w ≠ 0, G w = principalSum a w⁻¹ := by
  choose G hG he using fun p : A => principalPart_reciprocal (a p) p
  exact ⟨fun w => ∑ p, G p w, Finset.analyticAt_fun_sum _ fun p _ => hG p,
    fun w hw => Finset.sum_congr rfl fun p _ => he p w hw⟩

private theorem finite_field_germ {m : S → ℕ} {Z : S → ℂ} (hZ : Z ∈ fieldsWithPoleBounds m) (p : ℂ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧
      ∀ᶠ z in 𝓝 p, (m (sphereFinite p) = 0 ∨ z ≠ p) →
        H z = (z - p) ^ m (sphereFinite p) * Z (sphereFinite z) := by
  obtain ⟨H, hH, he⟩ := hZ.2 (sphereFinite p)
  simp only [degreeCoordinate_finite, fieldIn_finite] at hH he
  exact ⟨H, hH, he⟩

private theorem infinity_field_germ {m : S → ℕ} {Z : S → ℂ} (hZ : Z ∈ fieldsWithPoleBounds m) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      (m sphereInfty = 0 → H 0 = Z sphereInfty) ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), H w = -(w ^ (m sphereInfty + 2)) * Z (sphereFinite w⁻¹) := by
  obtain ⟨H, hH, he⟩ := hZ.2 sphereInfty
  simp only [degreeCoordinate_infty, reciprocal_at_infty, fieldIn_reciprocal] at hH he
  refine ⟨H, hH, ?_, ?_⟩
  · intro h0
    simpa [h0] using he.self_of_nhds (Or.inl h0)
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [he] with w hw hne
    change w ≠ 0 at hne
    rw [hw (Or.inr hne), ite_eq_right hne, pow_add]
    ring

private theorem finite_field_analytic {m : S → ℕ} {Z : S → ℂ} (hZ : Z ∈ fieldsWithPoleBounds m)
    (p : ℂ) (hp : m (sphereFinite p) = 0) : AnalyticAt ℂ (fun z => Z (sphereFinite z)) p := by
  obtain ⟨H, hH, he⟩ := finite_field_germ hZ p
  exact hH.congr (he.mono (fun z hz => by simpa [hp] using hz (Or.inl hp)))

private theorem field_polynomial_expansion (m : S → ℕ) (A : Finset ℂ)
    (hA : ∀ a, a ∈ A ↔ 0 < m (sphereFinite a)) (Z : S → ℂ)
    (hZ : Z ∈ fieldsWithPoleBounds m) :
    ∃ (b : Fin (3 + m sphereInfty) → ℂ) (a : PartCoefficients m A),
      (∀ z : ℂ, z ∉ A → Z (sphereFinite z) = polynomialPart b z + principalSum a z) ∧
        (m sphereInfty = 0 → Z sphereInfty = -b ⟨2, by omega⟩) := by
  have localExpansion (p : A) :
      ∃ (a : Fin (m (sphereFinite p)) → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G p ∧
        ∀ᶠ z in 𝓝[≠] (p : ℂ), Z (sphereFinite z) = principalPart a p z + G z := by
    obtain ⟨H, hH, he⟩ := finite_field_germ hZ (p : ℂ)
    exact expand_finite_pole hH (eventually_nhdsWithin_iff.mpr (he.mono fun _ h hn => h (Or.inr hn)))
  choose a G hG he using localExpansion
  classical
  let g (z : ℂ) : ℂ := if hz : z ∈ A then G ⟨z, hz⟩ z - otherParts a ⟨z, hz⟩ z
    else Z (sphereFinite z) - principalSum a z
  have hg : ∀ z, AnalyticAt ℂ g z := by
    intro p
    by_cases hp : p ∈ A
    · let q : A := ⟨p, hp⟩
      apply ((hG q).sub (otherParts_analytic a q)).congr
      apply eq_germ_of_punctured_and_value
      · filter_upwards [he q, A.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite p)]
          with z hz ha
        change G q z - otherParts a q z = g z
        rw [show g z = Z (sphereFinite z) - principalSum a z from dite_eq_right ha,
          hz, principalSum_split a q]
        ring
      · change G q p - otherParts a q p = g p
        simp [g, q, hp]
    · have hm : m (sphereFinite p) = 0 := Nat.eq_zero_of_not_pos (mt (hA p).mpr hp)
      refine ((finite_field_analytic hZ p hm).sub (principalSum_analytic a hp)).congr ?_
      filter_upwards [eventually_not_mem_finset hp] with z hz
      change Z (sphereFinite z) - principalSum a z = g z
      simp [g, hz]
  obtain ⟨H, hH, hH0, hHe⟩ := infinity_field_germ hZ
  obtain ⟨J, hJ, hJe⟩ := principalSum_reciprocal a
  let k := m sphereInfty + 2
  let K (w : ℂ) := -H w - w ^ k * J w
  have hK : AnalyticAt ℂ K 0 := hH.neg.sub ((analyticAt_id.pow k).mul hJ)
  have hinv : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w⁻¹ ∉ A :=
    ((A.finite_toSet.preimage ((inv_injective (G := ℂ)).injOn)).eventually_cofinite_notMem).filter_mono
      (nhdsNE_le_cofinite 0)
  have hKe : ∀ᶠ w in 𝓝[≠] (0 : ℂ), K w = w ^ k * g w⁻¹ := by
    filter_upwards [hHe, hinv, self_mem_nhdsWithin] with w hw hwa hn
    change w ≠ 0 at hn
    change -H w - w ^ k * J w = _
    rw [hw, hJe w hn]
    change _ = _ * (if _ : w⁻¹ ∈ A then _ else _)
    rw [dite_eq_right hwa]
    ring
  obtain ⟨b, hb, hb0⟩ := entire_reciprocal_polynomial k hg hK hKe
  let e : Fin (3 + m sphereInfty) ≃ Fin (k + 1) := finCongr (by dsimp [k]; omega)
  refine ⟨b ∘ e, a, fun z hz => ?_, fun h0 => ?_⟩
  · have h := hb z
    change (if _ : z ∈ A then _ else _) = _ at h
    rw [dite_eq_right hz] at h
    unfold polynomialPart
    rw [← Equiv.sum_comp e (fun i : Fin (k + 1) => b i * z ^ i.val)] at h
    exact sub_eq_iff_eq_add.mp h
  · have heLast : e ⟨2, by omega⟩ = Fin.last k := by apply Fin.ext; change 2 = k; simp [k, h0]
    rw [Function.comp_apply, heLast, hb0]
    simp [K, k, h0, hH0 h0]


private theorem polynomial_reverse {n : ℕ} (b : Fin (n + 1) → ℂ) :
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ P 0 = b (Fin.last n) ∧
      ∀ w ≠ 0, P w = w ^ n * polynomialPart b w⁻¹ := by
  let P (w : ℂ) := ∑ i : Fin (n + 1), b i * w ^ (n - i.val)
  refine ⟨P, Finset.analyticAt_fun_sum _ fun i _ => by fun_prop, ?_, ?_⟩
  · unfold P
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro i _ hi
      have hlt : i.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
        (fun h => hi (Fin.ext h))
      simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    · simp
  · intro w hw
    unfold P polynomialPart
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hni : (n - i.val) + i.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)
    have he : w ^ n = w ^ (n - i.val) * w ^ i.val := by rw [← pow_add, hni]
    rw [he, inv_pow]
    calc
      _ = b i * w ^ (n - i.val) * 1 := by ring
      _ = w ^ (n - i.val) * w ^ i.val * (b i * (w ^ i.val)⁻¹) := by
        rw [← mul_inv_cancel₀ (pow_ne_zero i.val hw)]
        ring

private theorem field_of_polynomial_expansion (m : S → ℕ) (A : Finset ℂ)
    (hA : ∀ a, a ∈ A ↔ 0 < m (sphereFinite a)) (Z : S → ℂ)
    (hZ : ∀ p, 0 < m p → Z p = 0)
    (b : Fin (3 + m sphereInfty) → ℂ) (a : PartCoefficients m A)
    (he : ∀ z : ℂ, z ∉ A → Z (sphereFinite z) = polynomialPart b z + principalSum a z)
    (hInf : m sphereInfty = 0 → Z sphereInfty = -b ⟨2, by omega⟩) :
    Z ∈ fieldsWithPoleBounds m := by
  classical
  refine ⟨hZ, fun p => ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    have hc : DegreeDefsSpec.degreeCoordinate (OnePoint.infty : S) = .reciprocal := degreeCoordinate_infty
    have hx : sphereCoordinate .reciprocal (OnePoint.infty : S) = 0 := reciprocal_at_infty
    simp only [hc, hx, fieldIn_reciprocal, sub_zero]
    let k := m sphereInfty + 2
    let e : Fin (k + 1) ≃ Fin (3 + m sphereInfty) := finCongr (by dsimp [k]; omega)
    obtain ⟨P, hP, hP0, hPe⟩ := polynomial_reverse (b ∘ e)
    obtain ⟨G, hG, hGe⟩ := principalSum_reciprocal a
    let J (w : ℂ) := -P w - w ^ k * G w
    refine ⟨J, ?_, ?_⟩
    · exact hP.neg.sub ((analyticAt_id.pow k).mul hG)
    · have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w⁻¹ ∉ A :=
        (A.finite_toSet.preimage (inv_injective (G := ℂ)).injOn).eventually_cofinite_notMem.filter_mono
          (nhdsNE_le_cofinite 0)
      filter_upwards [eventually_nhdsWithin_iff.mp hev] with w hw hh
      by_cases h : w = 0
      · subst w
        have h0 : m sphereInfty = 0 := hh.resolve_right (by simp)
        have hindex : e (Fin.last k) = ⟨2, by omega⟩ := by
          apply Fin.ext
          change k = 2
          simp [k, h0]
        change J 0 = 0 ^ m sphereInfty * _
        simp [J, k, h0, hP0, hindex, hInf h0]
      · have hpb : polynomialPart (b ∘ e) w⁻¹ = polynomialPart b w⁻¹ :=
          Equiv.sum_comp e (fun i : Fin (3 + m sphereInfty) => b i * (w⁻¹) ^ i.val)
        rw [ite_eq_right h, he _ (hw h)]
        change -P w - w ^ k * G w = _
        rw [hPe w h, hGe w h, hpb]
        change -(w ^ k * polynomialPart b w⁻¹) - w ^ k * principalSum a w⁻¹ =
          w ^ m sphereInfty * _
        unfold k
        rw [pow_add]
        ring
  | coe p =>
    have hc : DegreeDefsSpec.degreeCoordinate (↑p : S) = .finite := degreeCoordinate_finite p
    have hx : sphereCoordinate .finite (↑p : S) = p := rfl
    simp only [hc, hx, fieldIn_finite]
    by_cases hp : p ∈ A
    · let q : A := ⟨p, hp⟩
      let n := m (sphereFinite p)
      let J (z : ℂ) := polynomialPart (fun i => a q i.rev) (z - p) +
        (z - p) ^ n * (polynomialPart b z + otherParts a q z)
      have hJ : AnalyticAt ℂ J p := by
        apply ((polynomialPart_analytic (fun i => a q i.rev) (p - p)).comp
          (f := fun z : ℂ => z - p) (by fun_prop)).add
        exact (show AnalyticAt ℂ (fun z : ℂ => (z - p) ^ n) p by fun_prop).mul
          ((polynomialPart_analytic b p).add (otherParts_analytic a q))
      refine ⟨J, hJ, ?_⟩
      have hm := Nat.ne_of_gt ((hA p).mp hp)
      filter_upwards [eventually_nhdsWithin_iff.mp
        (A.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite p))]
        with z hz hcase
      have hn := hcase.resolve_left hm
      change J z = (z - p) ^ n * Z (sphereFinite z)
      rw [he _ (hz hn), principalSum_split a q]
      change polynomialPart _ (z - p) + _ = _
      rw [← principalPart_clear (a q) hn]
      ring
    · have hm := Nat.eq_zero_of_not_pos (mt (hA p).mpr hp)
      refine ⟨polynomialPart b + principalSum a,
        (polynomialPart_analytic b p).add (principalSum_analytic a hp), ?_⟩
      filter_upwards [eventually_not_mem_finset hp] with z hz _
      change polynomialPart b z + principalSum a z = (z - p) ^ m (sphereFinite p) * _
      simpa [hm] using (he z hz).symm


private theorem coefficients_zero {m : S → ℕ} {A : Finset ℂ} {n : ℕ}
    (b : Fin n → ℂ) (a : PartCoefficients m A)
    (h : ∀ z : ℂ, z ∉ A → polynomialPart b z + principalSum a z = 0) :
    b = 0 ∧ a = 0 := by
  have ha (p : A) : a p = 0 := by
    let J := fun z : ℂ => -(polynomialPart b z + otherParts a p z)
    have hJ : AnalyticAt ℂ J p := ((polynomialPart_analytic b p).add
      (otherParts_analytic a p)).neg
    let N := m (sphereFinite p)
    let a' := fun i : Fin N => a p i.rev
    let X := fun z : ℂ => polynomialPart a' (z - p)
    let Y := fun z : ℂ => (z - p) ^ N * J z
    have hX : AnalyticAt ℂ X p :=
      (polynomialPart_analytic a' ((p : ℂ) - p)).comp (f := fun z : ℂ => z - p) (by fun_prop)
    have hY : AnalyticAt ℂ Y p :=
      (show AnalyticAt ℂ (fun z : ℂ => (z - p) ^ N) p by fun_prop).mul hJ
    have he : X =ᶠ[𝓝[≠] (p : ℂ)] Y := by
      filter_upwards [A.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite (p : ℂ)),
        self_mem_nhdsWithin] with z hz hne
      change z ≠ (p : ℂ) at hne
      have hsum := h z hz
      rw [principalSum_split a p] at hsum
      have hj : principalPart (a p) p z = J z := by
        dsimp [J]
        linear_combination hsum
      change polynomialPart a' (z - p) = _
      rw [← principalPart_clear (a p) hne, hj]
    have he' := eq_germ_of_punctured_and_value he (analytic_eq_at_of_punctured hX hY he)
    let J₀ (w : ℂ) := J (w + p)
    have hJ₀ : AnalyticAt ℂ J₀ 0 := hJ.comp_of_eq
      (f := fun w : ℂ => w + p) (by fun_prop) (zero_add _)
    have ht : Tendsto (fun w : ℂ => w + p) (𝓝 0) (𝓝 p) := by
      have hc : ContinuousAt (fun w : ℂ => w + p) 0 := by fun_prop
      simpa using hc.tendsto
    have ho : (N : ℕ∞) ≤ analyticOrderAt (polynomialPart a') 0 :=
      (natCast_le_analyticOrderAt (polynomialPart_analytic a' 0)).mpr
        ⟨J₀, hJ₀, (ht.eventually he').mono fun w hw => by
          change polynomialPart a' (w + p - p) = (w + p - p) ^ N * J₀ w at hw
          simpa only [add_sub_cancel_right, sub_zero, smul_eq_mul] using hw⟩
    have hz := polynomialPart_eq_zero_of_order ho
    funext i
    simpa [a'] using congrFun hz i.rev
  have ha' : a = 0 := funext ha
  have hb0 : polynomialPart b = 0 := by
    funext z
    apply analytic_eq_at_of_punctured (polynomialPart_analytic b z) analyticAt_const
    filter_upwards [A.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite z)] with w hw
    simpa [ha', principalSum, principalPart] using h w hw
  have ho : analyticOrderAt (0 : ℂ → ℂ) 0 = ⊤ :=
    analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)
  exact ⟨polynomialPart_eq_zero_of_order (by rw [hb0, ho]; exact le_top), ha'⟩

private abbrev FieldCoefficients (m : S → ℕ) (A : Finset ℂ) :=
  (Fin (3 + m sphereInfty) → ℂ) × PartCoefficients m A

private def evaluateCoefficients (m : S → ℕ) (A : Finset ℂ)
    (hA : ∀ a, a ∈ A ↔ 0 < m (sphereFinite a)) :
    FieldCoefficients m A →ₗ[ℂ] fieldsWithPoleBounds m := by
  classical
  let Z (u : FieldCoefficients m A) (p : S) : ℂ := OnePoint.elim p
    (if m sphereInfty = 0 then -u.1 ⟨2, by omega⟩ else 0)
    (fun z => if z ∈ A then 0 else polynomialPart u.1 z + principalSum u.2 z)
  have hZero (u : FieldCoefficients m A) (p : S) (hp : 0 < m p) : Z u p = 0 := by
    cases p using OnePoint.rec with
    | infty => exact ite_eq_right (Nat.ne_of_gt hp)
    | coe z => exact ite_eq_left ((hA z).mpr hp)
  refine
    { toFun := fun u => ⟨Z u, field_of_polynomial_expansion m A hA (Z u)
        (hZero u) u.1 u.2 (fun _ hz => ite_eq_right hz) (fun h0 => ite_eq_left h0)⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro u v
    apply Subtype.ext
    funext p
    change Z (u + v) p = Z u p + Z v p
    cases p using OnePoint.rec with
    | infty => by_cases h0 : m sphereInfty = 0 <;> simp [Z, h0]; ring
    | coe z =>
      change (if z ∈ A then 0 else _) = (if z ∈ A then 0 else _) + (if z ∈ A then 0 else _)
      by_cases hz : z ∈ A
      · simp [hz]
      · simp only [ite_eq_right hz, polynomialPart, principalSum, principalPart, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib]
        ring
  · intro c u
    apply Subtype.ext
    funext p
    change Z (c • u) p = c * Z u p
    cases p using OnePoint.rec with
    | infty => by_cases h0 : m sphereInfty = 0 <;> simp [Z, h0]
    | coe z =>
      change (if z ∈ A then 0 else _) = c * (if z ∈ A then 0 else _)
      by_cases hz : z ∈ A
      · simp [hz]
      · simp only [ite_eq_right hz, polynomialPart, principalSum, principalPart,
          mul_add, Finset.mul_sum]
        change (∑ i, (c * u.1 i) * z ^ i.val) +
            (∑ p : A, ∑ i, (c * u.2 p i) / (z - p.val) ^ (i.val + 1)) = _
        simp only [mul_assoc, mul_div_assoc]

private theorem evaluateCoefficients_finite {m : S → ℕ} {A : Finset ℂ}
    (hA : ∀ a, a ∈ A ↔ 0 < m (sphereFinite a))
    (v : FieldCoefficients m A) {z : ℂ} (hz : z ∉ A) :
    (evaluateCoefficients m A hA v).val (sphereFinite z) =
      polynomialPart v.1 z + principalSum v.2 z := ite_eq_right hz

private theorem evaluateCoefficients_infty {m : S → ℕ} {A : Finset ℂ}
    (hA : ∀ a, a ∈ A ↔ 0 < m (sphereFinite a))
    (v : FieldCoefficients m A) (h0 : m sphereInfty = 0) :
    (evaluateCoefficients m A hA v).val sphereInfty = -v.1 ⟨2, by omega⟩ := ite_eq_left h0

private theorem evaluateCoefficients_bijective {m : S → ℕ} {A : Finset ℂ}
    (hA : ∀ a, a ∈ A ↔ 0 < m (sphereFinite a)) :
    Function.Bijective (evaluateCoefficients m A hA) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, ?_⟩
  · apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    obtain ⟨hb, ha⟩ := coefficients_zero u.1 u.2 fun z hz => by
      rw [← evaluateCoefficients_finite hA u hz, hu]
      rfl
    exact Prod.ext hb ha
  · intro Z
    obtain ⟨b, a, he, hInf⟩ := field_polynomial_expansion m A hA Z.val Z.property
    refine ⟨(b, a), Subtype.ext (funext fun p => ?_)⟩
    cases p using OnePoint.rec with
    | infty =>
      by_cases h0 : m sphereInfty = 0
      · exact (evaluateCoefficients_infty hA (b, a) h0).trans (hInf h0).symm
      · exact (ite_eq_right h0).trans (Z.property.1 _ (Nat.pos_of_ne_zero h0)).symm
    | coe z =>
      by_cases hz : z ∈ A
      · exact (ite_eq_left hz).trans (Z.property.1 _ ((hA z).mp hz)).symm
      · exact (evaluateCoefficients_finite hA (b, a) hz).trans (he z hz).symm

private def fieldCoefficientsEquiv {m : S → ℕ} {A : Finset ℂ}
    (hA : ∀ a, a ∈ A ↔ 0 < m (sphereFinite a)) :
    FieldCoefficients m A ≃ₗ[ℂ] fieldsWithPoleBounds m :=
  LinearEquiv.ofBijective _ (evaluateCoefficients_bijective hA)

theorem meromorphic_field_principal_parts : ClDimensionSpec.meromorphic_field_principal_parts_type := by
  intro m A hA Z
  classical
  constructor
  · intro hZ
    obtain ⟨b, a, he, hInf⟩ := field_polynomial_expansion m A hA Z hZ
    refine ⟨hZ.1, ⟨b, a⟩, ⟨fun z hz => he z (fun hm => (Nat.ne_of_gt ((hA z).mp hm)) hz), hInf⟩, ?_⟩
    intro u hu
    apply (evaluateCoefficients_bijective hA).injective
    apply Subtype.ext
    funext p
    cases p using OnePoint.rec with
    | infty =>
      by_cases h0 : m sphereInfty = 0
      · exact (evaluateCoefficients_infty hA u h0).trans
          ((hu.2 h0).symm.trans ((hInf h0).trans (evaluateCoefficients_infty hA (b, a) h0).symm))
      · exact (ite_eq_right h0).trans (ite_eq_right h0).symm
    | coe z =>
      by_cases hz : z ∈ A
      · exact (ite_eq_left hz).trans (ite_eq_left hz).symm
      · have hm := Nat.eq_zero_of_not_pos (mt (hA z).mpr hz)
        exact (evaluateCoefficients_finite hA u hz).trans
          ((hu.1 z hm).symm.trans ((he z hz).trans (evaluateCoefficients_finite hA (b, a) hz).symm))
  · rintro ⟨h0, u, hu, _⟩
    exact field_of_polynomial_expansion m A hA Z h0 u.1 u.2
      (fun z hz => hu.1 z (Nat.eq_zero_of_not_pos (mt (hA z).mpr hz))) hu.2


private theorem fields_finrank {m : S → ℕ} {A : Finset ℂ}
    (hA : ∀ a, a ∈ A ↔ 0 < m (sphereFinite a)) :
    FiniteDimensional ℂ (fieldsWithPoleBounds m) ∧
    Module.finrank ℂ (fieldsWithPoleBounds m) = 3 + m sphereInfty + ∑ p : A, m (sphereFinite p) := by
  let E := fieldCoefficientsEquiv hA
  refine ⟨FiniteDimensional.of_surjective E.toLinearMap E.surjective, E.finrank_eq.symm.trans ?_⟩
  change Module.finrank ℂ ((Fin (3 + m sphereInfty) → ℂ) × PartCoefficients m A) = _
  rw [Module.finrank_prod, Module.finrank_pi]
  unfold PartCoefficients
  rw [Module.finrank_pi_fintype]
  simp

private theorem fields_zero_bounds :
    fieldsWithPoleBounds (fun _ => 0) = holomorphicVectorFields := by
  have hid : DiskSpec.SphereHolomorphicOn univ (id : S → S) := holomorphic_id (M := .sphere)
  ext Z
  change Z ∈ fieldsWithPoleBounds (fun _ => 0) ↔ Z ∈ holomorphicSections id
  rw [sections_iff_chosen hid]
  constructor
  · intro h p
    obtain ⟨H, hH, he⟩ := h.2 p
    exact hH.congr (he.mono (fun z hz => by simpa [fieldIn] using hz (Or.inl rfl)))
  · intro h
    exact ⟨fun _ hp => (Nat.not_lt_zero _ hp).elim, fun p =>
      ⟨fieldIn (DegreeDefsSpec.degreeCoordinate p) Z, h p, Eventually.of_forall fun _ _ => by simp⟩⟩

theorem holomorphic_vector_fields_finrank : ClDimensionSpec.holomorphic_vector_fields_finrank_type := by
  have h := fields_finrank (m := fun _ => 0) (A := ∅) (fun _ => by simp)
  change FiniteDimensional ℂ holomorphicVectorFields ∧ Module.finrank ℂ holomorphicVectorFields = 3
  rw [fields_zero_bounds] at h
  simpa using h

theorem infinitesimal_conjugacy_finrank_le : ClDimensionSpec.infinitesimal_conjugacy_finrank_le_type := by
  intro f
  let := holomorphic_vector_fields_finrank.1
  calc
    _ ≤ Module.finrank ℂ holomorphicVectorFields :=
      Submodule.finrank_map_le (infinitesimalConjugacy f) holomorphicVectorFields
    _ = 3 := holomorphic_vector_fields_finrank.2

private theorem ramificationOrder_pos_iff_critical (f : S → S) (p : S) :
    0 < ClDimension.ramificationOrder f p ↔ p ∈ DegreeDefsSpec.criticalSet univ f := by
  change 0 < localDegree f p - 1 ↔ p ∈ univ ∧ 1 < localDegree f p
  simp

private theorem sections_finrank_from_critical_set {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (C : Finset S) (hC : ∀ p, p ∈ C ↔ p ∈ DegreeDefsSpec.criticalSet univ f.val) :
    FiniteDimensional ℂ (holomorphicSections f.val) ∧
      Module.finrank ℂ (holomorphicSections f.val) = 3 + ∑ p ∈ C, ClDimension.ramificationOrder f.val p := by
  classical
  let m := ClDimension.ramificationOrder f.val
  let A := (C.finite_toSet.preimage
    (show Function.Injective sphereFinite from OnePoint.coe_injective).injOn).toFinset
  have hA (z : ℂ) : z ∈ A ↔ 0 < m (sphereFinite z) := by
    change _ ↔ 0 < ClDimension.ramificationOrder f.val (sphereFinite z)
    rw [ramificationOrder_pos_iff_critical, ← hC]
    exact Set.Finite.mem_toFinset _
  obtain ⟨E, _⟩ := sections_divide_differential hd f
  obtain ⟨hfd, hfr⟩ := fields_finrank hA
  have hFin : FiniteDimensional ℂ (holomorphicSections f.val) :=
    letI := hfd
    FiniteDimensional.of_surjective E.symm.toLinearMap E.symm.surjective
  have hsum : ∑ p : A, m (sphereFinite p) = ∑ p ∈ C.erase sphereInfty, m p := by
    rw [show (∑ p : A, m (sphereFinite p)) = ∑ z ∈ A, m (sphereFinite z) from
      Finset.sum_attach A (fun z => m (sphereFinite z))]
    apply Finset.sum_bij (fun z _ => sphereFinite z)
    · intro z hz
      exact Finset.mem_erase.mpr ⟨OnePoint.coe_ne_infty z, (hC _).mpr
        ((ramificationOrder_pos_iff_critical _ _).mp ((hA z).mp hz))⟩
    · intro z _ w _ hzw
      exact OnePoint.coe_injective hzw
    · intro p hp
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_erase.mp hp
      refine ⟨D12Complex.finiteCoordinate p, ?_, (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty hp₁).symm⟩
      rw [hA]
      have heq : sphereFinite (D12Complex.finiteCoordinate p) = p :=
        (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty hp₁).symm
      rw [heq]
      exact (ramificationOrder_pos_iff_critical _ _).mpr ((hC _).mp hp₂)
    · simp
  have hsInf : m sphereInfty + ∑ p ∈ C.erase sphereInfty, m p = ∑ p ∈ C, m p := by
    by_cases h : sphereInfty ∈ C
    · rw [add_comm, Finset.sum_erase_add _ _ h]
    · have hzero : m sphereInfty = 0 := Nat.eq_zero_of_not_pos
        (fun hp => h ((hC _).mpr ((ramificationOrder_pos_iff_critical _ _).mp hp)))
      rw [Finset.erase_eq_of_notMem h, hzero, zero_add]
  have hdim : Module.finrank ℂ (holomorphicSections f.val) = 3 + ∑ p ∈ C, m p := by
    rw [E.finrank_eq, hfr, hsum, add_assoc, hsInf]
  exact ⟨hFin, hdim⟩

theorem holomorphic_sections_finrank : ClDimensionSpec.holomorphic_sections_finrank_type := by
  intro d hd f
  obtain ⟨C, hC, hRam⟩ := rat_total_ramification hd f
  obtain ⟨hFin, hdim⟩ := sections_finrank_from_critical_set hd f C hC
  have hsum : ∑ p ∈ C, ClDimension.ramificationOrder f.val p = 2 * d - 2 := hRam
  refine ⟨hFin, ?_, fun C' hC' => (sections_finrank_from_critical_set hd f C' hC').2⟩
  change Module.finrank ℂ (holomorphicSections f.val) = 2 * d + 1
  rw [hdim, hsum]
  omega

end YeChenII
