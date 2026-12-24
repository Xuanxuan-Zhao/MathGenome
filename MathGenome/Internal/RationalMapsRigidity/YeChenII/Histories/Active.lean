import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Active
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndAccess
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOrbitAvoid
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mark
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndAccess
open Set Filter MeasureTheory Metric
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Chordal (chartRotation reciprocal)
open D12Complex.Mobius (spherePair)

noncomputable section

namespace YeChenII

open CoefficientSpec (SphereRegularPatch)
open private physicalChart_holomorphic physicalChart_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

/-- At a center in both coordinate sources, the two physical charts differ
by a fixed unit phase. The homogeneous calculation also covers chart poles. -/
private theorem reciprocal_chart_phase {b : ℂ} (hb : b ≠ 0)
    (u v : UnitPhase) (hv : (v : ℂ) = -(b / star b) * (u : ℂ)) (t : ℝ) :
    A .reciprocal u (sphereFinite b) t = A .finite v (sphereFinite b) t := by
  let C : D12Complex.Mobius.Coefficients := !![1, b⁻¹; -(star b)⁻¹, 1]
  have hb' : star b ≠ 0 := by simpa using hb
  have hC : D12Complex.Mobius.Regular C := by
    rw [D12Complex.Mobius.Regular, Matrix.det_fin_two]
    change (1 : ℂ) * 1 - b⁻¹ * (-(star b)⁻¹) ≠ 0
    have hpos : (b * star b + 1 : ℂ) ≠ 0 := by
      change b * (starRingEnd ℂ) b + 1 ≠ 0
      rw [Complex.mul_conj']
      exact_mod_cast (show ‖b‖ ^ 2 + (1 : ℝ) ≠ 0 by positivity)
    intro h
    apply hpos
    field_simp [hb, hb'] at h
    linear_combination h
  funext z
  let w := (u : ℂ) * ((t : ℂ) * z)
  let W := (v : ℂ) * ((t : ℂ) * z)
  change reciprocal (chartRotation (-b⁻¹) (sphereFinite w)) =
    chartRotation (-b) (sphereFinite W)
  have hpair : w + b⁻¹ ≠ 0 ∨ -(star b)⁻¹ * w + 1 ≠ 0 := by
    simpa [C] using D12Complex.Mobius.image_pair_nonzero C hC w 1 (Or.inr one_ne_zero)
  have hchart : chartRotation (-b⁻¹) (sphereFinite w) =
      spherePair (w + b⁻¹) (-(star b)⁻¹ * w + 1) := by
    change spherePair (1 * w + -(-b⁻¹)) (star (-b⁻¹) * w + 1) = _
    simp
  rw [hchart, D12Complex.Chordal.reciprocal, D12Complex.Mobius.mobiusMap_pair _ _ _ hpair]
  have hW : W = -(b / star b) * w := by simp only [W, w, hv, mul_assoc]
  change spherePair (0 * (w + b⁻¹) + 1 * (-(star b)⁻¹ * w + 1))
      (1 * (w + b⁻¹) + 0 * (-(star b)⁻¹ * w + 1)) =
    spherePair (1 * W + -(-b)) (star (-b) * W + 1)
  simp only [zero_mul, one_mul, zero_add, add_zero]
  rw [← D12Complex.Mobius.spherePair_scale _ _ b hb]
  congr 1 <;> rw [hW] <;> simp only [neg_neg, star_neg] <;> field_simp

private theorem change_chart_phase (c c' : SphereCoordinate) (x : S)
    (hx : x ∈ (sphereCoordinate c).source) (hx' : x ∈ (sphereCoordinate c').source)
    (u : UnitPhase) : ∃ v : UnitPhase, ∀ t, A c u x t = A c' v x t := by
  have both (b : ℂ) (hb : b ≠ 0) :
      ∀ u : UnitPhase, ∃ v : UnitPhase,
        (v : ℂ) = -(b / star b) * (u : ℂ) := by
    intro u
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [norm_mul, norm_neg, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hb),
      u.property, mul_one]
  cases c <;> cases c'
  · exact ⟨u, fun _ => rfl⟩
  · rcases D12Complex.sphere_eq_infty_or_finite x with rfl | ⟨b, rfl⟩
    · exact (hx rfl).elim
    have hb : b ≠ 0 := fun h => hx' (by simp [h])
    have hb' : star b ≠ 0 := by simpa using hb
    let v : UnitPhase := ⟨(-(b / star b))⁻¹ * (u : ℂ), by
      rw [norm_mul, norm_inv, norm_neg, norm_div, norm_star,
        div_self (norm_ne_zero_iff.mpr hb), inv_one, u.property, mul_one]⟩
    refine ⟨v, fun t => (reciprocal_chart_phase hb v u ?_ t).symm⟩
    change (u : ℂ) = -(b / star b) * ((-(b / star b))⁻¹ * (u : ℂ))
    rw [← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr (div_ne_zero hb hb')), one_mul]
  · rcases D12Complex.sphere_eq_infty_or_finite x with rfl | ⟨b, rfl⟩
    · exact (hx' rfl).elim
    have hb : b ≠ 0 := fun h => hx (by simp [h])
    obtain ⟨v, hv⟩ := both b hb u
    exact ⟨v, reciprocal_chart_phase hb u v hv⟩
  · exact ⟨u, fun _ => rfl⟩

private theorem unit_constant_patch {μ : SphereCoefficient univ} {c : SphereCoordinate}
    {x : S} {a : ℂ} (hμ : CoefficientSpec.CoefficientNormalized μ)
    (hL : coefficientLebesgueValue c μ x a) (ha : ‖a‖ = 1)
    (u : UnitPhase) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    SphereRegularPatch atTop (fun _ => univ) (fun n => A c u x (t n)) μ (disk 0 r) := by
  have hx : x ∈ (sphereCoordinate c).source := hL.1
  have hscale : LimitSpec.ScaleIsBigO atTop (fun _ : ℕ => sphericalDist x x) t := by
    refine ⟨Eventually.of_forall ht, ?_⟩
    refine Asymptotics.isBigO_iff.mpr ⟨0, Eventually.of_forall fun n => ?_⟩
    simp [sphericalDist, DiskSpec.sphericalDist, D12Complex.Chordal.chordal_self]
  have hlim := lebesgueMark_blowup atTop c u μ x a hμ hL ha (fun _ => x) t
    (Eventually.of_forall fun _ => hx) ht₀ hscale
  let b := beltramiPullValue (u : ℂ) a
  have hb : ‖b‖ = 1 := by
    simp [b, CoefficientSpec.beltramiPullValue, u.property, ha]
  let V := disk (0 : ℂ) r
  let ν : PlaneCoefficient V := AEEqFun.const ℂ b
  have hν : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict V] fun _ => b := AEEqFun.coeFn_const ℂ b
  refine ⟨⟨0, r, hr, rfl⟩, Eventually.of_forall ?_, ν, ?_, ?_⟩
  · intro n
    exact ⟨⟨⟨isOpen_univ, fun z _ => physicalChart_holomorphic c u x _ (ht n) z⟩,
      (physicalChart_injective c u x _ (ht n)).injOn⟩, mapsTo_univ _ _⟩
  · refine ⟨isOpen_ball, fun z hz => ⟨V, id, ⟨b, hb⟩, hz, Subset.rfl, ?_, ?_⟩⟩
    · exact ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩, Function.injective_id.injOn⟩
    · exact hν.mono fun z hz => by
        change ν z = CoefficientSpec.beltramiPullValue (deriv id z) b
        rw [hz, deriv_id]
        simp [CoefficientSpec.beltramiPullValue]
  · refine ⟨fun K hK hKV => hlim.1 K hK (subset_univ _), fun K hK hKV => ?_⟩
    obtain ⟨hbK, hP, hT⟩ := hlim.2 K hK (subset_univ _)
    have hνK := hν.filter_mono (ae_mono (Measure.restrict_mono hKV le_rfl))
    refine ⟨hbK.congr hνK.symm, hP, ?_⟩
    convert hT using 1
    funext n
    exact integral_congr_ae (hνK.mono fun z hz => by
      change ‖CoefficientSpec.planeSphereBeltramiPull (A c u x (t n)) μ z - ν z‖ =
        ‖CoefficientSpec.planeSphereBeltramiPull (A c u x (t n)) μ z - b‖
      rw [hz])

private theorem mark_has_patches {μ : SphereCoefficient univ} {c : SphereCoordinate}
    {x : S} {a : ℂ} (hμ : CoefficientSpec.CoefficientNormalized μ)
    (hL : coefficientLebesgueValue c μ x a) (ha : ‖a‖ = 1) :
    IndAccessSpec.HasPatchesAtEveryScale μ x := by
  intro c' u hx' t ht ht₀
  obtain ⟨v, hv⟩ := change_chart_phase c' c x hx' hL.1 u
  refine ⟨id, strictMono_id, ?_⟩
  intro r hr
  refine ⟨disk 0 r, Subset.rfl, ?_⟩
  simpa only [id_eq, hv] using unit_constant_patch hμ hL ha v t ht ht₀ hr

theorem activeCriticalOrbit_conditional :
    IndAccessSpec.inductionAccess_type → ActiveSpec.activeCriticalOrbit_type := by
  intro access d f hd μ hμ hne hregular x hx horbit c a hL ha
  have hdisjoint : Disjoint (forwardOrbit f x) (criticalSet univ f.val) := by
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨n, rfl⟩ hq
    exact (horbit n).1 hq
  obtain ⟨_, _, _, δ, hδ, hmark, hactive⟩ := orbitAvoid hd f x hx hdisjoint
  obtain ⟨n, q, hq, hclose⟩ :=
    access f hd μ hμ hne hregular x hx (mark_has_patches hμ.2 hL ha) δ hδ
  refine ⟨⟨q, ?_⟩, δ, hδ, hmark, hactive⟩
  by_contra h
  exact (not_lt_of_ge (hmark n q ⟨hq, h⟩)) hclose

end YeChenII

theorem _root_.«YeChenII».«activeCriticalOrbit» : _root_.«YeChenII».«ActiveSpec».«activeCriticalOrbit_type» :=
  @_root_.«YeChenII».«activeCriticalOrbit_conditional» (@_root_.«YeChenII».«inductionAccess»)
