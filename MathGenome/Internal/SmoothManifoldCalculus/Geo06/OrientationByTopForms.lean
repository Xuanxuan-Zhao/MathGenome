import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientationByTopForms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldOrientations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DifferentialForms

/-! The top-form description of orientations in GEO-06, C05.01. -/

set_option autoImplicit false

namespace Geo06.OrientationByTopForms

open _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationResults
open _root_.SmoothManifolds.TangentData (TangentSpace)
open _root_.Specs.Geo06.OrientationByTopForms

universe u

/-- Signed dual coordinate wedges glued with a subordinate smooth partition
give a positive representative. A positive smooth representative also detects
continuity of the ray field. -/
theorem positive_top_form : positive_top_formType.{u} :=
  SmoothManifolds.OrientationResults.positive_top_form

/-- A nonvanishing top form determines its ray by strict positivity of the
determinant pairing. The quotient identifies representatives by smooth
positive rescaling. -/
theorem top_form_quotient : top_form_quotientType.{u} :=
  SmoothManifolds.OrientationResults.top_form_quotient

/-- Equality in the quotient is exactly multiplication by a smooth positive
function. -/
theorem positive_multiple : positive_multipleType.{u} :=
  SmoothManifolds.OrientationResults.positive_multiple

set_option maxHeartbeats 600000 in
theorem smooth_ratio : smooth_ratioType.{u} := by
  classical
  intro n a M _ S C B α β
  have hpoint (p : M) : ∃ t : ℝ, β.val.field p = t • α.val.field p := by
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    let b : Module.Basis (Fin n) ℝ (TangentSpace S p) :=
      (Pi.basisFun ℝ (Fin n)).map (C.tangent.fiberCoordinates.equiv c hc p hp).symm
    have hdim := @dual_top_finrank (TangentSpace S p) inferInstance inferInstance n b
    obtain ⟨t, ht⟩ :=
      (finrank_eq_one_iff_of_nonzero' (K := ℝ) (α.val.field p) (α.property p)).mp
        hdim (β.val.field p)
    exact ⟨t, ht.symm⟩
  choose f hf using hpoint
  have hsm := smooth_scalar_of_smul_relation
    SmoothManifolds.ExteriorAlgebraResults.smooth_iff_coefficients S C B α.val β.val f hf
    (topIndex n) (fun c hc p => coefficients_top_ne_zero C c hc α.val.field α.property p)
  have huniq (g : M → ℝ) (hg : ∀ p, β.val.field p = g p • α.val.field p) : g = f :=
    funext (fun p => smul_left_injective ℝ (α.property p) ((hg p).symm.trans (hf p)))
  refine ⟨f, ⟨(vectorSmooth_scalar_iff _ _).mp hsm, hf, ?_⟩, fun g hg => huniq g hg.2.1⟩
  rw [positive_multiple S C B α β]
  constructor
  · rintro ⟨g, _, hpos, hg⟩
    simpa only [huniq g hg] using hpos
  · intro hpos
    exact ⟨f, hsm, hpos, hf⟩

theorem realized_correspondence : realized_correspondenceType.{u} := by
  intro n a M _ S
  obtain ⟨TB, R, E, hE, hdet⟩ := Geo06.ManifoldOrientations.determinant_bundle S
  obtain ⟨C, B, hB⟩ := Geo06.DifferentialForms.exists_formBundles S
  let := R.space.topology
  let := (SmoothManifolds.CovectorData.cotangentSpace C).topology
  exact ⟨TB, R, E, C, B n, hE, hdet, hB n,
    Geo06.DifferentialForms.bundle_coordinates C n (B n) (hB n),
    top_form_quotient S C (B n)⟩

/-- The pairing with the unit empty wedge is the canonical scalar coordinate. -/
private theorem pairing_zero {V : Type u} [AddCommGroup V] [Module ℝ V]
    (α : ⋀[ℝ]^0 (Module.Dual ℝ V)) :
    exteriorPower.pairingDual ℝ V 0 α ((exteriorPower.zeroEquiv ℝ V).symm 1) =
      exteriorPower.zeroEquiv ℝ (Module.Dual ℝ V) α := by
  let w := exteriorPower.ιMulti ℝ 0 (fun i => (Fin.elim0 i : Module.Dual ℝ V))
  let v := exteriorPower.ιMulti ℝ 0 (fun i => (Fin.elim0 i : V))
  let e := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ V)
  have hw : e w = 1 := exteriorPower.zeroEquiv_ιMulti _
  have hv : (exteriorPower.zeroEquiv ℝ V).symm 1 = v := by
    apply (exteriorPower.zeroEquiv ℝ V).injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.zeroEquiv_ιMulti]
  have ha : α = e α • w := by
    apply e.injective
    rw [map_smul, hw, smul_eq_mul, mul_one]
  have hpair : exteriorPower.pairingDual ℝ V 0 w v = 1 := by
    rw [exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_isEmpty]
  calc
    _ = exteriorPower.pairingDual ℝ V 0 (e α • w) v := by
      rw [hv, ← ha]
    _ = e α := by
      rw [map_smul, LinearMap.smul_apply, hpair, smul_eq_mul, mul_one]

theorem zero_dimension : zero_dimensionType.{u} := by
  intro a M _ S C B
  obtain ⟨e, he⟩ := top_form_quotient S C B
  obtain ⟨sign, hsign⟩ := Geo06.ManifoldOrientations.zero_dimension S
  refine ⟨e.trans sign, ?_⟩
  intro ω p
  change sign (e (Quot.mk _ ω)) p = true ↔ _
  rw [hsign, he, pairing, pairing_zero]
  rfl

theorem empty : emptyType.{u} := by
  intro n a M _ _ S C B
  obtain ⟨e, _⟩ := top_form_quotient S C B
  obtain ⟨⟨o⟩, hu⟩ := Geo06.ManifoldOrientations.empty S
  exact ⟨⟨e.symm o⟩, ⟨fun x y => e.injective (hu.elim (e x) (e y))⟩⟩

end Geo06.OrientationByTopForms
