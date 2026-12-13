import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatCharts

open AlgebraicGeometry CategoryTheory Limits
open Specs.GeoVolumeTwo.EtaTorsorParam
open GeoVolumeTwo.EtaFlatLift
open Specs.GeoVolumeTwo.EtaFlatCharts
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundleSpecs (tensorSection)
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaFlatRecovery
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Divide by the coordinate frame of the twist and pull back to the probe. -/
def value {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) {D : Probe C} (t : D.overBase ⟶ test R A)
    (e : ℤ) (x : Γ(twisted G W e,⊤)) : sections W t :=
  let h : ⊤ ≤ fst W t ⁻¹ᵁ (toLine G W ⁻¹ᵁ chart G D.i) := by
    rw [chart_eq, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    have he : (fst W t ≫ toLine G W) ≫ G.p = snd W t ≫ D.p := by
      simp only [fst, snd, toLine, Category.assoc, IsPullback.lift_fst,
        pullback.condition_assoc, onProbe, pullback.lift_fst_assoc, pullback.condition]
    rw [he, Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ snd W t ⁻¹ᵁ ⊤ from le_rfl).trans ((snd W t).preimage_mono D.inside)
  (fst W t).appLE _ ⊤ h
    (Function.invFun (fun y : Γ(pushed G W,chart G D.i) =>
      tensorSection (pushed G W) _ _ y (powerSection G D.i e)) (restrictModule le_top x))

def complete : Prop :=
  ∀ {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) (e : ℤ) {r s : ℕ}
    (a : Coeff r s (test R A).left) (Q : Quotients W e a C),
    ∃! v : Fin r → Γ(twisted G W e,⊤), ∀ D t j,
      Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) = value G W t e (v j)
end Specs.GeoVolumeTwo.EtaFlatRecovery
