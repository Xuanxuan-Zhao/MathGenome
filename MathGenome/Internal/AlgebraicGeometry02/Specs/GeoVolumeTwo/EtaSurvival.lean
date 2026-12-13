import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSurvivalPieces

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus GeoVolumeTwo.Etale.Obstruction
open GeoVolumeTwo.Etale.Pieces
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace Specs.GeoVolumeTwo.EtaSurvival
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {V S U T : Scheme.{u}} (p : V ⟶ S) (n : ℤ) (q : ℕ)

/-- Localize the failing diagram, retaining its coefficients. -/
def localize : Prop :=
  0 < q → lower s p n q →
  ∀ {U T : Scheme.{u}} (b : U ⟶ S) (g : T ⟶ U) [QuasiCompact g] [QuasiSeparated g]
    (F : AbSheaf T), n • 𝟙 F = 0 → ¬ IsIso (mate s p b g q F) →
  ∃ (W : Scheme.{u}) (j : W ⟶ U), IsAffine W ∧ IsOpenImmersion j ∧
    let t := pullback.snd g j
    let M := (inverseImage AddCommGrpCat.{u} (pullback.fst g j)).obj F
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω)
      (v : Point (pullback p (j ≫ b)) Ω)
      (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p (j ≫ b) t q)).obj M)),
      (stalkAb v).map (cokernel.π (mate s p (j ≫ b) t q M)) x ≠ 0

/-- Field detection for every choice of nonzero class on the localized diagram. -/
def fieldTest : Prop :=
  0 < q → lower s p n q →
  ∀ {U T : Scheme.{u}} [IsAffine U] (b : U ⟶ S) (g : T ⟶ U)
    [QuasiCompact g] [QuasiSeparated g] (F : AbSheaf T), n • 𝟙 F = 0 →
  ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (v : Point (pullback p b) Ω)
    (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F)),
    (stalkAb v).map (cokernel.π (mate s p b g q F)) x ≠ 0 →
    ∃ (E : Type u) (_ : Field E) (j : Spec (.of E) ⟶ T), survives s p b g j q F v x

def result : Prop :=
  ∀ {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {V S : Scheme.{u}} (p : V ⟶ S) (n : ℤ) (q : ℕ),
    localize s p n q ∧ fieldTest s p n q
end Specs.GeoVolumeTwo.EtaSurvival
