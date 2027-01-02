import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Banach

noncomputable section
namespace IndexGeometry.AN10.Banach
universe u
open Specs.IndexGeometry.AN10.Banach


abbrev IsBanach : IsBanachType.{u} :=
  ExpandedFA.BanachAlgebra.IsBanachAlgebra

abbrev IsUnitalBanach : IsUnitalBanachType.{u} :=
  ExpandedFA.BanachAlgebra.IsUnitalBanachAlgebra

abbrev operatorAlgebra : operatorAlgebraType.{u} :=
  Specs.IndexGeometry.AN10.Banach.operatorAlgebra

abbrev spectrum : spectrumType.{u} :=
  fun A _ _ => _root_.spectrum ℂ (A := A)

abbrev radius : radiusType.{u} :=
  fun A _ _ => ExpandedFA.BanachAlgebra.algebraSpectralRadius ℂ A

abbrev resolvent : resolventType.{u} :=
  fun _ _ _ a z => _root_.resolvent a z

abbrev forcedUnitization : forcedUnitizationType.{u} :=
  ExpandedFA.BanachAlgebra.L1Unitization

abbrev inclusion : inclusionType.{u} :=
  ExpandedFA.BanachAlgebra.unitizationInclusion

abbrev augmentation : augmentationType.{u} :=
  Specs.IndexGeometry.AN10.Banach.augmentation

abbrev nonunitalSpectrum : nonunitalSpectrumType.{u} :=
  ExpandedFA.BanachAlgebra.nonunitalSpectrum

abbrev nonunitalRadius : nonunitalRadiusType.{u} :=
  ExpandedFA.BanachAlgebra.nonunitalSpectralRadius

abbrev nonunitalResolvent : nonunitalResolventType.{u} :=
  ExpandedFA.BanachAlgebra.nonunitalResolvent

abbrev Character : CharacterType.{u} :=
  fun A _ _ => ExpandedFA.BanachAlgebra.Character ℂ A

abbrev characterTopology : characterTopologyType.{u} :=
  Specs.IndexGeometry.AN10.Banach.characterTopology

abbrev transform : transformType.{u} :=
  Specs.IndexGeometry.AN10.Banach.transform

section
variable {A : Type u} [Ring A] [Algebra ℂ A]

theorem character_one (χ : Character A) : χ.val 1 = 1 := by
  by_contra h
  apply χ.property.1
  ext a
  have he : χ.val a * (χ.val 1 - 1) = 0 := by
    rw [mul_sub, ← χ.property.2, mul_one, mul_one, sub_self]
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)

/-- Only the unital source needs a proof of preservation of one. -/
def toAlgHom (χ : Character A) : A →ₐ[ℂ] ℂ where
  toFun := χ.val
  map_zero' := χ.val.map_zero
  map_one' := character_one χ
  map_add' := χ.val.map_add
  map_mul' := χ.property.2
  commutes' z := by
    change χ.val (algebraMap ℂ A z) = z
    rw [Algebra.algebraMap_eq_smul_one, map_smul, character_one, smul_eq_mul, mul_one]

def characterEquiv : Character A ≃ (A →ₐ[ℂ] ℂ) where
  toFun := toAlgHom
  invFun f := ⟨f.toLinearMap, by
    refine ⟨?_, fun x y => map_mul f x y⟩
    intro h
    have h1 : f 1 = 0 := LinearMap.congr_fun h 1
    exact one_ne_zero ((map_one f).symm.trans h1)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := AlgHom.ext fun _ => rfl

end

theorem characterIdentification :
    Specs.IndexGeometry.AN10.Banach.characterIdentification.{u} := by
  intro A _ _
  exact ⟨characterEquiv, fun _ _ => rfl⟩

theorem normalizedConvention :
    Specs.IndexGeometry.AN10.Banach.normalizedConvention.{u} := by
  intro A _ _
  constructor
  · rintro ⟨hc, _, hn⟩
    exact ⟨hc, hn.norm_one⟩
  · rintro ⟨hc, hn⟩
    refine ⟨hc, ⟨1, 0, ?_⟩, ⟨hn⟩⟩
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn

end IndexGeometry.AN10.Banach
