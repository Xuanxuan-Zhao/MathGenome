import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.Conventions

/-! AN-10, chapter 1. The predicates add the analytic hypotheses to the native
structures. Algebraic constructions remain usable before completeness is known.
Forced unitization always adjoins a fresh unit, even for a ring with a unit. -/
noncomputable section
namespace Specs.IndexGeometry.AN10.Banach
universe u

abbrev IsBanachType :=
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A], Prop

abbrev IsBanach : IsBanachType.{u} :=
  fun A _ _ _ _ => CompleteSpace A

abbrev IsUnitalBanachType :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], Prop

abbrev IsUnitalBanach : IsUnitalBanachType.{u} :=
  fun A _ _ => CompleteSpace A ∧ Nontrivial A ∧ NormOneClass A

abbrev operatorAlgebraType :=
  ∀ (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A], Type u

abbrev operatorAlgebra : operatorAlgebraType.{u} :=
  fun A _ _ => A →L[ℂ] A

abbrev spectrumType :=
  ∀ (A : Type u) [Ring A] [Algebra ℂ A], A → Set ℂ

abbrev spectrum : spectrumType.{u} :=
  fun A _ _ a => {z | ¬ IsUnit (algebraMap ℂ A z - a)}

abbrev radiusType :=
  ∀ (A : Type u) [Ring A] [Algebra ℂ A], A → ℝ

abbrev radius : radiusType.{u} :=
  fun A _ _ a => sSup ((fun z : ℂ => ‖z‖) '' spectrum A a)

abbrev resolventType :=
  ∀ (A : Type u) [Ring A] [Algebra ℂ A], A → ℂ → A

abbrev resolvent : resolventType.{u} :=
  fun A _ _ a z => Ring.inverse (algebraMap ℂ A z - a)

abbrev forcedUnitizationType :=
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A], Type u

abbrev forcedUnitization : forcedUnitizationType.{u} :=
  fun A _ _ _ _ => WithLp 1 (Unitization ℂ A)

abbrev inclusionType :=
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A], A → forcedUnitization A

abbrev inclusion : inclusionType.{u} :=
  fun _ _ _ _ _ a => WithLp.toLp 1 (Unitization.inr a)

abbrev augmentationType :=
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A], forcedUnitization A → ℂ

abbrev augmentation : augmentationType.{u} :=
  fun _ _ _ _ _ x => (WithLp.ofLp x).fst

abbrev nonunitalSpectrumType :=
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A], A → Set ℂ

abbrev nonunitalSpectrum : nonunitalSpectrumType.{u} :=
  fun A _ _ _ _ a => spectrum (forcedUnitization A) (inclusion A a)

abbrev nonunitalRadiusType :=
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A], A → ℝ

abbrev nonunitalRadius : nonunitalRadiusType.{u} :=
  fun A _ _ _ _ a => radius (forcedUnitization A) (inclusion A a)

abbrev nonunitalResolventType :=
  ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A], A → ℂ → forcedUnitization A

abbrev nonunitalResolvent : nonunitalResolventType.{u} :=
  fun A _ _ _ _ a => resolvent (forcedUnitization A) (inclusion A a)

abbrev CharacterType :=
  ∀ (A : Type u) [NonUnitalRing A] [Module ℂ A], Type u

abbrev Character : CharacterType.{u} :=
  fun A _ _ => ExpandedFA.BanachAlgebra.Character ℂ A

abbrev characterTopologyType :=
  ∀ (A : Type u) [NonUnitalRing A] [Module ℂ A], TopologicalSpace (Character A)

abbrev characterTopology : characterTopologyType.{u} :=
  fun A _ _ => TopologicalSpace.induced (fun χ : Character A => fun a : A => χ.val a) Pi.topologicalSpace

abbrev transformType :=
  ∀ (A : Type u) [NonUnitalRing A] [Module ℂ A], A → Character A → ℂ

abbrev transform : transformType.{u} :=
  fun _ _ _ a χ => χ.val a


def characterIdentification : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra ℂ A],
    ∃ e : Character A ≃ (A →ₐ[ℂ] ℂ), ∀ χ a, e χ a = transform A a χ

def normalizedConvention : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A],
    IsUnitalBanach A ↔ CompleteSpace A ∧ ‖(1 : A)‖ = 1

end Specs.IndexGeometry.AN10.Banach
