import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTrace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaQCoh

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived
open scoped TensorProduct
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Specs.GeoVolumeTwo.EtaCurveConstant

/-- Restriction to the actual inverse image of the prime constant sheaf. -/
def restriction : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [ConnectedSpace X], IsSmoothProjectiveCurve p →
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (l : ℕ), l.Prime → ∀ n : ℕ,
      let f := pullback.fst p (QC.specMap (k := k) K)
      let M := (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X l))
      ∀ {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
        (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f))),
        IsIso (Slice.pullCohomology s f hf (M := M) (𝟙 _) n)

/-- The semilinear assertion for any finite-dimensional model, including H¹(O). -/
def frobeniusComparison : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (F : V →+ V), (∀ (a : k) x, F (a • x) = a ^ p • F x) →
    Function.Surjective (fun x => F x - x) ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      {W : Type u} [AddCommGroup W] [Module K W]
      (e : (K ⊗[k] V) ≃ₗ[K] W) (G : W →+ W),
      (∀ (a : K) x, G (a • x) = a ^ p • G x) →
      (∀ x, G (e (1 ⊗ₜ[k] x)) = e (1 ⊗ₜ[k] F x)) →
      Set.BijOn (fun x => e (1 ⊗ₜ[k] x)) {x | F x = x} {y | G y = y}

end Specs.GeoVolumeTwo.EtaCurveConstant
