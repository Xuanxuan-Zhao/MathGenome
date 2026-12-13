import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Cycles
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowIntersectionRing

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowMovingLemma
open Specs.SchemeFoundations.MovingByProjectiveTranslation (TestSubvariety)
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open Specs.SchemeFoundations.ChowIntersectionRing (gradedCycleProduct)
open Specs.SchemeFoundations.ProperIntersectionTorCycle (CyclesMeetProperly)
open GeoVolumeTwo

universe u
namespace Specs.GeoVolumeTwo.Moving

def movingType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) →
    ∃ hX : IsNoetherian X, letI := hX
      ∀ {ι : Type u} [Finite ι] (T : ι → TestSubvariety X) (d : ℤ) (a : Cycles X d),
        ∃ b : Cycles X d, MeetsTests n T b ∧ cycleClass d b = cycleClass d a

def invarianceType : Prop :=
  Specs.SchemeFoundations.RationalInvarianceOfProperProducts.rationalInvarianceType.{u}

/-- A single denominator suffices for the moved representative. -/
def movingQType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) →
    ∃ hX : IsNoetherian X, letI := hX
      ∀ {ι : Type u} [Finite ι] (T : ι → TestSubvariety X) (d : ℤ)
        (a : ℚ ⊗[ℤ] Cycles X d), ∃ (q : ℚ) (b : Cycles X d),
          MeetsTests n T b ∧ q ⊗ₜ[ℤ] cycleClass d b = rationalMap (cycleClass d) a

/-- In codimension grading, every proper product with rational coefficients
is computed by a bilinear map on the quotient, hence depends only on classes. -/
def invarianceQType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) →
    ∃ hX : IsNoetherian X, letI := hX
      ∀ i j : ℤ, ∃ m : ChowQ X (n - i) →ₗ[ℚ] ChowQ X (n - j) →ₗ[ℚ] ChowQ X (n - (i+j)),
        ∀ (q t : ℚ) (a : Cycles X (n - i)) (b : Cycles X (n - j)),
          CyclesMeetProperly n a b →
          m (q ⊗ₜ[ℤ] cycleClass _ a) (t ⊗ₜ[ℤ] cycleClass _ b) =
            (q*t) ⊗ₜ[ℤ] cycleClass _ (gradedCycleProduct n a b)

end Specs.GeoVolumeTwo.Moving
