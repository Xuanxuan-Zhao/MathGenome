import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SeparatingProjection
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PowerSeries
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.FiniteAlgebraCompletion
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open IsLocalRing Specs.CommutativeAlgebraNotes.FiniteAlgebraCompletion
universe u

namespace Specs.GeoVolumeTwo.CompletedProjection

/-- Work on an affine neighbourhood with coordinate domain B. The projection
is any separating projection as in SeparatingProjection.projection. -/
def completedProjection : Prop :=
  ∀ (k B : Type u) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [IsIntegrallyClosed B],
    ringKrullDim B = 2 →
    ∀ g : MvPolynomial (Fin 2) k →ₐ[k] B, Function.Injective g → g.Finite →
    Algebra.IsSeparable (IntermediateField.adjoin k
      (Set.range fun i => algebraMap B (FractionRing B) (g (MvPolynomial.X i)))) (FractionRing B) →
    ∀ (m : Ideal B) [m.IsMaximal],
    letI := g.toAlgebra
    let p := m.comap g
    let q : PrimesOver p B := ⟨⟨m, inferInstance⟩, rfl⟩
    let R := LocalCompletion (Localization.AtPrime p)
    let A := Factor p q
    letI : q.1.asIdeal.LiesOver p := ⟨rfl⟩
    letI := Localization.AtPrime.algebraOfLiesOver p q.1.asIdeal
    let F := (fromBaseCompletion p q).toRingHom
    letI := F.toAlgebra
    letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
    Nonempty (MvPowerSeries (Fin 2) k ≃ₐ[k] R) ∧
    ringKrullDim A = 2 ∧ IsNoetherianRing A ∧ IsAdicComplete (maximalIdeal A) A ∧
    Function.Bijective ((residue A).comp ((algebraMap B A).comp (algebraMap k B))) ∧
    IsLocalHom F ∧ Function.Injective F ∧ F.Finite ∧ Module.IsTorsionFree R A ∧
    ∃ (_ : IsDomain R) (_ : IsDomain A), IsIntegrallyClosed A ∧
      ∃ (_ : Algebra (FractionRing R) (FractionRing A)),
        (∀ r : R, algebraMap (FractionRing R) (FractionRing A) (algebraMap R _ r) =
          algebraMap A _ (F r)) ∧
        Module.Finite (FractionRing R) (FractionRing A) ∧
        Algebra.IsSeparable (FractionRing R) (FractionRing A)

end Specs.GeoVolumeTwo.CompletedProjection
