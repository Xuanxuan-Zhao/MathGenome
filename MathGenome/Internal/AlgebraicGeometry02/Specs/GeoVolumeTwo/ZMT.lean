import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

namespace Specs.GeoVolumeTwo.ZMT

def finiteFactorization : Prop :=
  ∀ {X S : Scheme.{u}} [IsNoetherian S] (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f],
    ∃ (T : Scheme.{u}) (j : X ⟶ T) (p : T ⟶ S),
      j ≫ p = f ∧ IsOpenImmersion j ∧ QuasiCompact j ∧ IsFinite p

def properQuasiFiniteIsFinite : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [LocallyQuasiFinite f], IsFinite f

def iffFiniteGeometricFibers : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f],
    LocallyQuasiFinite f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (g : Spec (CommRingCat.of K) ⟶ S), Finite ↑(pullback f g : Scheme.{u})

def iffFiniteSepClosedFibers : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f],
    LocallyQuasiFinite f ↔ ∀ (K : Type u) [Field K] [IsSepClosed K]
      (g : Spec (CommRingCat.of K) ⟶ S), Finite ↑(pullback f g : Scheme.{u})

def iffFiniteClosureFibers : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f],
    LocallyQuasiFinite f ↔ ∀ (s : S) (K : Type u) [Field K]
      [Algebra (S.residueField s) K] [IsAlgClosure (S.residueField s) K],
      Finite (SchemeFoundations.SchemeFibers.geometricFiberValue f s K)

end Specs.GeoVolumeTwo.ZMT
