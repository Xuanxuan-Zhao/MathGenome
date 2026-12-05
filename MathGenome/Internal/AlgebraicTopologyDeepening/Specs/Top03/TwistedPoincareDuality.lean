import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CapTransfer
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.TwistedFundamentalClass
import Mathlib.Algebra.Homology.QuasiIso

/-! Integral Poincaré duality with the canonical orientation system. -/

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.LocalOrientation (Manifold IntegralCover Orientation)
open Top03Specs.OrientationSheetExactSequences
open Top03Specs.CapTransfer (baseChains twistedChains twistedCochains CycleMaps)
open Top03Specs.CapCochain (regraded regradedHomologyIso)
open Top03Specs.TwistedFundamentalClass.Expected (fundamentalClassValue)

namespace Top03Specs.TwistedPoincareDuality

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

/-- The map on homology of a cochain map with the complementary grading
on its target. -/
def complementaryHomologyMap {C : Cochains.{u}} {E : Chains.{u}} {q : ℤ}
    (f : C ⟶ regraded q E) (p : ℤ) : C.homology p ⟶ E.homology (q-p) :=
  homologyMap f p ≫ (regradedHomologyIso q E p).hom

/-- Both dualities are induced by the prescribed cap on every cycle representing
the canonical twisted fundamental class. The same homology maps work for every
such representative, including in negative degrees. -/
def CapDuality (D : AbsoluteData A) (J : AbsoluteDuality D)
    {A' : Manifold n (IntegralCover A)} (o : Orientation ℤ A') : Prop :=
  ∃ (F : ∀ p : ℤ, (dual (baseChains M)).homology p ⟶ (twistedChains A).homology ((n : ℤ)-p))
    (G : ∀ p : ℤ, (twistedCochains A).homology p ⟶ (baseChains M).homology ((n : ℤ)-p)),
    (∀ p, IsIso (F p) ∧ IsIso (G p)) ∧
    (∃ z : (twistedChains A).cycles (n : ℤ),
      (twistedChains A).homologyπ (n : ℤ) z = fundamentalClassValue D o) ∧
    ∀ z : (twistedChains A).cycles (n : ℤ),
      (twistedChains A).homologyπ (n : ℤ) z = fundamentalClassValue D o →
      Nonempty (CycleMaps D J (n : ℤ) z) ∧
      ∀ (K : CycleMaps D J (n : ℤ) z) (p : ℤ),
        complementaryHomologyMap K.F p = F p ∧ complementaryHomologyMap K.G p = G p

namespace Expected

/-- For any presentation of the signed sheet sequences and the tautological
orientation, the two cap maps with the canonical class are isomorphisms. -/
def capDuality : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {A : Manifold n M} (D : AbsoluteData A) (J : AbsoluteDuality D)
    {A' : Manifold n (IntegralCover A)} (o : Orientation ℤ A'),
    A'.atlas = OrientedCoverManifold.liftedAtlas A →
    OrientedCoverManifold.LiftsGenerator A D.projectionContinuous o.val →
    CapDuality D J o

/-- Every closed connected manifold admits the canonical data used by the
cap duality assertion. -/
def existsCapDuality : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (A : Manifold n M),
    ∃ (D : AbsoluteData A) (J : AbsoluteDuality D) (A' : Manifold n (IntegralCover A))
      (o : Orientation ℤ A'),
      A'.atlas = OrientedCoverManifold.liftedAtlas A ∧
      OrientedCoverManifold.LiftsGenerator A D.projectionContinuous o.val ∧
      CapDuality D J o

end Expected
end Top03Specs.TwistedPoincareDuality
