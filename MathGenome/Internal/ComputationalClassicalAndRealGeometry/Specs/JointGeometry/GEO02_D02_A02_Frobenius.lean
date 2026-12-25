import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Simple

noncomputable section

open AlgebraicGeometry
open scoped WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Frobenius
attribute [local instance] Classical.decEq

/-- The same nonsingular short Weierstrass equation over an extension field. -/
def extend {k L : Type u} [Field k] [Field L] [Algebra k L] (E : Data k) : Data L where
  A := algebraMap k L E.A
  B := algebraMap k L E.B
  nonsingular := by
    have h : (weierstrass E.A E.B).map (algebraMap k L) =
        weierstrass (algebraMap k L E.A) (algebraMap k L E.B) := by
      simp [WeierstrassCurve.map, weierstrass]
    rw [← h, WeierstrassCurve.map_Δ, map_ne_zero_iff _ (algebraMap k L).injective]
    exact E.nonsingular

abbrev geometric {k : Type u} [Field k] (E : Data k) : Data (AlgebraicClosure k) :=
  extend E

/-- The action of the base-linear Frobenius in normalized projective coordinates.
An endomorphism includes the scheme map and its realization over all extensions. -/
def IsCoordinateFrobenius {k : Type u} [Field k] [Fintype k] {E : Data k}
    (π : Endomorphism (geometric E)) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra (AlgebraicClosure k) L]
    (P : Point (geometric E) L) (i : Fin 3),
    coordinates (π.mapPoint L P) i = coordinates P i ^ Fintype.card k

def ExistsFrobenius : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ (E : Data k), ∃ π : Endomorphism (geometric E), IsCoordinateFrobenius π

def FrobeniusDegree : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} [IsIntegral (scheme (geometric E))]
      (π : Endomorphism (geometric E)), IsCoordinateFrobenius π →
      degree π = Fintype.card k

def FrobeniusDifferential : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} (π : Endomorphism (geometric E)), IsCoordinateFrobenius π →
      ∀ x : scheme (geometric E), ¬ Differential.NonzeroDifferentialAt π.hom x

/-- A normalized geometric point is fixed exactly when it comes from a base-field point. -/
def FixedPoints : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} (π : Endomorphism (geometric E)), IsCoordinateFrobenius π →
      ∀ P : Point (geometric E) (AlgebraicClosure k),
        π.mapPoint (AlgebraicClosure k) P = P ↔
          ∃ Q : Point E k, ∀ i : Fin 3,
            coordinates P i = algebraMap k (AlgebraicClosure k) (coordinates Q i)

def OneSubDegree : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} [IsIntegral (scheme (geometric E))]
      (π : Endomorphism (geometric E)), IsCoordinateFrobenius π →
      ∃ f : Endomorphism (geometric E),
        (∀ (L : Type u) [Field L] [Algebra (AlgebraicClosure k) L]
          (P : Point (geometric E) L), f.mapPoint L P = P - π.mapPoint L P) ∧
        Differential.NonzeroDifferentialAt f.hom (Cubic.originValue (geometric E)) ∧
        degree f = Nat.card (Point E k)

end Specs.JointGeometry.ShortWeierstrass.Frobenius
