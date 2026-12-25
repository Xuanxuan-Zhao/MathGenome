import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Poncelet
import Mathlib.Analysis.Convex.Between

namespace JointGeometry.Specs.GEO03.Poncelet

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

def TwoInnerTangents : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : E₂ ≃ᵃ[ℝ] P), StrictlyNested K C →
    ∀ p ∈ boundary K, ∃ L M : Set P, L ≠ M ∧
      {l | ∃ u ∈ Metric.sphere (0 : E₂) 1, l = tangentLine C u ∧ p ∈ l} = {L, M}

def ContactBetweenEndpoints : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : E₂ ≃ᵃ[ℝ] P), StrictlyNested K C →
    ∀ p ∈ boundary K, ∀ u ∈ Metric.sphere (0 : E₂) 1,
      p ∈ tangentLine C u →
      ∃ q : P, p ≠ q ∧ Sbtw ℝ p (C u) q ∧
        tangentLine C u ∩ boundary K = {p, q}

def OuterTangentDisjoint : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : E₂ ≃ᵃ[ℝ] P), StrictlyNested K C →
    ∀ u ∈ Metric.sphere (0 : E₂) 1, Disjoint (tangentLine K u) (filled C)

def TwoTangentEndpoints : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : E₂ ≃ᵃ[ℝ] P), StrictlyNested K C →
    ∀ p ∈ boundary K, ∃ q r : P, q ≠ r ∧
      {x | x ∈ boundary K ∧ TangentChord C p x} = {q, r}

def UniqueOrientedSteps : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (o : P ≃ᵃ[ℝ] E₂) (K C : E₂ ≃ᵃ[ℝ] P), Positive o C → StrictlyNested K C →
    ∀ p ∈ boundary K, (∃! q, LeftStep o K C p q) ∧ (∃! q, RightStep o K C p q)

def OrientedStepEquiv : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (o : P ≃ᵃ[ℝ] E₂) (K C : E₂ ≃ᵃ[ℝ] P), Positive o C → StrictlyNested K C →
    ∃ T : boundary K ≃ boundary K,
      (∀ p q : boundary K, LeftStep o K C p.val q.val ↔ T p = q) ∧
      (∀ p q : boundary K, RightStep o K C p.val q.val ↔ T.symm p = q) ∧
      (∀ p, T p ≠ p) ∧ (∀ p, T.symm p ≠ p)

end JointGeometry.Specs.GEO03.Poncelet
