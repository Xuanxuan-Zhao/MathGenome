import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.SecondTrace

noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
open ExpandedFA.Distributions ExpandedFA.Sobolev ExpandedFA.Sobolev.Trace
open ExpandedFA.PartIV.SecondTrace ExpandedFA.PartIV.SharpTrace
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces

namespace Specs.IndexGeometry.GEO12.Trace

/-- Euclidean balls in the coordinate model (whose typeclass norm is the sup norm). -/
def ball {d : ℕ} (a : Domain d) (r : ℝ) : Opens (Domain d) :=
  ⟨{x | ∑ j, (x j - a j)^2 < r^2}, isOpen_lt (by fun_prop) continuous_const⟩

def geometry : Prop :=
  ∀ (d : ℕ) (a : Domain d) (r : ℝ), 0 < r →
    Bornology.IsBounded (ball a r : Set (Domain d)) ∧ IsC2Domain (ball a r)

def first : Prop :=
  ∀ (K : Type) [RCLike K] (d : ℕ) (Ω : Opens (Domain d)),
    Bornology.IsBounded (Ω : Set (Domain d)) → IsC2Domain Ω →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → ∀ hp : p ≠ ∞,
    ∃ (B : C2BoundaryModel K Ω p)
      (T : SpaceValue K d Ω 1 p →L[K] BoundaryLp K Ω p),
      IsTrace T ∧ T.ker = ZeroSpaceValue K d Ω 1 p hp ∧
      let M := B.toBoundaryModel
      let s := 1 - 1 / p.toReal
      ∃ (C D : ℝ) (E : M.Data s → SpaceValue K d Ω 1 p),
        0 ≤ C ∧ 0 ≤ D ∧
        (∀ u, ∃ h : M.FiniteEnergy s (T u), M.dataNorm s ⟨T u, h⟩ ≤ C * ‖u‖) ∧
        (∀ g h k, k.val = g.val + h.val → E k = E g + E h) ∧
        (∀ (c : K) g h, h.val = c • g.val → E h = c • E g) ∧
        (∀ g, ‖E g‖ ≤ D * M.dataNorm s g) ∧ ∀ g, T (E g) = g.val

def restriction : Prop :=
  ∀ (K : Type) [RCLike K] (d : ℕ) (Ω : Opens (Domain d)),
    Bornology.IsBounded (Ω : Set (Domain d)) → IsC2Domain Ω →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ∞ →
    ∀ T : SpaceValue K d Ω 1 p →L[K] BoundaryLp K Ω p, IsTrace T →
    ∀ (u : SpaceValue K d Ω 1 p) (f : Domain d → K),
      ContinuousOn f (closure (Ω : Set (Domain d))) →
      u.val (zeroIndex d 1) =ᵐ[volume.restrict (Ω : Set (Domain d))] f →
      T u =ᵐ[surfaceMeasure Ω] f

def jets : Prop := Specs.ExpandedFA.PartIV.SecondTrace.DomainJetTheorem

def normalLift : Prop :=
  ∀ (K : Type) [RCLike K] (d : ℕ) (Ω : Opens (Domain d)),
    Bornology.IsBounded (Ω : Set (Domain d)) → IsC2Domain Ω →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ∞ →
    ∀ (B : C2BoundaryModel K Ω p) (ν : Domain d → Domain d), IsOutwardNormal Ω ν →
    ∀ T : SpaceValue K d Ω 1 p →L[K] BoundaryLp K Ω p, IsTrace T →
    let M := B.toBoundaryModel
    let s := 1 - 1 / p.toReal
    ∃ (C : ℝ) (E : M.Data s → SpaceValue K d Ω 2 p),
      0 ≤ C ∧
      (∀ g h k, k.val = g.val + h.val → E k = E g + E h) ∧
      (∀ (c : K) g h, h.val = c • g.val → E h = c • E g) ∧
      (∀ g, ‖E g‖ ≤ C * M.dataNorm s g) ∧
      ∀ g, HasDomainJets ν T (E g) 0 g.val

end Specs.IndexGeometry.GEO12.Trace
