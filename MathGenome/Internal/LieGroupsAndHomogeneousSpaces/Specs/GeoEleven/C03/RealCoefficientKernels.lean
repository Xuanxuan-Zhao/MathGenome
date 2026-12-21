import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.SchurOrthogonality
import Mathlib.Topology.ContinuousMap.Compact

/-! The scalar kernel and finite translation space used in the proof of C03.10.
The assertions use only the compact topological group underlying the Lie group. -/

namespace Specs.GeoEleven.C03.RealCoefficientKernels

open AN06.Groups SchurOrthogonalitySpecs
open scoped BigOperators

universe u

/-- All row and column entries of finite-dimensional irreducible unitary models. -/
abbrev ModelEntry (G : Type u) [TopologicalSpace G] [Group G] :=
  Σ π : IrreducibleMatrixModel G, Fin π.dim × Fin π.dim

variable {G : Type u} [TopologicalSpace G] [Group G]

/-- Real parts of finite complex linear combinations of irreducible matrix coefficients. -/
def IsRealCoefficientKernel (p : C(G, ℝ)) : Prop :=
  ∃ q : C(G, ℂ), q ∈ Submodule.span ℂ
    (Set.range fun i : ModelEntry G => modelCoefficient i.1 i.2.1 i.2.2) ∧
    ∀ g, p g = (q g).re

variable [IsTopologicalGroup G]

/-- Left translation of a continuous function, with the inverse in the argument. -/
def translate (a : G) (f : C(G, ℝ)) : C(G, ℝ) :=
  ⟨fun g => f (a⁻¹ * g), f.continuous.comp (continuous_const.mul continuous_id)⟩

/-- The section in the first variable of the kernel sending (g,k) to p(g⁻¹ k). -/
def kernelSection (p : C(G, ℝ)) (k : G) : C(G, ℝ) :=
  ⟨fun g => p (g⁻¹ * k), p.continuous.comp (continuous_inv.mul continuous_const)⟩

def isRealCoefficientKernelType :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G], C(G, ℝ) → Prop

def translateType :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
    G → C(G, ℝ) → C(G, ℝ)

def kernelSectionType :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
    C(G, ℝ) → G → C(G, ℝ)

def uniformApproximationProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (f : C(G, ℝ)) (ε : ℝ), 0 < ε →
      ∃ p : C(G, ℝ), IsRealCoefficientKernel p ∧ ‖p - f‖ < ε

def finiteTranslationExpansionProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (p : C(G, ℝ)), IsRealCoefficientKernel p →
    ∃ D : Submodule ℝ C(G, ℝ), FiniteDimensional ℝ D ∧
      (∀ (a : G) (f : C(G, ℝ)), f ∈ D → translate a f ∈ D) ∧
      (∀ k : G, kernelSection p k ∈ D) ∧
      ∃ (n : ℕ) (φ : Fin n → D) (c : Fin n → C(G, ℝ)),
        ∀ g k : G, p (g⁻¹ * k) = ∑ i, c i k * (φ i : C(G, ℝ)) g

end Specs.GeoEleven.C03.RealCoefficientKernels
