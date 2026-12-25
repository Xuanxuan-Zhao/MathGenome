import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_01
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open Set

namespace JointGeometry.Nash

/-- The intrinsic differential is invertible if its expression in local
source and target graph charts is a continuous linear equivalence. -/
def HasInvertibleDifferentialAt {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M → N) (x : M) : Prop :=
  ∃ (d k e l : ℕ) (c : AnalyticGraphChart M d k) (b : AnalyticGraphChart N e l)
    (W : Set (Euclidean d)) (h : Euclidean d → Euclidean e)
    (A : Euclidean d ≃L[ℝ] Euclidean e),
    x.val ∈ c.ambient ∧ (f x).val ∈ b.ambient ∧
    IsOpen W ∧ (c.split x.val).1 ∈ W ∧ AnalyticOnNhd ℝ h W ∧
    HasFDerivAt h (A : Euclidean d →L[ℝ] Euclidean e) (c.split x.val).1 ∧
    ∃ hW : W ⊆ c.base, ∀ a : W, ∃ ha : h a.val ∈ b.base,
      f (c.param ⟨a.val, hW a.property⟩) = b.param ⟨h a.val, ha⟩

/-- Analyticity and semialgebraicity of the graph on the stated domain.
The Cartesian input is identified with its concatenated Euclidean coordinates. -/
def IsNashOnProduct {p q r : ℕ}
    (F : Euclidean p × Euclidean q → Euclidean r)
    (U : Set (Euclidean p × Euclidean q)) : Prop :=
  IsNashMap (M := EuclideanSpace.finAddEquivProd ⁻¹' U) (N := univ)
    (fun z => ⟨F (EuclideanSpace.finAddEquivProd z.val), mem_univ _⟩)

end JointGeometry.Nash

namespace Specs.GEO13_D01_03

open JointGeometry.Nash

def NashInverse : Prop :=
  ∀ {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M → N) (x : M), IsNashMap f → HasInvertibleDifferentialAt f x →
    ∃ (U : Set (Euclidean n)) (V : Set (Euclidean m)),
      IsOpen U ∧ IsOpen V ∧ x.val ∈ U ∧ (f x).val ∈ V ∧
      ∃ e : (M ∩ U : Set (Euclidean n)) ≃ (N ∩ V : Set (Euclidean m)),
        IsNashDiffeomorphism e ∧
        ∀ y : (M ∩ U : Set (Euclidean n)), (e y).val = (f ⟨y.val, y.property.1⟩).val

def NashImplicit : Prop :=
  ∀ {p q : ℕ} {U : Set (Euclidean p × Euclidean q)}
    {F : Euclidean p × Euclidean q → Euclidean q}
    {a : Euclidean p} {b : Euclidean q} {B : Euclidean q ≃L[ℝ] Euclidean q},
    IsOpen U → (a, b) ∈ U → IsNashOnProduct F U → F (a, b) = 0 →
    HasFDerivAt (fun y => F (a, y)) (B : Euclidean q →L[ℝ] Euclidean q) b →
    ∃ (V : Set (Euclidean p)) (W : Set (Euclidean q)) (g : V → W),
      IsOpen V ∧ IsOpen W ∧ IsSemialgebraic V ∧ IsSemialgebraic W ∧
      ∃ (ha : a ∈ V) (hb : b ∈ W),
        V ×ˢ W ⊆ U ∧ IsNashMap g ∧ g ⟨a, ha⟩ = ⟨b, hb⟩ ∧
        ∀ (x : V) (y : W), F (x.val, y.val) = 0 ↔ y = g x

end Specs.GEO13_D01_03
