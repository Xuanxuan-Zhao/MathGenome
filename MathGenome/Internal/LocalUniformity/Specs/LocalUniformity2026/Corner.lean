import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms

namespace LocalUniformity.CornerSpec

universe u v

open scoped BigOperators

/-- The top vertex is omitted. Reflection in all cube directions exchanges it with zero. -/
abbrev KnownVertex (s : ℕ) := {w : CubeVertex s // w ≠ Finset.univ}

/-- The Boolean monomial with support `a`, evaluated on a group-valued face. -/
def face {s : ℕ} {G : Type v} [One G] (a : CubeVertex s) (g : G)
    (w : CubeVertex s) : G := if a ⊆ w then g else 1

/-- Exponential coordinates of the Boolean-face Lie algebra. -/
def BooleanLogCube {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (X : FilteredNilmanifold N k) (z : CubeVertex s → N.Algebra) : Prop :=
  ∃ a : CubeVertex s → N.Algebra,
    (∀ w, a w ∈ X.lieLayer w.card) ∧
    ∀ w, z w = ∑ j ∈ w.powerset, a j

def IsGroupCube {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (X : FilteredNilmanifold N k) (g : CubeVertex s → N.G) : Prop :=
  BooleanLogCube X (fun w => N.log (g w))

def productLattice (s : ℕ) {G : Type v} [Group G] (Γ : Subgroup G) :
    Subgroup (CubeVertex s → G) := Subgroup.pi Set.univ (fun _ => Γ)

def algebraStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k s : ℕ) (X : FilteredNilmanifold N k),
    ∃ C : Subgroup (CubeVertex s → N.G),
      (∀ g, g ∈ C ↔ IsGroupCube X g) ∧
      IsRationalSubgroup (productLattice s X.lattice) C ∧
      (∀ (p : X.AdaptedPolynomial) (n : ℝ) (h : Fin s → ℝ),
        (fun w => FilteredNilmanifold.AdaptedPolynomial.eval X p (n + ∑ i ∈ w, h i)) ∈ C) ∧
      (∀ g ∈ C, (fun w => g (Finset.univ \ w)) ∈ C)

def evalWord {s : ℕ} {G : Type v} [Group G]
    (word : List (KnownVertex s × Bool)) (g : KnownVertex s → G) : G :=
  (word.map fun (w, inverse) => if inverse then (g w)⁻¹ else g w).prod

def wordStatement : Prop :=
  ∀ k s : ℕ, k < s → ∃ word : List (KnownVertex s × Bool),
    (∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N k)
      (g : CubeVertex s → N.G), IsGroupCube X g →
      g Finset.univ = evalWord word (fun w => g w)) ∧
    ∀ (G : Type v) [Group G] (Γ : Subgroup G) (g : KnownVertex s → G),
      (∀ w, g w ∈ Γ) → evalWord word g ∈ Γ

def knownCorners {N : NilpotentLieGroup.{u,v}} {k s : ℕ} {X : FilteredNilmanifold N k}
    (g : CubeVertex s → N.G) (w : KnownVertex s) : X.Quotient := QuotientGroup.mk (g w)

def CubeImage {N : NilpotentLieGroup.{u,v}} {k s : ℕ} (X : FilteredNilmanifold N k) :=
  {a : KnownVertex s → X.Quotient // ∃ g, IsGroupCube X g ∧ knownCorners g = a}

def completionStatement : Prop :=
  ∀ k s : ℕ, k < s → ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N k)
      (d M : ℕ) (B : AdaptedIntegralBasis X d),
      1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∃ fill : CubeImage (s := s) X → X.Quotient,
        (∀ g (hg : IsGroupCube X g),
          fill ⟨knownCorners g, ⟨g, hg, rfl⟩⟩ = QuotientGroup.mk (g Finset.univ)) ∧
        ∀ (a b : CubeImage (s := s) X) (ξ : ℝ), 0 ≤ ξ →
          (∀ w, B.quotientDistance (a.val w) (b.val w) ≤ ξ) →
          B.quotientDistance (fill a) (fill b) ≤
            (RationalOpsSpec.iteratedBudget d M C : ℝ) * ξ

def tensorStatement : Prop :=
  ∀ k s : ℕ, k < s → ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N k)
      (d M : ℕ) (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ) (ζ : ℝ),
      1 ≤ M → ChartSpec.RationalBasis B.basis M →
      (∀ x, ‖F x‖ ≤ 1) → (∀ x y, ‖F x - F y‖ ≤ M * B.quotientDistance x y) →
      0 < ζ → ζ < 1 → ζ⁻¹ ≤ M →
      ∃ (T : ℕ) (c : Fin T → ℂ) (φ : Fin T → KnownVertex s → X.Quotient → ℂ),
        T ≤ RationalOpsSpec.iteratedBudget d M C ∧
        (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i w x, ‖φ i w x‖ ≤ 1) ∧
        ∀ g, IsGroupCube X g →
          ‖F (QuotientGroup.mk (g Finset.univ)) -
            ∑ i, c i * ∏ w, φ i w (knownCorners g w)‖ ≤ ζ

end LocalUniformity.CornerSpec
