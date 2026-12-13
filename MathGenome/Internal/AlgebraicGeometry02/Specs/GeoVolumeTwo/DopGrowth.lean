import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbertPolynomial
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace GeoVolumeTwo.DopGrowth
open Differential DOP01
variable {n : ℕ}
abbrev Exp (n : ℕ) := (Fin n → ℕ) × (Fin n → ℕ)
def wt (a : Exp n) : ℤ := ↑(total a.1 + total a.2)
abbrev step (n : ℕ) := weylStep n .total

def layer (n : ℕ) (i : ℤ) :=
  Submodule.span ℂ {P : Weyl n | ∃ a : Exp n, wt a = i ∧ P = pbw a}

/-- PBW gives the independent monomials. The direct complements give the
homogeneous bases, and addition of exponents is polynomial multiplication. -/
def gradedPolynomial (n : ℕ) : Prop :=
  (∃ b : Module.Basis (Exp n) ℂ (Weyl n), ∀ a, b a = pbw a) ∧
  (∀ i : ℤ, step n i = step n (i-1) ⊔ layer n i ∧
    Disjoint (step n (i-1)) (layer n i)) ∧
  ∀ a b : Exp n, pbw a * pbw b - pbw (a+b) ∈ step n (wt a + wt b - 1)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (Weyl n) M]
  [IsScalarTower ℂ (Weyl n) M]
def generated (n : ℕ) [Module (Weyl n) M] (V : Submodule ℂ M) (i : ℤ) :=
  Submodule.span ℂ {s : M | ∃ P ∈ step n i, ∃ v ∈ V, s = P • v}

abbrev Symbols (n : ℕ) := MvPolynomial (Letter n) ℂ

def symbol (a : Exp n) : Symbols n :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (Sum.elim a.1 a.2)) 1

/-- Homogeneous annihilator generators tested on every layer, in representatives. -/
def ann (n : ℕ) [Module (Weyl n) M] (F : ℤ → Submodule ℂ M) : Ideal (Symbols n) :=
  Ideal.span {p | ∃ (i : ℤ) (s : Finset (Exp n)) (c : Exp n → ℂ),
    (∀ a ∈ s, wt a = i) ∧ p = ∑ a ∈ s, c a • symbol a ∧
    ∀ j, ∀ v ∈ F j, (∑ a ∈ s, c a • pbw a) • v ∈ F (i+j-1)}

/-- The support of the finite graded module is V(ann). -/
def supportDim (n : ℕ) [Module (Weyl n) M] (F : ℤ → Submodule ℂ M) :=
  ringKrullDim (Symbols n ⧸ ann n F)

abbrev piece (F : ℤ → Submodule ℂ M) (j : ℤ) :=
  F j ⧸ (F (j-1)).comap (F j).subtype

/-- Degree i of (gr F)[t] is the direct sum of t^(i-j) gr_j F,
starting above any index b with F b = 0. -/
def extendedHilbert (F : ℤ → Submodule ℂ M) (b i : ℤ) :=
  ∑ j ∈ Finset.Ioc b i, Module.finrank ℂ (piece F j)

def growth (F : ℤ → Submodule ℂ M) (d : ℕ) : Prop :=
  (∀ i, Module.Finite ℂ (F i)) ∧
  (∀ b, F b = ⊥ → ∀ i, extendedHilbert F b i = Module.finrank ℂ (F i)) ∧
  ∃ P : Polynomial ℚ, 0 < P.leadingCoeff ∧ P.natDegree = d ∧
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → P.eval (i : ℚ) = (Module.finrank ℂ (F i) : ℚ)
end GeoVolumeTwo.DopGrowth

namespace Specs.GeoVolumeTwo.DopGrowth
open _root_.GeoVolumeTwo.Differential _root_.GeoVolumeTwo.DopGrowth
universe u
def graded : Prop := ∀ n, gradedPolynomial n

def embedding : Prop :=
  ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (Weyl n) M]
    [IsScalarTower ℂ (Weyl n) M] (V : Submodule ℂ M), Module.Finite ℂ V → V ≠ ⊥ →
    Submodule.span (Weyl n) (V : Set M) = ⊤ →
    WeylGood n .total M (generated n V) ∧
    ∀ i : ℕ, ∃ f : step n i →ₗ[ℂ] (generated n V i →ₗ[ℂ] generated n V (2*i)),
      Function.Injective f ∧ ∀ P v, (f P v).val = P.val • v.val

def bound : Prop :=
  ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module ℂ M] [Module (Weyl n) M]
    [IsScalarTower ℂ (Weyl n) M] [Nontrivial M] [Module.Finite (Weyl n) M],
    ∃ d : ℕ, n ≤ d ∧ d ≤ 2*n ∧
      ∀ F, WeylGood n .total M F → growth F d ∧ supportDim n F = d
end Specs.GeoVolumeTwo.DopGrowth
