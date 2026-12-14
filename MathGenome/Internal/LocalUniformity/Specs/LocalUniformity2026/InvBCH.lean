import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.BchPolynomial

open scoped Manifold ContDiff

namespace LocalUniformity.InvBCHSpec

open BchPolynomialSpec

universe u v

/-- A Lie bracket on the given real normed space. Its linearity and Lie identities
use the addition and scalar multiplication of that same normed space. -/
class RealLieBracket (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends Bracket E E where
  add_lie : ∀ x y z : E, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  lie_add : ∀ x y z : E, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  lie_self : ∀ x : E, ⁅x, x⁆ = 0
  leibniz_lie : ∀ x y z : E, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆
  lie_smul : ∀ (r : ℝ) (x y : E), ⁅x, r • y⁆ = r • ⁅x, y⁆

instance {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [h : RealLieBracket E] :
    LieRing E where
  toAddCommGroup := inferInstance
  toBracket := h.toBracket
  add_lie := h.add_lie
  lie_add := h.lie_add
  lie_self := h.lie_self
  leibniz_lie := h.leibniz_lie

instance {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [h : RealLieBracket E] :
    LieAlgebra ℝ E where
  toModule := NormedSpace.toModule
  lie_smul := h.lie_smul

/-- The BCH multiplication is smooth in the linear coordinates. -/
def smoothStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RealLieBracket E] (s : ℕ),
    ContDiff ℝ ∞ (fun p : E × E => lawValue s p.1 p.2)

/-- The BCH group uses the ordinary vector-space manifold, with identity zero and inverse
given by negation. The hypothesis allows any valid cutoff, including zero in dimension zero. -/
def groupStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [RealLieBracket E] (s : ℕ),
    LieModule.lowerCentralSeries ℝ E E s = ⊥ →
    ∃ g : Group E, letI := g
      LieGroup (𝓘(ℝ, E)) ∞ E ∧
      (∀ x y : E, x * y = lawValue s x y) ∧ (1 : E) = 0 ∧
      (∀ x : E, x⁻¹ = -x)

/-- Realization in the shared Lie group interface. The global log coordinates are inverse
to the exponential of the input algebra under its identification with the tangent algebra.
The identification is the differential of the coordinate map at zero. -/
def realizationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [RealLieBracket E] (s : ℕ),
    LieModule.lowerCentralSeries ℝ E E s = ⊥ →
    ∃ (N : NilpotentLieGroup.{u,u}) (e : E ≃ N.G) (a : E ≃ₗ⁅ℝ⁆ N.Algebra),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, N.Model) ∞ e ∧
      ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, E) ∞ e.symm ∧
      (∀ x y : E, e (lawValue s x y) = e x * e y) ∧
      e 0 = 1 ∧
      (∀ x : E, e (-x) = (e x)⁻¹) ∧
      (∀ x : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, N.Model) e 0 x = a x) ∧
      (∀ x : E, N.exp (a x) = e x) ∧
      (∀ g : N.G, N.log g = a (e.symm g))

/-- In linear coordinates a Lie map induces the smooth group map with the same formula,
also when the source and target have different cutoffs. -/
def naturalityStatement : Prop :=
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [RealLieBracket E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [RealLieBracket F] (s t : ℕ),
    LieModule.lowerCentralSeries ℝ E E s = ⊥ →
    LieModule.lowerCentralSeries ℝ F F t = ⊥ →
    ∀ f : E →ₗ⁅ℝ⁆ F, ContDiff ℝ ∞ f ∧
      ∀ x y : E, f (lawValue s x y) = lawValue t (f x) (f y)

end LocalUniformity.InvBCHSpec
