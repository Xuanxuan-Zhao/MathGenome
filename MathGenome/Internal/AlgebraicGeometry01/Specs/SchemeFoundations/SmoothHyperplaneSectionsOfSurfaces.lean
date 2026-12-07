import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The smooth effective Cartier sections in GEO-01 SUR-A01. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry BigOperators

universe u

namespace Specs.SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces

open RelativeProjectiveSpace (PolynomialPieces affineProj grading)
open ProjTwistingLine (TwistingData LocalDegreeOne standardOpen chartRatio twisting)
open _root_.SchemeFoundations.DivisorSpecs (CartierDiv HasEquation IsEffectiveCartier associatedModule)
open MvPolynomial (C X)

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Base (k : Type u) [Field k] := Spec (CommRingCat.of k)

abbrev baseOpen (k : Type u) [Field k] : (Base k).affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

/-- Substitute `a_j T` for the homogeneous coefficient coordinate `Y_j`. -/
def coefficientEvaluation {k : Type u} [Field k] {n : ℕ} (a : Fin (n + 1) → k) :
    grading k n →+*ᵍ MvPolynomial.homogeneousSubmodule Unit k :=
  ⟨MvPolynomial.eval₂Hom C (fun j ↦ C (a j) * X ()),
    fun {m p} hp ↦ by
      change (MvPolynomial.eval₂ C (fun j ↦ C (a j) * X ()) p).IsHomogeneous m
      simpa only [one_mul] using
        (show p.IsHomogeneous m from hp).eval₂ C _ (MvPolynomial.isHomogeneous_C _)
          (fun j ↦ MvPolynomial.isHomogeneous_C_mul_X (a j) ())⟩

/-- A point of the dual projective space represented by a nonzero coefficient vector. -/
def coefficientPoint {k : Type u} [Field k] {n : ℕ} (a : Fin (n + 1) → k) (ha : a ≠ 0) :
    ProjectiveSpectrum (grading k n) where
  asHomogeneousIdeal := (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule Unit k)).comap
    (coefficientEvaluation a)
  isPrime := (inferInstance : (⊥ : Ideal (MvPolynomial Unit k)).IsPrime).comap
    (coefficientEvaluation a)
  not_irrelevant_le := by
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    intro h
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem (grading k n) Nat.one_pos
      (MvPolynomial.isHomogeneous_X k j))
    change MvPolynomial.eval₂Hom C (fun l ↦ C (a l) * X ()) (X j) ∈
      (⊥ : Ideal (MvPolynomial Unit k)) at hm
    rw [MvPolynomial.eval₂Hom_X'] at hm
    exact (mul_ne_zero (fun hz ↦ hj (MvPolynomial.C_injective _ _ (hz.trans (map_zero C).symm)))
      (MvPolynomial.X_ne_zero (R := k) ())) (Ideal.mem_bot.mp hm)

variable {k : Type u} [Field k] {n : ℕ}

abbrev projectiveOver (P : PolynomialPieces (Base k) n) : Over (Base k) :=
  RelativeProj.relativeProj (Base k) P.algebra

/-- The degree-one element of the polynomial sheaf over the entire field base. -/
def linearForm (P : PolynomialPieces (Base k) n) (a : Fin (n + 1) → k) :
    LocalDegreeOne P.algebra (baseOpen k) :=
  ⟨∑ j, C ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (a j)) * X j,
    Submodule.sum_mem _ (fun j _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ j)⟩

/-- The coordinate `X_j` in the degree-one part of the polynomial sheaf. -/
def coordinate (P : PolynomialPieces (Base k) n) (j : Fin (n + 1)) :
    LocalDegreeOne P.algebra (baseOpen k) :=
  ⟨X j, MvPolynomial.isHomogeneous_X _ j⟩

variable {P : PolynomialPieces (Base k) n}

/-- The chart of the ambient projective space carrying the P07 frame `X_j`. -/
abbrev ambientChart (G : RelativeProj.Gluing P.algebra (projectiveOver P))
    (j : Fin (n + 1)) : (projectiveOver P).left.Opens :=
  standardOpen G (baseOpen k) (coordinate P j)

/-- The pullback to an affine subopen of the ratio of the degree-one form by the frame. -/
def hyperplaneEquation (G : RelativeProj.Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} (i : Y ⟶ (projectiveOver P).left)
    (a : Fin (n + 1) → k) (j : Fin (n + 1))
    (U : Y.affineOpens) (h : U.1 ≤ i ⁻¹ᵁ ambientChart G j) : Γ(Y, U.1) :=
  i.appLE (ambientChart G j) U.1 h (chartRatio G (baseOpen k) (coordinate P j) (linearForm P a))

/-- Chartwise identification of the ideal sheaf of the zero scheme and the Cartier
equations of its divisor with the coefficients of the restricted P07 section. -/
def IsHyperplaneSection (G : RelativeProj.Gluing P.algebra (projectiveOver P))
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ (projectiveOver P).left)
    (a : Fin (n + 1) → k) (I : Y.IdealSheafData) (D : CartierDiv Y) : Prop :=
  ∀ (j : Fin (n + 1)) (U : Y.affineOpens) [Nonempty U.1]
    (h : U.1 ≤ i ⁻¹ᵁ ambientChart G j),
      let s := hyperplaneEquation G i a j U h
      I.ideal U = Ideal.span {s} ∧
      ∃ hs : Y.germToFunctionField U.1 s ≠ 0,
        HasEquation D U.1 (Units.mk0 (Y.germToFunctionField U.1 s) hs)

/-- A nonempty open of the dual projective space gives smooth nonempty
degree-one Cartier sections of a smooth integral projective surface. -/
def SmoothHyperplaneSections : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ),
    ∃ (h : Nonempty (PolynomialPieces (Base k) n)),
      let P := Classical.choice h
      ∃ (G : RelativeProj.Gluing P.algebra (projectiveOver P)),
        ProjTwistingLine.gluingModel P.algebra = some G ∧
        Nonempty (TwistingData G (twisting (Base k) P.algebra)) ∧
        (⨆ j, ambientChart G j) = ⊤ ∧
        ∀ (Y : Scheme.{u}) [IsIntegral Y] (i : Y ⟶ (projectiveOver P).left)
          [IsClosedImmersion i] [Smooth (i ≫ (projectiveOver P).hom)],
          topologicalKrullDim Y = (2 : WithBot ℕ∞) →
          ∃ O : (Proj (grading k n)).Opens, Nonempty O ∧
            ∀ (a : Fin (n + 1) → k) (ha : a ≠ 0), coefficientPoint a ha ∈ O →
              ∃ (I : Y.IdealSheafData) (D : CartierDiv Y),
                IsHyperplaneSection G i a I D ∧ IsEffectiveCartier I ∧
                Nonempty I.subscheme ∧
                Smooth (I.subschemeι ≫ i ≫ (projectiveOver P).hom) ∧
                topologicalKrullDim I.subscheme = (1 : WithBot ℕ∞) ∧
                Nonempty (associatedModule D ≅
                  (Scheme.Modules.pullback i).obj (twisting (Base k) P.algebra))

end

end Specs.SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces
