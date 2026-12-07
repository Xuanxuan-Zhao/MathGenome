import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothSurfaceComponents
import Mathlib.Data.Fintype.BigOperators

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.RelativeProjectiveSpace (affineProj grading projectiveSpace)
open Specs.SchemeFoundations.SmoothSurfaceComponents
  (IntegralPartition OpenCoproduct PointComparison PointSequence pointBlowup)

universe u

namespace Specs.SchemeFoundations.ProjectiveSurfaceComponents

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev polynomialModel (k : Type u) [Field k] (n : ℕ) := affineProj (CommRingCat.of k) n

/-- An embedding of coordinates realizes the smaller projective space as the
homogeneous quotient by the variables outside the block. -/
def CoordinateBlockStatement : Prop :=
  ∀ (k : Type u) [Field k] {m n : ℕ} (b : Fin (m + 1) ↪ Fin (n + 1)),
    ∃ (q : grading k n →+*ᵍ grading k m)
      (hq : HomogeneousIdeal.irrelevant (grading k m) ≤
        (HomogeneousIdeal.irrelevant (grading k n)).map q),
      Function.Surjective q ∧
      (∀ j, q (X (b j)) = X j) ∧
      RingHom.ker q.toRingHom =
        Ideal.span (X '' (Set.range b)ᶜ : Set (MvPolynomial (Fin (n + 1)) k)) ∧
      IsClosedImmersion (Proj.map q hq) ∧
      Proj.map q hq ≫ (polynomialModel k n).hom = (polynomialModel k m).hom

/-- The actual inclusions of the projective components give a coproduct over the field. -/
def ProjectiveComponentsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f], ClassicallyProjective f →
    (∀ C : irreducibleComponents X, topologicalKrullDim ↥C.1 = 2) →
    Finite (irreducibleComponents X) ∧
    ∃ U : irreducibleComponents X → X.Opens,
      (∀ C, (U C : Set X) = C.1) ∧ IntegralPartition U ∧
      (∀ C, Smooth ((U C).ι ≫ f) ∧ ClassicallyProjective ((U C).ι ≫ f)) ∧
      OpenCoproduct U f

/-- Given a finite nonempty family of embeddings, the coproduct embeds in the
projective space with one coordinate for each coordinate of each summand. -/
def CoproductEmbeddingStatement : Prop :=
  ∀ {k : Type u} [Field k] {ι : Type u} [Fintype ι] [Nonempty ι]
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Spec (.of k)) (n : ι → ℕ)
    (e : ∀ i, X i ⟶ (projectiveSpace (Spec (.of k)) (n i)).left),
    (∀ i, IsClosedImmersion (e i)) →
    (∀ i, e i ≫ (projectiveSpace (Spec (.of k)) (n i)).hom = f i) →
    ∃ N : ℕ, N + 1 = ∑ i, (n i + 1) ∧
      ∃ j : (∐ X) ⟶ (projectiveSpace (Spec (.of k)) N).left,
        IsClosedImmersion j ∧ j ≫ (projectiveSpace (Spec (.of k)) N).hom = Sigma.desc f

/-- Smoothness and classical projectivity for the induced map on the scheme coproduct.
The empty family is included. -/
def CoproductSurfaceStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {ι : Type u} [Finite ι]
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Spec (.of k)),
    (∀ i, Smooth (f i)) → (∀ i, ClassicallyProjective (f i)) →
    (∀ i, IsIntegral (X i)) → (∀ i, topologicalKrullDim (X i) = 2) →
    Smooth (Sigma.desc f) ∧ ClassicallyProjective (Sigma.desc f) ∧
      IntegralPartition (fun i => (Sigma.ι X i).opensRange) ∧
      OpenCoproduct (fun i => (Sigma.ι X i).opensRange) (Sigma.desc f) ∧
      (∀ i, ∃ e : X i ≅ (Sigma.ι X i).opensRange.toScheme,
        e.hom ≫ (Sigma.ι X i).opensRange.ι = Sigma.ι X i ∧
        e.hom ≫ (Sigma.ι X i).opensRange.ι ≫ Sigma.desc f = f i)

/-- The actual point blowup and every finite tower on the coproduct restrict to
the component comparisons, including the exceptional ideals at each stage. -/
def CoproductBlowupsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {ι : Type u} [Finite ι]
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Spec (.of k)),
    (∀ i, Smooth (f i)) → (∀ i, ClassicallyProjective (f i)) →
    (∀ i, IsIntegral (X i)) → (∀ i, topologicalKrullDim (X i) = 2) →
    let U : ι → (∐ X).Opens := fun i => (Sigma.ι X i).opensRange
    (∀ p : (∐ X : Scheme), ∀ hp : IsClosed ({p} : Set (∐ X : Scheme)),
      PointComparison U p hp ∧
      OpenCoproduct (fun i => (pointBlowup p).hom ⁻¹ᵁ U i)
        ((pointBlowup p).hom ≫ Sigma.desc f)) ∧
    (∀ {Z : Scheme.{u}} (s : PointSequence (∐ X) Z),
      s.Componentwise U ∧ IntegralPartition (fun i => s.map ⁻¹ᵁ U i) ∧
      OpenCoproduct (fun i => s.map ⁻¹ᵁ U i) (s.map ≫ Sigma.desc f) ∧
      ∀ i, IsDominant (s.map ∣_ U i))

end

end Specs.SchemeFoundations.ProjectiveSurfaceComponents
