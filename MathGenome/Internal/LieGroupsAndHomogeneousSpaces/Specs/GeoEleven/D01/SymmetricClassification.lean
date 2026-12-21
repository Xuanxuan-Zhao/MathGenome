import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricTypeTopology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricDuality

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SymmetricClassification

open CurvatureDefs EffectiveSymmetricAlgebra GlobalSymmetryDefs HolonomyDefs
  LengthDistance ProductCurvature RiemannianDefs SymmetricProduct D01.SymmetricTypeSigns
open _root_.GeoEleven (RiemannianMetricData)


/-- A symmetric realization of the dual at the chosen point, with curvature
and metric compared by the same tangent identification. Its effective algebra
is identified with the sign-changed algebra. -/
def RealizesDual.{u,v} (A : Geometry.{u,v}) (p : A.Space) (c : ℝ)
    (dual : Model (-A.curvature.val p) (fun x y ↦ A.metric.inner p x y)) : Prop :=
  let V := TangentSpace 𝓘(ℝ, A.Model) p
  letI := dual.lieRing
  letI := dual.lieAlgebra
  ∃ (B : Geometry.{0,0}) (o : B.Space)
    (t : V ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, B.Model) o),
    SimplyConnectedSpace B.Space ∧ completeDef B.metric ∧
    IsGloballySymmetricValue B.metric ∧ B.Parallel ∧ ¬ IsFlatValue B.curvature ∧
    HolonomyIrreducibleAtValue B.metric B.connection B.leviCivita o ∧
    (∀ x y, B.metric.inner o (t x) (t y) = A.metric.inner p x y) ∧
    (∀ x y z, B.curvature.val o (t x) (t y) (t z) = t (-(A.curvature.val p x y z))) ∧
    (∀ q x y, ricciValue B.curvature q x y = -c * B.metric.inner q x y) ∧
    (∀ q, ∃ D : Model (B.curvature.val q) (fun x y ↦ B.metric.inner q x y),
      PointwiseSigns B.metric B.curvature q (-c) D) ∧
    ∃ D : Model (B.curvature.val o) (fun x y ↦ B.metric.inner o x y),
      letI := D.lieRing
      letI := D.lieAlgebra
      ∃ e : (dual.isotropy × V) ≃ₗ⁅ℝ⁆ (D.isotropy × TangentSpace 𝓘(ℝ, B.Model) o),
        (∀ a, (e a).2 = t a.2) ∧
        (∀ a x, (e a).1.val (t x) = t (a.1.val x)) ∧
        (∀ a, e (dual.involution a) = D.involution (e a))

/-- The global Ricci scalar determines the type, the curvature signs and the
topology. At every point the same isotropy and inner product define the dual
model. The bracket formula for the negated curvature keeps the isotropy
commutator and mixed action and negates the bracket on the negative eigenspace. -/
def HasClassification.{u,v} (A : Geometry.{u,v}) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧
    (∀ q x y, ricciValue A.curvature q x y = c * A.metric.inner q x y) ∧
    (0 < c → CompactSpace A.Space) ∧
    (c < 0 → ∀ q : A.Space,
      let I := 𝓘(ℝ, A.Model)
      letI fiberNorm := Manifolds.tangentNormedAddCommGroupValue I q
      letI := Manifolds.tangentNormedSpaceValue I q
      letI := fiberNorm.toMetricSpace.toUniformSpace.toTopologicalSpace
      letI := chartedSpaceSelf (TangentSpace I q)
      Nonempty (TangentSpace I q ≃ₘ⟮𝓘(ℝ, TangentSpace I q), I⟯ A.Space)) ∧
    ∀ p : A.Space,
      ∃ (original : Model (A.curvature.val p) (fun x y ↦ A.metric.inner p x y))
        (dual : Model (-A.curvature.val p) (fun x y ↦ A.metric.inner p x y)),
        PointwiseSigns A.metric A.curvature p c original ∧
        dual.isotropy = original.isotropy ∧ RealizesDual A p c dual

/-- The isometric finite product with its Euclidean factor and classified
nonflat irreducible symmetric factors. -/
def classificationType.{u,v} : Prop :=
  ∀ {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)),
    IsGloballySymmetricValue g →
    ∃ (P F : Geometry.{u,0}) (as : List Geometry.{u,0})
      (f : P.Space ≃ₘ^∞⟮𝓘(ℝ, P.Model), 𝓘(ℝ, E)⟯ M),
      Factors P (F :: as) ∧ IsEuclidean F ∧
      (∀ A ∈ as, IsNonflatFactor A ∧ HasClassification A) ∧
      pullbackTangentFormValue f g.inner = P.metric.inner

/-- The same classification for a symmetric metric presented in half-space
charts, with the product isometry in the original manifold structure. -/
def classificationHalfSpaceType.{u} : Prop :=
  ∀ {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) (𝓡∂ n)),
    IsGloballySymmetricValue g →
    ∃ (P F : Geometry.{u,0}) (as : List Geometry.{u,0})
      (f : P.Space ≃ₘ^∞⟮𝓘(ℝ, P.Model), 𝓡∂ n⟯ M),
      Factors P (F :: as) ∧ IsEuclidean F ∧
      (∀ A ∈ as, IsNonflatFactor A ∧ HasClassification A) ∧
      pullbackTangentFormValue f g.inner = P.metric.inner

end Specs.GeoEleven.SymmetricClassification
