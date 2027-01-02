import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Isotopy

noncomputable section
open scoped Manifold ContDiff Topology
open JointTopology.HandleData Set
namespace IndexGeometry.TOP08.Surgery.Framed
open Geometry Rounding

variable {M : Space} {p q : ℕ}

/-- Use the standard smooth disk product, including its rim. The compact
track lies in the interior, hence away from the old boundary. -/
def Track (A B : Datum M p q) (H : unitInterval × Foot p q → M) : Prop :=
  (∀ z, H (0,z) = A.a z) ∧ (∀ z, H (1,z) = B.a z) ∧
  range H ⊆ M.model.interior M ∧
  ∃ L : SmoothManifolds.SmoothManifold (p+(q+1)) .halfSpace (Foot p q),
    (∀ z, matchesAt (ambient (fun w : Foot p q => (w.1.val,w.2.val)))
      (charts L) id z) ∧ JointTopology.IsEmbeddingIsotopy L M.presentation H

/-- Carry the prescribed rounding data along with the attaching map.
Both end diagrams refer to the same trace diffeomorphism. -/
def transportType : Prop :=
  ∀ {M : Space} {p q : ℕ} (A B : Datum M p q) (H : unitInterval × Foot p q → M),
    Track A B H → ∀ (G : Germs A) (P : Presentation A G),
    ∃ (J : Germs B) (Q : Presentation B J) (F : Diffeo P.W Q.W) (f : Diffeo P.N Q.N),
      (∀ x, F (bottom G P x) = bottom J Q x) ∧
      (∀ y, F (topEnd G P y) = topEnd J Q (f y)) ∧
      ∀ z, F (P.body (block A z)) = Q.body (block B z)

abbrev E (q : ℕ) := V (q+1)
abbrev Orth (q : ℕ) := E q ≃ₗᵢ[ℝ] E q

/-- Use the first orthonormal frame as coordinates on the metric normal
bundle. A smooth lift of this frame is taken modulo the tangent plane.
The lift need not be orthogonal in any ambient metric. -/
structure BasedFrame (M : Space) (p q : ℕ) where
  dim : M.dim = p+(q+1)
  i : S p → M
  inside : range i ⊆ M.model.interior M
  emb : Topology.IsEmbedding i
  smooth : ContMDiff 𝓘(ℝ,V p) M.model ∞ i
  lift : ∀ x, E q →ₗ[ℝ] GEO12.Tangent M (i x)
  regular : ∀ v : E q, ContMDiff 𝓘(ℝ,V p) (M.model.prod 𝓘(ℝ, Fin M.dim → ℝ)) ∞
    (fun x => (⟨i x,lift x v⟩ : TangentBundle M.model M))
  full : ∀ x, Function.Bijective (fun z : V p × E q =>
    mfderiv 𝓘(ℝ,V p) M.model i x z.1 + lift x z.2)

def rotate (R : S p → Orth q) (z : Foot p q) : Foot p q :=
  (z.1, ⟨R z.1 z.2.val, by rw [LinearIsometryEquiv.norm_map]; exact z.2.property⟩)

/-- The vertical derivative is prescribed in the actual normal quotient. -/
def realizes (C : BasedFrame M p q) (A : Datum M p q) (r : ℝ) : Prop :=
  ∃ h : core A = C.i, ∀ x v,
    diskDerivative A x v = (corePlane A x).mkQ
      (r • (congrArg (fun f : S p → M => GEO12.Tangent M (f x)) h.symm ▸ C.lift x v))

/-- The second frame and the continuous deformation are written relative
to the first. One chart suffices for every sufficiently small radius. -/
def framingType : Prop :=
  ∀ {M : Space} {p q : ℕ} (C : BasedFrame M p q) (R : S p → Orth q),
    (∀ v, ContMDiff 𝓘(ℝ,V p) 𝓘(ℝ,E q) ∞ (fun x => R x v)) →
    (∃ U : unitInterval × S p → Orth q, (∀ v, Continuous (fun z => U z v)) ∧
      (∀ x v, U (0,x) v = v) ∧ (∀ x, U (1,x) = R x)) →
    ∃ (T : S p × E q → M) (b : ℝ), 0 < b ∧ ∀ r ∈ Ioo 0 b,
      ∃ (A B : Datum M p q) (H : unitInterval × Foot p q → M),
        realizes C A r ∧ (∀ z, A.a z = T (z.1,r • z.2.val)) ∧
        (∀ z, B.a z = A.a (rotate R z)) ∧ Track A B H ∧
        ∀ t x, H (t,x,center q) = C.i x

end IndexGeometry.TOP08.Surgery.Framed
