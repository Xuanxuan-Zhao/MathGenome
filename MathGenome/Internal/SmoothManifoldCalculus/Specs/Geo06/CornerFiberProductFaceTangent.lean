import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProduct
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ResolvedFaceOrientation

/-! Full tangent comparison at an actual resolved face of a corner fiber product. -/

namespace Specs.Geo06.CornerFiberProductFaceTangent

open Set
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerProductData
open _root_.SmoothManifolds.CornerOrientationData (faceInsertion)
open Specs.Geo06.CornerManifolds
open Specs.Geo06.CornerTransverseInverseImage
open Specs.Geo06.ResolvedCornerBoundary
open Specs.Geo06.CornerFiberProduct

universe u v w

/-- Basic deletion coordinates on the selected sheet and its base. -/
structure FaceChartAt {n : ℕ} {X : Type u} [TopologicalSpace X]
    (U : Set (CornerChart (n + 1) X)) (x : ResolvedFaceSpace U) where
  bulk : CornerChartAt U x.1
  index : Fin (n + 1)
  constrained : index.val < bulk.val.1.val
  face : CornerChartAt (resolvedAtlas ⊤ U) x
  count : face.val.1 = faceConstraintCount bulk.val.1
  source : face.val.2.source = faceSheet U bulk.val index univ
  coords : ∀ y ∈ face.val.2.source, (face.val.2 y).val = index.removeNth (bulk.val.2 y.1).val
  inverse : ∀ z ∈ face.val.2.target,
    (bulk.val.2 (faceProjection U (face.val.2.symm z))).val = index.insertNth 0 z.val

def FaceChartAtType := type_of% @FaceChartAt
def FaceChartAtValue : FaceChartAtType.{u} := @FaceChartAt

def faceChartAt_existsType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X]
    (U : Set (CornerChart (n + 1) X)) (x : ResolvedFaceSpace U),
    IsCornerAtlas ⊤ U → Nonempty (FaceChartAt U x)

def FaceChartAt.derivativeType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X]
    {U : Set (CornerChart (n + 1) X)} {x : ResolvedFaceSpace U} (A : FaceChartAt U x),
    (cornerChartDerivative A.face.val A.bulk.val (faceProjection U) x).toLinearMap =
      faceInsertion A.index

def FaceChartAt.linealityType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X]
    {U : Set (CornerChart (n + 1) X)} {x : ResolvedFaceSpace U} (A : FaceChartAt U x),
    Submodule.map (faceInsertion A.index) (modelLineality (A.face.val.2 x)) =
      modelLineality (A.bulk.val.2 x.1)

/-- The ordered pair of the actual derivatives of the pullback projections. -/
noncomputable def pairedProjectionDerivative {m n q : ℕ} {M : Type u} {N : Type v}
    {P : Type w} [TopologicalSpace M] [TopologicalSpace N] {f : M → P} {g : N → P}
    (z : fiberProduct f g) (e : CornerChart q (fiberProduct f g))
    (a : CornerChart m M) (b : CornerChart n N) :
    Euclidean q →ₗ[ℝ] (Euclidean m × Euclidean n) :=
  (cornerChartDerivative e a (fun x : fiberProduct f g => x.val.1) z).toLinearMap.prod
    (cornerChartDerivative e b (fun x : fiberProduct f g => x.val.2) z).toLinearMap

/-- The ordinary target coordinate derivative difference, with the first factor positive. -/
noncomputable def differenceDerivative {m n p : ℕ} {M : Type u} {N : Type v}
    {P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {f : M → P} {g : N → P} (z : fiberProduct f g)
    (a : CornerChart m M) (b : CornerChart n N) (d : ModelChart p .euclidean P) :
    (Euclidean m × Euclidean n) →ₗ[ℝ] Euclidean p :=
  (ordinaryChartDerivative a d f z.val.1).toLinearMap.comp (LinearMap.fst ℝ _ _) -
    (ordinaryChartDerivative b d g z.val.2).toLinearMap.comp (LinearMap.snd ℝ _ _)

def pairedProjectionDerivativeType := type_of% @pairedProjectionDerivative
noncomputable def pairedProjectionDerivativeValue :
    pairedProjectionDerivativeType.{u,v,w} := @pairedProjectionDerivative
def differenceDerivativeType := type_of% @differenceDerivative
noncomputable def differenceDerivativeValue :
    differenceDerivativeType.{u,v,w} := @differenceDerivative

/-- The inclusion and quotient give a short exact sequence in the selected charts. -/
def ProjectionExact {a b c : Type*} [AddCommGroup a] [Module ℝ a]
    [AddCommGroup b] [Module ℝ b] [AddCommGroup c] [Module ℝ c]
    (I : a →ₗ[ℝ] b) (L : b →ₗ[ℝ] c) : Prop :=
  Function.Injective I ∧ LinearMap.range I = LinearMap.ker L ∧ Function.Surjective L

/-- Comparison of the two exact sequences in deletion charts. The section
gives common lifts by composing with the ambient face insertion. -/
def HasFaceTangentComparison {p q r : ℕ} {F V : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup V] [Module ℝ V]
    (I : Euclidean (q + 1) →ₗ[ℝ] V) (G : Euclidean r →ₗ[ℝ] F)
    (L : V →ₗ[ℝ] Euclidean p) (L_F : F →ₗ[ℝ] Euclidean p)
    (D : F →ₗ[ℝ] V) (J : Euclidean r →ₗ[ℝ] Euclidean q)
    (j : Fin (q + 1)) (normal : V → ℝ) : Prop :=
  I.comp ((faceInsertion j).comp J) = D.comp G ∧
  L_F = L.comp D ∧ r = q ∧ Function.Bijective J ∧
  (∃ s : Euclidean p →ₗ[ℝ] F, L_F.comp s = LinearMap.id ∧
    L.comp (D.comp s) = LinearMap.id) ∧
  ∃ v : Euclidean (q + 1), v j < 0 ∧ normal (I v) < 0

def ProjectionExactType := type_of% @ProjectionExact
def ProjectionExactValue : ProjectionExactType := @ProjectionExact
def HasFaceTangentComparisonType := type_of% @HasFaceTangentComparison
def HasFaceTangentComparisonValue : HasFaceTangentComparisonType := @HasFaceTangentComparison

/-- Compare full tangents for a face in the left factor. The local exactness
hypotheses are imposed on the actual chart derivatives of both embedded products. -/
def left_face_tangentType : Prop :=
  ∀ {m n p q r : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold (m + 1) M) (T : CornerManifold n N)
    (R : SmoothManifold p .euclidean P) (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f →
    CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g →
    ∀ {C : ProductCoordinateFamily (m + 1) n}
      {C_F : ProductCoordinateFamily m n}
      (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
        (fiberProduct f g) (q + 1))
      (E_F : EmbeddedCornerSubset ⊤
        (cornerMaximalExtension (productAtlas C_F (resolvedAtlas ⊤ S.atlas) T.atlas))
        (fiberProduct (f ∘ faceProjection S.atlas) g) r)
      (H : fiberProduct (f ∘ faceProjection S.atlas) g → ResolvedFaceSpace E.manifold.atlas),
      CornerMapContDiffIn ⊤ E_F.manifold.atlas (resolvedAtlas ⊤ E.manifold.atlas) H →
      (∀ z, (faceProjection E.manifold.atlas (H z)).val = (faceProjection S.atlas z.val.1, z.val.2)) →
      ∀ (z : fiberProduct (f ∘ faceProjection S.atlas) g)
        (A : FaceChartAt S.atlas z.val.1) (B : FaceChartAt E.manifold.atlas (H z))
        (b : CornerChartAt T.atlas z.val.2) (e : CornerChartAt E_F.manifold.atlas z)
        (d : ModelChart p .euclidean P), d ∈ R.smoothStructure.val →
        f (H z).1.val.1 ∈ d.source →
        let I := pairedProjectionDerivative (H z).1 B.bulk.val A.bulk.val b.val
        let G := pairedProjectionDerivative z e.val A.face.val b.val
        let L := differenceDerivative (H z).1 A.bulk.val b.val d
        let L_F := differenceDerivative z A.face.val b.val d
        let D := LinearMap.prodMap (faceInsertion A.index) LinearMap.id
        let J := (cornerChartDerivative e.val B.face.val H z).toLinearMap
        ProjectionExact I L → ProjectionExact G L_F →
        HasFaceTangentComparison I G L L_F D J B.index (fun v => v.1 A.index)

/-- Compare full tangents for a face in the right factor. The local exactness
hypotheses are imposed on the actual chart derivatives of both embedded products. -/
def right_face_tangentType : Prop :=
  ∀ {m n p q r : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold m M) (T : CornerManifold (n + 1) N)
    (R : SmoothManifold p .euclidean P) (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f →
    CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g →
    ∀ {C : ProductCoordinateFamily m (n + 1)}
      {C_F : ProductCoordinateFamily m n}
      (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
        (fiberProduct f g) (q + 1))
      (E_F : EmbeddedCornerSubset ⊤
        (cornerMaximalExtension (productAtlas C_F S.atlas (resolvedAtlas ⊤ T.atlas)))
        (fiberProduct f (g ∘ faceProjection T.atlas)) r)
      (H : fiberProduct f (g ∘ faceProjection T.atlas) → ResolvedFaceSpace E.manifold.atlas),
      CornerMapContDiffIn ⊤ E_F.manifold.atlas (resolvedAtlas ⊤ E.manifold.atlas) H →
      (∀ z, (faceProjection E.manifold.atlas (H z)).val = (z.val.1, faceProjection T.atlas z.val.2)) →
      ∀ (z : fiberProduct f (g ∘ faceProjection T.atlas))
        (A : FaceChartAt T.atlas z.val.2) (B : FaceChartAt E.manifold.atlas (H z))
        (b : CornerChartAt S.atlas z.val.1) (e : CornerChartAt E_F.manifold.atlas z)
        (d : ModelChart p .euclidean P), d ∈ R.smoothStructure.val →
        f (H z).1.val.1 ∈ d.source →
        let I := pairedProjectionDerivative (H z).1 B.bulk.val b.val A.bulk.val
        let G := pairedProjectionDerivative z e.val b.val A.face.val
        let L := differenceDerivative (H z).1 b.val A.bulk.val d
        let L_F := differenceDerivative z b.val A.face.val d
        let D := LinearMap.prodMap LinearMap.id (faceInsertion A.index)
        let J := (cornerChartDerivative e.val B.face.val H z).toLinearMap
        ProjectionExact I L → ProjectionExact G L_F →
        HasFaceTangentComparison I G L L_F D J B.index (fun v => v.2 A.index)

end Specs.Geo06.CornerFiberProductFaceTangent
