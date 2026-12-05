import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ResolvedCornerBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation

/-! The signed and outward-first orientations for GEO-06 D01.02. -/
set_option autoImplicit false

noncomputable section

namespace Specs.Geo06.ResolvedFaceOrientation

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerProductData
  _root_.SmoothManifolds.CornerOrientationData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.OrientationProductData
open Specs.Geo06.CornerManifolds (CornerChartAt tangentFiber CornerMapContDiffIn)
open Set

universe u

/-- The chart evaluation on the full tangent space, built from the actual
ambient derivatives of the corner transitions. -/
def IsCornerTangentCoordinates {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (p : M) (c : CornerChartAt S.atlas p)
    (E : tangentFiber S.atlas p ≃ₗ[ℝ] Euclidean n) : Prop :=
  ∀ v, E v = v.val c

/-- A ray field is continuous when each coordinate determinant ray has a
locally constant sign. This uses the discrete topology of the two oriented rays
in the local determinant-line trivializations, including in degree zero. -/
def CornerDeterminantOrientation {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) :=
  {r : ∀ p : M, Module.Ray ℝ (⋀[ℝ]^n (tangentFiber S.atlas p)) //
    ∀ c : CornerChart n M, ∀ hc : c ∈ S.atlas,
      ∃ s : c.2.source → Bool, IsLocallyConstant s ∧
        ∀ p : c.2.source, ∀ E : tangentFiber S.atlas p.val ≃ₗ[ℝ] Euclidean n,
          IsCornerTangentCoordinates S p.val ⟨c, hc, p.property⟩ E →
          IsPositive (Module.Ray.map (determinantMap n E) (r p.val))
            (signValue (s p) • coordinateVolume n)}

def CornerDeterminantOrientationType := type_of% @CornerDeterminantOrientation
def CornerDeterminantOrientationValue : CornerDeterminantOrientationType.{u} :=
  @CornerDeterminantOrientation

/-- The signs in the maximal corner atlas are equivalent to continuous
positive rays in the top exterior power of the full corner tangent space. -/
def determinant_orientation_equivType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold n M),
    ∃ e : CornerOrientation S ≃ CornerDeterminantOrientation S,
      ∀ (o : CornerOrientation S) (c : CornerChart n M) (hc : c ∈ S.atlas)
        (p : c.2.source) (E : tangentFiber S.atlas p.val ≃ₗ[ℝ] Euclidean n),
        IsCornerTangentCoordinates S p.val ⟨c, hc, p.property⟩ E →
        IsPositive (Module.Ray.map (determinantMap n E) ((e o).val p.val))
          (signValue (o.sign c hc p) • coordinateVolume n)

/-- The orientation of the actual smooth resolved boundary is canonical. The
positive ray on each sheet is the outward-first ray for every representative
with negative normal coordinate. -/
def resolved_orientationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} (o : CornerOrientation S),
    ∃ T : CornerManifold n (Specs.Geo06.ResolvedCornerBoundary.ResolvedFaceSpace S.atlas),
      ∃! b : CornerOrientation T, IsResolvedOrientation o b ∧
        ∀ (c : CornerChart (n + 1) M) (hc : c ∈ S.atlas)
          (i : Fin (n + 1)) (_hi : i.val < c.1.val)
          (e : CornerChart n (ResolvedFaceSpace S)) (he : e ∈ T.atlas),
          e.1 = faceConstraintCount c.1 → e.2.source = faceSheet S c i univ →
          (∀ q ∈ e.2.source, (e.2 q).val = i.removeNth ((c.2 q.1).val)) →
          ∀ (q : e.2.source) (hp : q.val.1 ∈ c.2.source)
            (r : Module.Ray ℝ (⋀[ℝ]^(n + 1) (Euclidean (n + 1))))
            (s : Module.Ray ℝ (⋀[ℝ]^n (Euclidean n))),
            IsPositive r (signValue (o.sign c hc ⟨q.val.1, hp⟩) • coordinateVolume (n + 1)) →
            IsPositive s (signValue (b.sign e he q) • coordinateVolume n) →
            ∀ v : Euclidean (n + 1), v i < 0 → ∀ η : ⋀[ℝ]^n (Euclidean n),
              IsPositive s η ↔
                IsPositive r (Specs.Geo06.OutwardFirstOrientation.normalWedgeValue
                  (faceInsertion i) v η)

abbrev normal_half_lineType := _root_.Specs.SmoothManifolds.Corners.FaceOrientations.normal_half_lineType
abbrev normal_quotient_transportType :=
  _root_.Specs.SmoothManifolds.Corners.FaceOrientations.normal_quotient_transportType

/-- For two coordinate labels of the same local face, the actual overlap
differential induces a normal quotient map preserving the two half-lines. -/
def face_transition_normal_quotientType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (c d : CornerChart n M)
    (_hc : c ∈ S.atlas) (_hd : d ∈ S.atlas) (p : M)
    (_hp : p ∈ c.2.source) (_hq : p ∈ d.2.source)
    (H : OrthantExtension (c.2.symm.trans d.2).source (c.2.symm.trans d.2) (c.2 p))
    (i : activeCoordinates (c.2 p)) (j : activeCoordinates (d.2 p)),
    chartFaceGerm c p i.val = chartFaceGerm d p j.val →
    ∃ Q : FaceNormalLine i.val ≃ₗ[ℝ] FaceNormalLine j.val,
      (∀ v, Q (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (fderiv ℝ H.map (c.2 p).val v)) ∧
      Q '' coordinateOutwardRay i.val = coordinateOutwardRay j.val ∧
      Q '' coordinateInwardRay i.val = coordinateInwardRay j.val

abbrev outward_independentType :=
  _root_.Specs.SmoothManifolds.Corners.FaceOrientations.outward_independentType
abbrev ordinary_orientation_equivType :=
  _root_.Specs.SmoothManifolds.Corners.FaceOrientations.ordinary_orientation_equivType.{u}

/-- The ordinary boundary frame and the resolved frame use the same
coordinates and carry the same sign on each matching pair of charts. -/
def OrdinaryFaceChartsAgree {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S))
    {R : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace R)}
    (b : CornerOrientation T) (h : intrinsicBoundary S ≃ₜ ResolvedFaceSpace R)
    (t : SignedCharts B) : Prop :=
  ∀ (c : ModelChart (n + 1) .halfSpace M) (_hc : c ∈ S.smoothStructure.val)
    (f : ModelChart n .euclidean (intrinsicBoundary S)) (hf : f ∈ B.smoothStructure.val),
    IsFaceRestriction S c f → Nonempty f.source →
    ∃ (e : CornerChart n (ResolvedFaceSpace R)) (he : e ∈ T.atlas),
      IsResolvedFaceChart R e ∧ e.2.source = h '' f.source ∧
      ∀ p : f.source, ∃ hp : h p.val ∈ e.2.source,
        (e.2 (h p.val)).val = (f p.val).val ∧
        signValue (b.sign e he ⟨h p.val, hp⟩) = signValue (t.sign f hf p)

/-- The ordinary outward-first orientation agrees with the resolved orientation
under the unique face over an ordinary boundary point. The ordinary bulk
coordinates are converted by moving the last coordinate to the front, leaving
the tangential order intact. The signed comparison is on the actual matching
face restriction and resolved deletion charts. -/
def ordinary_boundary_orientationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S)),
    IsNaturalBoundary S B →
    ∀ (o : Orientation S) (q : Orientation B),
    Specs.Geo06.OutwardFirstOrientation.IsInducedOrientationValue o q →
    let E := Specs.Geo06.OutwardFirstOrientation.ordinaryCornerCoordinates n
    ∃ (R : CornerManifold (n + 1) M)
      (hR : ordinaryCornerAtlas E S.smoothStructure.val ⊆ R.atlas)
      (a : CornerOrientation R)
      (T : CornerManifold n (ResolvedFaceSpace R))
      (b : CornerOrientation T)
      (h : intrinsicBoundary S ≃ₜ ResolvedFaceSpace R),
      R.atlas = cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val) ∧
      R.atlas = cornerMaximalExtension (ordinaryCornerAtlas
        (Specs.Geo06.ResolvedCornerBoundary.ordinaryCoordinates (n + 1) .halfSpace)
        S.smoothStructure.val) ∧
      IsOrdinaryOrientation S E R hR a o ∧ IsResolvedOrientation a b ∧
      (∀ p : intrinsicBoundary S, ∀ z : ResolvedFaceSpace R,
        faceProjection R z = p.val ↔ z = h p) ∧
      ∃ t : SignedCharts B, RepresentsSignedCharts q.val t ∧
        OrdinaryFaceChartsAgree S B b h t ∧
        let D := ordinaryCornerAtlas
          (Specs.Geo06.ResolvedCornerBoundary.ordinaryCoordinates n .euclidean) B.smoothStructure.val
        CornerMapContDiffIn (⊤ : ℕ∞) D T.atlas h ∧
        CornerMapContDiffIn (⊤ : ℕ∞) T.atlas D h.symm

end Specs.Geo06.ResolvedFaceOrientation
