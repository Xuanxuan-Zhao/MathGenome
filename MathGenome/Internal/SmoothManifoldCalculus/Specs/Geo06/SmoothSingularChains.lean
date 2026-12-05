import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ResolvedFaceOrientation
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Comparison.AmbientSimplexStokes

/-! Standard oriented corner simplices and the real smooth singular complex for C05.08. -/
noncomputable section

namespace Specs.Geo06.SmoothSingularChains

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerOrientationData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.AmbientSimplexData
open _root_.SmoothManifolds.SmoothSingularData hiding Simplex
open Set
open scoped ContDiff

universe u v w

/-- The standard simplex uses the shared real coordinates from vertex zero. -/
abbrev SimplexType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.SimplexType
def SimplexValue : SimplexType := @_root_.SmoothManifolds.SmoothSingularData.Simplex

abbrev faceAmbientType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.faceAmbientType
def faceAmbientValue : faceAmbientType := @_root_.SmoothManifolds.SmoothSingularData.faceAmbient

abbrev faceType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.faceType
def faceValue : faceType := @_root_.SmoothManifolds.SmoothSingularData.face

abbrev vertexType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.vertexType
def vertexValue : vertexType := @_root_.SmoothManifolds.SmoothSingularData.vertex

abbrev SimplexSmoothType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.SimplexSmoothType.{u}
def SimplexSmoothValue : SimplexSmoothType.{u} := @_root_.SmoothManifolds.SmoothSingularData.SimplexSmooth.{u}

abbrev SingularSimplexType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.SingularSimplexType.{u}
def SingularSimplexValue : SingularSimplexType.{u} := @_root_.SmoothManifolds.SmoothSingularData.SingularSimplex.{u}

abbrev ChainsType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.ChainsType.{u}
def ChainsValue : ChainsType.{u} := @_root_.SmoothManifolds.SmoothSingularData.Chains.{u}

abbrev generateType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.generateType.{u}
def generateValue : generateType.{u} := @_root_.SmoothManifolds.SmoothSingularData.generate.{u}

abbrev boundaryType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.boundaryType.{u}
def boundaryValue : boundaryType.{u} := @_root_.SmoothManifolds.SmoothSingularData.boundary.{u}

abbrev boundaryZeroType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.boundaryZeroType.{u}
def boundaryZeroValue : boundaryZeroType.{u} := @_root_.SmoothManifolds.SmoothSingularData.boundaryZero.{u}

abbrev CochainsType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.CochainsType.{u}
def CochainsValue : CochainsType.{u} := @_root_.SmoothManifolds.SmoothSingularData.Cochains.{u}

abbrev coboundaryType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.coboundaryType.{u}
def coboundaryValue : coboundaryType.{u} := @_root_.SmoothManifolds.SmoothSingularData.coboundary.{u}

abbrev cocyclesType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.cocyclesType.{u}
def cocyclesValue : cocyclesType.{u} := @_root_.SmoothManifolds.SmoothSingularData.cocycles.{u}

abbrev previousCoboundaryType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.previousCoboundaryType.{u}
def previousCoboundaryValue : previousCoboundaryType.{u} := @_root_.SmoothManifolds.SmoothSingularData.previousCoboundary.{u}

abbrev coboundariesType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.coboundariesType.{u}
def coboundariesValue : coboundariesType.{u} := @_root_.SmoothManifolds.SmoothSingularData.coboundaries.{u}

abbrev CohomologyType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.CohomologyType.{u}
def CohomologyValue : CohomologyType.{u} := @_root_.SmoothManifolds.SmoothSingularData.Cohomology.{u}

abbrev chainMapType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.chainMapType.{u,v}
def chainMapValue : chainMapType.{u,v} := @_root_.SmoothManifolds.SmoothSingularData.chainMap.{u,v}

abbrev cochainMapType :=
  Specs.SmoothManifolds.Comparison.SmoothSingularComplex.cochainMapType.{u,v}
def cochainMapValue : cochainMapType.{u,v} := @_root_.SmoothManifolds.SmoothSingularData.cochainMap.{u,v}

def simplexModelType : Prop :=
  ∀ q : ℕ, IsCompact (simplexSet q) ∧
    ∃ E : Simplex q ≃ₜ {b : Euclidean (q+1) // (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1},
      ∀ x, (E x).val = simplexBarycentric x.val

abbrev simplexGeometryType :=
  Specs.SmoothManifolds.Corners.FaceOrientations.simplex_source_orientationType

/-- The active barycentric functions can be used simultaneously as local coordinates. -/
def activeDifferentialsType : Prop :=
  ∀ (q : ℕ) (x : Simplex q), LinearIndependent ℝ
    (fun i : {i : Fin (q+1) // simplexBarycentric x.val i = 0} =>
      (fderiv ℝ (fun y : Euclidean q => simplexBarycentric y i.val) x.val).toLinearMap)

def zeroResolvedBoundaryType : Prop :=
  ∀ S : CornerManifold 0 (Simplex 0),
    IsEmpty (Specs.Geo06.ResolvedCornerBoundary.ResolvedFaceSpace S.atlas)

/-- This uses the actual resolved space from D01.02. In a chart omitting a
positive barycentric coordinate k, deleting coordinate i gives exactly the
ordered face chart omitting the remaining positive coordinate. The sign of
that chart differs from the ordered face's source sign by the stated factor. -/
def resolvedSimplexType : Prop :=
  ∀ (q : ℕ) (S : CornerManifold (q+1) (Simplex (q+1)))
    (c : Fin (q+2) → CornerChart (q+1) (Simplex (q+1))) (o : CornerOrientation S),
    (h : IsSimplexChartFamily S c) →
    (∀ k (p : (c k).2.source), signValue (o.sign (c k) (h.mem_atlas k) p) = (-1 : ℝ)^k.val) →
    ∃ (E : (Fin (q+2) × Simplex q) ≃ₜ Specs.Geo06.ResolvedCornerBoundary.ResolvedFaceSpace S.atlas)
      (T : CornerManifold q (ResolvedFaceSpace S)) (b : CornerOrientation T),
      IsResolvedOrientation o b ∧
      (∀ j y, (E (j,y)).1 = face j y ∧
        (E (j,y)).2.val = simplexFaceGerm (E (j,y)).1 j) ∧
      ∀ (k : Fin (q+2)) (i : Fin (q+1)),
        (∃ e ∈ T.atlas, e.1 = faceConstraintCount (c k).1 ∧
          e.2.source = faceSheet S (c k) i univ ∧
          ∀ z ∈ e.2.source, (e.2 z).val = i.removeNth ((c k).2 z.1).val) ∧
        let j := k.succAbove i
        let l := i.predAbove k
        ∀ (e : CornerChart q (ResolvedFaceSpace S)) (he : e ∈ T.atlas),
          e.1 = faceConstraintCount (c k).1 →
          e.2.source = faceSheet S (c k) i univ →
          (∀ z ∈ e.2.source, (e.2 z).val = i.removeNth ((c k).2 z.1).val) →
          ∀ y : Simplex q,
            (E (j,y) ∈ e.2.source ↔ 0 < simplexBarycentric y.val l) ∧
            ∀ hy : E (j,y) ∈ e.2.source,
              (e.2 (E (j,y))).val = simplexOmitBarycentric l y.val ∧
              signValue (b.sign e he ⟨E (j,y),hy⟩) = (-1 : ℝ)^j.val * (-1 : ℝ)^l.val

abbrev orderedFacesType := Specs.SmoothManifolds.Comparison.SmoothSingularComplex.ordered_facesType
abbrev outwardFrameType := Specs.SmoothManifolds.Comparison.AmbientSimplexStokes.face_outwardType
abbrev faceDerivativeType := Specs.SmoothManifolds.Comparison.AmbientSimplexStokes.face_derivativeType
abbrev faceOrientationType := Specs.SmoothManifolds.Comparison.AmbientSimplexStokes.face_orientationType

/-- Chart smoothness uses local ambient extensions on the actual
source-target chart overlap. No extension is required to take values
in the target half-space away from the overlap. -/
def ChartSmooth {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart q (Simplex q))) (S : SmoothManifold n a M)
    (f : Simplex q → M) : Prop :=
  Continuous f ∧ ∀ c ∈ A, ∀ d ∈ S.smoothStructure.val,
    OrthantContDiffOn (⊤ : ℕ∞)
      {x | x ∈ c.2.target ∧ f (c.2.symm x) ∈ d.source}
      (fun x => (d (f (c.2.symm x))).val)

def chartSmooth_iffType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (C : CornerManifold q (Simplex q)) (c : Fin (q+1) → CornerChart q (Simplex q)),
    IsSimplexChartFamily C c → ∀ (S : SmoothManifold n a M) (f : Simplex q → M),
    SimplexSmooth S f ↔ ChartSmooth C.atlas S f

abbrev smoothClosureType := Specs.SmoothManifolds.Comparison.SmoothSingularComplex.smooth_closureType.{u,v}
abbrev complexIdentitiesType := Specs.SmoothManifolds.Comparison.SmoothSingularComplex.complex_identitiesType.{u}
abbrev naturalityType := Specs.SmoothManifolds.Comparison.SmoothSingularComplex.naturalityType.{u,v,w}
abbrev freeChainsType := Specs.SmoothManifolds.Comparison.SmoothSingularComplex.free_chainsType.{u,v}

end Specs.Geo06.SmoothSingularChains
