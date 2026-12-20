import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0605
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.InducedConnections
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section

namespace Specs.Geo0702.Immersion.C0605Line

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData SmoothManifolds.SectionExtensionData
  SmoothManifolds.ConstantRankData SmoothManifolds.PartitionData
open SmoothManifolds.SectionExtension (totalSection totalSection_of_mem)
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.TorsionMetricData
  P202.InducedConnectionData
open P202.Geometry
open InducedConnections (mixedUnit_coefficient mixedScalarSection mixedScalarSection_apply
  mixedUnitConnection mixedUnitConnection_rule mixedUnitGenerator)
open ConnectionForms (local_frame_representative)
open Specs.Geo0702.Immersion.C0605
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData
open Filter Set
open scoped Topology

universe u v w

variable {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

/-- The degree-zero exterior bundle, with its canonical scalar trivialization. -/
abbrev line (S : SmoothManifold 2 .euclidean M) :=
  (mixedUnitBundle (tangentBundle S)).space

abbrev lineBundle (S : SmoothManifold 2 .euclidean M) := (line S).bundle

local notation "B" => lineBundle S

abbrev scalar (p : M) :=
  exteriorPower.zeroEquiv ℝ (TangentSpace S p)

abbrev lineTopology (S : SmoothManifold 2 .euclidean M) : TopologicalSpace
    (Bundle.TotalSpace (Euclidean (Nat.choose 2 0)) (fun p : M => ⋀[ℝ]^0 (TangentSpace S p))) :=
  (line S).topology

attribute [local instance] lineTopology

abbrev lineConnection (S : SmoothManifold 2 .euclidean M) : Connection (lineBundle S) :=
  mixedUnitConnection (tangentBundle S)

abbrev lineUnit (S : SmoothManifold 2 .euclidean M) : Section (lineBundle S) :=
  mixedUnitGenerator (tangentBundle S)

local notation "D" => lineConnection S

def coefficient (s : Section B) : GlobalSmooth S :=
  frameCoefficient (mixedUnitFrame (tangentBundle S)) s ⟨0, by decide⟩

private theorem coefficient_apply (s : Section B) (p : M) :
    (coefficient s).val p = scalar (S := S) p (s.val p) :=
  mixedUnit_coefficient (tangentBundle S) s _ p

private def lineForm (p : M) :
    LinearMap.BilinForm ℝ (⋀[ℝ]^0 (TangentSpace S p)) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (scalar (S := S) p).toLinearMap (scalar (S := S) p).toLinearMap

private theorem scalar_smooth (s : Section B) (p : M) :
    VectorSmoothAt S.smoothStructure.val (fun q => scalar (S := S) q (s.val q)) p :=
  VectorSmoothAt.congr
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (coefficient s).property p))
    (Eventually.of_forall (coefficient_apply s))

/-- Testing a fiberwise function on smooth sections also tests it on the
individual coordinate columns of a local trivialization. -/
theorem smooth_on_coordinate_column
    {r : ℕ} {ι : Type*} {E : M → Type*}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (W : SmoothVectorBundle S r ι E) (f : ∀ p, E p → ℝ)
    (hf : ∀ (s : Section W) (p : M),
      VectorSmoothAt S.smoothStructure.val (fun q => f q (s.val q)) p)
    (i : ι) (l : Fin r) (p : M) (hp : p ∈ W.baseSet i) :
    VectorSmoothAt S.smoothStructure.val
      (fun q => f q ((W.trivialization i).symm q (Pi.single l 1))) p := by
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame W i
  obtain ⟨s, hs⟩ := local_frame_representative W b ⟨p, hp⟩
  refine (hf (s l) p).congr ?_
  have ho : IsOpen (W.baseSet i) := W.trivialization_baseSet i ▸ (W.trivialization i).open_baseSet
  filter_upwards [ho.mem_nhds hp, hs l] with q hq he
  apply congrArg (f q)
  rw [he, totalSection_of_mem (E := E) (V := W.baseSet i) (b.section_ l) q hq]
  change ((Pi.basisFun ℝ (Fin r)).map (W.fiberCoordinates i q hq).symm) l = _
  rw [Module.Basis.map_apply, Pi.basisFun_apply, SmoothVectorBundle.fiberCoordinates_symm_apply]

private theorem lineForm_smooth (i : TangentIndex S) (j k : Fin (Nat.choose 2 0)) :
    SmoothOnBase S (fun p => lineForm (S := S) p
      ((B).trivialization i |>.symm p (Pi.single j 1))
      ((B).trivialization i |>.symm p (Pi.single k 1))) ((B).baseSet i) := by
  intro p hp
  exact ScalarCalculus.vectorSmooth_mul
    (smooth_on_coordinate_column B (fun q x => scalar (S := S) q x) scalar_smooth i j p hp)
    (smooth_on_coordinate_column B (fun q x => scalar (S := S) q x) scalar_smooth i k p hp)

/-- The product of the two scalar coordinates gives the fiber metric. -/
def lineMetric : SmoothFiberMetric B where
  form := lineForm
  symmetric _ _ _ := mul_comm _ _
  positive p _x hx := mul_self_pos.mpr fun hz => hx ((scalar (S := S) p).injective (hz.trans (map_zero _).symm))
  smooth := lineForm_smooth

theorem lineMetric_compatible : MetricCompatible B D lineMetric := by
  intro X s t p
  let a : M → ℝ := fun q => scalar (S := S) q (s.val q)
  let b : M → ℝ := fun q => scalar (S := S) q (t.val q)
  have ha : scalarDerivative S a p (X.val p) =
      scalar (S := S) p (((D).cov X s).val p) :=
    (mixedUnitConnection_rule (tangentBundle S) X s p).symm
  have hb : scalarDerivative S b p (X.val p) =
      scalar (S := S) p (((D).cov X t).val p) :=
    (mixedUnitConnection_rule (tangentBundle S) X t p).symm
  calc
    _ = a p * scalarDerivative S b p (X.val p) + b p * scalarDerivative S a p (X.val p) :=
      ScalarCalculus.scalarDerivative_mul (scalar_smooth s p) (scalar_smooth t p) (X.val p)
    _ = lineForm (S := S) p (((D).cov X s).val p) (t.val p) +
          lineForm (S := S) p (s.val p) (((D).cov X t).val p) := by
      let da := scalar (S := S) p (((D).cov X s).val p)
      let db := scalar (S := S) p (((D).cov X t).val p)
      change a p * scalarDerivative S b p (X.val p) + b p * scalarDerivative S a p (X.val p) =
        da * b p + a p * db
      rw [ha, hb]
      exact (add_comm (a p * db) (b p * da)).trans
        (congrArg (fun z : ℝ => z + a p * db) (mul_comm (b p) da))

variable {g : RiemannianMetric S}

def scalarSecond (A : ShapeField g) (X Y : Field S) : GlobalSmooth S := by
  let f : M → ℝ := fun p => pairing g p (A.linear p (X.val p)) (Y.val p)
  refine ⟨f, (SmoothManifolds.mem_globalSmoothAlgebra_iff S f).mpr (fun p => ?_)⟩
  apply (SmoothManifolds.scalarContDiffAt_iff (⊤ : ℕ∞) S.smoothStructure.val f p).mpr
  exact TorsionAndMetric.metricPairing_smooth (tangentBundle S) g (applyField A X) Y p

/-- The normal form has scalar coordinate equal to the tangent metric pairing with the shape field. -/
def normalData (A : ShapeField g) : NormalData B where
  metric := lineMetric
  connection := D
  metricCompatible := lineMetric_compatible
  form p := ((pairing g p).compl₁₂ (A.linear p) LinearMap.id).compr₂ (scalar (S := S) p).symm.toLinearMap
  symmetric p x y := by
    change (scalar (S := S) p).symm (pairing g p (A.linear p x) y) =
      (scalar (S := S) p).symm (pairing g p (A.linear p y) x)
    rw [A.selfAdjoint p x y]
    exact congrArg (scalar (S := S) p).symm (g.symmetric p x (A.linear p y))
  smooth X Y := by
    let s := mixedScalarSection (tangentBundle S) (scalarSecond A X Y)
    have he : s.val = fun p => (scalar (S := S) p).symm
        (pairing g p (A.linear p (X.val p)) (Y.val p)) :=
      funext (mixedScalarSection_apply (tangentBundle S) (scalarSecond A X Y))
    change SmoothSection B (fun p => (scalar (S := S) p).symm
      (pairing g p (A.linear p (X.val p)) (Y.val p)))
    rw [← he]
    exact s.property

abbrev LineType := type_of% (@line)
abbrev LineBundleType := type_of% (@lineBundle)
abbrev LineTopologyType := type_of% (@lineTopology)
abbrev ScalarType := type_of% (@scalar)
abbrev LineConnectionType := type_of% (@lineConnection)
abbrev LineUnitType := type_of% (@lineUnit)
abbrev CoefficientType := type_of% (@coefficient)
abbrev LineMetricType := type_of% (@lineMetric)
abbrev NormalDataType := type_of% (@normalData)

def CoefficientApply : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (s : Section (lineBundle S)) (p : M), (coefficient s).val p = scalar (S := S) p (s.val p)

def CovCoefficient : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (X : Field S) (s : Section (lineBundle S)), coefficient ((lineConnection S).cov X s) = act S X (coefficient s)

def ScalarSmooth : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (s : Section (lineBundle S)) (p : M),
    VectorSmoothAt S.smoothStructure.val (fun q => scalar (S := S) q (s.val q)) p

def SmoothOnCoordinateColumn : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    {r : ℕ} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (W : SmoothVectorBundle S r ι E) (f : ∀ p, E p → ℝ),
    (∀ (s : Section W) (p : M),
      VectorSmoothAt S.smoothStructure.val (fun q => f q (s.val q)) p) →
    ∀ (i : ι) (j : Fin r) (p : M), p ∈ W.baseSet i →
      VectorSmoothAt S.smoothStructure.val
        (fun q => f q ((W.trivialization i).symm q (Pi.single j 1))) p

def LineMetricCompatible : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M},
    MetricCompatible (lineBundle S) (lineConnection S) (lineMetric (S := S))

def FormScalar : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    {g : RiemannianMetric S} (A : ShapeField g) (p : M) (x y : TangentSpace S p),
    scalar (S := S) p ((normalData A).form p x y) = pairing g p (A.linear p x) y

def ShapeScalar : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    {g : RiemannianMetric S} (A : ShapeField g) (p : M)
    (ξ : ⋀[ℝ]^0 (TangentSpace S p)) (x : TangentSpace S p),
    shapeValue g (normalData A) p ξ x = scalar (S := S) p ξ • A.linear p x

def UnitScalar : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M} (p : M),
    scalar (S := S) p ((lineUnit S).val p) = 1

def CovUnit : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (X : Field S), (lineConnection S).cov X (lineUnit S) = 0

def LineFlat : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (X Y : Field S) (ξ : Section (lineBundle S)) (p : M),
    (P202.CurvatureEquationsData.bundleCurvature (lineConnection S) X Y ξ).val p = 0

def Equations : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    {g : RiemannianMetric S} (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (A : ShapeField g), Gauss C A → Codazzi C A → equationsValue g C hC (normalData A) 0

end Specs.Geo0702.Immersion.C0605Line
