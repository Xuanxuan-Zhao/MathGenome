import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse
import Mathlib.Topology.Compactness.Paracompact

/-! Specifications for closed Pontryagin–Thom collapse and its comparison maps. -/

namespace JointGeometry.PTCollapse.Closed.Specs

open JointGeometry.PTCollapse.Specs
open JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle
open _root_.Specs.JointGeometry.GEO13_Bordism
open SmoothManifolds.ModelData (Euclidean)
open Set Topology
open scoped unitInterval

def gaussMapExistsType : Prop := JointGeometry.PTCollapse.Specs.gaussMapExistsType

def placementExistsType : Prop := JointGeometry.PTCollapse.Specs.placementExistsType

def collapseExistsType : Prop := JointGeometry.PTCollapse.Specs.collapseExistsType

def gaussCollapseExistsType : Prop := JointGeometry.PTCollapse.Specs.gaussCollapseExistsType

def tubeAndNormalIndependenceType : Prop := JointGeometry.PTCollapse.Specs.tubeAndNormalIndependenceType

def stabilizationType : Prop := JointGeometry.PTCollapse.Specs.stabilizationType

def representative_realizationType : Prop :=
  ∀ {d n : ℕ} (A : Representative d) (_h : 2 * d + 1 ≤ d + n),
    ∃ E : Embedded d n, IsRealization E A.manifold

def gaussCollapse_isEmbeddedCollapseType : Prop :=
  ∀ {d n : ℕ} {E : Embedded d n} {f : CubicalLoop (d + n) (thomStage n)}
    (_hf : IsGaussCollapse E f),
    IsEmbeddedCollapse E f

def stableClass_of_homotopicType : Prop :=
  ∀ {d n : ℕ} (maps : StructureMaps) (hn : tailStart (d : ℤ) ≤ n)
    {f g : CubicalLoop (d + n) (thomStage n)} (_h : GenLoop.Homotopic f g),
    stableClass maps hn f = stableClass maps hn g

def stableClass_suspensionType : Prop :=
  ∀ {d n : ℕ} (maps : StructureMaps) (hn : tailStart (d : ℤ) ≤ n)
    (f : CubicalLoop (d + n) (thomStage n)),
    stableClass maps (n := n + 1) (by omega : tailStart (d : ℤ) ≤ n + 1)
      (mapLoop (maps n) (suspendLoop f)) = stableClass maps hn f

def stabilizeToType : Prop :=
  ∀ {d n : ℕ} {m : ℕ} (maps : StructureMaps) (_hm : UsesLineStabilization maps)
    (hn : tailStart (d : ℤ) ≤ n) (h : n ≤ m)
    (E : Embedded d n) (f : CubicalLoop (d + n) (thomStage n))
    (_hf : IsEmbeddedCollapse E f),
    ∃ (F : Embedded d m) (e : JointGeometry.Smooth.Diffeomorph E.manifold F.manifold)
      (g : CubicalLoop (d + m) (thomStage m)),
      IsEmbeddedCollapse F g ∧ stableClass maps (hn.trans h) g = stableClass maps hn f ∧
      ∀ p : E.carrier, ∀ i : Fin (d + m),
        (e.toEquiv p).val i = if hi : i.val < d + n then p.val ⟨i.val, hi⟩ else 0

def homotopic_of_slab_diskType : Prop :=
  ∀ {D : Type} [TopologicalSpace D] [CompactSpace D]
    {q : ℕ} {Y : BasedSpace.{0}} {f g : CubicalLoop q Y}
    (L : ℝ) (j : C(D, I × Euclidean q)) (_hj : Function.Injective j)
    (U : Set (I × Euclidean q)) (_hU : IsOpen U) (_hUrange : U ⊆ range j)
    (b : C(D, Y)) (_hb : ∀ z, j z ∉ U → b z = Y.point)
    (_hside : ∀ (t : I) (x : Fin q → I), x ∈ Cube.boundary (Fin q) → (t, cubePoint L x) ∉ U)
    (_hf : ∀ x z, j z = (0, cubePoint L x) → b z = f x)
    (_hg : ∀ x z, j z = (1, cubePoint L x) → b z = g x)
    (_hf' : ∀ x, (0, cubePoint L x) ∉ U → f x = Y.point)
    (_hg' : ∀ x, (1, cubePoint L x) ∉ U → g x = Y.point),
    GenLoop.Homotopic f g

def uniform_normal_disk_of_localType : Prop :=
  ∀ {X Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Z] [T2Space Z] [RegularSpace Z] [ParacompactSpace Z] {q : ℕ}
    (N : X → Submodule ℝ (Euclidean q))
    (F : {p : X × Euclidean q // p.2 ∈ N p.1} → Z) (_hF : Continuous F)
    (_hzero : IsEmbedding (fun x : X => F ⟨(x, 0), (N x).zero_mem⟩))
    (_hloc : ∀ x : X, ∃ U : Set {p : X × Euclidean q // p.2 ∈ N p.1},
      IsOpen U ∧ ⟨(x, 0), (N x).zero_mem⟩ ∈ U ∧
      IsOpenEmbedding (U.domRestrict F)),
    ∃ r > 0, IsOpenEmbedding
      ({p : {p : X × Euclidean q // p.2 ∈ N p.1} | squaredLength p.val.2 < r^2}.domRestrict F)

def descends_of_invarianceType : Prop :=
  ∀ (_hbord : bordismInvarianceType) (_hadd : additivityType),
    descendsType

def embeddingIndependence_of_bordismInvarianceType : Prop :=
  ∀ (_hbord : bordismInvarianceType),
    embeddingIndependenceType

end JointGeometry.PTCollapse.Closed.Specs
