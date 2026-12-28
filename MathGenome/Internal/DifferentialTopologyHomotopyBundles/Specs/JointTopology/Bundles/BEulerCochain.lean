import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiskDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.CellularChains

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202.Cellular P202Specs.CellularChains
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open Top03Specs.LocalSingular (vertex postcompose)
namespace JointTopology.EulerCell
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems
  EulerSpec ThomSumSpec
attribute [-instance] AddCommGroup.toIntModule
universe w
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) {n : ℕ}

structure Coordinates (f : C(Disk n,X)) where
  frame : ∀ y, Frame V (f y)
  forward : Continuous (fun z : Disk n × DiskSpec.E V.rank =>
    (⟨f z.1, frame z.1 z.2⟩ : V.Total))
  backward : ∀ v : ∀ y, V.E (f y), Continuous (fun y => (⟨f y,v y⟩ : V.Total)) →
    Continuous (fun y => (frame y).symm (v y))

variable [CWStructure X] (O : Orientation V)
abbrev rel : Pair.{w} := ⟨TopCat.of X,skeletonLT X V.rank⟩
abbrev inc : skeletalPair X V.rank ⟶ rel V :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩, fun _ h => h⟩
abbrev layer := cycles ℤ (skeletalPair X V.rank) (pullback (inc V).map O.system) V.rank
abbrev Partial := ∀ x : skeletonLT X V.rank, V.E x.val
def UnitOn (g : V.Metric) (v : Partial V) : Prop :=
  Continuous (fun x => (⟨x.val,v x⟩ : V.Total)) ∧
    ∀ x, g.inner x.val (v x) (v x) = 1
def Extends (v : Partial V) (s : ∀ x, V.E x) : Prop :=
  Continuous (fun x => (⟨x,s x⟩ : V.Total)) ∧ ∀ x : skeletonLT X V.rank, s x.val = v x

abbrev D := referenceDiskPair.{w} V.rank
abbrev small := P202Specs.SpheresDisks.diskPair V.rank
def upSimplex : Simplex (small V).space V.rank ≃ Simplex (D V).space V.rank :=
  (simplexEquiv _ _).trans
    ((Homeomorph.continuousMapCongr (Homeomorph.refl _) Homeomorph.ulift.symm).trans
      (simplexEquiv (D V).space V.rank).symm)
abbrev chi (c : Cell X V.rank) := characteristic X V.rank c
abbrev diskInclusion (c : Cell X V.rank) := characteristicPairMap V.rank c
abbrev center (c : Cell X V.rank) (y : Disk V.rank) := chi V c y
abbrev contraction (y : Disk V.rank) :=
  ContinuousMap.Homotopy (ContinuousMap.id (Disk V.rank)) (ContinuousMap.const _ y)

/-- Evaluate on an oriented disk cycle, transporting first-vertex values along
the contraction in that disk. F is the induced functional on relative chains. -/
def Reads (l : layer V O) (c : Cell X V.rank) (y : Disk V.rank)
    (T : contraction V y) (a : (DiskDegree.H V.rank).obj (small V))
    (m : O.system.obj ⟨center V c y⟩) : Prop :=
  let C := P202Specs.RelativeSingularChains.ordinary ℤ ℤ (small V)
  ∃ F : C.X (V.rank : ℤ) →ₗ[ℤ] O.system.obj ⟨center V c y⟩,
    (∀ s, F ((coords (small V) V.rank).symm (Submodule.Quotient.mk (Finsupp.single s 1))) =
      O.system.map (FundamentalGroupoid.fromPath
        (.mk ((T.evalAt (vertex (upSimplex V s) 0).down).map (chi V c).continuous)))
        (l.val.val (postcompose (diskInclusion V c).map (upSimplex V s)))) ∧
    ∀ z : (C.sc (V.rank : ℤ)).g.hom.ker, cycleValue C V.rank z = a → F z.val = m

def extensionType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (g : V.Metric), 2 ≤ V.rank → ∀ v, UnitOn V g v → ∃ s, Extends V v s

def comparisonType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (g : V.Metric) (O : Orientation V) (hr : 2 ≤ V.rank)
    (v : Partial V), UnitOn V g v → ∀ s (hs : Extends V v s),
    ∀ U : Z V O, Thom V O U →
    ∃ (b : cycles ℤ (rel V) O.system V.rank) (l : layer V O),
      (∀ t, b.val.val t = collapse.hom.app (O.system.obj ⟨vertex t 0⟩)
        (U.val.val (postcompose (TopCat.ofHom (⟨fun x => (⟨x,s x⟩ : V.Total),
          hs.1⟩ : C(X,V.Total))) t))) ∧
      forgetLocal ℤ (rel V) O.system V.rank (Submodule.Quotient.mk b) =
        integralEuler V O (by omega) ∧
      (∀ t, l.val.val t = b.val.val (postcompose (inc V).map t)) ∧
      ∃ δ, DiskDegree.Outward V.rank δ ∧
      ∀ c : Cell X V.rank, Nonempty (Coordinates V (chi V c)) ∧
        ∀ e : Coordinates V (chi V c),
        ∃ f : DiskDegree.SectionMap V.rank,
          (∀ x, f.map x = (e.frame x).symm (s (chi V c x))) ∧
          ∀ a k : (DiskDegree.H V.rank).obj (small V), DiskDegree.Gen a → DiskDegree.Gen k →
          ∃ d : ℤ, (DiskDegree.B V.rank).map (DiskDegree.normalized f) (δ.hom a) = d • δ.hom k ∧
            ∀ y (T : contraction V y), Reads V O l c y T a
              (d • O.fiber (center V c y) ((DiskDegree.H V.rank).map
                (LinearSignSpec.induced (e.frame y))
                ((DiskDegree.H V.rank).map (DiskSpec.intoLocal V.rank) k)))

end JointTopology.EulerCell
