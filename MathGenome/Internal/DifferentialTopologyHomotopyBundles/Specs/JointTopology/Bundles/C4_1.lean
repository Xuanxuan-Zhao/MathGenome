import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_2

noncomputable section
namespace JointTopology.EulerOb
open P202.Cellular EulerCell EulerSpec BOrientationSpec Bundles
set_option backward.isDefEq.respectTransparency false
attribute [-instance] AddCommGroup.toIntModule
universe w
variable {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)

def HasUnit (g : V.Metric) : Prop :=
  ∃ s : ∀ x, V.E x, Continuous (fun x => (⟨x,s x⟩ : V.Total)) ∧
    ∀ x, g.inner x (s x) (s x) = 1

def Cancelled (g : V.Metric) : Prop :=
  ∃ v : Partial V, UnitOn V g v ∧
    ∀ c : Cell X V.rank, ∃ (e : Coordinates V (chi V c)) (f : C(S V.rank,S V.rank)),
      Degree f 0 ∧ ∀ z, ∃ t : ℝ, 0 < t ∧
        v (attachingMap _ c z) = t • e.frame (boundaryInclusion _ z) (f z).val

def identificationType : Prop :=
  skeletonType.{w} ∧ primaryType.{w} ∧ higherType ∧ circleType ∧ linearType ∧
    Characteristic.topRealType.{w} ∧ vanishingEulerWithoutSectionType

def necessaryType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (hr : 2 ≤ V.rank) (O : Orientation V) (g : V.Metric),
    HasUnit V g → integralEuler V O (by omega) = 0

def extensionCriterionType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X),
    2 ≤ V.rank → ∀ g : V.Metric, Cancelled V g →
    Nonempty (Loop.Section (Loop.unitInc V g) V.rank)

def boundedType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (hr : 2 ≤ V.rank) (O : Orientation V) (g : V.Metric),
    skeletonLT X (V.rank+1) = Set.univ →
      (HasUnit V g ↔ integralEuler V O (by omega) = 0)

namespace Angular
open CategoryTheory LocalSystems ThomSpec ThomSumSpec CupCapSpec
open P202Specs.CellularChains
set_option maxHeartbeats 1200000

variable (O : Orientation V) {n : ℕ}
abbrev K := ThomClassSpec.coeff V O
abbrev L := over ℤ (X := TopCat.of X) O.system

/-- An absolute primitive of a normalized relative Thom representative. -/
def Primitive (a : Cochain (K V O) n) : Prop :=
  ∃ (h : V.rank = n+1) (U : Z V O), Thom V O U ∧
    coboundary (K V O) n a =
      cast (congrArg (fun j => Cochain (K V O) j) h) U.val.val

abbrev stage (X : Type w) [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    skeletalSpace X (n+1) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

abbrev UnitStage (g : V.Metric) (n : ℕ) := Loop.Section (Loop.unitInc V g) n

def graph {g : V.Metric} (s : UnitStage V g n) :
    skeletalSpace X (n+1) ⟶ (punctured V).space :=
  TopCat.ofHom ⟨fun x => ⟨x.val,(s.val x).val⟩,continuous_subtype_val.comp s.cont⟩

abbrev OnStage (n : ℕ) := pullback (stage X n) (L V O)

def onGraph {g : V.Metric} (s : UnitStage V g n) :
    pullback (graph V s) (K V O) ⟶ OnStage V O n where
  app x := 𝟙 _
  naturality := by
    rintro x y ⟨p⟩
    rw [Category.comp_id,Category.id_comp]
    rfl

def along {g : V.Metric} (s : UnitStage V g n) (a : Cochain (K V O) n) :
    Cochain (OnStage V O n) n :=
  pull (graph V s) (K := K V O) (onGraph V O s) n a

def sum {T : TopCat.{w}} {M : System.{0,0,w} ℤ T} (a b : Cochain M n) : Cochain M n := a + b

def diff {T : TopCat.{w}} {M : System.{0,0,w} ℤ T} (a b : Cochain M n) : Cochain M n := a - b

/-- A top-dimensional cocycle can be made relative to the preceding skeleton. -/
def normalizeType : Prop :=
  ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (j : ℕ), 0 < j →
    ∀ (M : System.{0,0,w} ℤ (skeletalSpace Y (j+1))) (z : Cochain M j),
    coboundary M j z = 0 →
    ∃ b : cycles ℤ (skeletalPair Y j) M j, exactIn M ∅ ∅ j (sum (M := M) z b.val.val)

/-- A relative cocycle trivial on every characteristic disk is absolutely exact. -/
def detectType : Prop :=
  ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (j : ℕ), 0 < j →
    ∀ (M : System.{0,0,w} ℤ (skeletalSpace Y (j+1))) (z : Cochain M j),
    coboundary M j z = 0 → z ∈ vanishing (skeletalPair Y j) M j →
    (∀ c : Cell Y j, let f := (characteristicPairMap j c).map
      let U := (referenceDiskPair.{w} j).subspace
      exactIn (pullback f M) U U j (pull f (K := M) (𝟙 (pullback f M)) j z)) →
    exactIn M ∅ ∅ j z

def modifyType : Prop :=
  ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (A : VBundle ℝ Y)
    (P : Orientation A) (g : A.Metric) (j : ℕ), 0 < j →
    ∀ a : Cochain (K A P) j, Primitive A P a →
    ∀ (s : UnitStage A g j) (b : cycles ℤ (skeletalPair Y j) (OnStage A P j) j),
    ∃ t : UnitStage A g j, let z := diff (M := OnStage A P j) (along A P t a) (sum (M := OnStage A P j) (along A P s a) b.val.val)
      z ∈ vanishing (skeletalPair Y j) (OnStage A P j) j ∧
      ∀ c : Cell Y j, let f := (characteristicPairMap j c).map
        let U := (referenceDiskPair.{w} j).subspace
        exactIn (pullback f (OnStage A P j)) U U j
          (pull f (K := OnStage A P j) (𝟙 (pullback f (OnStage A P j))) j z)

def degreeTestType : Prop :=
  ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (A : VBundle ℝ Y)
    (P : Orientation A) (g : A.Metric) (j : ℕ), 0 < j →
    ∀ a : Cochain (K A P) j, Primitive A P a →
    ∀ t : UnitStage A g j, exactIn (OnStage A P j) ∅ ∅ j (along A P t a) →
    Cancelled A g

end Angular
end JointTopology.EulerOb
