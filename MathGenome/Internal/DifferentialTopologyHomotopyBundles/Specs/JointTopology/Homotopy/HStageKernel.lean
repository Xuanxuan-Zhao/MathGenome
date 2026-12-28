import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HStageData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HWeakStage

noncomputable section
universe u v
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.UniversalCoefficientsCohomology
open scoped unitInterval
namespace JointTopology.Homotopy.HStageKernel.Spec
open HCG HCG.Spec HReplacements.Spec HPi.Spec HUniversal.Spec C3_6.Spec
open C1_2.Spec HWeakStage.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {X Y U V A D : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V] [AddCommGroup A] [AddCommGroup D]
  {x : X} {y : Y} {a : U} {d : V} {r : ℕ}

abbrev Total (k : PointedMap X U x a) := hofib k.map a
abbrev proj (k : PointedMap X U x a) (z : Total k) := pathSource k.map (forgetK z).val
abbrev arc (k : PointedMap X U x a) (z : Total k) := forgetK (forgetK (forgetK z).val).val.2
def origin (k : PointedMap X U x a) : Total k := forgetK.symm ⟨C3_12.Spec.center k,rfl⟩
abbrev Loops (k : PointedMap X U x a) := kSubspace {z : Total k | proj k z = x}
def zeroLoop (k : PointedMap X U x a) : Loops k := forgetK.symm ⟨origin k,rfl⟩

/-- Fix the label by adjunction with the path parameter last. -/
def labelled (k : PointedMap X U x a)
    (m : positivePi (r+2) U a ≃* Multiplicative A)
    (l : positivePi (r+1) (Loops k) (zeroLoop k) ≃* Multiplicative A) : Prop :=
  ∀ b : CubeMap (r+2) (zeroLoop k), ∃ c : CubeMap (r+3) a,
    (∀ z t, c.val (snoc (z,t)) = arc k (forgetK (b.val z)).val t) ∧
    m (cubeClass c) = l (cubeClass b)

def approximated (k : PointedMap X U x a) (j : PointedMap Y V y d)
    (g : PointedMap _ _ (zeroLoop k) (zeroLoop j))
    (l : positivePi (r+1) (Loops k) (zeroLoop k) ≃* Multiplicative A)
    (m : positivePi (r+1) (Loops j) (zeroLoop j) ≃* Multiplicative D)
    (φ : A →+ D) : Prop :=
  ∃ (W Z : Type u) (_ : TopologicalSpace W) (_ : TopologicalSpace Z)
    (_ : CWStructure W) (_ : CWStructure Z)
    (M : Model A (r+1) W) (N : Model D (r+1) Z)
    (i : PointedMap W _ M.point (zeroLoop k)) (p : PointedMap Z _ N.point (zeroLoop j))
    (w : PointedMap W Z M.point N.point),
    weakEquivalence i.map ∧ weakEquivalence p.map ∧
    (∀ z, l (induced (r+1) i z) = M.label z) ∧
    (∀ z, m (induced (r+1) p z) = N.label z) ∧
    (p.comp w).map.HomotopicRel (g.comp i).map {M.point} ∧
    ∀ z, (N.label (induced (r+1) w z)).toAdd = φ (M.label z).toAdd

def overMap (B : Type v) [CommRing B] (f : PointedMap X Y x y)
    (k : PointedMap X U x a) (j : PointedMap Y V y d) (w : PointedMap U V a d)
    (L : positivePi (r+2) U a ≃* Multiplicative A)
    (M : positivePi (r+2) V d ≃* Multiplicative D) (φ : A →+ D) : Prop :=
  ∃ (H : ContinuousMap.HomotopyRel (j.comp f).map (w.comp k).map {x})
    (F : PointedMap _ _ (origin k) (origin j))
    (g : PointedMap _ _ (zeroLoop k) (zeroLoop j))
    (l : positivePi (r+1) (Loops k) (zeroLoop k) ≃* Multiplicative A)
    (m : positivePi (r+1) (Loops j) (zeroLoop j) ≃* Multiplicative D),
    (∀ z, proj j (F.map z) = f.map (proj k z)) ∧
    (∀ z (t s : I), (s : ℝ) = 2*t → arc j (F.map z) t = H (s,proj k z)) ∧
    (∀ z (t s : I), (s : ℝ) = 2*t-1 → arc j (F.map z) t = w.map (arc k z s)) ∧
    (∀ z, (forgetK (g.map z)).val = F.map (forgetK z).val) ∧
    labelled k L l ∧ labelled j M m ∧
    (∀ z, (m (induced (r+1) g z)).toAdd = φ (l z).toAdd) ∧
    approximated k j g l m φ ∧ equivalence B (TopCat.ofHom g.map) ∧
    equivalence B (TopCat.ofHom F.map)

/-- Degree n = r+2. Any simply connected CW bases suffice. -/
def stageKernel : Prop :=
  ∀ (B : Type v) [CommRing B] (r : ℕ) {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    (φ : A →+ D), HStageData.Spec.emComparison B r φ → HStageData.Spec.comparison B D →
  ∀ {X Y U : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
    [CWStructure X] [CWStructure Y] [CWStructure U]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] {x : X} {y : Y},
    x ∈ skeleton X 0 → y ∈ skeleton Y 0 →
  ∀ (f : PointedMap X Y x y), HLocalData.Spec.homologyEquivalence B f →
  ∀ (M : Model A (r+2) U) (h : Hure.{u}) (c : cohom A (r+2) M.point),
    normalized h → realizes h M c → represents c →
  ∀ (k : PointedMap X U x M.point),
    let image := homologyMap (coefficientMap ℤ A D (red x) φ.toIntLinearMap)
      ((r+3 : ℕ) : ℤ) (pull k c)
    ∃ b : cohom D (r+2) y, pull f b = image ∧
      (∀ b', pull f b' = image → b' = b) ∧
    ∃ (V : Type u) (_ : TopologicalSpace V) (_ : CWStructure V)
      (N : Model D (r+2) V) (e : cohom D (r+2) N.point)
      (w : PointedMap U V M.point N.point) (j : PointedMap Y V y N.point),
      realizes h N e ∧ represents e ∧ pull j e = b ∧
      (∀ z, (N.label (induced (r+2) w z)).toAdd = φ (M.label z).toAdd) ∧
      overMap B f k j w M.label N.label φ

end JointTopology.Homotopy.HStageKernel.Spec
