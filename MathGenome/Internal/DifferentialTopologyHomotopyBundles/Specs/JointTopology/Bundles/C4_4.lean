import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_14

noncomputable section
namespace JointTopology.Bundles.FrameObstruction
open P202.Cellular P202Specs.CupProduct Loop FrameNatural Characteristic BOrientationSpec
universe u
variable {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (m : V.Metric)

def emptyType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X), V.rank = 0 →
    Nonempty V.Metric ∧ ∀ m : V.Metric, ∃ s : ∀ x, FrameFiber V m V.rank x,
      Continuous (fun x => frameInc V m V.rank x (s x))

abbrev Full (x : X) := FrameFiber V m V.rank x

def volume (i : BOrientationSpec.Chart V) (x : X) (h : x ∈ i.val.baseSet)
    (a : Full V m x) : ℝ :=
  (EuclideanSpace.basisFun (Fin V.rank) ℝ).toBasis.det
    (fun t => (frame V i x h).symm (a.val t))

def label (i : BOrientationSpec.Chart V) (x : X) (h : x ∈ i.val.baseSet)
    (a : Full V m x) : ℝ := if 0 < volume V m i x h a then 1 else -1

/-- Local coordinates for the component double cover. The component
obstruction is the first class of its associated sign line. -/
def Components (S : LineCore V) : Prop :=
  (∀ i : BOrientationSpec.Chart V, S.baseSet i = i.val.baseSet) ∧
  (∀ (i : BOrientationSpec.Chart V) (x : X) (h : x ∈ i.val.baseSet),
    Set.range (label V m i x h) = {1,-1} ∧
    ∀ a b, Joined a b ↔ label V m i x h a = label V m i x h b) ∧
  ∀ (i j : BOrientationSpec.Chart V) (x : X) (hi : x ∈ i.val.baseSet)
    (hj : x ∈ j.val.baseSet) (a : Full V m x),
    S.coordChange i j x (label V m i x hi a) = label V m j x hj a

def firstType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X), 0 < V.rank →
    Nonempty V.Metric ∧ ∀ m : V.Metric, ∃ S : LineCore V, Components V m S ∧
      ∀ μ : NaturalCohomologyRing.{0,u} (ZMod 2), sw μ (lineOfCore V S) 1 = sw μ V 1

/-- i = n + 2, k = j + 1. Primary uses the loop obstruction for n = 0. -/
def higherType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (j n : ℕ), V.rank = j + (n+2) →
    Nonempty V.Metric ∧ ∀ m : V.Metric, (∃ b, Primary V m j n b) ∧
    ∀ b, Primary V m j n b → ∀ μ : NaturalCohomologyRing.{0,u} (ZMod 2),
      ProjectiveFormula.Rep (S := ZMod 2) (Y := TopCat.of X) (n := n+2) (Nat.one_mul (n+2) ▸ sw μ V (n+2))
        (fun s => b.val s)


/-- Intermediate statements for the skeletal proof. -/
def fiberSignsType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X), 0 < V.rank →
    Nonempty V.Metric ∧ ∀ (m : V.Metric) (i : BOrientationSpec.Chart V) (x : X)
      (hi : x ∈ i.val.baseSet), Set.range (label V m i x hi) = {1,-1} ∧
      ∀ a b, Joined a b ↔ label V m i x hi a = label V m i x hi b

def detectType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
      (V : VBundle ℝ X) (j n : ℕ), V.rank = j + (n+2) →
      ∀ b : Z (F X) (n+2), ∀ μ : NaturalCohomologyRing.{0,u} (ZMod 2),
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
        (f : C(Y,X)) (W : VBundle ℝ Y), W.rank = n+2 ∧
        let U := W.sum (VBundle.trivial ℝ Y j)
        U.rank = V.rank ∧ Nonempty (U.Iso (V.pullback f)) ∧
        ∀ a : Z (F Y) (n+2),
          Same (F Y) a.val (fun t => b.val (Top03Specs.LocalSingular.postcompose
            (TopCat.ofHom f) t)) →
          ProjectiveFormula.Rep (S := ZMod 2) (Y := TopCat.of Y) (n := n+2)
            (Nat.one_mul (n+2) ▸ sw μ W (n+2)) (fun t => a.val t) →
          ProjectiveFormula.Rep (S := ZMod 2) (Y := TopCat.of X) (n := n+2)
            (Nat.one_mul (n+2) ▸ sw μ V (n+2)) (fun t => b.val t)

def splitAt (n : ℕ) : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [CWStructure Y]
      (W : VBundle ℝ Y) (j : ℕ), W.rank = n+2 →
      let U := W.sum (VBundle.trivial ℝ Y j)
      U.rank = j + (n+2) →
      ∀ μ : NaturalCohomologyRing.{0,u} (ZMod 2),
        ∃ g : U.Metric, ∃ a, Primary U g j n a ∧
          ProjectiveFormula.Rep (S := ZMod 2) (Y := TopCat.of Y) (n := n+2)
            (Nat.one_mul (n+2) ▸ sw μ W (n+2)) (fun t => a.val t)

end JointTopology.Bundles.FrameObstruction
