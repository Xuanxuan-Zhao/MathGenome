import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BConnectionCharts

noncomputable section
namespace JointTopology.Bundles.ChernFlagLines
open SmoothManifolds.ModelData Frames FrameEquivalence SmoothFrames ChernForm
open Specs.Geo0702.Core.Principal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

variable {n t r : ℕ} {X Y P : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] {T : Manifold t .euclidean Y}

structure Domains (Y : Type) [TopologicalSpace Y] where
  U : Y → Set Y
  op : ∀ i, IsOpen (U i)
  covers : ∀ y, ∃ i, y ∈ U i

abbrev Sections {C : Model r} (B : Principal C T P) (D : Domains Y) :=
  ∀ i, FormData.LocalSection B (D.U i) (D.op i)

def cover {C : Model r} (B : Principal C T P) (D : Domains Y) (s : Sections B D) :
    ConnectionCharts.Cover B Y := ⟨D.U,D.op,D.covers,s⟩

structure Line (T : Manifold t .euclidean Y) (D : Domains Y) (M : Model 1) where
  V : VBundle ℂ Y
  A : Lift T V
  metric : V.Metric
  total : Type
  [top : TopologicalSpace total]
  B : Principal M T total
  J : Link (U 1).subtype B.toPrincipalBundle V (some metric)
  eval : Evaluates (B := B) A J
  s : Sections B D

attribute [instance] Line.top

def Matches {C : Model r} (B : Principal C T P) (D : Domains Y) (s : Sections B D)
    {M : Model 1} (l : Line T D M) (a : Fin r) : Prop :=
  ∀ (i j : Y) {k : ℕ} {Z : Type} [TopologicalSpace Z] (R : Manifold k .euclidean Z)
    (x : Z → D.U i) (y : Z → D.U j) (g : Z → U r),
    IsSmooth R (openManifold T _ (D.op i)) x →
    IsSmooth R (openManifold T _ (D.op j)) y → IsSmooth R C.L g →
    (∀ z, (s j).toFun (y z) = B.action.act ((s i).toFun (x z)) (g z)) →
    ∃ u : Z → U 1, IsSmooth R M.L u ∧
      (∀ z, (l.s j).toFun (y z) = l.B.action.act ((l.s i).toFun (x z)) (u z)) ∧
      ∀ z v, (g z).val v a = (u z).val (fun _ => v a) 0

def Diagonal (g : U r) : Prop :=
  ∀ a, g.val (Pi.single a 1) = entry a a g • Pi.single a 1

def resultType : Prop :=
  ∀ {n t : ℕ} {X Y P : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {T : Manifold t .euclidean Y}
    {V : VBundle ℂ X} {C : Model V.rank}
    (A : Lift S V) (m : V.Metric) (B : Principal C S P)
    (J : Link (U V.rank).subtype B.toPrincipalBundle V (some m)), Evaluates (B := B) A J →
  ∀ (f : C(Y,X)), IsSmooth T S f →
  ∀ (D : Domains Y) (q : ∀ i, D.U i → P),
    (∀ i, IsSmooth (openManifold T _ (D.op i)) B.totalManifold (q i)) →
    (∀ i y, B.proj (q i y) = f y.val) →
    (∀ i j (x : D.U i) (y : D.U j) g, x.val = y.val → q j y = B.action.act (q i x) g → Diagonal g) →
  ∃ (E : SmoothPrincipalPullback B T f f.continuous) (s : Sections E.bundle D),
    (∀ i y, ((s i).toFun y).val = (y.val,q i y)) ∧
    ∃ (M : Model 1) (l : Fin V.rank → Line T D M),
      Nonempty (Characteristic.LineSplitting (V.pullback f) (fun a => (l a).V)) ∧
      ∀ a, Matches E.bundle D s (l a) a

end JointTopology.Bundles.ChernFlagLines
