import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRelativeJets
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.WeakWhitney
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.DoubleCover

noncomputable section
namespace JointTopology.PairData
open SmoothManifolds ModelData TangentData OrientationData OrientationCoverData
  DoubleData Set Module RegularLevelData

abbrev Line := Euclidean 1
abbrev Axis := Manifold 1 .euclidean Line
def time (s : unitInterval) : Line := fun _ => s.val

variable {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold m a M} {L : Axis}

def Regular (g : SmoothMaps L S) (x : Line) : Prop :=
  jetExtension 1 g x ∉ RankJets.locus L S 0

def Simple (g : SmoothMaps L S) (P : Set M) (C : Set Line) : Prop :=
  InjOn g.val C ∧ (∀ x ∈ C, Regular g x) ∧
    ∀ x ∈ C, g.val x ∈ P → x = 0 ∨ x = 1

def Apart (g h : SmoothMaps L S) (C : Set Line) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, g.val x ≠ h.val y

def Relative (g h : SmoothMaps L S) (C : Set Line) : Prop :=
  EqOn h.val g.val C ∧ ∃ H : unitInterval × unitInterval → M, Continuous H ∧
    (∀ t, H (0,t) = g.val (time t)) ∧ (∀ t, H (1,t) = h.val (time t)) ∧
    ∀ s t, time t ∈ C → H (s,t) = g.val (time t)

def relativeType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold m a M} {L : Axis}, IsBoundaryless L → IsBoundaryless S → 3 ≤ m →
    ∀ (C : Set Line), closure (interior C) = C → 0 ∈ C → 1 ∈ C →
    ∀ P : Set M, P.Countable → ∀ g h : SmoothMaps L S,
    Simple g P C → Simple h P C → Apart g h C →
    ∃ u v : SmoothMaps L S, Relative g u C ∧ Relative h v C ∧
      Simple u P univ ∧ Simple v P univ ∧ Apart u v univ

def reversingType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), ¬ Nonempty (DetData.SmoothOrientation S) →
    ∀ x : Space S, Nonempty (Path x (deck S x))

abbrev Ambient (m : ℕ) := Manifold (m+m) .euclidean (Euclidean (m+m))
variable {T : Ambient m}

def SignAt (t : DetData.SmoothOrientation T) (f : M → Euclidean (m+m))
    (x y : Space S) (s : ℝ) : Prop :=
  DoublePair f x.1 y.1 ∧ ∃ (A : TangentSpace S x.1 →ₗ[ℝ] TangentSpace T (f x.1))
    (B : TangentSpace S y.1 →ₗ[ℝ] TangentSpace T (f x.1))
    (p : Basis (Fin m) ℝ (TangentSpace S x.1)) (q : Basis (Fin m) ℝ (TangentSpace S y.1))
    (e : Basis (Fin (m+m)) ℝ (TangentSpace T (f x.1))),
    AtValue S T f x.1 (f x.1) A ∧ AtValue S T f y.1 (f x.1) B ∧
    IsCompl (LinearMap.range A) (LinearMap.range B) ∧
    IsPositive x.2 (exteriorPower.ιMulti ℝ m p) ∧
    IsPositive y.2 (exteriorPower.ιMulti ℝ m q) ∧
    IsPositive (t.val (f x.1)) (exteriorPower.ιMulti ℝ (m+m) e) ∧
    let E := e.reindex finSumFinEquiv.symm
    orderedSign (LinearMap.toMatrix p E A) (LinearMap.toMatrix q E B) = s

def Bad {N : Type} (f : M → N) := {x | ∃ y, DoublePair f x y}

def LiftArc (g : SmoothMaps L S) (w : unitInterval → Space S) :=
  Continuous w ∧ ∀ t, projection S (w t) = g.val (time t)

def pairingType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M) (L : Axis) (T : Ambient m),
    IsClosedManifold S → 3 ≤ m → HasStandardEuclideanChart L →
    HasStandardEuclideanChart T → ∀ (t : DetData.SmoothOrientation T)
    (f : M → Euclidean (m+m)), IsSmoothImmersion S T f →
    (Bad f).Finite → TripleFree f → (∀ x y, DoublePair f x y → TransverseDouble S T f x y) →
    ∀ p r q z, DoublePair f p r → DoublePair f q z → f p ≠ f q →
    (Odd m ∨ (¬ Nonempty (DetData.SmoothOrientation S)) ∨
      ∃ (o : DetData.SmoothOrientation S) (s : ℝ),
        HasOrderedSign o t f p r s ∧ HasOrderedSign o t f q z (-s)) →
    ∃ (g h : SmoothMaps L S) (u v : unitInterval → Space S) (s : ℝ),
      g.val 0 = p ∧ h.val 0 = r ∧
      ((g.val 1 = q ∧ h.val 1 = z) ∨ (Odd m ∧ g.val 1 = z ∧ h.val 1 = q)) ∧
      Simple g (Bad f) univ ∧ Simple h (Bad f) univ ∧ Apart g h univ ∧
      IsSmoothImmersion L S g.val ∧ IsSmoothImmersion L S h.val ∧
      IsSmoothImmersion L T (f ∘ g.val) ∧ IsSmoothImmersion L T (f ∘ h.val) ∧
      Function.Injective (f ∘ g.val) ∧ Function.Injective (f ∘ h.val) ∧
      (∀ x y, f (g.val x) = f (h.val y) ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1)) ∧
      LiftArc g u ∧ LiftArc h v ∧ s ≠ 0 ∧ SignAt t f (u 0) (v 0) s ∧
        SignAt t f (u 1) (v 1) (-s)
end JointTopology.PairData
