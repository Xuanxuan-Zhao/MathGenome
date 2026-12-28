import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
open Bundle
open scoped Bundle
namespace JointTopology.Bundles.Frames
universe u
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

abbrev Std (𝕜 : Type) (n : ℕ) := Fin n → 𝕜

abbrev GeneralLinear (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := Std 𝕜 n ≃ₗ[𝕜] Std 𝕜 n

scoped instance groupTopology (𝕜 : Type) [RCLike 𝕜] (n : ℕ) :
    TopologicalSpace (GeneralLinear 𝕜 n) :=
  TopologicalSpace.induced (fun g => LinearMap.toMatrix' g.toLinearMap) inferInstance

def pairing {n : ℕ} (v w : Std 𝕜 n) : 𝕜 := ∑ i, star (v i) * w i

/-- The orthogonal or unitary subgroup, including rank zero. -/
def isometryGroup (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Subgroup (GeneralLinear 𝕜 n) where
  carrier := {g | ∀ v w, pairing (g v) (g w) = pairing v w}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh v w
    exact (hg (h v) (h w)).trans (hh v w)
  inv_mem' := by
    intro g hg v w
    change pairing (g.symm v) (g.symm w) = pairing v w
    simpa using (hg (g.symm v) (g.symm w)).symm

variable (V : JointTopology.VBundle 𝕜 X)

structure Frame where
  base : X
  iso : Std 𝕜 V.rank ≃ₗ[𝕜] V.E base

def orthonormal (m : V.Metric) (a : Frame V) : Prop :=
  ∀ v w, m.inner a.base (a.iso v) (a.iso w) = pairing v w

def right (a : Frame V) (g : GeneralLinear 𝕜 V.rank) : Frame V :=
  ⟨a.base, g.trans a.iso⟩

abbrev Chart := Trivialization V.F (π V.F V.E)

def coordinates (e : Chart V) [MemTrivializationAtlas e] (x : X) (h : x ∈ e.baseSet) :
    V.E x ≃ₗ[𝕜] Std 𝕜 V.rank :=
  (e.linearEquivAt 𝕜 x h).trans V.standard.toLinearEquiv

def frameCoordinates (e : Chart V) [MemTrivializationAtlas e] (a : Frame V)
    (h : a.base ∈ e.baseSet) : GeneralLinear 𝕜 V.rank :=
  a.iso.trans (coordinates V e a.base h)

def matrix (e : Chart V) [MemTrivializationAtlas e] (a : Frame V) (h : a.base ∈ e.baseSet) :
    Matrix (Fin V.rank) (Fin V.rank) 𝕜 :=
  LinearMap.toMatrix' (frameCoordinates V e a h).toLinearMap

/-- Generate by chart preimages of open subsets of the product. -/
@[instance_reducible] def chartTopology {P : Type u} {M : Type} [TopologicalSpace M] (p : P → X)
    (c : ∀ e : Chart V, [MemTrivializationAtlas e] → ∀ a : P, p a ∈ e.baseSet → M) :
    TopologicalSpace P :=
  TopologicalSpace.generateFrom {s | ∃ (e : Chart V) (he : MemTrivializationAtlas e)
    (U : Set (X × M)), IsOpen U ∧ s = {a | ∃ h : p a ∈ e.baseSet, (p a, @c e he a h) ∈ U}}

instance frameTopology : TopologicalSpace (Frame V) :=
  chartTopology V Frame.base (matrix V)

abbrev OrthoFrame (m : V.Metric) := {a : Frame V // orthonormal V m a}

def orthoRight (m : V.Metric) (a : OrthoFrame V m) (g : isometryGroup 𝕜 V.rank) :
    OrthoFrame V m :=
  ⟨right V a.val g.val, fun v w => (a.property (g.val v) (g.val w)).trans (g.property v w)⟩

variable {A B : Type} [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]

abbrev Line (𝕜 A : Type) [RCLike 𝕜] [AddCommGroup A] [Module 𝕜 A] :=
  {L : Submodule 𝕜 A // Module.finrank 𝕜 L = 1}

structure FullFlag (𝕜 A : Type) [RCLike 𝕜] [AddCommGroup A] [Module 𝕜 A] (n : ℕ) where
  spaces : Fin (n+1) → Submodule 𝕜 A
  nested : Monotone spaces
  dim : ∀ i, Module.finrank 𝕜 (spaces i) = i.val

def mapLine (e : A ≃ₗ[𝕜] B) (l : Line 𝕜 A) : Line 𝕜 B :=
  ⟨l.val.map e.toLinearMap, (e.submoduleMap l.val).finrank_eq.symm.trans l.property⟩

def mapFlag {n : ℕ} (e : A ≃ₗ[𝕜] B) (f : FullFlag 𝕜 A n) : FullFlag 𝕜 B n where
  spaces i := (f.spaces i).map e.toLinearMap
  nested _ _ h := Submodule.map_mono (f.nested h)
  dim i := (e.submoduleMap (f.spaces i)).finrank_eq.symm.trans (f.dim i)

/-- Subspace coordinates in a splitting, with the first summand as domain. -/
def graphChart {k l : ℕ} (e : (Std 𝕜 k × Std 𝕜 l) ≃ₗ[𝕜] A)
    (t : Matrix (Fin l) (Fin k) 𝕜) : Submodule 𝕜 A :=
  (Matrix.toLin' t).graph.map e.toLinearMap

@[instance_reducible] def subspaceTopology (𝕜 A : Type) [RCLike 𝕜] [AddCommGroup A] [Module 𝕜 A] :
    TopologicalSpace (Submodule 𝕜 A) :=
  TopologicalSpace.generateFrom {s | ∃ (k l : ℕ) (e : (Std 𝕜 k × Std 𝕜 l) ≃ₗ[𝕜] A)
    (U : Set (Matrix (Fin l) (Fin k) 𝕜)), IsOpen U ∧ s = graphChart e '' U}

attribute [scoped instance] subspaceTopology

instance flagTopology (n : ℕ) : TopologicalSpace (FullFlag 𝕜 A n) :=
  TopologicalSpace.induced FullFlag.spaces inferInstance

structure Projective where
  base : X
  line : Line 𝕜 (V.E base)

structure Flag where
  base : X
  flag : FullFlag 𝕜 (V.E base) V.rank

def lineCoordinates (e : Chart V) [MemTrivializationAtlas e] (a : Projective V)
    (h : a.base ∈ e.baseSet) := mapLine (coordinates V e a.base h) a.line

def flagCoordinates (e : Chart V) [MemTrivializationAtlas e] (a : Flag V)
    (h : a.base ∈ e.baseSet) := mapFlag (coordinates V e a.base h) a.flag

instance projectiveTopology : TopologicalSpace (Projective V) :=
  chartTopology V Projective.base (lineCoordinates V)

instance totalFlagTopology : TopologicalSpace (Flag V) :=
  chartTopology V Flag.base (flagCoordinates V)

structure Tautological where
  base : Projective V
  vector : ↥(base.line.val)

instance tautologicalTopology : TopologicalSpace (Tautological V) :=
  TopologicalSpace.induced (fun a => (a.base, (⟨a.base.base, a.vector.val⟩ : V.Total))) inferInstance

/-- Scalar coordinate on the affine patch where the i-th coordinate of the
line is nonzero, using the generator normalized to have i-th coordinate one. -/
def tautologicalCoordinate (e : Chart V) [MemTrivializationAtlas e] (i : Fin V.rank)
    (a : Tautological V) (h : a.base.base ∈ e.baseSet)
    (_hi : ∃ v ∈ (lineCoordinates V e a.base h).val, v i ≠ 0) : 𝕜 :=
  coordinates V e a.base.base h a.vector.val i

def normSq (m : V.Metric) (a : V.Total) : ℝ := RCLike.re (m.inner a.1 a.2 a.2)

abbrev Sphere (m : V.Metric) := {a : V.Total // normSq V m a = 1}
abbrev Disk (m : V.Metric) := {a : V.Total // normSq V m a ≤ 1}

structure RankPieces (𝕜 : Type) [RCLike 𝕜] (X : Type u) [TopologicalSpace X] where
  rank : X → ℕ
  clopen : ∀ n, IsClopen {x | rank x = n}
  piece : ∀ n, JointTopology.VBundle 𝕜 {x // rank x = n}
  rank_piece : ∀ n, (piece n).rank = n

/-- Disjoint union, with the coproduct topology, of any of the constructions. -/
abbrev onPieces (D : RankPieces 𝕜 X)
    (T : ∀ n, JointTopology.VBundle 𝕜 {x // D.rank x = n} → Type u) :=
  Σ n, T n (D.piece n)

namespace Expected
abbrev StdType := type_of% @JointTopology.Bundles.Frames.Std
abbrev StdValue : StdType := @JointTopology.Bundles.Frames.Std
abbrev GeneralLinearType := type_of% @JointTopology.Bundles.Frames.GeneralLinear
abbrev GeneralLinearValue : GeneralLinearType := @JointTopology.Bundles.Frames.GeneralLinear
abbrev groupTopologyType := type_of% @JointTopology.Bundles.Frames.groupTopology
abbrev groupTopologyValue : groupTopologyType := @JointTopology.Bundles.Frames.groupTopology
abbrev pairingType := type_of% @JointTopology.Bundles.Frames.pairing
abbrev pairingValue : pairingType := @JointTopology.Bundles.Frames.pairing
abbrev isometryGroupType := type_of% @JointTopology.Bundles.Frames.isometryGroup
abbrev isometryGroupValue : isometryGroupType := @JointTopology.Bundles.Frames.isometryGroup
abbrev FrameType := type_of% @JointTopology.Bundles.Frames.Frame
abbrev FrameValue : FrameType := @JointTopology.Bundles.Frames.Frame
abbrev orthonormalType := type_of% @JointTopology.Bundles.Frames.orthonormal
abbrev orthonormalValue : orthonormalType := @JointTopology.Bundles.Frames.orthonormal
abbrev rightType := type_of% @JointTopology.Bundles.Frames.right
abbrev rightValue : rightType := @JointTopology.Bundles.Frames.right
abbrev ChartType := type_of% @JointTopology.Bundles.Frames.Chart
abbrev ChartValue : ChartType := @JointTopology.Bundles.Frames.Chart
abbrev coordinatesType := type_of% @JointTopology.Bundles.Frames.coordinates
abbrev coordinatesValue : coordinatesType := @JointTopology.Bundles.Frames.coordinates
abbrev frameCoordinatesType := type_of% @JointTopology.Bundles.Frames.frameCoordinates
abbrev frameCoordinatesValue : frameCoordinatesType := @JointTopology.Bundles.Frames.frameCoordinates
abbrev matrixType := type_of% @JointTopology.Bundles.Frames.matrix
abbrev matrixValue : matrixType := @JointTopology.Bundles.Frames.matrix
abbrev chartTopologyType := type_of% @JointTopology.Bundles.Frames.chartTopology
abbrev chartTopologyValue : chartTopologyType := @JointTopology.Bundles.Frames.chartTopology
abbrev frameTopologyType := type_of% @JointTopology.Bundles.Frames.frameTopology
abbrev frameTopologyValue : frameTopologyType := @JointTopology.Bundles.Frames.frameTopology
abbrev OrthoFrameType := type_of% @JointTopology.Bundles.Frames.OrthoFrame
abbrev OrthoFrameValue : OrthoFrameType := @JointTopology.Bundles.Frames.OrthoFrame
abbrev orthoRightType := type_of% @JointTopology.Bundles.Frames.orthoRight
abbrev orthoRightValue : orthoRightType := @JointTopology.Bundles.Frames.orthoRight
abbrev LineType := type_of% @JointTopology.Bundles.Frames.Line
abbrev LineValue : LineType := @JointTopology.Bundles.Frames.Line
abbrev FullFlagType := type_of% @JointTopology.Bundles.Frames.FullFlag
abbrev FullFlagValue : FullFlagType := @JointTopology.Bundles.Frames.FullFlag
abbrev mapLineType := type_of% @JointTopology.Bundles.Frames.mapLine
abbrev mapLineValue : mapLineType := @JointTopology.Bundles.Frames.mapLine
abbrev mapFlagType := type_of% @JointTopology.Bundles.Frames.mapFlag
abbrev mapFlagValue : mapFlagType := @JointTopology.Bundles.Frames.mapFlag
abbrev graphChartType := type_of% @JointTopology.Bundles.Frames.graphChart
abbrev graphChartValue : graphChartType := @JointTopology.Bundles.Frames.graphChart
abbrev subspaceTopologyType := type_of% @JointTopology.Bundles.Frames.subspaceTopology
abbrev subspaceTopologyValue : subspaceTopologyType := @JointTopology.Bundles.Frames.subspaceTopology
abbrev flagTopologyType := type_of% @JointTopology.Bundles.Frames.flagTopology
abbrev flagTopologyValue : flagTopologyType := @JointTopology.Bundles.Frames.flagTopology
abbrev ProjectiveType := type_of% @JointTopology.Bundles.Frames.Projective
abbrev ProjectiveValue : ProjectiveType := @JointTopology.Bundles.Frames.Projective
abbrev FlagType := type_of% @JointTopology.Bundles.Frames.Flag
abbrev FlagValue : FlagType := @JointTopology.Bundles.Frames.Flag
abbrev lineCoordinatesType := type_of% @JointTopology.Bundles.Frames.lineCoordinates
abbrev lineCoordinatesValue : lineCoordinatesType := @JointTopology.Bundles.Frames.lineCoordinates
abbrev flagCoordinatesType := type_of% @JointTopology.Bundles.Frames.flagCoordinates
abbrev flagCoordinatesValue : flagCoordinatesType := @JointTopology.Bundles.Frames.flagCoordinates
abbrev projectiveTopologyType := type_of% @JointTopology.Bundles.Frames.projectiveTopology
abbrev projectiveTopologyValue : projectiveTopologyType := @JointTopology.Bundles.Frames.projectiveTopology
abbrev totalFlagTopologyType := type_of% @JointTopology.Bundles.Frames.totalFlagTopology
abbrev totalFlagTopologyValue : totalFlagTopologyType := @JointTopology.Bundles.Frames.totalFlagTopology
abbrev TautologicalType := type_of% @JointTopology.Bundles.Frames.Tautological
abbrev TautologicalValue : TautologicalType := @JointTopology.Bundles.Frames.Tautological
abbrev tautologicalTopologyType := type_of% @JointTopology.Bundles.Frames.tautologicalTopology
abbrev tautologicalTopologyValue : tautologicalTopologyType := @JointTopology.Bundles.Frames.tautologicalTopology
abbrev tautologicalCoordinateType := type_of% @JointTopology.Bundles.Frames.tautologicalCoordinate
abbrev tautologicalCoordinateValue : tautologicalCoordinateType := @JointTopology.Bundles.Frames.tautologicalCoordinate
abbrev normSqType := type_of% @JointTopology.Bundles.Frames.normSq
abbrev normSqValue : normSqType := @JointTopology.Bundles.Frames.normSq
abbrev SphereType := type_of% @JointTopology.Bundles.Frames.Sphere
abbrev SphereValue : SphereType := @JointTopology.Bundles.Frames.Sphere
abbrev DiskType := type_of% @JointTopology.Bundles.Frames.Disk
abbrev DiskValue : DiskType := @JointTopology.Bundles.Frames.Disk
abbrev RankPiecesType := type_of% @JointTopology.Bundles.Frames.RankPieces
abbrev RankPiecesValue : RankPiecesType := @JointTopology.Bundles.Frames.RankPieces
abbrev onPiecesType := type_of% @JointTopology.Bundles.Frames.onPieces
abbrev onPiecesValue : onPiecesType := @JointTopology.Bundles.Frames.onPieces
end Expected
end JointTopology.Bundles.Frames
