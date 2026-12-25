import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalClassifying_Projective
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WhitneySum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FieldProducts
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.Field.ZMod

noncomputable section

namespace JointGeometry.BO.Specs

open CategoryTheory Bundle
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.CupProduct (H HStar hPullback)
open P202Specs.RealProjectiveRing (cupPower)
open JointGeometry.CohomologyRing.Specs (F₂ naturalRing)
open JointGeometry.UniversalBundle
open JointGeometry.UniversalClassifying
open JointGeometry.Flags.Specs
open JointGeometry.WhitneySum.Specs (LineDecomposition)
open JointGeometry.RPInfinite.Specs (Projective Sphere antipode projection stage space)
open _root_.Specs.JointGeometry.GEO13_UniversalClassifying_Projective (IsRankOneComparison)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (MetricBundleMap)
open _root_.Specs.Geo0702.Spin.OrientationClass (SignBundle w1)
open Geo0702.ThomData.Spec (bundlePair eulerClass)
open Geo0702.Cohomology.Spec (Relative)
open JointGeometry.ThomIso.Specs (Normalized FiberNorm)

abbrev cohomology (X : TopCat) := HStar F₂ X
abbrev projectiveProduct (n : ℕ) := TopCat.of (Fin n → Projective)
abbrev flagSpace (n : ℕ) := TopCat.of (OrderedFlags n)

scoped instance (X : TopCat) : DirectSum.GRing (H F₂ X) :=
  (naturalRing.ring X).gradedRing
scoped instance (X : TopCat) : DirectSum.GAlgebra F₂ (H F₂ X) :=
  (naturalRing.ring X).algebra

abbrev homogeneous {X : TopCat} (i : ℕ) := DirectSum.of (H F₂ X) i
abbrev pullback {X Y : TopCat} (f : X ⟶ Y) := naturalRing.pullback f

def coordinate (n : ℕ) (i : Fin n) : projectiveProduct n ⟶ space :=
  TopCat.ofHom ⟨fun x => x i, continuous_apply i⟩

def lineCoordinate (n : ℕ) (i : Fin n) : C(OrderedFlags n, BO 1) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

def productGenerator (u : H F₂ space 1) {n : ℕ} (i : Fin n) :
    H F₂ (projectiveProduct n) 1 :=
  hPullback F₂ (coordinate n i) 1 u

def IsProjectiveGenerator (u : H F₂ space 1) : Prop :=
  (∃ e : Polynomial F₂ ≃ₐ[F₂] cohomology space,
    ∀ n : ℕ, e (Polynomial.X ^ n) =
      homogeneous n (cupPower (naturalRing.ring space) u n)) ∧
  ∀ m n : ℕ, n ≤ m →
    Function.Bijective (fun r : F₂ =>
      r • hPullback F₂ (stage m) n (cupPower (naturalRing.ring space) u n))

/-- A metric bundle with total space identified with the actual universal pullback.
The ambient vector coordinates determine both its linear operations and metric. -/
structure TautologicalModel {X : Type} [TopologicalSpace X] {m : ℕ}
    (f : C(X, BO (m + 1))) where
  Fiber : X → Type
  addGroup : ∀ x, AddCommGroup (Fiber x)
  module : letI := addGroup; ∀ x, Module ℝ (Fiber x)
  topology : TopologicalSpace (TotalSpace (Euclidean (m + 1)) Fiber)
  Index : Type
  bundle : letI := addGroup; letI := module; letI := topology; MetricBundle m Index Fiber
  total : TotalSpace (Euclidean (m + 1)) Fiber ≃ₜ UniversalPullback f
  over : ∀ p, (total p).val.1 = p.proj
  linear : letI := addGroup; letI := module
    ∀ x, IsLinearMap ℝ (fun v : Fiber x => universalVector (m + 1) (total ⟨x, v⟩).val.2)
  metric : letI := addGroup; letI := module; letI := topology
    ∀ x a b, bundle.metric x a b =
      ∑' j : ℕ, universalVector (m + 1) (total ⟨x, a⟩).val.2 j *
        universalVector (m + 1) (total ⟨x, b⟩).val.2 j

attribute [instance] TautologicalModel.addGroup TautologicalModel.module TautologicalModel.topology

def TautologicalModel.vector {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f) (x : X) (a : B.Fiber x) : ℕ → ℝ :=
  universalVector (m + 1) (B.total ⟨x, a⟩).val.2

abbrev UniversalModel (m : ℕ) := TautologicalModel (ContinuousMap.id (BO (m + 1)))

def IsUniversalWhitneyFamily (w : ∀ n i : ℕ, H F₂ (TopCat.of (BO n)) i)
    (B : ∀ m, UniversalModel m) : Prop :=
  (∀ i, w 0 i = whitneyZeroValue _ i) ∧
  ∀ m i, w (m + 1) i = whitneyValue (B m).bundle i

/-- Unit frames of the tautological metric line identify the given cover,
including the sign action and the ambient vector of each frame. -/
def HasLineNormalization (B : UniversalModel 0)
    (e : Projective ≃ₜ BO 1) (u : H F₂ space 1) : Prop :=
  let A := lineAtlasOfMetric B.bundle
  ∃ (m : FiberNorm A) (P : SignBundle (BO 1) (JointGeometry.EulerBundle.Specs.UnitVectors A m))
    (F : Sphere ≃ₜ JointGeometry.EulerBundle.Specs.UnitVectors A m)
    (t : Relative F₂ (bundlePair A) 1),
    (∀ p, m.length p ^ 2 = B.bundle.metric p.proj p.2 p.2) ∧
    JointGeometry.EulerBundle.Specs.IsUnitCover A m P ∧
    (∀ x, P.proj (F x) = e (projection x)) ∧
    (∀ x, B.vector (F x).val.proj (F x).val.2 = x.val) ∧
    (∀ x, F (antipode x) = P.action.act (F x) ⟨-1⟩) ∧
    Normalized A t ∧ whitneyValue B.bundle 1 = eulerClass F₂ A t ∧
    eulerClass F₂ A t = w1 P ∧
    hPullback F₂ (stage 1) 1
      (hPullback F₂ (TopCat.ofHom ⟨e, e.continuous⟩) 1 (whitneyValue B.bundle 1)) ≠ 0 ∧
    hPullback F₂ (TopCat.ofHom ⟨e, e.continuous⟩) 1 (whitneyValue B.bundle 1) = u

def IsFlagProjection {n : ℕ} (p : C(OrderedFlags n, BO n)) : Prop :=
  ∀ N (A : FiniteFrames n N),
    p ⟨orderedLines A, ⟨N, A, rfl⟩⟩ = ofStage (coordinateInclusion n) N (finiteSpan A)

/-- The actual metric flag over the span map, and the orthogonal splitting by
the pullbacks of the tautological line under the ordered coordinates. -/
def HasOrderedSplitting {m : ℕ} (B : UniversalModel m) (L : UniversalModel 0)
    (p : C(OrderedFlags (m + 1), BO (m + 1)))
    (x : Fin (m + 1) → H F₂ (flagSpace (m + 1)) 1) : Prop :=
  ∃ (F : FlagSpace B.bundle ≃ₜ OrderedFlags (m + 1))
    (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (S : LineDecomposition (E := A.Fiber) (L := fun i => (D i).Fiber)),
    (∃ g : MetricBundleMap A.bundle B.bundle p,
      ∀ q v, B.vector (p q) (g.fiber q v) = A.vector q v) ∧
    (∀ i, ∃ g : MetricBundleMap (D i).bundle L.bundle (lineCoordinate (m + 1) i),
      ∀ q v, L.vector (lineCoordinate (m + 1) i q) (g.fiber q v) = (D i).vector q v) ∧
    (∀ q : FlagSpace B.bundle, p (F q) = q.val.1) ∧
    (∀ q i, Set.range (fun v : flagLine B.bundle i q => B.vector q.val.1 v.val) =
      Set.range (fun v : (D i).Fiber (F q) => (D i).vector (F q) v)) ∧
    (∀ q v, A.vector q v = ∑ i, (D i).vector q (S.fiber q v i)) ∧
    ∀ i, whitneyValue (D i).bundle 1 = x i

def IsStabilization {n : ℕ} (s : C(BO n, BO (n + 1))) : Prop :=
  ∀ N (P : Grassmannian n N), s (ofStage (coordinateInclusion n) N P) =
    ofStage (coordinateInclusion (n + 1)) (1 + N) (stabilize n N P)

def projectiveFiniteHomologyType : Prop :=
  ∀ n : ℕ, FiniteDimensional F₂ (Homology.Specs.H F₂ space n)

def projectiveProductPresentationType : Prop :=
  ∀ u, IsProjectiveGenerator u → ∀ n : ℕ,
    ∃ q : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (projectiveProduct n),
      ∀ i, q (MvPolynomial.X i) = homogeneous 1 (productGenerator u i)

/-- The symmetric-polynomial step applied to pullback of the characteristic classes. -/
def IsUniversalPresentation (n : ℕ) (w : ∀ i : ℕ, H F₂ (TopCat.of (BO n)) i) : Prop :=
  ∃ E : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (TopCat.of (BO n)),
    ∀ i : Fin n, E (MvPolynomial.X i) = homogeneous (i.val + 1) (w (i.val + 1))

def HasFlagRing (u : H F₂ space 1) (e : Projective ≃ₜ BO 1) (n : ℕ)
    (p : C(OrderedFlags n, BO n)) (w : ∀ i : ℕ, H F₂ (TopCat.of (BO n)) i) : Prop :=
  ∃ (h : ContinuousMap.HomotopyEquiv (OrderedFlags n) (Fin n → Projective))
    (q : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (projectiveProduct n))
    (Q : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (flagSpace n)),
    (∀ L i, h.toFun L i = e.symm (L.val i)) ∧
    (∀ i, q (MvPolynomial.X i) = homogeneous 1 (productGenerator u i)) ∧
    (∀ a, Q a = pullback (TopCat.ofHom h.toFun) (q a)) ∧
    Function.Injective (pullback (TopCat.ofHom p)) ∧
    (∀ (σ : Equiv.Perm (Fin n)),
      ∃ r : C(OrderedFlags n, OrderedFlags n), (∀ L i, (r L).val (σ i) = L.val i) ∧
        ∀ L, p (r L) = p L) ∧
    (∀ a, a ∈ Set.range (pullback (TopCat.ofHom p)) ↔ (Q.symm a).IsSymmetric) ∧
    ∀ i : Fin n, pullback (TopCat.ofHom p) (homogeneous (i.val + 1) (w (i.val + 1))) =
      Q (MvPolynomial.esymm (Fin n) F₂ (i.val + 1))

def degreeOneNormalizationType : Prop :=
  ∀ (u a : H F₂ space 1), IsProjectiveGenerator u →
    hPullback F₂ (stage 1) 1 a ≠ 0 → a = u

/-- Once the pullback lies in the invariants, the elementary generators
give both the exact image and the graded polynomial presentation. -/
def symmetricPresentationType : Prop :=
  ∀ (n : ℕ) (X Y : TopCat.{0}) (f : X ⟶ Y)
    (Q : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology X)
    (w : ∀ i : ℕ, H F₂ Y i),
    Function.Injective (pullback f) →
    (∀ a, (Q.symm (pullback f a)).IsSymmetric) →
    (∀ i : Fin n, pullback f (homogeneous (i.val + 1) (w (i.val + 1))) =
      Q (MvPolynomial.esymm (Fin n) F₂ (i.val + 1))) →
    (∀ a, a ∈ Set.range (pullback f) ↔ (Q.symm a).IsSymmetric) ∧
    ∃ E : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology Y,
      ∀ i : Fin n, E (MvPolynomial.X i) = homogeneous (i.val + 1) (w (i.val + 1))

/-- All witnesses refer to the same universal classes and projective generator. -/
def universalRingType : Prop :=
  ∃ (B : ∀ m, UniversalModel m)
    (w : ∀ n i : ℕ, H F₂ (TopCat.of (BO n)) i)
    (e : Projective ≃ₜ BO 1) (u : H F₂ space 1)
    (p : ∀ n, C(OrderedFlags n, BO n)),
    IsUniversalWhitneyFamily w B ∧ IsRankOneComparison e ∧ IsProjectiveGenerator u ∧
    HasLineNormalization (B 0) e u ∧
    (∀ n, IsFlagProjection (p n) ∧ HasFlagRing u e n (p n) (w n) ∧
      IsUniversalPresentation n (w n)) ∧
    (∀ m, HasOrderedSplitting (B m) (B 0) (p (m + 1))
      (fun i => hPullback F₂ (TopCat.ofHom (lineCoordinate (m + 1) i)) 1
        (w 1 1))) ∧
    (∀ n i, hPullback F₂ (TopCat.ofHom (lineCoordinate n i)) 1 (w 1 1) =
      hPullback F₂ (TopCat.ofHom ⟨fun L : OrderedFlags n => e.symm (L.val i),
        e.symm.continuous.comp (lineCoordinate n i).continuous⟩) 1 u) ∧
    ∀ n, ∃ s : C(BO n, BO (n + 1)), IsStabilization s ∧
      (∀ i ≤ n, hPullback F₂ (TopCat.ofHom s) i (w (n + 1) i) = w n i) ∧
      hPullback F₂ (TopCat.ofHom s) (n + 1) (w (n + 1) (n + 1)) = 0

end JointGeometry.BO.Specs
