import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ZeroLocus
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WhitneySum
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.RealProjectiveSpace
import Mathlib.LinearAlgebra.Contraction

noncomputable section

open CategoryTheory Bundle Topology
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.ProjectiveData
open SmoothManifolds.Projective (projectiveManifold projectiveChart projectiveChart_spec)
open SmoothManifolds.SphereTorusData (Sphere)
open SmoothManifolds.ProductData (ProductCoordinates productAtlas)
open SmoothManifolds.AtlasData (maximalExtension)
open SmoothManifolds.TangentData (TangentSpace)
open SmoothManifolds.TangentBundleData (TangentBundleStructure)
open SmoothManifolds.BundleOperationsData
open SmoothManifolds.BundleData (SmoothVectorBundle)
open JointGeometry.Smooth (Manifold IsClosedManifold IsSmoothMap IsSmoothEmbedding)
open JointGeometry.ThomIso.Specs (F₂ Normalized)
open JointGeometry.CompactDuality.Specs (RepresentsCap)
open JointGeometry.ZeroLocus.Specs (graph zeros IsTransverse NormalIdentification)
open _root_.Specs.JointGeometry.GEO13_Fundamental (closedClassValue)
open JointGeometry.Homology.Specs (H homologyFunctor)
open Geo0702.ThomData.Spec (ofSmoothBundle bundlePair eulerClass)
open Geo0702.Cohomology.Spec (Absolute Relative pullback)
open scoped TensorProduct InnerProductSpace

namespace JointGeometry.ProjectiveTangent.Specs

abbrev RP := RealProjectiveSpace
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The line represented by a unit vector; negating the representative preserves the span. -/
def lineSubmodule {n : ℕ} (p : RP n) : Submodule ℝ (Ambient n) :=
  Quotient.lift (fun v : Sphere n => ℝ ∙ (WithLp.toLp 2 v.val : Ambient n)) (by
    intro x y h
    rcases h with h | h
    · rw [h]
    · rw [h]
      change ℝ ∙ (WithLp.toLp 2 (-y.val) : Ambient n) = ℝ ∙ (WithLp.toLp 2 y.val : Ambient n)
      simpa using Submodule.span_singleton_smul_eq (R := ℝ) (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero) : IsUnit (-1 : ℝ)) (WithLp.toLp 2 y.val : Ambient n)) p

abbrev Line {n : ℕ} (p : RP n) := ↥(lineSubmodule p)
abbrev Dual {n : ℕ} (p : RP n) := Module.Dual ℝ (Line p)
abbrev Perp {n : ℕ} (p : RP n) := ↥((lineSubmodule p)ᗮ)

/-- Rank-one bundle with the standard frame given by the representative
whose i-th coordinate is 1. The forward coordinate of a vector is its i-th coordinate. -/
structure Tautological (n : ℕ) where
  line : BundleSpace (projectiveManifold n) 1 (Fin (n + 1)) Line
  domain : letI := line.topology
    ∀ i, line.bundle.baseSet i = projectiveLocus i
  coordinate : letI := line.topology
    ∀ (i) (p : RP n), p ∈ projectiveLocus i → ∀ u : Line p,
      ((line.bundle.trivialization i) ⟨p, u⟩).2 0 = u.val i
  dual : letI := line.topology; DualBundle line.bundle
  thom : letI := line.topology; letI := dual.space.topology
    Relative F₂ (bundlePair (ofSmoothBundle dual.space.bundle)) 1
  normalized : letI := line.topology; letI := dual.space.topology
    Normalized (ofSmoothBundle dual.space.bundle) thom

def classOne {n : ℕ} (A : Tautological n) : Absolute F₂ (TopCat.of (RP n)) 1 :=
  letI := A.line.topology
  letI := A.dual.space.topology
  eulerClass F₂ (ofSmoothBundle A.dual.space.bundle) A.thom

def tautologicalType : Prop := ∀ n : ℕ, Nonempty (Tautological n)

theorem ratioChart_mem {n : ℕ} (i : Fin (n + 1)) :
    projectiveChart i ∈ (projectiveManifold n).smoothStructure.val := by
  change projectiveChart i ∈ maximalExtension (⊤ : ℕ∞) (projectiveAtlas n)
  exact SmoothManifolds.subset_maximalExtension
    (SmoothManifolds.Projective.projectiveAtlas_isContDiffAtlas n) ⟨i, projectiveChart_spec i⟩

/-- In a ratio chart the derivative of the graph of tL is the derivative of
the ratios of v + tL(v). This describes the canonical identification with Hom. -/
def IsGraphIdentification {n : ℕ} (TB : TangentBundleStructure (projectiveManifold n))
    (g : ∀ p : RP n, TangentSpace (projectiveManifold n) p ≃ₗ[ℝ] (Line p →ₗ[ℝ] Perp p)) :
    Prop :=
  ∀ (v : Sphere n) (i : Fin (n + 1))
      (hi : projectiveProjection v ∈ (projectiveChart i).source)
      (d : TangentSpace (projectiveManifold n) (projectiveProjection v)),
    let p := projectiveProjection v
    let u : Line p := ⟨WithLp.toLp 2 v.val, Submodule.subset_span (Set.mem_singleton _)⟩
    let w := (g p d u).val
    HasDerivAt (fun (t : ℝ) (j : Fin n) =>
      (v.val (i.succAbove j) + t * w (i.succAbove j)) / (v.val i + t * w i))
      (TB.fiberCoordinates.equiv (projectiveChart i) (ratioChart_mem i) p hi d) 0

/-- Stable tangent isomorphism on total spaces, with the scalar summand acting
by the corresponding scalar endomorphism of the tautological line. -/
def tangentType : Prop :=
  ∀ (n : ℕ) (A : Tautological n),
    ∃ (TB : TangentBundleStructure (projectiveManifold n))
      (R : TangentRealization TB)
      (g : ∀ p : RP n, TangentSpace (projectiveManifold n) p ≃ₗ[ℝ] (Line p →ₗ[ℝ] Perp p)),
      IsGraphIdentification TB g ∧
      ∃ (U : BundleSpace (projectiveManifold n) 1 Unit (fun _ => Euclidean 1)),
        letI := U.topology
        letI := R.space.topology
        ∃ (S : DirectSumBundle R.space.bundle U.bundle)
          (W : BundleSpace (projectiveManifold n) (n + 1) (Fin (n + 1))
            (fun p => Fin (n + 1) → Dual p))
          (e : ∀ p : RP n, (TangentSpace (projectiveManifold n) p × Euclidean 1) ≃ₗ[ℝ]
            (Fin (n + 1) → Dual p)),
          letI := S.space.topology
          letI := W.topology
          letI := A.line.topology
          letI := A.dual.space.topology
          U.bundle.baseSet () = Set.univ ∧
          (∀ p u, ((U.bundle.trivialization ()) ⟨p, u⟩).2 = u) ∧
          (∀ i, W.bundle.baseSet i = projectiveLocus i) ∧
          (∀ (i) (p : RP n), p ∈ projectiveLocus i →
            ∀ (w : Fin (n + 1) → Dual p) (j : Fin (n + 1)),
              ((W.bundle.trivialization i) ⟨p, w⟩).2 j =
                ((A.dual.space.bundle.trivialization i) ⟨p, w j⟩).2 0) ∧
          (∀ p d r j (u : Line p), e p (d, r) j u = (g p d u).val j + r 0 * u.val j) ∧
          IsSmoothMap S.space.bundle.totalManifold W.bundle.totalManifold
            (fun q => ⟨q.proj, e q.proj q.snd⟩) ∧
          IsSmoothMap W.bundle.totalManifold S.space.bundle.totalManifold
            (fun q => ⟨q.proj, (e q.proj).symm q.snd⟩)

def topPowerType : Prop :=
  ∀ (n : ℕ) (A : Tautological n) (h : IsClosedManifold (projectiveManifold n)),
    P202Specs.RealProjectiveRing.kronecker (TopCat.of (RP n)) n
      (P202Specs.RealProjectiveRing.cupPower
        (JointGeometry.CohomologyRing.Specs.naturalRing.ring (TopCat.of (RP n))) (classOne A) n)
      (closedClassValue (projectiveManifold n) h) = 1

/-- The inclusion of the first a+1 homogeneous coordinates, preserving the inner product. -/
abbrev pad {a b : ℕ} (h : a ≤ b) : Ambient a →ₗᵢ[ℝ] Ambient b :=
  P202Specs.RealProjectiveRing.standardCoordinateInclusion a b h

/-- Orthogonality is independent of the homogeneous representatives. -/
def orthogonalPairs {a b : ℕ} (h : a ≤ b) : Set (RP a × RP b) :=
  {p | ∀ (u : Line p.1) (v : Line p.2), ⟪pad h u.val, v.val⟫_ℝ = 0}

abbrev TensorLine {a b : ℕ} (p : RP a × RP b) := Dual p.1 ⊗[ℝ] Dual p.2

/-- The evaluation of a tensor of covectors on a pair of vectors. -/
def evaluateTensor {a b : ℕ} {p : RP a × RP b} (z : TensorLine p) (u : Line p.1)
    (v : Line p.2) : ℝ :=
  TensorProduct.dualDistrib ℝ (Line p.1) (Line p.2) z (u ⊗ₜ[ℝ] v)

def pulledClass {a b : ℕ} (A : Tautological a) (B : Tautological b) :
    Absolute F₂ (TopCat.of (RP a × RP b)) 1 :=
  pullback F₂ (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) 1 (classOne A) +
  pullback F₂ (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) 1 (classOne B)

/-- The actual zero locus and its normal bundle, with its pushforward in
singular mod-two homology identified by cap product with x+y. -/
def orthogonalHypersurfaceType : Prop :=
  ∀ (a b : ℕ) (_ : 2 ≤ a) (h : a ≤ b) (A : Tautological a) (B : Tautological b),
    letI := A.line.topology
    letI := A.dual.space.topology
    letI := B.line.topology
    letI := B.dual.space.topology
    ∃ (C : ProductCoordinates a .euclidean b .euclidean .euclidean)
      (P : Manifold (a + b) .euclidean (RP a × RP b))
      (hP : IsClosedManifold P)
      (L : PullbackBundle A.dual.space.bundle P Prod.fst)
      (M : PullbackBundle B.dual.space.bundle P Prod.snd),
      letI := L.space.topology
      letI := M.space.topology
      ∃ (N : TensorBundle L.space.bundle M.space.bundle)
        (s : ∀ p : RP a × RP b, TensorLine p),
        letI := N.space.topology
        P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (productAtlas C (projectiveManifold a).smoothStructure.val
            (projectiveManifold b).smoothStructure.val) ∧
        (∀ p (u : Line p.1) (v : Line p.2), evaluateTensor (s p) u v = ⟪pad h u.val, v.val⟫_ℝ) ∧
        zeros s = orthogonalPairs h ∧
        IsSmoothMap P N.space.bundle.totalManifold (graph s) ∧
        IsTransverse N.space.bundle s ∧
        ∃ (T : Manifold (a + b - 1) .euclidean (zeros s)) (hT : IsClosedManifold T),
          IsSmoothEmbedding T P Subtype.val ∧ NormalIdentification N.space.bundle s T ∧
          ∃ D : ∀ q : ℤ, Absolute F₂ (TopCat.of (RP a × RP b)) q ≃ₗ[F₂]
            H F₂ (TopCat.of (RP a × RP b)) ((↑(a + b) : ℤ) - q),
            RepresentsCap (TopCat.of (RP a × RP b)) (a + b) (closedClassValue P hP) D ∧
            D 1 (pulledClass A B) =
              (by
                change H F₂ (TopCat.of (RP a × RP b)) ((↑(a + b) : ℤ) - (↑(1 : ℕ) : ℤ))
                rw [← Int.ofNat_sub (by omega : 1 ≤ a + b)]
                exact (homologyFunctor F₂ ((a + b - 1 : ℕ) : ℤ)).map
                  (JointGeometry.ZeroLocus.Specs.inclusion s) (closedClassValue T hT))

end JointGeometry.ProjectiveTangent.Specs
