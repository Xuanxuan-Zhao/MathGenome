import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompactDuality
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomIso
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleOperations

noncomputable section

namespace JointGeometry.ZeroLocus.Specs

open CategoryTheory
open JointGeometry.Smooth (Manifold IsClosedManifold IsSmoothMap IsSmoothEmbedding boundary)
open JointGeometry.Homology.Specs (H homologyFunctor)
open JointGeometry.ThomIso.Specs (F₂ Normalized)
open JointGeometry.CompactDuality.Specs (RepresentsCap)
open _root_.Specs.JointGeometry.GEO13_Fundamental (closedClassValue)
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.BundleData (SmoothVectorBundle)
open SmoothManifolds.BundleOperationsData (NormalBundle PullbackBundle)
open SmoothManifolds.TangentData (TangentSpace)
open SmoothManifolds.DifferentialData (IsDifferential)
open Geo0702.ThomData.Spec (RealBundleAtlas ofSmoothBundle bundlePair zeroSection eulerClass)
open Geo0702.Cohomology.Spec (Absolute Relative pullback relativePullback forgetRelative pair)
open Bundle (TotalSpace)

universe u v

variable {M : Type u} [TopologicalSpace M] {n r : ℕ} {a : ModelKind}
  {S : Manifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]

abbrev graph (s : ∀ p, E p) (p : M) : TotalSpace (Euclidean r) E := ⟨p, s p⟩

def zeros (s : ∀ p, E p) : Set M := {p | s p = 0}

def zeroPair (s : ∀ p, E p) : JointGeometry.Homology.Specs.Pair.{u} :=
  pair M (zeros s)ᶜ

def tangentTransport {k : ℕ} {b : ModelKind} {X : Type u} [TopologicalSpace X]
    (U : Manifold k b X) {p q : X} (h : p = q) :
    TangentSpace U p ≃ₗ[ℝ] TangentSpace U q := by
  subst q
  exact LinearEquiv.refl ℝ _

/-- Ordinary transversality to the zero section, in the full tangent space
of the total bundle at the common value of the two sections. -/
def IsTransverse (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p) : Prop :=
  ∀ p : zeros s,
    let h : graph s p.val = graph (fun q => (0 : E q)) p.val :=
      congrArg (fun z : E p.val => (⟨p.val, z⟩ : TotalSpace (Euclidean r) E)) p.property
    ∀ (L : TangentSpace S p.val →ₗ[ℝ] TangentSpace B.totalManifold (graph s p.val))
      (K : TangentSpace S p.val →ₗ[ℝ]
        TangentSpace B.totalManifold (graph (fun q => (0 : E q)) p.val)),
      IsDifferential S B.totalManifold (graph s) p.val L →
      IsDifferential S B.totalManifold (graph (fun q => (0 : E q))) p.val K →
      LinearMap.range L ⊔
        LinearMap.range ((tangentTransport B.totalManifold h.symm).toLinearMap.comp K) = ⊤

/-- The section sends the complement of its zero set into the punctured bundle. -/
def sectionPairMap (A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (hs : Continuous (graph (r := r) s)) : zeroPair s ⟶ bundlePair (d := r) A where
  map := TopCat.ofHom ⟨graph s, hs⟩
  mapsTo := by
    intro p hp
    exact (JointGeometry.ThomIso.Specs.mem_punctured A (graph s p)).2 hp

abbrev inclusion (s : ∀ p, E p) : TopCat.of (zeros s) ⟶ TopCat.of M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev normalFiber {m : ℕ} {P : Type u} [TopologicalSpace P]
    {T : Manifold m a P} {i : P → M} (N : NormalBundle T S i) (p : P) :=
  SmoothManifolds.QuotientData.QuotientFiber
    (E := fun p => TangentSpace S (i p)) (fun p => LinearMap.range (N.differential p)) p

-- State smoothness on the given quotient and on the actual pullback of E.
def NormalIdentification (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (T : Manifold (n - r) a (zeros s)) : Prop :=
  ∃ (N : NormalBundle T S Subtype.val) (P : PullbackBundle B T Subtype.val)
    (e : ∀ p : zeros s, normalFiber N p ≃ₗ[ℝ] E p.val),
      letI := N.ambientRealization.space.topology
      letI := N.pullback.space.topology
      letI := N.quotient.topology
      letI := P.space.topology
      IsSmoothMap N.quotient.bundle.totalManifold P.space.bundle.totalManifold
        (fun q => ⟨q.proj, e q.proj q.snd⟩) ∧
      IsSmoothMap P.space.bundle.totalManifold N.quotient.bundle.totalManifold
        (fun q => ⟨q.proj, (e q.proj).symm q.snd⟩)

/-- The zero set has the subspace topology and the expected closed embedded
structure. A rank greater than the base dimension forces it to be empty. -/
def transverseZeroManifoldType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p),
    IsClosedManifold S → IsSmoothMap S B.totalManifold (graph s) → IsTransverse B s →
      (r > n → zeros s = ∅) ∧
      ∃ T : Manifold (n - r) a (zeros s),
        IsClosedManifold T ∧ IsSmoothEmbedding T S Subtype.val ∧ NormalIdentification B s T

/-- The mod-two pushforward of the zero manifold's fundamental class is the
cap product of the actual Euler class with the ambient fundamental class. -/
def zeroLocusEulerDualityType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p) (hS : IsClosedManifold S),
    IsSmoothMap S B.totalManifold (graph s) → IsTransverse B s →
    ∀ (T : Manifold (n - r) a (zeros s)) (hT : IsClosedManifold T),
      IsSmoothEmbedding T S Subtype.val →
    ∀ (t : Relative F₂ (bundlePair (ofSmoothBundle B)) (r : ℤ)),
      Normalized (ofSmoothBundle B) t →
    ∀ D : ∀ q : ℤ, Absolute F₂ (TopCat.of M) q ≃ₗ[F₂] H F₂ (TopCat.of M) ((n : ℤ) - q),
      RepresentsCap (TopCat.of M) n (closedClassValue S hS) D →
      (∀ h : r ≤ n,
        D (r : ℤ) (eulerClass F₂ (ofSmoothBundle B) t) =
          (by
            rw [← Int.ofNat_sub h]
            exact (homologyFunctor F₂ ((n - r : ℕ) : ℤ)).map (inclusion s)
              (closedClassValue T hT))) ∧
      (n < r → eulerClass F₂ (ofSmoothBundle B) t = 0)

/-- Forgetting the support of the relative section pullback computes the
Euler class, for any continuous section and relative class. -/
def forgetSectionPullbackType : Prop :=
  ∀ {r : ℕ} {M : Type u} [TopologicalSpace M] {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (A : RealBundleAtlas r ι E) (s : ∀ p, E p) (hs : Continuous (graph (r := r) s))
    (t : Relative F₂ (bundlePair A) (r : ℤ)),
    forgetRelative F₂ (zeroPair s) (r : ℤ)
      (relativePullback F₂ (sectionPairMap A s hs) (r : ℤ) t) =
      eulerClass F₂ A t

end JointGeometry.ZeroLocus.Specs
