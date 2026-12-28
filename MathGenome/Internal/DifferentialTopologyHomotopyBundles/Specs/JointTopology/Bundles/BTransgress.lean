import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInvariantRules
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace JointTopology.Bundles.Transgression
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds ModelData InvariantData FormData FormRules
universe u
variable {n d k : ℕ} {G M : Type u} [TopologicalSpace G] [Group G]
  [TopologicalSpace M] {L : Manifold d .euclidean G} {H : LieStructure L}
  {S : Manifold n .euclidean M}

def deg (i : Fin (k+1)) := if i = 0 then 1 else 2

def slots (a : LieForm S L 1) (F : LieForm S L 2) (i : Fin (k+1)) :
    LieForm S L (deg i) :=
  if h : i = 0 then cast (congrArg (LieForm S L) (by simp [deg,h] : 1 = deg i)) a
  else cast (congrArg (LieForm S L) (by simp [deg,h] : 2 = deg i)) F

def mixed (Q : homogeneous H (k+1)) (a : LieForm S L 1) (F : LieForm S L 2) :
    smoothFormValue S (2*k+1) :=
  shift (by simp [Fin.sum_univ_succ, deg, Nat.mul_comm, Nat.add_comm] :
    (∑ i : Fin (k+1), deg i) = 2*k+1)
    (polarizedForm (S := S) Q deg (slots (L := L) a F))

def integrand (Q : homogeneous H (k+1)) (A C : LieForm S L 1) (t : ℝ) :=
  mixed (S := S) Q (C-A) (localCurvature H (A + t • (C-A)))

def diff (S : Manifold n .euclidean M) (k : ℕ) :
    smoothFormValue S (2*k+1) →ₗ[ℝ] smoothFormValue S (2*(k+1)) :=
  (shift (by omega : 2*k+1+1 = 2*(k+1))).comp (exteriorDerivativeValue S _)

/-- Integration tested by every algebraic linear functional, including all point evaluations. -/
def Integral {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℝ → V) (v : V) : Prop :=
  ∀ l : V →ₗ[ℝ] ℝ, Continuous (fun t => l (f t)) ∧
    l v = ∫ t in (0:ℝ)..1, l (f t)

def variationType : Prop :=
  ∀ {n d' k : ℕ} {M G : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    {S : Manifold n .euclidean M} {L : Manifold d' .euclidean G}
    {H : LieStructure L} (Q : homogeneous H (k+1)) (A C : LieForm S L 1),
    (∀ t : ℝ, ∀ l : smoothFormValue S (2*(k+1)) →ₗ[ℝ] ℝ,
      HasDerivAt (fun r : ℝ => l (characteristicForm (S := S) Q (A + r • (C-A))))
        (l (((k+1 : ℕ) : ℝ) • diff S k (integrand Q A C t))) t) ∧
    ∃ I, Integral (integrand Q A C) I ∧ Integral (fun t => diff S k (integrand Q A C t)) (diff S k I)

/-- Global forms presented by all local representatives, agreeing on every
smoothly parametrized overlap, as in Curvature.localType. -/
def globalType : Prop :=
  ∀ {n d' k : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d' .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P) (Q : homogeneous H (k+1))
    (ω η : PrincipalConnection B) {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu)
    {V : Set M} {hv : IsOpen V} (s' : LocalSection B V hv)
    {m : ℕ} {N : Type u} [TopologicalSpace N] (T : Manifold m .euclidean N)
    (a : N → U) (b : N → V) (g : N → G)
    (ha : IsSmooth T (openManifold S U hu) a) (hb : IsSmooth T (openManifold S V hv) b)
    (hg : IsSmooth T L g),
    (∀ x, s'.toFun (b x) = B.action.act (s.toFun (a x)) (g x)) →
    let f := integrand Q (localForm B ω s) (localForm B η s)
    let h := integrand Q (localForm B ω s') (localForm B η s')
    (∀ t, pullbackValue a ha _ (f t) = pullbackValue b hb _ (h t)) ∧
    ∀ I J, Integral f I → Integral h J → pullbackValue a ha _ I = pullbackValue b hb _ J

end JointTopology.Bundles.Transgression
