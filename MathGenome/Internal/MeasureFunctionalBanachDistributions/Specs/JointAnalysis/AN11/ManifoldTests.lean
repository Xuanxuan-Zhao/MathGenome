import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTests
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open TopologicalSpace
open scoped ContDiff Matrix
namespace JointAnalysis.AN11.ManifoldTestsSpec

structure Atlas where
  M : Type
  [top : TopologicalSpace M]
  [haus : T2Space M]
  [countable : SecondCountableTopology M]
  X : Type
  [norm : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [fin : FiniteDimensional ℝ X]
  I : Type
  chart : I → OpenPartialHomeomorph M X
  cover : ∀ p, ∃ i, p ∈ (chart i).source
  smooth : ∀ i j p, p ∈ (chart i).source → p ∈ (chart j).source →
    ContDiffAt ℝ ∞ ((chart j) ∘ (chart i).symm) (chart i p)

attribute [instance] Atlas.top Atlas.haus Atlas.countable Atlas.norm Atlas.space Atlas.fin

def productAtlas (A D : Atlas) : Atlas where
  M := A.M × D.M
  X := A.X × D.X
  I := A.I × D.I
  chart i := (A.chart i.1).prod (D.chart i.2)
  cover p := by
    obtain ⟨i, hi⟩ := A.cover p.1
    obtain ⟨j, hj⟩ := D.cover p.2
    exact ⟨(i,j), hi, hj⟩
  smooth i j p hi hj := by
    exact ((A.smooth i.1 j.1 p.1 hi.1 hj.1).comp
      (A.chart i.1 p.1, D.chart i.2 p.2) contDiffAt_fst).prodMk
      ((D.smooth i.2 j.2 p.2 hi.2 hj.2).comp
      (A.chart i.1 p.1, D.chart i.2 p.2) contDiffAt_snd)

/-- Entry i j maps components in frame i to components in frame j at p. -/
abbrev Transitions (A : Atlas) (R : Type) := A.I → A.I → A.M → Matrix R R ℂ

variable {A D : Atlas} {R S : Type} [Fintype R] [DecidableEq R]

def IsBundle (B : Transitions A R) : Prop :=
  (∀ i p, p ∈ (A.chart i).source → B i i p = 1) ∧
  (∀ i j k p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    p ∈ (A.chart k).source → B j k p * B i j p = B i k p) ∧
  ∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    ∀ r s, ContDiffAt ℝ ∞ (fun x => B i j ((A.chart i).symm x) r s) (A.chart i p)

abbrev Bundle (A : Atlas) (R : Type) [Fintype R] [DecidableEq R] :=
  {B : Transitions A R // IsBundle B}

def jac (A : Atlas) (i j : A.I) (p : A.M) : ℂ :=
  ↑|LinearMap.det (fderiv ℝ ((A.chart j) ∘ (A.chart i).symm)
    (A.chart i p)).toLinearMap|

def trivial (A : Atlas) : Transitions A Unit := fun _ _ _ => 1

/-- From y to x, |dy| has coefficient |det D(y ∘ x⁻¹)|. -/
def density (A : Atlas) : Transitions A Unit :=
  fun j i p => jac A i j p • (1 : Matrix Unit Unit ℂ)

def dualDensity (B : Transitions A R) : Transitions A R :=
  fun j i p => jac A i j p • (B i j p)ᵀ

def external (B : Transitions A R) (C : Transitions D S) :
    Transitions (productAtlas A D) (R × S) :=
  fun i j p => Matrix.of fun r s =>
    B i.1 j.1 p.1 r.1 s.1 * C i.2 j.2 p.2 r.2 s.2

abbrev Columns (A : Atlas) (R : Type) := A.I → A.M → R → ℂ

def localColumn (f : Columns A R) (i : A.I) : A.X → R → ℂ :=
  f i ∘ (A.chart i).symm

/-- Off-source values are normalized to zero. No smoothness across the edge
of a chart in its coordinate space is required. -/
def tests (B : Transitions A R) : Submodule ℂ (Columns A R) where
  carrier := {f |
    (∀ i p, p ∉ (A.chart i).source → f i p = 0) ∧
    (∀ i x, x ∈ (A.chart i).target → ContDiffAt ℝ ∞ (localColumn f i) x) ∧
    (∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
      f j p = (B i j p).mulVec (f i p)) ∧
    ∃ K : Compacts A.M, ∀ p, p ∉ K → ∀ i, f i p = 0}
  zero_mem' := by
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => contDiffAt_const,
      fun i j p _ _ => (Matrix.mulVec_zero (B i j p)).symm,
      ⟨⊥, fun _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro f g ⟨hf, df, tf, K, k⟩ ⟨hg, dg, tg, L, l⟩
    refine ⟨fun i p h => ?_, fun i x h => (df i x h).add (dg i x h),
      fun i j p hi hj => ?_, K ⊔ L, fun p hp i => ?_⟩
    · exact congrArg₂ (· + ·) (hf i p h) (hg i p h) |>.trans (add_zero _)
    · change f j p + g j p = (B i j p).mulVec (f i p + g i p)
      rw [tf i j p hi hj, tg i j p hi hj, Matrix.mulVec_add]
    · change f i p + g i p = 0
      rw [k p (fun h => hp (Or.inl h)) i, l p (fun h => hp (Or.inr h)) i, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, df, tf, K, k⟩
    refine ⟨fun i p h => ?_, fun i x h => (contDiffAt_const (c := c)).smul (df i x h),
      fun i j p hi hj => ?_, K, fun p hp i => ?_⟩
    · change c • f i p = 0
      rw [hf i p h, smul_zero]
    · change c • f j p = (B i j p).mulVec (c • f i p)
      rw [tf i j p hi hj, Matrix.mulVec_smul]
    · change c • f i p = 0
      rw [k p hp i, smul_zero]

variable (B : Transitions A R)

def step (K : Compacts A.M) : Submodule ℂ (tests B) where
  carrier := {f | ∀ p, p ∉ K → ∀ i, f.val i p = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {_f _g} hf hg p h i => (congrArg₂ (· + ·) (hf p h i) (hg p h i)).trans (add_zero _)
  smul_mem' := fun c _f hf p h i => (congrArg (c • ·) (hf p h i)).trans (smul_zero _)

/-- Restriction of each derivative to a compact in a chart, with the sup norm. -/
def jet (K : Compacts A.M) (i : A.I) (L : Compacts A.X)
    (h : (L : Set A.X) ⊆ (A.chart i).target) (n : ℕ) :
    step B K →ₗ[ℂ] C(↥L, A.X [×n]→L[ℝ] (R → ℂ)) where
  toFun f := ⟨fun x => iteratedFDeriv ℝ n (localColumn f.val.val i) x.val,
    continuousOn_iff_continuous_domRestrict.mp (fun x hx =>
      ((f.val.property.2.1 i x (h hx)).continuousAt_iteratedFDeriv
        (show (n : WithTop ℕ∞) ≤ ∞ by simp)).continuousWithinAt)⟩
  map_add' f g := by
    ext x : 1
    exact iteratedFDeriv_add_apply
      ((f.val.property.2.1 i x.val (h x.property)).of_le (by simp))
      ((g.val.property.2.1 i x.val (h x.property)).of_le (by simp))
  map_smul' c f := by
    ext x : 1
    exact iteratedFDeriv_const_smul_apply (a := c)
      ((f.val.property.2.1 i x.val (h x.property)).of_le (by simp))

abbrev stepTopology (K : Compacts A.M) : TopologicalSpace (step B K) :=
  ⨅ i, ⨅ L, ⨅ h, ⨅ n, TopologicalSpace.induced (jet B K i L h n) inferInstance

abbrev testTopology : TopologicalSpace (tests B) :=
  sInf {t : TopologicalSpace (tests B) |
    (∀ K, TopologicalSpace.coinduced (step B K).subtype (stepTopology B K) ≤ t) ∧
    @IsTopologicalAddGroup (tests B) t _ ∧
    @ContinuousSMul ℂ (tests B) _ _ t ∧
    @LocallyConvexSpace ℝ (tests B) _ _ _ _ t}

abbrev Distribution (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :=
  letI := testTopology (dualDensity B)
  (tests (dualDensity B)) →L[ℂ] E

def derivativeSeminorm (K : Compacts A.M) (i : A.I) (L : Compacts A.X)
    (h : (L : Set A.X) ⊆ (A.chart i).target) (n : ℕ) : Seminorm ℂ (step B K) :=
  (normSeminorm ℂ C(↥L, A.X [×n]→L[ℝ] (R → ℂ))).comp (jet B K i L h n)

end JointAnalysis.AN11.ManifoldTestsSpec

namespace JointAnalysis.AN11.ManifoldTestsSpec
universe u
abbrev AtlasType := Type 1
abbrev AtlasValue : AtlasType := Atlas
abbrev productAtlasType := Atlas → Atlas → Atlas
abbrev TransitionsType := Atlas → Type → Type
abbrev IsBundleType := {A : Atlas} → {R : Type} → [Fintype R] → [DecidableEq R] →
  Transitions A R → Prop
abbrev BundleType := Atlas → (R : Type) → [Fintype R] → [DecidableEq R] → Type
abbrev jacType := (A : Atlas) → A.I → A.I → A.M → ℂ
abbrev trivialType := (A : Atlas) → Transitions A Unit
abbrev densityType := trivialType
abbrev dualDensityType := {A : Atlas} → {R : Type} → Transitions A R → Transitions A R
abbrev externalType := {A D : Atlas} → {R S : Type} → Transitions A R → Transitions D S →
  Transitions (productAtlas A D) (R × S)
abbrev testsType := {A : Atlas} → {R : Type} → [Fintype R] →
  Transitions A R → Submodule ℂ (Columns A R)
abbrev stepType := {A : Atlas} → {R : Type} → [Fintype R] → (B : Transitions A R) →
  Compacts A.M → Submodule ℂ (tests B)
abbrev derivativeSeminormType := {A : Atlas} → {R : Type} → [Fintype R] →
  (B : Transitions A R) → (K : Compacts A.M) → (i : A.I) → (L : Compacts A.X) →
  (L : Set A.X) ⊆ (A.chart i).target → ℕ → Seminorm ℂ (step B K)
abbrev stepTopologyType := {A : Atlas} → {R : Type} → [Fintype R] →
  (B : Transitions A R) → (K : Compacts A.M) → TopologicalSpace (step B K)
abbrev testTopologyType := {A : Atlas} → {R : Type} → [Fintype R] →
  (B : Transitions A R) → TopologicalSpace (tests B)
abbrev DistributionType := {A : Atlas} → {R : Type} → [Fintype R] →
  Transitions A R → (E : Type u) → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] → Type u
end JointAnalysis.AN11.ManifoldTestsSpec

namespace JointAnalysis.AN11.ManifoldTestsSpec
/- Prefer the test topologies over the subspace topology of pointwise
convergence on the ambient arrays. -/
attribute [instance high] ManifoldTestsSpec.testTopology ManifoldTestsSpec.stepTopology

variable {A : Atlas} {R : Type} [Fintype R] (B : Transitions A R)

instance : IsTopologicalAddGroup (tests B) :=
  isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ => ht

instance : ContinuousSMul ℂ (tests B) :=
  continuousSMul_sInf fun _ ⟨_, _, ht, _⟩ => ht

instance : LocallyConvexSpace ℝ (tests B) :=
  .sInf fun _ ⟨_, _, _, ht⟩ => ht

end JointAnalysis.AN11.ManifoldTestsSpec
