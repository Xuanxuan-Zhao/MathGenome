import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Thom
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory Opposite Set
open scoped TensorProduct
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec
open Geo0702.Thom.Spec (BundleMap project project_continuous)
open Geo0702.Cohomology.Spec (Absolute Relative relativePullback)
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.RelativeCupProduct (TwoSubspaces)

namespace JointGeometry.ThomIso.Specs

universe u v w

abbrev F₂ := ZMod 2

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {d : ℕ} {ι : Type v} {κ : Type w} {E : M → Type u} {F : N → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) F)]

variable (B : RealBundleAtlas d ι E)

abbrev Normalized (t : Relative F₂ (bundlePair B) d) : Prop :=
  HasFiberValues F₂ B (fun _ _ => True) t

def projection : (bundlePair B).space ⟶ TopCat.of M :=
  TopCat.ofHom ⟨project B, project_continuous B⟩

theorem mem_punctured (x : (bundlePair B).space) :
    x ∈ (bundlePair B).subspace ↔ x.snd ≠ 0 := by
  change x ∉ Set.range (fun p : M => (⟨p, 0⟩ : Bundle.TotalSpace (Euclidean d) E)) ↔ _
  apply not_congr
  constructor
  · rintro ⟨p, hp⟩
    have hs : p = x.proj := congrArg Bundle.TotalSpace.proj hp
    subst p
    exact (Bundle.TotalSpace.mk_injective x.proj hp).symm
  · intro h
    exact ⟨x.proj, congrArg (fun v => (⟨x.proj, v⟩ : Bundle.TotalSpace (Euclidean d) E)) h.symm⟩

theorem punctured_open : IsOpen (bundlePair B).subspace := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨i, hi⟩ := B.covers x.proj
  let e := B.trivialization i
  have hs : x ∈ e.source := e.mem_source.mpr hi
  let := B.linear i
  have hc : ContinuousAt (fun y => (e y).2) x :=
    e.toOpenPartialHomeomorph.continuousAt hs |>.snd
  have hv (y : (bundlePair B).space) (hy : y ∈ e.source) :
      (e y).2 ≠ 0 ↔ y.snd ≠ 0 :=
    (e.linearEquivAt ℝ y.proj (e.mem_source.mp hy)).map_ne_zero_iff
  have hz : (e x).2 ≠ 0 := (hv x hs).2 ((mem_punctured B x).1 hx)
  filter_upwards [e.open_source.mem_nhds hs, hc.preimage_mem_nhds (isOpen_ne.mem_nhds hz)]
    with y hy h
  exact (mem_punctured B y).2 ((hv y hy).1 h)

def cupSubspaces : TwoSubspaces.{u} :=
  ⟨(bundlePair B).space, ∅, (bundlePair B).subspace⟩

def emptyProjection : (cupSubspaces B).leftPair ⟶ emptyPair (TopCat.of M) :=
  ⟨projection B, fun _ h => h⟩

def unionInclusion : bundlePair B ⟶ (cupSubspaces B).unionPair :=
  ⟨𝟙 _, fun _ h => Or.inr h⟩

/-- Cup with a Thom class after pulling the ordinary class back from the base.
The empty-pair projection converts between ordinary and empty-relative cohomology. -/
def multiply (q : ℕ) (t : Relative F₂ (bundlePair B) d) (a : Absolute F₂ (TopCat.of M) q) :
    Relative F₂ (bundlePair B) ((q + d : ℕ) : ℤ) :=
  relativePullback F₂ (unionInclusion B) (q + d : ℕ)
    (Homology.Specs.relativeCup F₂ (cupSubspaces B) ⟨isOpen_empty, punctured_open B⟩ q d
      (relativePullback F₂ (emptyProjection B) q
        (HomologicalComplex.homologyMap
          ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
            (P202.GoodPairQuotient.emptyRelativeIso F₂ (TopCat.of M)).hom.op) q a) ⊗ₜ[F₂] t))

/-- Length for a chosen continuous bundle metric. Only its norm laws are used. -/
structure FiberNorm where
  length : (bundlePair B).space → ℝ
  continuous_length : Continuous length
  nonnegative : ∀ x, 0 ≤ length x
  zero_iff : ∀ x, length x = 0 ↔ x.snd = 0
  smul : ∀ (c : ℝ) (p : M) (x : E p), length ⟨p, c • x⟩ = |c| * length ⟨p, x⟩

abbrev Disk (m : FiberNorm B) := {x : (bundlePair B).space // m.length x ≤ 1}

def diskPair (m : FiberNorm B) : Homology.Specs.Pair.{u} :=
  ⟨TopCat.of (Disk B m), {x | m.length x.val = 1}⟩

def diskInclusion (m : FiberNorm B) : diskPair B m ⟶ bundlePair B :=
  ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩,
    fun x hx => (mem_punctured B x.val).2 fun h =>
      one_ne_zero (hx.symm.trans ((m.zero_iff x.val).2 h))⟩

/-- The based collapse, retaining a disjoint point if the sphere is empty.
The relation is the universe-polymorphic version of the universal bundle model. -/
def collapseRel (m : FiberNorm B) (x y : Unit ⊕ Disk B m) : Prop :=
  Sum.elim (fun _ => True) (fun z => m.length z.val = 1) x ∧
    Sum.elim (fun _ => True) (fun z => m.length z.val = 1) y

abbrev ThomSpace (m : FiberNorm B) := Quot (collapseRel B m)

def thomPair (m : FiberNorm B) : Homology.Specs.Pair.{u} :=
  ⟨TopCat.of (ThomSpace B m), {Quot.mk (collapseRel B m) (Sum.inl ())}⟩

def collapse (m : FiberNorm B) : diskPair B m ⟶ thomPair B m :=
  ⟨TopCat.ofHom ⟨fun x => Quot.mk _ (Sum.inr x), continuous_quot_mk.comp continuous_inr⟩,
    fun _ h => Set.mem_singleton_iff.mpr (Quot.sound ⟨h, trivial⟩)⟩

/-- The canonical comparison from cohomology relative to the distinguished
point to augmented reduced cohomology of the same Thom space. -/
def thomPairToReduced (m : FiberNorm B) (k : ℤ) :
    Relative F₂ (thomPair B m) k ⟶ Homology.Specs.reducedHC F₂ (thomPair B m).space k :=
  let P := thomPair B m
  let f := P202Specs.RelativeSingularChains.projection
    (P202Specs.SingularChains.reducedFunctor F₂ F₂) P ≫
      (P202.GoodPairQuotient.relativeComparison F₂ P).hom
  HomologicalComplex.homologyMap
    ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map f.op) k

def existsUnique_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E),
    ∃! t : Relative F₂ (bundlePair B) d, Normalized B t

def naturality_type : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {d : ℕ}
    {ι : Type v} {κ : Type w} {E : M → Type u} {F : N → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) F)]
    (B : RealBundleAtlas d ι E) (B' : RealBundleAtlas d κ F)
    {f : TopCat.of M ⟶ TopCat.of N} (g : BundleMap B B' f)
    (t : Relative F₂ (bundlePair B') d),
    Normalized B' t → Normalized B (relativePullback F₂ g.pairMap d t)

def cupIsomorphism_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) (t : Relative F₂ (bundlePair B) d),
    Normalized B t → (∀ q : ℕ, Function.Bijective (multiply B q t)) ∧
      ∀ k : ℤ, k < d → Limits.IsZero (Relative F₂ (bundlePair B) k)

def diskComparison_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) (m : FiberNorm B) (k : ℤ),
    IsIso ((Homology.Specs.relativeCohomologyFunctor F₂ k).map (diskInclusion B m).op)

def quotientComparison_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) (m : FiberNorm B) (k : ℤ),
    IsIso ((Homology.Specs.relativeCohomologyFunctor F₂ k).map (collapse B m).op)

def reducedComparison_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : RealBundleAtlas d ι E) (m : FiberNorm B) (k : ℤ),
    IsIso (thomPairToReduced B m k)

end JointGeometry.ThomIso.Specs
