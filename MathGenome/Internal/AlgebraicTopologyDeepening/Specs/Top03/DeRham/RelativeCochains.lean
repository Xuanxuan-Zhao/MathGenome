import MathGenome.Internal.TopologyRiemannianGeometry.P202.Comparison.DeRhamComparison
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Relative real cochains for open submanifolds, with the ordinary dual quotient
model and the kernel of restriction on the actual smooth simplex subcomplex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open SmoothManifolds
open P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison
open P202.DeRhamComparison

namespace Top03Specs.DeRham.RelativeCochains

universe u

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]

abbrev RealCochainComplex := CochainComplex (ModuleCat.{u} ℝ) ℤ

def openPair (U : TopologicalSpace.Opens M) : Pair :=
  ⟨TopCat.of M, U⟩

def ordinaryRow (U : TopologicalSpace.Opens M) : ShortComplex RealCochainComplex :=
  P202Specs.CohomologyPairs.cochainSequence ℝ ℝ (openPair U)

def smoothOpenRestriction (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    smoothCochains S ⟶ smoothCochains (openSubmanifold S U) :=
  smoothCochainMap (openSubmanifold S U) S Subtype.val (openSubmanifold_inclusion_smooth S U)

def smoothRow (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    ShortComplex RealCochainComplex :=
  ShortComplex.kernelSequence (smoothOpenRestriction S U)

def openSmoothBasis (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℕ) :
    SmoothSimplex (openSubmanifold S U) q ≃ SupportedSmoothSimplex S U q :=
  openSmoothSimplexEquiv S U (openSubmanifold S U)
    (openSubmanifold_restricted_atlas_subset S U) (openSubmanifold_inclusion_smooth S U) q

def evaluateOrdinary (X : TopCat.{u}) {q : ℕ}
    (c : (P202Specs.CohomologyPairs.ordinaryCochains ℝ ℝ X).X (q : ℤ))
    (σ : P202Specs.SingularChains.Simplex X q) : ℝ :=
  P202Specs.CohomologyPairs.ordinaryCochainsEquiv ℝ ℝ X q c (Finsupp.single σ 1)

section Pullbacks

variable (S : AtlasData.SmoothManifold n a M) (T : AtlasData.SmoothManifold m b N)
  (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
  (f : M → N) (hf : MapData.IsSmoothMap S T f) (hUV : Set.MapsTo f U V)

def openPairMap : openPair U ⟶ openPair V :=
  ⟨underlyingMap S T f hf, hUV⟩

def mapOnOpen : U → V := fun x => ⟨f x, hUV x.property⟩

include hf in
/-- Restrict the charts at the source and target points of a smooth map of pairs. -/
theorem mapOnOpen_smooth :
    MapData.IsSmoothMap (openSubmanifold S U) (openSubmanifold T V) (mapOnOpen U V f hUV) := by
  intro x
  obtain ⟨c, hc, hcx⟩ := S.smoothStructure.property.1.1 x.val
  obtain ⟨d, hd, hdx⟩ := T.smoothStructure.property.1.1 (f x.val)
  let c' := c.subtypeRestr (s := U) ⟨x⟩
  let d' := d.subtypeRestr (s := V) ⟨mapOnOpen U V f hUV x⟩
  have hc' : c' ∈ (openSubmanifold S U).smoothStructure.val :=
    openSubmanifold_restricted_atlas_subset S U ⟨⟨x⟩, c, hc, rfl⟩
  have hd' : d' ∈ (openSubmanifold T V).smoothStructure.val :=
    openSubmanifold_restricted_atlas_subset T V ⟨⟨mapOnOpen U V f hUV x⟩, d, hd, rfl⟩
  apply (manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    (openSubmanifold S U).smoothStructure.property.1
    (openSubmanifold T V).smoothStructure.property.1 (mapOnOpen U V f hUV) x).mpr
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).1)
  refine ⟨((hcont.comp continuous_subtype_val).subtype_mk _).continuousAt,
    c', hc', d', hd', ?_, ?_, ?_⟩
  · simpa only [c', OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hcx
  · simpa only [d', OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage, mapOnOpen] using hdx
  · exact LocalCoordinateExtension.precomp ((hf x.val).2 c hc d hd hcx hdx)
      continuous_subtype_val.continuousAt rfl

def ordinaryPullback : ordinaryRow V ⟶ ordinaryRow U :=
  P202Specs.CohomologyPairs.cochainSequenceMap ℝ ℝ (openPairMap S T U V f hf hUV)

def smoothPullbackOnOpen :
    smoothCochains (openSubmanifold T V) ⟶ smoothCochains (openSubmanifold S U) :=
  smoothCochainMap (openSubmanifold S U) (openSubmanifold T V) (mapOnOpen U V f hUV)
    (mapOnOpen_smooth S T U V f hf hUV)

theorem smoothOpenRestriction_natural :
    smoothOpenRestriction T V ≫ smoothPullbackOnOpen S T U V f hf hUV =
      smoothCochainMap S T f hf ≫ smoothOpenRestriction S U := by
  let h := openSubmanifold_inclusion_smooth S U
  have hf' : MapData.IsSmoothMap (openSubmanifold S U) T (fun x => f x.val) := by
    exact SmoothManifolds.manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ h hf
  unfold smoothOpenRestriction smoothPullbackOnOpen smoothCochainMap
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    ← P202.SmoothSingularComparison.smoothOrdinaryMap_comp
      (openSubmanifold S U) S T Subtype.val f h hf hf',
    ← P202.SmoothSingularComparison.smoothOrdinaryMap_comp
      (openSubmanifold S U) (openSubmanifold T V) T (mapOnOpen U V f hUV) Subtype.val
      (mapOnOpen_smooth S T U V f hf hUV) (openSubmanifold_inclusion_smooth T V) hf']
  rfl

def smoothRelativePullback : (smoothRow T V).X₁ ⟶ (smoothRow S U).X₁ :=
  kernel.map (smoothOpenRestriction T V) (smoothOpenRestriction S U)
    (smoothCochainMap S T f hf) (smoothPullbackOnOpen S T U V f hf hUV)
    (smoothOpenRestriction_natural S T U V f hf hUV)

end Pullbacks

section Comparison

variable (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M)

theorem restrictionSquare :
    (ordinaryRow U).g ≫ restriction (openSubmanifold S U) =
      restriction S ≫ (smoothRow S U).g :=
  P202.SmoothSingularComparison.restriction_natural (openSubmanifold S U) S
    Subtype.val (openSubmanifold_inclusion_smooth S U)

def relativeComparison : (ordinaryRow U).X₁ ⟶ (smoothRow S U).X₁ :=
  kernel.lift (smoothOpenRestriction S U) ((ordinaryRow U).f ≫ restriction S) (by
    rw [Category.assoc]
    change (ordinaryRow U).f ≫ (restriction S ≫ (smoothRow S U).g) = 0
    rw [← restrictionSquare S U, ← Category.assoc, (ordinaryRow U).zero, zero_comp])

end Comparison

def ordinaryKernel_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M),
    ∃ e : (ordinaryRow U).X₁ ≅ kernel (ordinaryRow U).g,
      e.hom ≫ kernel.ι (ordinaryRow U).g = (ordinaryRow U).f

def ordinaryExact_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M), DegreewiseShortExact (ordinaryRow U)

def smoothExact_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M),
    DegreewiseShortExact (smoothRow S U)

def restrictionSurjective_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℤ),
    Function.Surjective ((ordinaryRow U).g.f q) ∧ Function.Surjective ((smoothRow S U).g.f q)

def ordinaryVanishing_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M) (q : ℕ) (c : (ordinaryRow U).X₂.X (q : ℤ)),
    (∃ r, (ordinaryRow U).f.f (q : ℤ) r = c) ↔
      ∀ σ, InSubspace (openPair U) q σ → evaluateOrdinary (TopCat.of M) c σ = 0

def smoothVanishing_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    (q : ℕ) (c : (smoothCochains S).X (q : ℤ)),
    (∃ r, (smoothRow S U).f.f (q : ℤ) r = c) ↔
      ∀ σ : SupportedSmoothSimplex S U q, evaluateSmoothCochain S c σ.val = 0

def smoothBasis_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    (q : ℕ) (σ : SmoothSimplex (openSubmanifold S U) q),
    (openSmoothBasis S U q σ).val =
      smoothSimplexMap (openSubmanifold S U) S Subtype.val
        (openSubmanifold_inclusion_smooth S U) σ

def smoothRestrictionEvaluation_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    (q : ℕ) (c : (smoothCochains S).X (q : ℤ)) (σ : SmoothSimplex (openSubmanifold S U) q),
    evaluateSmoothCochain (openSubmanifold S U) ((smoothOpenRestriction S U).f (q : ℤ) c) σ =
      evaluateSmoothCochain S c (openSmoothBasis S U q σ).val

def comparisonEvaluation_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    (q : ℕ) (c : (ordinaryRow U).X₁.X (q : ℤ)) (σ : SmoothSimplex S q),
    evaluateSmoothCochain S
      ((smoothRow S U).f.f (q : ℤ) ((relativeComparison S U).f (q : ℤ) c)) σ =
    evaluateOrdinary (TopCat.of M) ((ordinaryRow U).f.f (q : ℤ) c) σ.val

def comparisonRows_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M),
    (relativeComparison S U ≫ (smoothRow S U).f = (ordinaryRow U).f ≫ restriction S) ∧
    ((ordinaryRow U).g ≫ restriction (openSubmanifold S U) = restriction S ≫ (smoothRow S U).g)

def pairPullback_type : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : AtlasData.SmoothManifold n a M) (T : AtlasData.SmoothManifold m b N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (f : M → N) (hf : MapData.IsSmoothMap S T f) (hUV : Set.MapsTo f U V),
    (smoothRelativePullback S T U V f hf hUV ≫ (smoothRow S U).f =
      (smoothRow T V).f ≫ smoothCochainMap S T f hf) ∧
    (smoothOpenRestriction T V ≫ smoothPullbackOnOpen S T U V f hf hUV =
      smoothCochainMap S T f hf ≫ smoothOpenRestriction S U) ∧
    ((ordinaryPullback S T U V f hf hUV).τ₁ ≫ relativeComparison S U =
      relativeComparison T V ≫ smoothRelativePullback S T U V f hf hUV)

theorem smoothId (S : AtlasData.SmoothManifold n a M) : MapData.IsSmoothMap S S id :=
  manifoldContDiff_id _ _ S.smoothStructure.property.1

def nestedRestrictions_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (W U : TopologicalSpace.Opens M) (hWU : W ≤ U),
    let p := ordinaryPullback S S W U id (smoothId S) (fun _ hx => hWU hx)
    let s := smoothRelativePullback S S W U id (smoothId S) (fun _ hx => hWU hx)
    (p.τ₁ ≫ (ordinaryRow W).f = (ordinaryRow U).f) ∧
    (s ≫ (smoothRow S W).f = (smoothRow S U).f) ∧
    (smoothOpenRestriction S U ≫ smoothCochainMap (openSubmanifold S W) (openSubmanifold S U)
      (openInclusionMap U W hWU) (openInclusionMap_smooth S U W hWU) =
      smoothOpenRestriction S W) ∧
    (p.τ₁ ≫ relativeComparison S W = relativeComparison S U ≫ s)

def ordinaryRow_type :=
  ∀ {M : Type u} [TopologicalSpace M], TopologicalSpace.Opens M → ShortComplex RealCochainComplex.{u}

def smoothOpenRestriction_type :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M),
    smoothCochains S ⟶ smoothCochains (openSubmanifold S U)

def smoothRow_type :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
    AtlasData.SmoothManifold n a M → TopologicalSpace.Opens M → ShortComplex RealCochainComplex.{u}

def openSmoothBasis_type :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M) (q : ℕ),
    SmoothSimplex (openSubmanifold S U) q ≃ SupportedSmoothSimplex S U q

def ordinaryPullback_type :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : AtlasData.SmoothManifold n a M) (T : AtlasData.SmoothManifold m b N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (f : M → N), MapData.IsSmoothMap S T f → Set.MapsTo f U V →
    (ordinaryRow V ⟶ ordinaryRow U)

def smoothRelativePullback_type :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : AtlasData.SmoothManifold n a M) (T : AtlasData.SmoothManifold m b N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (f : M → N), MapData.IsSmoothMap S T f → Set.MapsTo f U V →
    ((smoothRow T V).X₁ ⟶ (smoothRow S U).X₁)

def relativeComparison_type :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : AtlasData.SmoothManifold n a M) (U : TopologicalSpace.Opens M),
    (ordinaryRow U).X₁ ⟶ (smoothRow S U).X₁

end Top03Specs.DeRham.RelativeCochains
