import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomFoundation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveGridOperator
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveTotalFormula
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite Set
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec Geo0702.Thom.Spec Geo0702.Cohomology.Spec
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.SmallChainHomology
open P202Specs.ThomClass (modelPair)
open P202.ThomClass (secondProductPair secondProductFiberInclusion secondProductProjection)
open Geo0702.CoverComplex.Spec (intersection)

namespace JointGeometry.ThomIso

open JointGeometry.ThomIso.Specs

open private relativeEvaluation_pullback fiberSimplex_comp modelBasisEvaluation_bijective
  modelBasisSimplex localFiberSimplex localFiberSimplex_inclusion localFiberSimplex_restriction
  chartFiberSimplex coverOverBase edgeOfBaseCover column_boundaries transportedSimplex evaluate_simplexClass
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
open private coverGrid from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Augmentation

universe u v w

theorem naturality : Specs.naturality_type.{u,v,w} := by
  intro M N _ _ d ι κ E F _ _ _ _ _ _ B B' f g t ht p b _
  change relativeEval F₂ (bundlePair B) d (relativePullback F₂ g.pairMap d t)
    ((relativeHomologyFunctor F₂ F₂ (d : ℤ)).map (fiberSimplex B p b)
      (simplexClass F₂ d)) = 1
  erw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp, fiberSimplex_comp]
  exact ht _ _ trivial

variable {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]

private def LocalNormalized (B : RealBundleAtlas d ι E) (S : Set M)
    (t : Relative F₂ (localPair B S) d) : Prop :=
  ∀ (p : S) (b : Module.Basis (Fin d) ℝ (E p.val)),
    relativeEval F₂ (localPair B S) d t
      ((relativeHomologyFunctor F₂ F₂ (d : ℤ)).map (localFiberSimplex B p b)
        (simplexClass F₂ d)) = 1

private theorem localNormalized_restrict (B : RealBundleAtlas d ι E) {S T : Set M} (h : S ⊆ T)
    {t : Relative F₂ (localPair B T) d} (ht : LocalNormalized B T t) :
    LocalNormalized B S (relativePullback F₂ (localRestriction B h) d t) := by
  intro p b
  erw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp,
    localFiberSimplex_restriction]
  exact ht ⟨p.val, h p.property⟩ b

private theorem modelNormalized (hd : 0 < d) :
    ∃ t : Relative F₂ (modelPair.{u} d) d,
      ∀ b : Module.Basis (Fin d) ℝ (Euclidean d),
        relativeEval F₂ (modelPair.{u} d) d t
          ((relativeHomologyFunctor F₂ F₂ (d : ℤ)).map (modelBasisSimplex b)
            (simplexClass F₂ d)) = 1 := by
  obtain ⟨t, ht⟩ := (modelBasisEvaluation_bijective.{u} F₂ hd
    (Pi.basisFun ℝ (Fin d))).surjective 1
  have hn : t ≠ 0 := by
    rintro rfl
    simp only [map_zero, LinearMap.zero_apply, zero_ne_one] at ht
  refine ⟨t, fun b => ?_⟩
  let z := (relativeHomologyFunctor F₂ F₂ (d : ℤ)).map (modelBasisSimplex b)
    (simplexClass F₂ d)
  change relativeEval F₂ (modelPair.{u} d) d t z = 1
  have hf : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  rcases hf (relativeEval F₂ (modelPair.{u} d) d t z) with hz | hz
  · exfalso
    apply hn
    apply (modelBasisEvaluation_bijective.{u} F₂ hd b).injective
    simpa only [map_zero, LinearMap.zero_apply] using hz
  · exact hz

private theorem localNormalized_exists (B : RealBundleAtlas d ι E) (hd : 0 < d)
    (i : ι) {S : Set M} (hS : S ⊆ B.baseSet i) :
    ∃ t : Relative F₂ (localPair B S) d, LocalNormalized B S t := by
  obtain ⟨t, ht⟩ := modelNormalized.{u} hd
  let e := Geo0702.Thom.localPairIso B (B.trivialization i) (B.linear i) hS
  let A := modelPair.{u} d
  let f := e.hom ≫ secondProductProjection (TopCat.of S) A
  refine ⟨relativePullback F₂ f d t, fun p b => ?_⟩
  have he : localFiberSimplex B p b ≫ f =
      modelBasisSimplex (b.map (B.fiberCoordinates i p.val (hS p.property))) := by
    rw [← Category.assoc]
    rw [chartFiberSimplex B i hS p b, Category.assoc,
      P202.ThomClass.secondProductFiberInclusion_projection, Category.comp_id]
  erw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp, he]
  exact ht _

private theorem localNormalized_unique (B : RealBundleAtlas d ι E) (hd : 0 < d)
    (i : ι) {S : Set M} (hS : S ⊆ B.baseSet i)
    {t t' : Relative F₂ (localPair B S) d}
    (ht : LocalNormalized B S t) (ht' : LocalNormalized B S t') : t = t' := by
  let e := Geo0702.Thom.localPairIso B (B.trivialization i) (B.linear i) hS
  let H := relativeCohomologyFunctor F₂ F₂ (d : ℤ)
  let A := modelPair.{u} d
  apply (ModuleCat.mono_iff_injective (H.map e.inv.op)).mp inferInstance
  have hext : ∀ a c : Relative F₂ (secondProductPair (TopCat.of S) A) d,
      (∀ p : S, H.map (secondProductFiberInclusion (TopCat.of S) A p).op a =
        H.map (secondProductFiberInclusion (TopCat.of S) A p).op c) → a = c := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    exact P202.ThomClass.secondProduct_model_cohomology_ext F₂ (TopCat.of S) n F₂
  apply hext
  intro p
  let L := B.fiberCoordinates i p.val (hS p.property)
  let b := (Pi.basisFun ℝ (Fin d)).map L.symm
  let b' := b.map L
  let f := secondProductFiberInclusion (TopCat.of S) A p
  apply (modelBasisEvaluation_bijective.{u} F₂ hd b').injective
  have hs : modelBasisSimplex.{u} b' ≫ f ≫ e.inv = localFiberSimplex B p b := by
    rw [← Category.assoc]
    rw [← chartFiberSimplex B i hS p b, Category.assoc]
    simp [e]
  have hev (a : Relative F₂ (localPair B S) d) (ha : LocalNormalized B S a) :
      relativeEval F₂ A d (H.map f.op (H.map e.inv.op a))
        ((relativeHomologyFunctor F₂ F₂ (d : ℤ)).map (modelBasisSimplex b')
          (simplexClass F₂ d)) = 1 := by
    change relativeEval F₂ A d
      (relativePullback F₂ f d (relativePullback F₂ e.inv d a)) _ = _
    erw [relativeEvaluation_pullback, relativeEvaluation_pullback,
      ← ModuleCat.comp_apply, ← Functor.map_comp, ← ModuleCat.comp_apply, ← Functor.map_comp,
      Category.assoc, hs]
    exact ha p b
  exact (hev t ht).trans (hev t' ht').symm

def chartCover (B : RealBundleAtlas d ι E) : OpenCover (TopCat.of M) ι :=
  FoundationSpecs.chartCover B

private theorem chartColumns_exact_below (B : RealBundleAtlas d ι E) [LinearOrder ι]
    (hd : 0 < d) (p q : ℕ) (hq : q < d)
    (x : ((coverGrid F₂ (coverOverBase B (chartCover B))).grid.X p).X q)
    (hx : ((coverGrid F₂ (coverOverBase B (chartCover B))).grid.X p).d q (q+1) x = 0) :
    ∃ b, ((coverGrid F₂ (coverOverBase B (chartCover B))).grid.X p).d (q-1) q b = x := by
  let V := chartCover B
  let W := coverOverBase B V
  change (Geo0702.CoverComplex.column F₂ W p).d q (q+1) x = 0 at hx
  simp only [Geo0702.CoverComplex.column, CochainComplex.of_d] at hx
  apply column_boundaries W p q _ x hx
  intro t
  let S := ⋂ k : Fin (p+1), V.sets (t k)
  have he : intersection W t = project B ⁻¹' S := by
    ext x
    simp [intersection, W, coverOverBase, S]
  rw [he]
  change Limits.IsZero (Relative F₂ (localPair B S) q)
  exact Geo0702.Thom.localCohomology_below F₂ B (B.trivialization (t 0))
    (B.linear (t 0)) (Set.iInter_subset _ 0) hd q (by exact_mod_cast hq)

theorem existsUnique_of_pos (B : RealBundleAtlas d ι E) (hd : 0 < d) :
    ∃! t : Relative F₂ (bundlePair B) d, Normalized B t := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let W := chartCover B
  have h (i : ι) : ∃ c : Relative F₂ (localPair B (W.sets i)) ((n+1 : ℕ) : ℤ),
      LocalNormalized B (W.sets i) c := localNormalized_exists B hd i Set.Subset.rfl
  choose c hc using h
  have hcomp (i j : ι) :
      relativePullback F₂ (localRestriction B
        (Set.inter_subset_left : W.sets i ∩ W.sets j ⊆ W.sets i)) ((n+1 : ℕ) : ℤ) (c i) =
      relativePullback F₂ (localRestriction B
        (Set.inter_subset_right : W.sets i ∩ W.sets j ⊆ W.sets j)) ((n+1 : ℕ) : ℤ) (c j) :=
    localNormalized_unique B hd i Set.inter_subset_left
      (localNormalized_restrict B Set.inter_subset_left (hc i))
      (localNormalized_restrict B Set.inter_subset_right (hc j))
  obtain ⟨a, ha, hua⟩ := edgeOfBaseCover B W n (chartColumns_exact_below B hd) c hcomp
  refine ⟨a, ?_, ?_⟩
  · intro p b _
    obtain ⟨i, hi⟩ := W.covers p
    have ht := hc i ⟨p, hi⟩ b
    erw [← ha i, relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp,
      localFiberSimplex_inclusion] at ht
    exact ht
  · intro a' ha'
    apply hua a'
    intro i
    apply localNormalized_unique B hd i (Set.Subset.rfl : W.sets i ⊆ B.baseSet i) _ (hc i)
    intro p b
    erw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp,
      localFiberSimplex_inclusion]
    exact ha' p.val b trivial

section RankZero

open P202Specs.SingularChains P202Specs.CupProduct HomologicalComplex

private theorem rankZero_fiber {E : M → Type u} [∀ p, AddCommGroup (E p)]
    [∀ p, Module ℝ (E p)] [TopologicalSpace (Bundle.TotalSpace (Euclidean 0) E)]
    (B : RealBundleAtlas 0 ι E) (p : M) : Subsingleton (E p) := by
  obtain ⟨i, hi⟩ := B.covers p
  let e := B.fiberCoordinates i p hi
  exact ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩

-- In rank zero the zero section is the inverse of the bundle projection.
private def rankZeroHomeomorph {E : M → Type u} [∀ p, AddCommGroup (E p)]
    [∀ p, Module ℝ (E p)] [TopologicalSpace (Bundle.TotalSpace (Euclidean 0) E)]
    (B : RealBundleAtlas 0 ι E) : (bundlePair B).space ≃ₜ M where
  toFun := project B
  invFun p := ⟨p, 0⟩
  left_inv x := by
    obtain ⟨p, v⟩ := x
    have := rankZero_fiber B p
    exact congrArg (fun w => (⟨p, w⟩ : Bundle.TotalSpace (Euclidean 0) E)) (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := project_continuous B
  continuous_invFun := B.zero_continuous

variable {E₀ : M → Type u} [∀ p, AddCommGroup (E₀ p)] [∀ p, Module ℝ (E₀ p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean 0) E₀)] (B₀ : RealBundleAtlas 0 ι E₀)

private theorem rankZero_punctured : (bundlePair B₀).subspace = ∅ := by
  ext x
  have := rankZero_fiber B₀ x.proj
  simp only [mem_punctured, Set.mem_empty_iff_false, iff_false, not_not]
  exact Subsingleton.elim _ _

private theorem relativeToAbsolute_iso_of_empty (P : Pair.{u}) (h : P.subspace = ∅) :
    IsIso (relativeToAbsolute F₂ F₂ P) := by
  cases P with
  | mk X A =>
    change A = ∅ at h
    subst A
    exact inferInstanceAs (IsIso ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
      (P202.GoodPairQuotient.emptyRelativeIso F₂ X).inv.op))

private theorem rankZero_simplex_surjective (s : Simplex (bundlePair B₀).space 0) :
    ∃ (p : M) (b : Module.Basis (Fin 0) ℝ (E₀ p)),
      transportedSimplex 0 (fiberSimplex B₀ p b) = s := by
  let X := (bundlePair B₀).space
  let p : M := (simplexEquiv X 0 s default).proj
  obtain ⟨i, hi⟩ := B₀.covers p
  let b := (Pi.basisFun ℝ (Fin 0)).map (B₀.fiberCoordinates i p hi).symm
  refine ⟨p, b, (simplexEquiv X 0).injective ?_⟩
  ext z
  rw [transportedSimplex, P202.SingularChains.simplexEquiv_postcomp]
  have hz : z = default := Subsingleton.elim _ _
  rw [hz]
  apply (rankZeroHomeomorph B₀).injective
  rfl

private theorem rankZero_normalized_iff (t : Relative F₂ (bundlePair B₀) 0) :
    Normalized B₀ t ↔ forgetRelative F₂ (bundlePair B₀) 0 t =
      P202.CupProduct.hOne F₂ (bundlePair B₀).space := by
  let P := bundlePair B₀
  let X := P.space
  let C := relativeCochains F₂ F₂ P
  let D := ordinaryCochains F₂ F₂ X
  let f := relativeToAbsolute F₂ F₂ P
  let _ := relativeToAbsolute_iso_of_empty P (rankZero_punctured B₀)
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 0)).mp inferInstance t
  have value (s : Simplex X 0) :
      relativeSimplexValue P 0 (C.iCycles 0 a) s =
        cocycleValue F₂ X 0 (cyclesMap f 0 a) (Finsupp.single s 1) := by
    have hi := congrArg (fun k => k a) (cyclesMap_i f (0 : ℤ))
    change D.iCycles 0 (cyclesMap f 0 a) = f.f 0 (C.iCycles 0 a) at hi
    erw [cocycleValue, hi]
    change _ = ordinaryCochainsEquiv F₂ F₂ X 0 (f.f 0 (C.iCycles 0 a)) (Finsupp.single s 1)
    exact P202.CohomologyPairs.quotient_identification F₂ F₂ P 0 _ _
  have allOne : Normalized B₀ (C.homologyπ 0 a) ↔
      ∀ s : Simplex X 0, cocycleValue F₂ X 0 (cyclesMap f 0 a) (Finsupp.single s 1) = 1 := by
    constructor
    · intro ha s
      obtain ⟨p, b, rfl⟩ := rankZero_simplex_surjective B₀ s
      rw [← value]
      erw [← evaluate_simplexClass F₂ 0]
      exact ha p b trivial
    · intro ha p b _
      erw [evaluate_simplexClass F₂ 0, value]
      exact ha _
  rw [allOne]
  have hone (s : Simplex X 0) :
      oneCochain F₂ X (Finsupp.single s 1) = 1 :=
    P202.SingularChains.augmentationLinear_single F₂ F₂ X s 1
  have hf : forgetRelative F₂ P 0 (C.homologyπ 0 a) =
      D.homologyπ 0 (cyclesMap f 0 a) :=
    congrArg (fun k => k a) (homologyπ_naturality f 0)
  rw [hf]
  change _ ↔ D.homologyπ 0 (cyclesMap f 0 a) = D.homologyπ 0 (P202.CupProduct.unitCycle F₂ X)
  constructor
  · intro ha
    congr 1
    apply (P202.CupProduct.cocycleValue_injective F₂ X 0)
    apply Finsupp.basisSingleOne.ext
    intro s
    change cocycleValue F₂ X 0 (cyclesMap f 0 a) (Finsupp.single s 1) =
      cocycleValue F₂ X 0 (P202.CupProduct.unitCycle F₂ X) (Finsupp.single s 1)
    rw [ha s, P202.CupProduct.cocycleValue_unitCycle, hone]
  · intro ha s
    have hπ : Function.Injective (D.homologyπ 0) :=
      (injective_iff_map_eq_zero (D.homologyπ 0).hom).mpr fun b =>
        (P202.CupProduct.homologyπ_eq_zero_iff_zero F₂ X b).mp
    have hb := hπ ha
    rw [hb, P202.CupProduct.cocycleValue_unitCycle, hone]

theorem existsUnique_rankZero :
    ∃! t : Relative F₂ (bundlePair B₀) 0, Normalized B₀ t := by
  have := relativeToAbsolute_iso_of_empty (bundlePair B₀) (rankZero_punctured B₀)
  let f := homologyMap (relativeToAbsolute F₂ F₂ (bundlePair B₀)) (0 : ℤ)
  let _ : IsIso f := inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor _ _ (0 : ℤ)).map
    (relativeToAbsolute F₂ F₂ (bundlePair B₀))))
  obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso f).surjective
    (P202.CupProduct.hOne F₂ (bundlePair B₀).space)
  exact ⟨t, (rankZero_normalized_iff B₀ t).mpr ht, fun a ha =>
    (ConcreteCategory.bijective_of_isIso f).injective
      (((rankZero_normalized_iff B₀ a).mp ha).trans ht.symm)⟩

end RankZero

theorem existsUnique : Specs.existsUnique_type.{u,v} := by
  intro M _ d ι E _ _ _ B
  cases d with
  | zero => exact existsUnique_rankZero B
  | succ d => exact existsUnique_of_pos B (Nat.succ_pos _)

section Radial

open P202Specs.SingularChains HomologicalComplex
open scoped unitInterval

variable (B : RealBundleAtlas d ι E)

private theorem dualCohomology_isIso
    {C D : ChainComplex (ModuleCat.{u} F₂) ℤ} (f : C ⟶ D) (k : ℤ)
    [IsIso (homologyMap f k)] :
    IsIso (homologyMap ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map f.op) k) := by
  let eH := (asIso (homologyMap f k)).toLinearEquiv
  let ev := P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂
  let ep := LinearEquiv.ofBijective (ev C k)
    (P202.UniversalCoefficients.evaluation_bijective F₂ C k)
  let eq := LinearEquiv.ofBijective (ev D k)
    (P202.UniversalCoefficients.evaluation_bijective F₂ D k)
  let e := eq.trans (eH.dualMap.trans ep.symm)
  let g := homologyMap ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map f.op) k
  have he : (g : _ → _) = (e : _ → _) := by
    funext a
    apply ep.injective
    ext z
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      f LinearMap.id k a z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    change ev C k (g a) z = ep (e a) z
    refine h.trans ?_
    change _ = ep (ep.symm (eH.dualMap (eq a))) z
    rw [LinearEquiv.apply_symm_apply]
    rfl
  apply (ConcreteCategory.isIso_iff_bijective g).mpr
  rw [he]
  exact e.bijective

private theorem relativeCohomology_isIso {P Q : Pair.{u}} (f : P ⟶ Q) (k : ℤ)
    [IsIso ((relativeHomologyFunctor F₂ F₂ k).map f)] :
    IsIso ((relativeCohomologyFunctor F₂ F₂ k).map f.op) := by
  let f' := relativeMap (ordinaryFunctor F₂ F₂) f
  have : IsIso (homologyMap f' k) :=
    inferInstanceAs (IsIso ((relativeHomologyFunctor F₂ F₂ k).map f))
  exact dualCohomology_isIso f' k

private def scale (r : ℝ) (x : (bundlePair B).space) : (bundlePair B).space :=
  ⟨x.proj, r • x.snd⟩

private theorem continuous_scale :
    Continuous (fun x : ℝ × (bundlePair B).space => scale B x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨i, hi⟩ := B.covers a.2.proj
  let c := B.trivialization i
  let : c.IsLinear ℝ := B.linear i
  let W := (fun x : ℝ × (bundlePair B).space => x.2.proj) ⁻¹' c.baseSet
  have hproj : Continuous (fun x : ℝ × (bundlePair B).space => x.2.proj) :=
    (project_continuous B).comp continuous_snd
  have hW : IsOpen W := c.open_baseSet.preimage hproj
  have h : ContinuousOn (fun x : ℝ × (bundlePair B).space => scale B x.1 x.2) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    let base (x : W) : c.baseSet := ⟨x.val.2.proj, x.property⟩
    let e := c.preimageHomeomorph (Subset.rfl (s := c.baseSet))
    have hbase : Continuous base := (hproj.comp continuous_subtype_val).subtype_mk _
    have hv := (c.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val)
      (fun x : W => c.mem_source.mpr x.property)).snd
    have hc : Continuous (fun x : W => x.val.1 • (c x.val.2).2) :=
      (continuous_fst.comp continuous_subtype_val).smul hv
    apply (continuous_subtype_val.comp (e.symm.continuous.comp (hbase.prodMk hc))).congr
    intro x
    change (e.symm (base x, x.val.1 • (c x.val.2).2)).val = _
    rw [Bundle.Trivialization.preimageHomeomorph_symm_apply]
    change c.toOpenPartialHomeomorph.symm (x.val.2.proj, x.val.1 • (c x.val.2).2) = _
    rw [← c.mk_symm x.property, ← c.coe_symmₗ (R := ℝ) x.property, map_smul,
      c.coe_symmₗ (R := ℝ) x.property]
    rcases x with ⟨⟨r, p, z⟩, hp⟩
    rw [c.symm_apply_apply_mk hp]
    rfl
  exact (h a hi).continuousAt (hW.mem_nhds hi)

@[simp] private theorem scale_one (x : (bundlePair B).space) : scale B 1 x = x := by
  cases x
  simp [scale]

private theorem length_scale (m : FiberNorm B) (c : ℝ) (x : (bundlePair B).space)
    (hc : 0 ≤ c) : m.length (scale B c x) = c * m.length x := by
  obtain ⟨p, v⟩ := x
  rw [scale, m.smul, abs_of_nonneg hc]

private theorem punctured_length_pos (m : FiberNorm B) (x : (bundlePair B).sub) :
    0 < m.length x.val :=
  lt_of_le_of_ne (m.nonnegative _) (Ne.symm fun h =>
    ((mem_punctured B x.val).mp x.property) ((m.zero_iff _).mp h))

private def interpolate (t : unitInterval) (r : ℝ) : ℝ := (1 - (t : ℝ)) * r + t

private theorem continuous_interpolate : Continuous (fun x : unitInterval × ℝ =>
    interpolate x.1 x.2) := by
  unfold interpolate
  fun_prop

@[simp] private lemma interpolate_zero (r : ℝ) : interpolate 0 r = r := by
  simp [interpolate]

@[simp] private lemma interpolate_one (r : ℝ) : interpolate 1 r = 1 := by
  simp [interpolate]

private theorem interpolate_pos (t : unitInterval) {r : ℝ} (hr : 0 < r) :
    0 < interpolate t r := by
  have ha := t.property.1
  have hb := t.property.2
  dsimp [interpolate]
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simpa using hr
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) hr.le) h

private def diskRetraction (m : FiberNorm B) :
    (bundlePair B).space ⟶ (diskPair B m).space := by
  let r (x : (bundlePair B).space) := (max 1 (m.length x))⁻¹
  have hn (x : (bundlePair B).space) : 0 < max 1 (m.length x) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr : Continuous r := (continuous_const.max m.continuous_length).inv₀ (fun x => (hn x).ne')
  have h (x : (bundlePair B).space) : m.length (scale B (r x) x) ≤ 1 := by
    change m.length (scale B (max 1 (m.length x))⁻¹ x) ≤ 1
    rw [length_scale B m _ _ (inv_nonneg.mpr (hn x).le), inv_mul_eq_div]
    exact (div_le_one (hn x)).mpr (le_max_right _ _)
  exact TopCat.ofHom ⟨fun x => ⟨scale B (r x) x, h x⟩,
    ((continuous_scale B).comp (hr.prodMk continuous_id)).subtype_mk _⟩

private theorem diskRetraction_eq (m : FiberNorm B) (x : Disk B m) :
    diskRetraction B m x.val = x := by
  apply Subtype.ext
  change scale B (max 1 (m.length x.val))⁻¹ x.val = _
  rw [max_eq_left x.property, inv_one, scale_one]

private def diskRadialHomotopy (m : FiberNorm B) :
    TopCat.Homotopy (diskRetraction B m ≫ (diskInclusion B m).map) (𝟙 _) where
  toFun y := scale B (interpolate y.1 (max 1 (m.length y.2))⁻¹) y.2
  continuous_toFun :=
    (continuous_scale B).comp ((continuous_interpolate.comp (continuous_fst.prodMk
      (((continuous_const.max m.continuous_length).inv₀ (fun x =>
        (lt_of_lt_of_le zero_lt_one (le_max_left 1 (m.length x))).ne')).comp
        continuous_snd))).prodMk continuous_snd)
  map_zero_left x := by rw [interpolate_zero]; rfl
  map_one_left x := by simp

private def sphereRetraction (m : FiberNorm B) :
    (bundlePair B).sub ⟶ (diskPair B m).sub := by
  let r (x : (bundlePair B).sub) := scale B (m.length x.val)⁻¹ x.val
  have h (x : (bundlePair B).sub) : m.length (r x) = 1 := by
    have hx := punctured_length_pos B m x
    change m.length (scale B (m.length x.val)⁻¹ x.val) = 1
    rw [length_scale B m _ _ (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']
  have hr : Continuous r := (continuous_scale B).comp
    (((m.continuous_length.comp continuous_subtype_val).inv₀ (fun x =>
        (punctured_length_pos B m x).ne')).prodMk continuous_subtype_val)
  exact TopCat.ofHom ⟨fun x => ⟨⟨r x, (h x).le⟩, h x⟩,
    (hr.subtype_mk _).subtype_mk _⟩

private theorem sphereRetraction_eq (m : FiberNorm B) (x : (diskPair B m).sub) :
    sphereRetraction B m ((diskInclusion B m).restrict x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  have h : m.length x.val.val = 1 := x.property
  change scale B (m.length x.val.val)⁻¹ x.val.val = _
  rw [h, inv_one, scale_one]

private def sphereRadialHomotopy (m : FiberNorm B) :
    TopCat.Homotopy (sphereRetraction B m ≫ (diskInclusion B m).restrict) (𝟙 _) := by
  let f (y : unitInterval × (bundlePair B).sub) :=
    scale B (interpolate y.1 (m.length y.2.val)⁻¹) y.2.val
  have hm (y : unitInterval × (bundlePair B).sub) : f y ∈ (bundlePair B).subspace := by
    apply (mem_punctured B _).mpr
    have h := punctured_length_pos B m y.2
    exact smul_ne_zero (interpolate_pos y.1 (inv_pos.mpr h)).ne'
      ((mem_punctured B _).mp y.2.property)
  have hf : Continuous f :=
    (continuous_scale B).comp ((continuous_interpolate.comp (continuous_fst.prodMk
      (((m.continuous_length.comp continuous_subtype_val).inv₀ (fun x =>
        (punctured_length_pos B m x).ne')).comp continuous_snd))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  refine ⟨⟨fun y => ⟨f y, hm y⟩, hf.subtype_mk _⟩, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change scale B (interpolate 0 (m.length x.val)⁻¹) x.val = _
    rw [interpolate_zero]
    rfl
  · intro x
    apply Subtype.ext
    change scale B (interpolate 1 (m.length x.val)⁻¹) x.val = _
    rw [interpolate_one, scale_one]
    rfl

theorem diskComparison : Specs.diskComparison_type.{u,v} := by
  intro M _ d ι E _ _ _ B m k
  let f := diskInclusion B m
  have hE : f.map ≫ diskRetraction B m = 𝟙 _ := by
    ext x
    exact diskRetraction_eq B m x
  have hS : f.restrict ≫ sphereRetraction B m = 𝟙 _ := by
    apply TopCat.ext
    exact sphereRetraction_eq B m
  have h₁ (j : ℤ) : IsIso ((P202Specs.SingularChains.homologyFunctor F₂ F₂ j).map f.restrict) :=
    (P202.PrismHomotopy.homologyIso F₂ F₂ f.restrict (sphereRetraction B m)
      (hS.symm ▸ ContinuousMap.Homotopy.refl _) (sphereRadialHomotopy B m) j).1
  have h₂ (j : ℤ) : IsIso ((P202Specs.SingularChains.homologyFunctor F₂ F₂ j).map f.map) :=
    (P202.PrismHomotopy.homologyIso F₂ F₂ f.map (diskRetraction B m)
      (hE.symm ▸ ContinuousMap.Homotopy.refl _) (diskRadialHomotopy B m) j).1
  have := P202.LocalOrientation.relative_isIso_of_homology_isIso F₂ F₂ f h₁ h₂ k
  exact relativeCohomology_isIso f k

open P202Specs.GoodPairQuotient (Data collapseSetoid quotientPair quotientPairMap)

private def adjoinedLength (m : FiberNorm B) : Unit ⊕ Disk B m → ℝ :=
  Sum.elim (fun _ => 1) (fun x => m.length x.val)

private theorem continuous_adjoinedLength (m : FiberNorm B) :
    Continuous (adjoinedLength B m) :=
  continuous_sum_dom.mpr ⟨continuous_const, m.continuous_length.comp continuous_subtype_val⟩

private def adjoinedPair (m : FiberNorm B) : Pair.{u} :=
  ⟨TopCat.of (Unit ⊕ Disk B m), {x | adjoinedLength B m x = 1}⟩

private def adjoin (m : FiberNorm B) : diskPair B m ⟶ adjoinedPair B m :=
  ⟨TopCat.ofHom ⟨Sum.inr, continuous_inr⟩, fun _ h => h⟩

private theorem adjoin_homology_isIso (m : FiberNorm B) (n : ℕ) :
    IsIso ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map (adjoin B m)) := by
  let D : P202Specs.Excision.Data.{u} :=
    { pair := adjoinedPair B m
      removed := Set.range (Sum.inl : Unit → Unit ⊕ Disk B m)
      subset := by rintro _ ⟨⟨⟩, rfl⟩; rfl
      closure_subset := by
        rw [isClosed_range_inl.closure_eq]
        apply IsOpen.subset_interior_iff isOpen_range_inl |>.mpr
        rintro _ ⟨⟨⟩, rfl⟩
        rfl }
  let e : (diskPair B m).space ≃ₜ D.excised.space :=
    (Topology.IsEmbedding.inr.toHomeomorph :
      Disk B m ≃ₜ Set.range (Sum.inr : Disk B m → Unit ⊕ Disk B m)).trans
        (Homeomorph.setCongr (by
          ext x
          change x ∈ Set.range Sum.inr ↔ x ∉ Set.range Sum.inl
          cases x <;> simp))
  have he (x : (diskPair B m).space) : (e x).val = Sum.inr x := rfl
  let i := P202.GoodPairQuotient.pairIsoOfHomeomorph (diskPair B m) D.excised e
    (fun x => by
      change m.length x.val = 1 ↔ adjoinedLength B m (e x).val = 1
      rw [he]
      rfl)
  have hi : adjoin B m = i.hom ≫ D.inclusion := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    exact (he x).symm
  have : IsIso ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map D.inclusion) :=
    (P202.Homology.CoefficientExtension.ordinaryRelativeHomologyMap_isIso_iff
    F₂ F₂ D.inclusion n).mpr (P202.Excision.isomorphism F₂ D n)
  rw [hi, Functor.map_comp]
  infer_instance

private def shellScale (m : FiberNorm B) (t : unitInterval) (x : Disk B m) : ℝ :=
  interpolate t (max (1/2) (m.length x.val))⁻¹

private theorem shellScale_length (m : FiberNorm B) (t : unitInterval) (x : Disk B m) :
    m.length (scale B (shellScale B m t x) x.val) =
      (1 - (t : ℝ)) * (m.length x.val / max (1/2) (m.length x.val)) + t * m.length x.val := by
  have h : 0 < max (1/2) (m.length x.val) :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_left _ _)
  rw [shellScale, length_scale B m _ _ (interpolate_pos t (inv_pos.mpr h)).le]
  simp only [interpolate, div_eq_mul_inv]
  ring

private def shellMove (m : FiberNorm B) (y : unitInterval × Disk B m) : Disk B m :=
  ⟨scale B (shellScale B m y.1 y.2) y.2.val, by
    have ht := y.1.property
    have h : 0 < max (1/2) (m.length y.2.val) :=
      (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_left _ _)
    have hl := (div_le_one h).mpr (le_max_right (1/2) (m.length y.2.val))
    rw [shellScale_length]
    have h₀ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2)
    have h₁ := mul_le_mul_of_nonneg_left y.2.property ht.1
    linarith⟩

private theorem continuous_shellMove (m : FiberNorm B) : Continuous (shellMove B m) := by
  have hL := m.continuous_length.comp (continuous_subtype_val : Continuous (fun x : Disk B m => x.val))
  have hr := ((continuous_const.max hL).inv₀ (fun x : Disk B m =>
    ((by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_left _ (m.length x.val))).ne'))
  exact ((continuous_scale B).comp ((continuous_interpolate.comp
    (continuous_fst.prodMk (hr.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private def adjoinedMove (m : FiberNorm B) :
    C(unitInterval × (adjoinedPair B m).space, (adjoinedPair B m).space) := by
  let f : (unitInterval × Unit) ⊕ (unitInterval × Disk B m) → (adjoinedPair B m).space :=
    Sum.elim (Sum.inl ∘ Prod.snd) (Sum.inr ∘ shellMove B m)
  have hf : Continuous f := continuous_sum_dom.mpr
    ⟨continuous_inl.comp continuous_snd, continuous_inr.comp (continuous_shellMove B m)⟩
  let e := Homeomorph.prodSumDistrib (X := unitInterval) (Y := Unit) (Z := Disk B m)
  exact ⟨f ∘ e, hf.comp e.continuous⟩

private def adjoinedGoodPair (m : FiberNorm B) : Data.{u} where
  pair := adjoinedPair B m
  nonempty := ⟨Sum.inl (), rfl⟩
  closed := isClosed_eq (continuous_adjoinedLength B m) continuous_const
  neighborhood := {x | 1/2 < adjoinedLength B m x}
  open_neighborhood := isOpen_lt continuous_const (continuous_adjoinedLength B m)
  subset_neighborhood := by
    intro x hx
    change adjoinedLength B m x = 1 at hx
    change 1/2 < adjoinedLength B m x
    rw [hx]
    norm_num
  deformation := ⟨fun y => ⟨adjoinedMove B m (unitInterval.symm y.1, y.2.val), by
    have hy := y.2.property
    change 1/2 < adjoinedLength B m (adjoinedMove B m (unitInterval.symm y.1, y.2.val))
    cases hx : y.2.val with
    | inl a => change (1/2 : ℝ) < 1; norm_num
    | inr x =>
      change 1/2 < adjoinedLength B m y.2.val at hy
      rw [hx] at hy
      change 1/2 < m.length x.val at hy
      change 1/2 < m.length (scale B (shellScale B m (unitInterval.symm y.1) x) x.val)
      rw [shellScale_length, max_eq_right hy.le, div_self (by linarith : m.length x.val ≠ 0)]
      have ht := (unitInterval.symm y.1).property
      have hh := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr x.property)
      nlinarith⟩, by
      apply ((adjoinedMove B m).continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  at_zero := by
    intro x
    apply Subtype.ext
    change adjoinedMove B m (unitInterval.symm 0, x.val) = x.val
    cases x.val with
    | inl a => rfl
    | inr a =>
      apply congrArg Sum.inr
      apply Subtype.ext
      change scale B (interpolate (unitInterval.symm 0) (max (1/2) (m.length a.val))⁻¹) a.val = _
      rw [unitInterval.symm_zero, interpolate_one, scale_one]
  at_one := by
    intro x
    have hh := x.property
    cases hx : x.val with
    | inl a =>
      change adjoinedLength B m (adjoinedMove B m (unitInterval.symm 1, x.val)) = 1
      rw [hx]
      rfl
    | inr a =>
      change 1/2 < adjoinedLength B m x.val at hh
      rw [hx] at hh
      change 1/2 < m.length a.val at hh
      change adjoinedLength B m (adjoinedMove B m (unitInterval.symm 1, x.val)) = 1
      rw [hx]
      change m.length (scale B (shellScale B m (unitInterval.symm 1) a) a.val) = 1
      rw [shellScale_length, max_eq_right hh.le, div_self (by linarith : m.length a.val ≠ 0)]
      simp
  fixes := by
    intro t x h
    apply Subtype.ext
    change adjoinedLength B m x.val = 1 at h
    change adjoinedMove B m (unitInterval.symm t, x.val) = x.val
    cases hx : x.val with
    | inl a => rfl
    | inr a =>
      rw [hx] at h
      change m.length a.val = 1 at h
      apply congrArg Sum.inr
      apply Subtype.ext
      change scale B (shellScale B m (unitInterval.symm t) a) a.val = a.val
      have hel (t : unitInterval) : interpolate t 1 = 1 := by unfold interpolate; ring
      rw [shellScale, h, max_eq_right (by norm_num : (1/2 : ℝ) ≤ 1), inv_one, hel, scale_one]

private def quotientHomeomorph (m : FiberNorm B) :
    (quotientPair (adjoinedPair B m)).space ≃ₜ (thomPair B m).space where
  toFun := Quotient.lift (Quot.mk (collapseRel B m)) (by
    intro x y h
    change x = y ∨ (x ∈ (adjoinedPair B m).subspace ∧ y ∈ (adjoinedPair B m).subspace) at h
    rcases h with rfl | h
    · rfl
    · apply Quot.sound
      rcases h with ⟨hx, hy⟩
      exact ⟨by cases x <;> first | exact hx | exact True.intro, by cases y <;> first | exact hy | exact True.intro⟩)
  invFun := Quot.lift (Quotient.mk (collapseSetoid (adjoinedPair B m))) (by
    intro x y h
    apply Quotient.sound
    right
    exact ⟨by cases x <;> first | rfl | exact h.1, by cases y <;> first | rfl | exact h.2⟩)
  left_inv x := by induction x using Quotient.inductionOn; rfl
  right_inv x := by induction x using Quot.inductionOn; rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

private def quotientPairIso (m : FiberNorm B) :
    quotientPair (adjoinedPair B m) ≅ thomPair B m :=
  P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ (quotientHomeomorph B m) (by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply Set.mem_singleton_iff.mpr
      apply Quot.sound
      exact ⟨by cases y <;> first | exact hy | exact True.intro, trivial⟩
    · intro h
      refine ⟨Sum.inl (), rfl, (quotientHomeomorph B m).injective ?_⟩
      exact (Set.mem_singleton_iff.mp h).symm)

theorem quotientComparison : Specs.quotientComparison_type.{u,v} := by
  intro M _ d ι E _ _ _ B m k
  by_cases hk : k < 0
  · exact Limits.isIso_of_source_target_iso_zero _
      ((P202.CohomologyPairs.negative F₂ F₂).2 (thomPair B m) k hk).2.isoZero
      ((P202.CohomologyPairs.negative F₂ F₂).2 (diskPair B m) k hk).2.isoZero
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hk)
  let P := adjoinedPair B m
  let f := adjoin B m
  let g := quotientPairMap P
  let e := quotientPairIso B m
  have hcollapse : collapse B m = f ≫ g ≫ e.hom := by
    apply PairMap.ext
    rfl
  have hf : IsIso ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map f) :=
    adjoin_homology_isIso B m n
  have hg : IsIso ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map g) :=
    (P202.Homology.CoefficientExtension.ordinaryRelativeHomologyMap_isIso_iff F₂ F₂ g n).mpr
      (P202.GoodPairQuotient.relative_quotient_isIso_conditional
        P202.Excision.isomorphism P202.Excision.naturality F₂ (adjoinedGoodPair B m) n)
  have : IsIso ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map (collapse B m)) := by
    rw [hcollapse, Functor.map_comp, Functor.map_comp]
    infer_instance
  exact relativeCohomology_isIso (collapse B m) n

theorem reducedComparison : Specs.reducedComparison_type.{u,v} := by
  intro M _ d ι E _ _ _ B m k
  let P := thomPair B m
  let p : P.space := Quot.mk (collapseRel B m) (Sum.inl ())
  have hp : P.subspace = {p} := rfl
  let : Unique P.sub :=
    { default := ⟨p, by rw [hp]; simp⟩
      uniq := fun x => Subtype.ext (Set.mem_singleton_iff.mp (Eq.mp (congrArg (fun S : Set P.space => x.val ∈ S) hp) x.property)) }
  let f := projection (reducedFunctor F₂ F₂) P
  let c := P202.GoodPairQuotient.relativeComparison F₂ P
  have : IsIso (homologyMap f k) :=
    P202.GoodPairQuotient.reduced_projection_isIso F₂ P
      (P202.PrismHomotopy.contractible F₂ F₂ P.sub) k
  have : IsIso (homologyMap (f ≫ c.hom) k) := by
    rw [homologyMap_comp]
    infer_instance
  exact dualCohomology_isIso (f ≫ c.hom) k

/-- The disk pair and the Thom space carry canonically isomorphic groups,
with the distinguished-point comparison specifying the maps in degree zero. -/
def thomReducedIso (B : RealBundleAtlas d ι E) (m : FiberNorm B) (k : ℤ) :
    Homology.Specs.reducedHC F₂ (thomPair B m).space k ≅ Relative F₂ (diskPair B m) k :=
  letI := reducedComparison B m k
  letI := quotientComparison B m k
  (asIso (thomPairToReduced B m k)).symm ≪≫
    asIso ((Homology.Specs.relativeCohomologyFunctor F₂ k).map (collapse B m).op)

theorem thomReducedIso_comparison : FoundationSpecs.reducedIso_type.{u,v} := by
  intro M _ d ι E _ _ _ B m k
  refine ⟨thomReducedIso B m k, ?_⟩
  simp [thomReducedIso]

end Radial

section TrivialProduct

open scoped DirectSum TensorProduct
open P202Specs.GoodPairQuotient (emptyPair)
open Top03Specs.RelativeCohomologyKunneth (crossSum CohomologySum)
open Top03Specs.CohomologyCrossProduct (product)
open Top03Specs.HomologyCrossProduct (unionPair)
open P202Specs.AlexanderWhitney (Diagonal)

private theorem tensor_eq_zero_of_right_subsingleton {U V : Type*}
    [AddCommGroup U] [Module F₂ U] [AddCommGroup V] [Module F₂ V] [Subsingleton V]
    (z : U ⊗[F₂] V) : z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

private theorem modelCohomology_isZero (n : ℕ) (k : ℤ) (hk : k ≠ ((n+1 : ℕ) : ℤ)) :
    Limits.IsZero (Relative F₂ (modelPair.{u} (n+1)) k) := by
  let P := modelPair.{u} (n+1)
  let e := LinearEquiv.ofBijective (relativeEval F₂ P k)
    (P202.UniversalCoefficients.evaluation_bijective F₂ (ordinary F₂ F₂ P) k)
  have := ModuleCat.subsingleton_of_isZero (P202.ThomClass.modelHomology_isZero F₂ n k hk)
  have hz (a : Relative F₂ P k) : a = 0 := by
    apply e.injective
    rw [map_zero]
    ext x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hz a).trans (hz b).symm⟩

private theorem modelHomology_finite (n j : ℕ) :
    FiniteDimensional F₂ (relativeHomology F₂ F₂ (modelPair.{u} (n+1)) j) := by
  by_cases hj : j = n+1
  · subst j
    let e := (P202.ThomClass.modelHomologySelfIso F₂ n).toLinearEquiv
    exact Module.Finite.of_surjective ((e.trans ULift.moduleEquiv).symm.toLinearMap)
      (e.trans ULift.moduleEquiv).symm.surjective
  · have := ModuleCat.subsingleton_of_isZero (P202.ThomClass.modelHomology_isZero F₂ n j
      (by exact_mod_cast hj))
    infer_instance

private theorem modelPointOpen (d : ℕ) : IsOpen (modelPair.{u} d).subspace := by
  change IsOpen {x : ULift.{u} (Euclidean d) | x.down ≠ 0}
  exact (isOpen_ne (x := (0 : Euclidean d))).preimage continuous_uliftDown

/-- Right cup with the normalized fibre generator on a trivial bundle.
This uses the exterior product of the actual relative pairs. -/
theorem trivialProduct_bijective (X : TopCat.{u}) (p n : ℕ)
    (t : Relative F₂ (modelPair.{u} (n+1)) (n+1 : ℕ))
    (ht : t ≠ 0) :
    Function.Bijective (fun a : Relative F₂ (emptyPair X) p =>
      product F₂ (emptyPair X) (modelPair.{u} (n+1)) isOpen_empty (modelPointOpen (n+1)) p (n+1)
        (a ⊗ₜ[F₂] t)) := by
  let d := n+1
  let P := emptyPair X
  let Q := modelPair.{u} d
  let P' : Top03Specs.RelativeHomologyKunneth.OpenPair.{u} := ⟨P, isOpen_empty⟩
  let Q' : Top03Specs.RelativeHomologyKunneth.OpenPair.{u} := ⟨Q, modelPointOpen d⟩
  let i : Diagonal (p+d) := ⟨(p,d), rfl⟩
  let V (j : Diagonal (p+d)) := Top03Specs.RelativeCohomologyKunneth.CohomologySummand F₂ P Q j.val
  have hcross := (Top03.Products.relativeCohomologyKunneth F₂).1 P' Q'
    (Or.inr (modelHomology_finite n)) (p+d)
  let l := DirectSum.lof F₂ (Diagonal (p+d)) V i
  have hl : Function.Bijective l := by
    constructor
    · intro x y h
      exact DirectSum.of_injective (β := V) i h
    · intro z
      induction z using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | of j x =>
        by_cases h : j = i
        · subst j
          exact ⟨x, rfl⟩
        · have hj : j.val.2 ≠ d := by
            intro h₂
            apply h
            apply Subtype.ext
            apply Prod.ext
            · have hs := j.property
              change j.val.1 + j.val.2 = p+d at hs
              change j.val.1 = p
              omega
            · exact h₂
          have := ModuleCat.subsingleton_of_isZero (modelCohomology_isZero.{u} n j.val.2
            (by exact_mod_cast hj))
          have hx : x = 0 := tensor_eq_zero_of_right_subsingleton x
          subst x
          exact ⟨0, by rw [map_zero, map_zero]⟩
      | add x y hx hy =>
        obtain ⟨x', rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hy
        exact ⟨x'+y', map_add _ _ _⟩
  let b := Pi.basisFun ℝ (Fin d)
  let z := (relativeHomologyFunctor F₂ F₂ (d : ℤ)).map (modelBasisSimplex b) (simplexClass F₂ d)
  let ev : Relative F₂ Q d →ₗ[F₂] F₂ :=
    (LinearMap.applyₗ z).comp (relativeEval F₂ Q d)
  let e := LinearEquiv.ofBijective ev (modelBasisEvaluation_bijective.{u} F₂ (Nat.succ_pos n) b)
  have he : e t = 1 := by
    have hf : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
    rcases hf (e t) with h | h
    · exact (ht (e.injective (h.trans (map_zero e).symm))).elim
    · exact h
  let E := (TensorProduct.congr (LinearEquiv.refl F₂ (Relative F₂ P p)) e).trans
    (TensorProduct.rid F₂ (Relative F₂ P p))
  have hE (a : Relative F₂ P p) : E (a ⊗ₜ[F₂] t) = a := by
    simp [E, he]
  have hT : Function.Bijective (fun a : Relative F₂ P p => (a ⊗ₜ[F₂] t)) :=
    (show (fun a : Relative F₂ P p => a ⊗ₜ[F₂] t) = E.symm from
      funext fun a => E.injective ((hE a).trans (E.apply_symm_apply a).symm)) ▸ E.symm.bijective
  have htensor := hcross.comp (hl.comp hT)
  convert htensor using 1
  funext a
  change _ = crossSum F₂ P' Q' (p+d) (l (a ⊗ₜ[F₂] t))
  rw [crossSum, DirectSum.toModule_lof]
  rfl

end TrivialProduct

section BelowRank

open HomologicalComplex
open Geo0702.CoverComparison.Spec (relativeClassIso Tot)
open private total_boundary_from_columns cochain_boundary_iff
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

/-- The cover total complex vanishes below the fibre rank. This uses only
finitely many bidegrees per total degree, even for an infinite chart cover. -/
theorem cohomology_below_rank (B : RealBundleAtlas d ι E) (k : ℤ) (hk : k < d) :
    Limits.IsZero (Relative F₂ (bundlePair B) k) := by
  by_cases hn : k < 0
  · exact ((P202.CohomologyPairs.negative F₂ F₂).2 _ k hn).2
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
  have hnd : n < d := by exact_mod_cast hk
  have hd : 0 < d := Nat.zero_lt_of_lt hnd
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let U := coverOverBase B (chartCover B)
  let K := coverGrid F₂ U
  let D := Classical.choice (Geo0702.CoverComparison.relativeComparison F₂ U K)
  let e := (relativeClassIso D n).toLinearEquiv
  let C := Tot K
  have hz (x : C.homology n) : x = 0 := by
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance x
    have ha : C.d n (n+1) (C.iCycles n a) = 0 := by
      rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
      rfl
    obtain ⟨b, _, hb⟩ := total_boundary_from_columns K.grid n 0
      (fun i j hij _ => chartColumns_exact_below B hd i j (by omega))
      (C.iCycles n a) ha (fun i _ _ h => (Nat.not_lt_zero i h).elim)
    have hp : (ComplexShape.up ℕ).prev n = n-1 := by
      cases n with
      | zero => exact (ComplexShape.up ℕ).prev_eq_self 0 (by intro h; change (ComplexShape.up ℕ).prev 0 + 1 = 0 at h; omega)
      | succ n => exact (ComplexShape.up ℕ).prev_eq' (by rfl)
    have hnext : (ComplexShape.up ℕ).next n = n+1 := (ComplexShape.up ℕ).next_eq' rfl
    exact (cochain_boundary_iff C hp hnext a).mpr ⟨b, hb⟩
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ULift.up_injective (e.injective ?_)⟩
  exact (hz (e (ULift.up x))).trans (hz (e (ULift.up y))).symm

end BelowRank

section RankZeroCup

open HomologicalComplex
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.CupProduct (cocycleValue oneCochain)
open scoped TensorProduct

private theorem forget_natural_apply {P Q : Pair.{u}} (f : P ⟶ Q) (k : ℤ)
    (x : Relative F₂ Q k) :
    forgetRelative F₂ P k (relativePullback F₂ f k x) =
      pullback F₂ f.map k (forgetRelative F₂ Q k x) := by
  have h := ((P202.CohomologyPairs.long_exact F₂ F₂).choose_spec.2 _ _ f).1 k
  exact (congrArg (fun a => a x) h).symm

private theorem emptyLift_forget (X : TopCat.{u}) (k : ℤ) (x : Absolute F₂ X k) :
    forgetRelative F₂ (emptyPair X) k (homologyMap
      ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
        (P202.GoodPairQuotient.emptyRelativeIso F₂ X).hom.op) k x) = x := by
  let e := P202.GoodPairQuotient.emptyRelativeIso F₂ X
  let D := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  change (homologyMap (D.map e.hom.op) k ≫ homologyMap (D.map e.inv.op) k) x = x
  rw [← homologyMap_comp, ← D.map_comp, ← op_comp, e.inv_hom_id, op_id]
  erw [D.map_id, homologyMap_id]
  rfl

private theorem right_cup_unit (X : TopCat.{u}) (q : ℕ) (a : Absolute F₂ X q) :
    P202.CupProduct.hCup F₂ X q 0 a (P202.CupProduct.hOne F₂ X) = a := by
  have h := (P202.CupProduct.represented_product_laws F₂ X
    (P202.CupProduct.hCup F₂ X) (P202.CupProduct.hOne F₂ X)
    (P202.CupProduct.hCup_represents F₂ X)
    ⟨P202.CupProduct.unitCycle F₂ X, P202.CupProduct.cocycleValue_unitCycle F₂ X, rfl⟩).2.1 q a
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem forget_multiply (B : RealBundleAtlas d ι E) (q : ℕ)
    (t : Relative F₂ (bundlePair B) d) (a : Absolute F₂ (TopCat.of M) q) :
    forgetRelative F₂ (bundlePair B) (q+d : ℕ) (multiply B q t a) =
      P202.CupProduct.hCup F₂ (bundlePair B).space q d (pullback F₂ (projection B) q a)
        (forgetRelative F₂ (bundlePair B) d t) := by
  unfold multiply
  rw [forget_natural_apply]
  have hi : (unionInclusion B).map = 𝟙 _ := rfl
  rw [hi]
  rw [pullback, op_id]
  erw [(ordinaryCohomologyFunctor F₂ F₂ (q+d : ℕ)).map_id]
  simp only [ModuleCat.hom_id]
  let R := P202.RelativeCupProduct.cupProductOfComparison F₂ P202.RelativeCupProduct.comparison
  let P := cupSubspaces B
  let a₀ := homologyMap
    ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
      (P202.GoodPairQuotient.emptyRelativeIso F₂ (TopCat.of M)).hom.op) q a
  let C := Geo0702.Cohomology.ring F₂
  have h := R.absolute P ⟨isOpen_empty, punctured_open B⟩ q d
    (relativePullback F₂ (emptyProjection B) q a₀) t (C.ring P.space)
  change _ = _
  refine h.trans ?_
  change P202.CupProduct.hCup F₂ (bundlePair B).space q d
    (forgetRelative F₂ P.leftPair q (relativePullback F₂ (emptyProjection B) q a₀))
    (forgetRelative F₂ (bundlePair B) d t) = _
  rw [forget_natural_apply, emptyLift_forget]
  rfl

theorem cupIsomorphism_rankZero {E₀ : M → Type u} [∀ p, AddCommGroup (E₀ p)]
    [∀ p, Module ℝ (E₀ p)] [TopologicalSpace (Bundle.TotalSpace (Euclidean 0) E₀)]
    (B : RealBundleAtlas 0 ι E₀) (t : Relative F₂ (bundlePair B) 0)
    (ht : Normalized B t) (q : ℕ) : Function.Bijective (multiply B q t) := by
  let X := (bundlePair B).space
  let e : X ≅ TopCat.of M := TopCat.isoOfHomeo (rankZeroHomeomorph B)
  have hproj : IsIso (projection B) := inferInstanceAs (IsIso e.hom)
  let pr := (ordinaryCohomologyFunctor F₂ F₂ (q : ℤ)).map (projection B).op
  let _ : IsIso pr := inferInstanceAs
    (IsIso ((ordinaryCohomologyFunctor F₂ F₂ (q : ℤ)).map (projection B).op))
  let j := homologyMap (relativeToAbsolute F₂ F₂ (bundlePair B)) (q : ℤ)
  have := relativeToAbsolute_iso_of_empty (bundlePair B) (rankZero_punctured B)
  let _ : IsIso j := inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor _ _ (q : ℤ)).map
    (relativeToAbsolute F₂ F₂ (bundlePair B))))
  have he (a : Absolute F₂ (TopCat.of M) q) : j (multiply B q t a) = pr a := by
    change forgetRelative F₂ (bundlePair B) (q+0 : ℕ) (multiply B q t a) =
      pullback F₂ (projection B) q a
    rw [forget_multiply]
    erw [(rankZero_normalized_iff B t).mp ht, right_cup_unit]
  have hfun : (fun a : Absolute F₂ (TopCat.of M) q => multiply B q t a) =
      (asIso j).toLinearEquiv.symm ∘ pr := by
    funext a
    apply (ConcreteCategory.bijective_of_isIso j).injective
    exact (he a).trans (((asIso j).toLinearEquiv.apply_symm_apply (pr a)).symm)
  change Function.Bijective (fun a => multiply B q t a)
  rw [hfun]
  exact (asIso j).toLinearEquiv.symm.bijective.comp (ConcreteCategory.bijective_of_isIso pr)

end RankZeroCup

section CupNaturality

open HomologicalComplex
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open Top03.Products.Expected (fstPairMap sndPairMap)
open P202Specs.AlexanderWhitney (firstProjection)
open scoped TensorProduct

open private relativePullback_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

def absoluteLift (X : TopCat.{u}) (q : ℕ) :
    Absolute F₂ X q ⟶ Relative F₂ (emptyPair X) q :=
  FoundationSpecs.absoluteLift X q

theorem absoluteLift_bijective (X : TopCat.{u}) (q : ℕ) :
    Function.Bijective (absoluteLift X q) := by
  let e := ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).mapIso
    (P202.GoodPairQuotient.emptyRelativeIso F₂ X).op)
  exact ConcreteCategory.bijective_of_isIso (homologyMap e.hom (q : ℤ))

open private rightCupPair rightCupInclusion rightCupMap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomFoundation

def projectedCup (P : Pair.{u}) (hP : IsOpen P.subspace) {X : TopCat.{u}}
    (f : P.space ⟶ X) (q d : ℕ) (a : Relative F₂ (emptyPair X) q) (t : Relative F₂ P d) :
    Relative F₂ P ((q+d : ℕ) : ℤ) :=
  FoundationSpecs.projectedCup P hP f q d a t

private theorem projectedCup_natural {P Q : Pair.{u}} (hP : IsOpen P.subspace)
    (hQ : IsOpen Q.subspace) {X : TopCat.{u}} (g : P ⟶ Q) (f : Q.space ⟶ X)
    (q d : ℕ) (a : Relative F₂ (emptyPair X) q) (t : Relative F₂ Q d) :
    relativePullback F₂ g (q+d : ℕ) (projectedCup Q hQ f q d a t) =
      projectedCup P hP (g.map ≫ f) q d a (relativePullback F₂ g d t) := by
  let G : (rightCupPair P).Map (rightCupPair Q) := ⟨g.map, fun _ h => h, g.mapsTo⟩
  have hG : g ≫ rightCupInclusion Q = rightCupInclusion P ≫ G.unionMap := by
    apply PairMap.ext
    change g.map ≫ 𝟙 _ = 𝟙 _ ≫ g.map
    simp
  have hL : G.leftMap ≫ rightCupMap Q f = rightCupMap P (g.map ≫ f) := by
    apply PairMap.ext
    rfl
  unfold projectedCup FoundationSpecs.projectedCup
  rw [relativePullback_comp F₂, hG, ← relativePullback_comp F₂]
  have h := (Geo0702.Cohomology.relativeProduct F₂).naturality (rightCupPair P) (rightCupPair Q)
    ⟨isOpen_empty, hP⟩ ⟨isOpen_empty, hQ⟩ G q d (relativePullback F₂ (rightCupMap Q f) q a) t
  change relativePullback F₂ G.unionMap (q+d : ℕ) _ = _ at h
  erw [h, relativePullback_comp F₂, hL]
  rfl

private theorem projectedCup_product {X : TopCat.{u}} (A : Pair.{u}) (hA : IsOpen A.subspace)
    (q d : ℕ) (a : Relative F₂ (emptyPair X) q) (t : Relative F₂ A d) :
    let P := secondProductPair X A
    let T := Top03.Products.Expected.productSubspaces (emptyPair X) A
    let j : P ⟶ T.unionPair := ⟨𝟙 _, fun _ h => Or.inr h⟩
    projectedCup P (hA.preimage continuous_snd) (firstProjection X A.space) q d a
      (relativePullback F₂ (secondProductProjection X A) d t) =
        relativePullback F₂ j (q+d : ℕ)
          (Top03Specs.CohomologyCrossProduct.product F₂ (emptyPair X) A isOpen_empty hA q d
            (a ⊗ₜ[F₂] t)) := by
  dsimp only
  let P := secondProductPair X A
  let T := Top03.Products.Expected.productSubspaces (emptyPair X) A
  let F : (rightCupPair P).Map T := ⟨𝟙 _, fun _ h => h, fun _ h => h⟩
  let j : P ⟶ T.unionPair := ⟨𝟙 _, fun _ h => Or.inr h⟩
  have hj : j = rightCupInclusion P ≫ F.unionMap := by
    apply PairMap.ext
    change (𝟙 P.space) = 𝟙 _ ≫ 𝟙 _
    simp
  have hL : F.leftMap ≫ fstPairMap (emptyPair X) A =
      rightCupMap P (firstProjection X A.space) := by
    apply PairMap.ext
    change 𝟙 _ ≫ firstProjection X A.space = firstProjection X A.space
    simp
  have hR : F.rightMap ≫ sndPairMap (emptyPair X) A = secondProductProjection X A := by
    apply PairMap.ext
    change 𝟙 _ ≫ _ = _
    simp only [Category.id_comp]
    rfl
  change _ = relativePullback F₂ j (q+d : ℕ) _
  rw [hj, ← relativePullback_comp F₂]
  unfold projectedCup FoundationSpecs.projectedCup Top03Specs.CohomologyCrossProduct.product
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
  have h := (Geo0702.Cohomology.relativeProduct F₂).naturality (rightCupPair P) T
    ⟨isOpen_empty, hA.preimage continuous_snd⟩
    ⟨isOpen_empty.preimage continuous_fst, hA.preimage continuous_snd⟩
    F q d (relativePullback F₂ (fstPairMap (emptyPair X) A) q a)
      (relativePullback F₂ (sndPairMap (emptyPair X) A) d t)
  change relativePullback F₂ F.unionMap (q+d : ℕ) _ = _ at h
  erw [h, relativePullback_comp F₂, relativePullback_comp F₂, hL, hR]
  rfl

omit [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)] in
set_option maxHeartbeats 850000 in
/-- The cup map on the restriction to any subspace lying in a bundle chart.
In particular, the result applies to any nonempty or empty chart intersection. -/
theorem localCup_bijective [TopologicalSpace (Bundle.TotalSpace (Euclidean (d+1)) E)]
    (B : RealBundleAtlas (d+1) ι E)
    (i : ι) {S : Set M} (hS : S ⊆ B.baseSet i) (q : ℕ)
    (t : Relative F₂ (bundlePair B) (d+1 : ℕ)) (ht : Normalized B t) :
    let P := localPair B S
    let f : P.space ⟶ TopCat.of S :=
      TopCat.ofHom ⟨fun x => ⟨x.val.proj, x.property⟩,
        ((project_continuous B).comp continuous_subtype_val).subtype_mk _⟩
    let hP : IsOpen P.subspace := (punctured_open B).preimage continuous_subtype_val
    Function.Bijective (fun a : Absolute F₂ (TopCat.of S) q =>
      projectedCup P hP f q (d+1) (absoluteLift _ q a)
        (relativePullback F₂ (localInclusion B S) (d+1 : ℕ) t)) := by
  dsimp only
  let X := TopCat.of S
  let P := localPair B S
  let A := modelPair.{u} (d+1)
  let Q := secondProductPair X A
  let e := Geo0702.Thom.localPairIso B (B.trivialization i) (B.linear i) hS
  let f := firstProjection X A.space
  let hP : IsOpen P.subspace := (punctured_open B).preimage continuous_subtype_val
  let hA : IsOpen A.subspace := modelPointOpen _
  let hQ : IsOpen Q.subspace := hA.preimage continuous_snd
  obtain ⟨c, hc⟩ := modelNormalized.{u} (Nat.succ_pos d)
  have hcn : c ≠ 0 := by
    have h := hc (Pi.basisFun ℝ (Fin (d+1)))
    rintro rfl
    simp only [map_zero, LinearMap.zero_apply, zero_ne_one] at h
  let t₀ := relativePullback F₂ (localInclusion B S) (d+1 : ℕ) t
  let t₁ := relativePullback F₂ (secondProductProjection X A) (d+1 : ℕ) c
  have hl : LocalNormalized B S t₀ := by
    intro p b
    change relativeEval F₂ P (d+1 : ℕ) (relativePullback F₂ (localInclusion B S) (d+1 : ℕ) t)
      ((relativeHomologyFunctor F₂ F₂ ((d+1 : ℕ) : ℤ)).map (localFiberSimplex B p b)
        (simplexClass F₂ (d+1))) = 1
    erw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp,
      localFiberSimplex_inclusion]
    exact ht p.val b trivial
  have hl' : LocalNormalized B S (relativePullback F₂ e.hom (d+1 : ℕ) t₁) := by
    intro p b
    have he : localFiberSimplex B p b ≫ e.hom ≫ secondProductProjection X A =
        modelBasisSimplex (b.map (B.fiberCoordinates i p.val (hS p.property))) := by
      rw [← Category.assoc, chartFiberSimplex B i hS p b, Category.assoc,
        P202.ThomClass.secondProductFiberInclusion_projection, Category.comp_id]
    change relativeEval F₂ P (d+1 : ℕ)
      (relativePullback F₂ e.hom (d+1 : ℕ)
        (relativePullback F₂ (secondProductProjection X A) (d+1 : ℕ) c)) _ = 1
    erw [relativePullback_comp, relativeEvaluation_pullback, ← ModuleCat.comp_apply,
      ← Functor.map_comp, he]
    exact hc _
  have ht₀ := localNormalized_unique B (Nat.succ_pos d) i hS hl hl'
  let j : Q ⟶ (Top03.Products.Expected.productSubspaces (emptyPair X) A).unionPair := ⟨𝟙 _, fun _ h => Or.inr h⟩
  have hj : IsIso j := by
    refine ⟨⟨⟨𝟙 _, fun _ h => h.elim (fun h => h.elim) id⟩, ?_, ?_⟩⟩ <;>
      apply PairMap.ext <;> exact Category.id_comp _
  let J := (relativeCohomologyFunctor F₂ F₂ ((q+(d+1) : ℕ) : ℤ))
  have hJ : Function.Bijective (J.map j.op) := ConcreteCategory.bijective_of_isIso _
  have hE : Function.Bijective (J.map e.hom.op) := ConcreteCategory.bijective_of_isIso _
  have hcross := trivialProduct_bijective X q d c hcn
  have h (a : Absolute F₂ X q) :
      projectedCup P hP (e.hom.map ≫ f) q (d+1) (absoluteLift X q a) t₀ =
        J.map e.hom.op (J.map j.op
          (Top03Specs.CohomologyCrossProduct.product F₂ (emptyPair X) A isOpen_empty hA q (d+1)
            (absoluteLift X q a ⊗ₜ[F₂] c))) := by
    rw [ht₀, ← projectedCup_natural hP hQ e.hom f]
    change relativePullback F₂ e.hom (q+(d+1) : ℕ)
      (projectedCup Q hQ f q (d+1) (absoluteLift X q a)
        (relativePullback F₂ (secondProductProjection X A) (d+1 : ℕ) c)) = _
    rw [projectedCup_product]
    rfl
  let f₀ : P.space ⟶ X :=
    TopCat.ofHom ⟨fun x => ⟨x.val.proj, x.property⟩,
      ((project_continuous B).comp continuous_subtype_val).subtype_mk _⟩
  have hf : e.hom.map ≫ f = f₀ := by
    apply TopCat.ext
    intro x
    change ((B.trivialization i).preimageHomeomorph hS x).1 = ⟨x.val.proj, x.property⟩
    rw [Bundle.Trivialization.preimageHomeomorph_apply]
  change Function.Bijective (fun a : Absolute F₂ X q =>
    projectedCup P hP f₀ q (d+1) (absoluteLift X q a) t₀)
  rw [← hf]
  simp only [h]
  exact hE.comp (hJ.comp (hcross.comp (absoluteLift_bijective X q)))

end CupNaturality

section CoverCup

open private cochain_boundary_iff from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

open HomologicalComplex ComplexShape
open Geo0702.CoverComplex.Spec (AbsolutePair)
open Geo0702.CoverComplex (coverBicomplex)

variable [LinearOrder ι]

/-- Pull back along the bundle projection and cup with the given relative
cocycle on each chart intersection. -/
def bundleCupGrid (B : RealBundleAtlas d ι E)
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ)) :
    Geo0702.TotalComparison.shiftedGrid d
      (coverBicomplex F₂ (P := AbsolutePair (TopCat.of M)) (chartCover B)) ⟶
      coverBicomplex F₂ (P := bundlePair B) (coverOverBase B (chartCover B)) :=
  FoundationSpecs.bundleCupGrid B b

/-- Below the fibre rank, the components of the shifted chart comparison
already induce isomorphisms because both column cohomology groups vanish. -/
theorem bundleCupGrid_below (B : RealBundleAtlas d ι E)
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (p q : ℕ) (hq : q < d) : IsIso (homologyMap ((bundleCupGrid B b).f p) q) := by
  let V := chartCover B
  let U := coverOverBase B V
  let K := coverBicomplex F₂ (P := AbsolutePair (TopCat.of M)) V
  let L := coverBicomplex F₂ (P := bundlePair B) U
  let F := bundleCupGrid B b
  change IsIso (homologyMap (F.f p) q)
  have hz : Limits.IsZero (((Geo0702.TotalComparison.shiftedGrid d K).X p).homology q) :=
    ((Geo0702.TotalComparison.degreeRaiseExactBelow (K.X p) d q hq).isZero_homology)
  have ht : Limits.IsZero ((L.X p).homology q) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    have hzero (x : (L.X p).homology q) : x = 0 := by
      obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective ((L.X p).homologyπ q)).mp inferInstance x
      have ha : (L.X p).d q (q+1) ((L.X p).iCycles q a) = 0 := by
        rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
        rfl
      obtain ⟨b, hb⟩ := chartColumns_exact_below B (Nat.zero_lt_of_lt hq) p q hq _ ha
      have hp : (up ℕ).prev q = q-1 := by
        cases q with
        | zero => exact (up ℕ).prev_eq_self 0 (by intro h; change (up ℕ).prev 0 + 1 = 0 at h; omega)
        | succ q => exact (up ℕ).prev_eq' (by rfl)
      exact (cochain_boundary_iff (L.X p) hp ((up ℕ).next_eq' rfl) a).mpr ⟨b, hb⟩
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  exact Limits.isIso_of_source_target_iso_zero _ hz.isoZero ht.isoZero

end CoverCup

section RelativeCupRepresentatives

open private rightCupPair rightCupInclusion rightCupMap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomFoundation

open HomologicalComplex
open P202Specs.SingularChains
open P202Specs.CupProduct (cup delta Cochain)
open P202Specs.RelativeCupProduct (TwoSubspaces relativeCocycleValue sumCocycleValue
  sumCochains unionComparison sumToAbsolute)
open P202.RelativeCupProduct (relativeValueLinear cycleOfElement relativeValueLinear_d
  iCycles_cycleOfElement)
open scoped TensorProduct

private def relativeValueEquiv (P : Pair.{u}) (k : ℕ) :
    (relativeCochains F₂ F₂ P).X (k : ℤ) ≃ₗ[F₂] vanishingCochains F₂ F₂ P k :=
  (quotientCochainsEquiv F₂ F₂ P k).trans
    (P202.CohomologyPairs.quotient_vanishing F₂ F₂ P k).choose

private theorem relativeValueEquiv_val (P : Pair.{u}) (k : ℕ)
    (x : (relativeCochains F₂ F₂ P).X (k : ℤ)) :
    (relativeValueEquiv P k x).val = relativeValueLinear F₂ P k x := by
  apply LinearMap.ext
  intro c
  exact ((P202.CohomologyPairs.quotient_vanishing F₂ F₂ P k).choose_spec
    (quotientCochainsEquiv F₂ F₂ P k x) c).trans
    (P202.CohomologyPairs.quotient_identification F₂ F₂ P k x c)

theorem relativeValue_injective (P : Pair.{u}) (k : ℕ) :
    Function.Injective (relativeValueLinear F₂ P k) := by
  intro a b h
  apply (relativeValueEquiv P k).injective
  apply Subtype.ext
  exact (relativeValueEquiv_val P k a).trans (h.trans (relativeValueEquiv_val P k b).symm)

/-- If the second relative support contains the first, the actual relative
cup is represented by the singular front/back formula in the union pair. -/
theorem relativeCup_representative_of_subset (T : TwoSubspaces.{u}) (hT : T.IsOpen)
    (h : T.left ⊆ T.right) (q d : ℕ)
    (a : (relativeCochains F₂ F₂ T.leftPair).cycles (q : ℤ))
    (b : (relativeCochains F₂ F₂ T.rightPair).cycles (d : ℤ)) :
    ∃ z : (relativeCochains F₂ F₂ T.unionPair).cycles ((q+d : ℕ) : ℤ),
      relativeCocycleValue F₂ T.unionPair (q+d) z =
        cup F₂ T.space q d (relativeCocycleValue F₂ T.leftPair q a)
          (relativeCocycleValue F₂ T.rightPair d b) ∧
      (relativeCochains F₂ F₂ T.unionPair).homologyπ ((q+d : ℕ) : ℤ) z =
        Homology.Specs.relativeCup F₂ T hT q d
          ((relativeCochains F₂ F₂ T.leftPair).homologyπ (q : ℤ) a ⊗ₜ[F₂]
            (relativeCochains F₂ F₂ T.rightPair).homologyπ (d : ℤ) b) := by
  let a₀ := relativeCocycleValue F₂ T.leftPair q a
  let b₀ := relativeCocycleValue F₂ T.rightPair d b
  let c := cup F₂ T.space q d a₀ b₀
  have hb₀ : b₀ ∈ vanishingCochains F₂ F₂ T.rightPair d :=
    P202.RelativeCupProduct.relativeValue_vanishes F₂ T.rightPair d _
  have hc₀ : c ∈ vanishingCochains F₂ F₂ T.rightPair (q+d) :=
    P202.RelativeCupProduct.cup_vanishes_right F₂ T.rightPair q d a₀ b₀ hb₀
  have hc : c ∈ vanishingCochains F₂ F₂ T.unionPair (q+d) := by
    rw [P202.CohomologyPairs.vanishing_on_simplices] at hc₀ ⊢
    intro s hs
    apply hc₀ s
    intro x
    exact (hs x).elim (fun hx => h hx) id
  let K := relativeCochains F₂ F₂ T.unionPair
  let z₀ := (relativeValueEquiv T.unionPair (q+d)).symm ⟨c, hc⟩
  have hz₀ : relativeValueLinear F₂ T.unionPair (q+d) z₀ = c :=
    (relativeValueEquiv_val T.unionPair (q+d) z₀).symm.trans
      (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _))
  have hzclosed : K.d ((q+d : ℕ) : ℤ) ((q+d+1 : ℕ) : ℤ) z₀ = 0 := by
    apply relativeValue_injective T.unionPair (q+d+1)
    rw [relativeValueLinear_d, hz₀, map_zero]
    exact P202.CupProduct.cup_cocycle F₂ T.space q d a₀ b₀
      (P202.RelativeCupProduct.relativeCocycleValue_delta F₂ T.leftPair q a)
      (P202.RelativeCupProduct.relativeCocycleValue_delta F₂ T.rightPair d b)
  let z := cycleOfElement F₂ K (q+d) z₀ hzclosed
  have hz : relativeCocycleValue F₂ T.unionPair (q+d) z = c := by
    change relativeValueLinear F₂ T.unionPair (q+d) (K.iCycles _ z) = _
    rw [iCycles_cycleOfElement, hz₀]
  refine ⟨z, hz, ?_⟩
  let g := unionComparison F₂ T
  let H := homologyMap g ((q+d : ℕ) : ℤ)
  have : IsIso H := P202.RelativeCupProduct.comparison F₂ T hT _
  apply (ConcreteCategory.bijective_of_isIso H).injective
  obtain ⟨w, hw, he⟩ := (Geo0702.Cohomology.relativeProduct F₂).represents T hT q d a b
  change H _ = _ at he
  erw [he]
  have hn := congrArg (fun f => f z) (homologyπ_naturality g ((q+d : ℕ) : ℤ))
  change H (K.homologyπ _ z) = _ at hn
  rw [hn]
  change (sumCochains F₂ T).homologyπ ((q+d : ℕ) : ℤ)
    (cyclesMap g ((q+d : ℕ) : ℤ) z) = (sumCochains F₂ T).homologyπ ((q+d : ℕ) : ℤ) w
  apply congrArg (fun x => (sumCochains F₂ T).homologyπ ((q+d : ℕ) : ℤ) x)
  apply P202.RelativeCupProduct.sumCocycleValue_injective F₂ T (q+d)
  rw [hw]
  change _ = c
  rw [← hz]
  unfold sumCocycleValue relativeCocycleValue
  have hi := congrArg (fun f => f z) (cyclesMap_i g ((q+d : ℕ) : ℤ))
  change (sumCochains F₂ T).iCycles _ (cyclesMap g _ z) = g.f _ (K.iCycles _ z) at hi
  rw [hi]
  have hcmp := P202.RelativeCupProduct.comparison_absolute F₂ T
  exact congrArg (fun f => ordinaryCochainsEquiv F₂ F₂ T.space (q+d)
    (f.f ((q+d : ℕ) : ℤ) (K.iCycles _ z))) hcmp

set_option maxHeartbeats 800000 in
/-- A representative of the cup after pulling the base cocycle back along
the projection. Its underlying singular cochain is the specified cup. -/
theorem projectedCup_representative (P : Pair.{u}) (hP : IsOpen P.subspace)
    {X : TopCat.{u}} (f : P.space ⟶ X) (q d : ℕ)
    (a : (relativeCochains F₂ F₂ (P202Specs.GoodPairQuotient.emptyPair X)).cycles (q : ℤ))
    (b : (relativeCochains F₂ F₂ P).cycles (d : ℤ)) :
    ∃ z : (relativeCochains F₂ F₂ P).cycles ((q+d : ℕ) : ℤ),
      relativeCocycleValue F₂ P (q+d) z =
        cup F₂ P.space q d (P202Specs.CupProduct.pullback F₂ f q
          (relativeCocycleValue F₂ (P202Specs.GoodPairQuotient.emptyPair X) q a))
          (relativeCocycleValue F₂ P d b) ∧
      (relativeCochains F₂ F₂ P).homologyπ ((q+d : ℕ) : ℤ) z =
        projectedCup P hP f q d
          ((relativeCochains F₂ F₂ (P202Specs.GoodPairQuotient.emptyPair X)).homologyπ (q : ℤ) a)
          ((relativeCochains F₂ F₂ P).homologyπ (d : ℤ) b) := by
  let T := rightCupPair P
  let l := rightCupMap P f
  let r := rightCupInclusion P
  let a' := cyclesMap ((relativeCochainFunctor F₂ F₂).map l.op) (q : ℤ) a
  obtain ⟨z', hz', he⟩ := relativeCup_representative_of_subset T ⟨isOpen_empty, hP⟩
    (fun _ hx => hx.elim) q d a' b
  let z := cyclesMap ((relativeCochainFunctor F₂ F₂).map r.op) ((q+d : ℕ) : ℤ) z'
  refine ⟨z, ?_, ?_⟩
  · change relativeCocycleValue F₂ P (q+d)
      (cyclesMap ((relativeCochainFunctor F₂ F₂).map r.op) _ z') = _
    rw [P202.RelativeCupProduct.relativeCocycleValue_pullback, hz']
    have hi : r.map = 𝟙 P.space := rfl
    rw [hi]
    have hid (u : Cochain F₂ P.space (q+d)) :
        P202Specs.CupProduct.pullback F₂ (𝟙 P.space) (q+d) u = u := by
      apply LinearMap.ext
      intro x
      change u ((chainMap F₂ F₂ (𝟙 P.space)).f (q+d) x) = u x
      rw [P202.SingularChains.chainMap_id]
      rfl
    erw [hid, P202.RelativeCupProduct.relativeCocycleValue_pullback]
    rfl
  · change (relativeCochains F₂ F₂ P).homologyπ ((q+d : ℕ) : ℤ)
      (cyclesMap ((relativeCochainFunctor F₂ F₂).map r.op) _ z') = _
    refine (P202.RelativeCupProduct.relativePullback_class F₂ r (q+d) z').symm.trans ?_
    refine congrArg (relativePullback F₂ r (q+d : ℕ)) (he.trans ?_)
    exact congrArg (fun x => Homology.Specs.relativeCup F₂ T ⟨isOpen_empty, hP⟩ q d
      (x ⊗ₜ[F₂] (relativeCochains F₂ F₂ P).homologyπ (d : ℤ) b))
      (P202.RelativeCupProduct.relativePullback_class F₂ l q a).symm

end RelativeCupRepresentatives

/-- The linear map with underlying function given by the Thom cup operation. -/
def multiplyLinear (B : RealBundleAtlas d ι E) (q : ℕ)
    (t : Relative F₂ (bundlePair B) d) :
    Absolute F₂ (TopCat.of M) q →ₗ[F₂] Relative F₂ (bundlePair B) ((q+d : ℕ) : ℤ) :=
  FoundationSpecs.multiplyLinear B q t

/-- The rank-zero Thom isomorphism uses the actual quotient with its
adjoined point, and is given by the same pullback and cup construction. -/
def thomIsomorphism_rankZero {E₀ : M → Type u} [∀ p, AddCommGroup (E₀ p)]
    [∀ p, Module ℝ (E₀ p)] [TopologicalSpace (Bundle.TotalSpace (Euclidean 0) E₀)]
    (B : RealBundleAtlas 0 ι E₀) (m : FiberNorm B) (t : Relative F₂ (bundlePair B) 0)
    (ht : Normalized B t) (q : ℕ) :
    Absolute F₂ (TopCat.of M) q ≃ₗ[F₂] Homology.Specs.reducedHC F₂ (thomPair B m).space q :=
  letI := diskComparison B m q
  (LinearEquiv.ofBijective (multiplyLinear B q t) (cupIsomorphism_rankZero B t ht q)).trans
    (((asIso ((Homology.Specs.relativeCohomologyFunctor F₂ (q : ℤ)).map
      (diskInclusion B m).op)).toLinearEquiv).trans ((thomReducedIso B m q).toLinearEquiv.symm))

section TotalCupComparison

open HomologicalComplex HomologicalComplex₂ ComplexShape
open Geo0702.CoverComplex.Spec (C AbsolutePair LocalSimplex Tuple mapSimplex map_supported)
open Geo0702.CoverComparison.Spec (Relative relativeClassIso Tot)
open Geo0702.CoverComplex (coverBicomplex column)
open Geo0702.Spin.ProjectiveGridOperator (inverseImageCover inverseImageSubordinate
  inverseImagePullback_apply gridMapOfShiftedComponents_f)
open P202Specs.RelativeCupProduct (relativeCocycleValue)
open P202Specs.AlexanderWhitney (interval)
open private compareCycles compareCycles_class compareCycles_value
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison
open private reindexTotal reindexTotal_isIso reindexTotal_on homology_reindex_on_cycle
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveTotalFormula
open private intervalSupported from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveGridOperator

variable (B : RealBundleAtlas d ι E) [LinearOrder ι]

abbrev baseGrid := FoundationSpecs.baseGrid B
abbrev bundleGrid := FoundationSpecs.bundleGrid B

open private relativeCoverCup from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomFoundation
open FoundationSpecs (relativeCoverCupGrid)

theorem bundleCupGrid_cell
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ)) (p q : ℕ)
    (a : C F₂ (AbsolutePair (TopCat.of M)) (chartCover B) p q)
    (t : Tuple ι p)
    (s : LocalSimplex (bundlePair B) (intersection (coverOverBase B (chartCover B)) t) (q+d)) :
    let e := ((baseGrid B).grid.X p).extendXIso (embeddingUp'Add (1 : ℕ) d) (i := q) rfl
    let z := ((bundleCupGrid B b).f p).f (q+d) (e.inv a)
    (z t).val s =
      (a t).val ⟨mapSimplex (Specs.projection B) (interval s.val 0 q (by omega)),
        map_supported (Specs.projection B) (by
          intro x hx
          exact Set.mem_iInter.mpr fun k => Set.mem_iInter.mp hx k)
          (intervalSupported s.property 0 q _)⟩ *
      relativeCocycleValue F₂ (bundlePair B) d b
        (Finsupp.single (interval s.val q d (by omega)) 1) := by
  dsimp only
  let V := chartCover B
  let U := coverOverBase B V
  let f := Specs.projection B
  let g := inverseImageSubordinate f V
  let G := Geo0702.CoverComplex.bicomplexPullback (R := F₂) g
  let b₀ := relativeCocycleValue F₂ (bundlePair B) d b
  let hb := P202.RelativeCupProduct.relativeValue_vanishes F₂ (bundlePair B) d
    ((relativeCochains F₂ F₂ (bundlePair B)).iCycles (d : ℤ) b)
  let hc := P202.RelativeCupProduct.relativeCocycleValue_delta F₂ (bundlePair B) d b
  let r := embeddingUp'Add (1 : ℕ) d
  let e := ((baseGrid B).grid.X p).extendXIso r (i := q) (i' := q+d) rfl
  have h :
      ((bundleCupGrid B b).f p).f (q+d) =
        e.hom ≫ ModuleCat.ofHom (Geo0702.CoverComplex.Spec.pullback F₂ g p q) ≫
          ModuleCat.ofHom (relativeCoverCup U p q d (q+d) rfl b₀ hb) := by
    change (extendMap (G.f p) r).f (q+d) ≫
      ((relativeCoverCupGrid U d b₀ hb hc).f p).f (q+d) = _
    rw [extendMap_f (G.f p) r (i' := q+d) (i := q) rfl]
    have hc' : ((relativeCoverCupGrid U d b₀ hb hc).f p).f (q+d) =
        (((coverBicomplex F₂ (P := AbsolutePair (bundlePair B).space) U).X p).extendXIso
          r (i := q) (i' := q+d) rfl).hom ≫
            ModuleCat.ofHom (relativeCoverCup U p q d (q+d) rfl b₀ hb) := by
      erw [relativeCoverCupGrid, gridMapOfShiftedComponents_f]
    rw [hc']
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    rfl
  erw [h, ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  change ((Geo0702.CoverComplex.Spec.pullback F₂ g p q a t).val
    ⟨interval s.val 0 q (by omega), intervalSupported s.2 0 q _⟩) * _ = _
  rw [inverseImagePullback_apply]

private abbrev cellInclusion {P : Pair.{u}} {U : OpenCover P.space ι} (p q n : ℕ)
    (h : p+q=n) :=
  (coverGrid F₂ U).grid.ιTotal (up ℕ) p q n h

set_option maxHeartbeats 1000000 in
/-- On total cohomology the grid map is the same cup with the bundle class.
This identifies the morphism whose isomorphism is to be checked on columns. -/
theorem bundleCupGrid_total_class
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (Y : Geo0702.CoverComparison.Spec.Relative (baseGrid B))
    (Z : Geo0702.CoverComparison.Spec.Relative (bundleGrid B))
    (q : ℕ) (a : (relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).cycles (q : ℤ)) :
    let K := (baseGrid B).grid
    let F := bundleCupGrid B b
    let r := embeddingUp'Add (1 : ℕ) d
    (((Tot (baseGrid B)).extendHomologyIso r (j := q) (j' := q+d) rfl).inv ≫
      homologyMap (reindexTotal K d) (q+d) ≫
      homologyMap (HomologicalComplex₂.total.map F (up ℕ)) (q+d))
      ((relativeClassIso Y q).hom (ULift.up
        ((relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).homologyπ (q : ℤ) a))) =
      (relativeClassIso Z (q+d)).hom (ULift.up
        (projectedCup (bundlePair B) (punctured_open B) (Specs.projection B) q d
          ((relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).homologyπ (q : ℤ) a)
          ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b))) := by
  dsimp only
  let K := (baseGrid B).grid
  let L := (bundleGrid B).grid
  let F := bundleCupGrid B b
  let r := embeddingUp'Add (1 : ℕ) d
  let totalF := HomologicalComplex₂.total.map F (up ℕ)
  let a₀ := compareCycles (baseGrid B) Y q (ULift.up a)
  let a₁ := ((Tot (baseGrid B)).extendCyclesIso r (j := q) (j' := q+d) rfl).inv a₀
  let a₂ := cyclesMap (reindexTotal K d) (q+d) a₁
  obtain ⟨z, hzval, hz⟩ := projectedCup_representative (bundlePair B) (punctured_open B)
    (Specs.projection B) q d a b
  let z₀ := compareCycles (bundleGrid B) Z (q+d) (ULift.up z)
  have hcompare : cyclesMap totalF (q+d) a₂ = z₀ := by
    apply (ModuleCat.mono_iff_injective ((Tot (bundleGrid B)).iCycles (q+d))).mp inferInstance
    obtain ⟨x, hxval, hx⟩ := Y.values q (ULift.up
      ((relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).iCycles (q : ℤ) a))
    obtain ⟨y, hyval, hy⟩ := Z.values (q+d) (ULift.up
      ((relativeCochains F₂ F₂ (bundlePair B)).iCycles ((q+d : ℕ) : ℤ) z))
    have ha₀ : (Tot (baseGrid B)).iCycles q a₀ = K.ιTotal (up ℕ) 0 q q (Nat.zero_add q) x :=
      (compareCycles_value (baseGrid B) Y q a).trans hx
    have hz₀ : (Tot (bundleGrid B)).iCycles (q+d) z₀ =
        L.ιTotal (up ℕ) 0 (q+d) (q+d) (Nat.zero_add _) y :=
      (compareCycles_value (bundleGrid B) Z (q+d) z).trans hy
    let e := (K.X 0).extendXIso r (i := q) (i' := q+d) rfl
    have ha₂ := congrArg (fun f : (Tot (baseGrid B)).cycles q ⟶ _ => f a₀) (show
        ((Tot (baseGrid B)).extendCyclesIso r (j := q) (j' := q+d) rfl).inv ≫
          cyclesMap (reindexTotal K d) (q+d) ≫ (Geo0702.TotalComparison.Spec.Total
            (Geo0702.TotalComparison.shiftedGrid d K)).iCycles (q+d) =
          (Tot (baseGrid B)).iCycles q ≫ ((Tot (baseGrid B)).extendXIso r (i := q)
            (i' := q+d) rfl).inv ≫ (reindexTotal K d).f (q+d) by
      erw [cyclesMap_i, ← Category.assoc]
      erw [extendCyclesIso_inv_iCycles, Category.assoc])
    simp only [ModuleCat.comp_apply] at ha₂
    rw [ha₀] at ha₂
    have hdiag := congrArg (fun f => f x) (reindexTotal_on K d 0 q q (Nat.zero_add q))
    simp only [ModuleCat.comp_apply] at hdiag
    erw [hdiag] at ha₂
    have hi := congrArg (fun f => f a₂) (cyclesMap_i totalF (q+d))
    simp only [ModuleCat.comp_apply] at hi
    erw [hi, ha₂, hz₀]
    have hg := congrArg (fun f => f (e.inv x))
      (HomologicalComplex₂.ιTotal_map (Geo0702.TotalComparison.shiftedGrid d K) L F (up ℕ)
        0 (q+d) (q+d) (Nat.zero_add _))
    simp only [ModuleCat.comp_apply] at hg
    erw [hg]
    congr 1
    funext t
    apply Subtype.ext
    funext s
    erw [bundleCupGrid_cell B b 0 q x t s, hxval, hyval]
    have eval (P : Pair.{u}) (n : ℕ)
        (c : (relativeCochains F₂ F₂ P).cycles (n : ℤ))
        (σ : P202Specs.SingularChains.Simplex P.space n) :
        relativeSimplexValue P n ((relativeCochains F₂ F₂ P).iCycles (n : ℤ) c) σ =
          relativeCocycleValue F₂ P n c (Finsupp.single σ 1) :=
      P202.CohomologyPairs.quotient_identification F₂ F₂ P n _ _
    change relativeSimplexValue (AbsolutePair (TopCat.of M)) q
      ((relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).iCycles (q : ℤ) a)
      (mapSimplex (Specs.projection B) (interval s.val 0 q (by omega))) *
      relativeCocycleValue F₂ (bundlePair B) d b
        (Finsupp.single (interval s.val q d (by omega)) 1) =
        relativeSimplexValue (bundlePair B) (q+d)
          ((relativeCochains F₂ F₂ (bundlePair B)).iCycles ((q+d : ℕ) : ℤ) z) s.val
    erw [eval, eval, hzval, P202.CupProduct.cup_single, one_mul]
    apply congrArg (fun r : F₂ => r * relativeCocycleValue F₂ (bundlePair B) d b
      (Finsupp.single (interval s.val q d (by omega)) 1))
    change relativeCocycleValue F₂ (AbsolutePair (TopCat.of M)) q a _ =
      relativeCocycleValue F₂ (AbsolutePair (TopCat.of M)) q a
        (((P202Specs.SingularChains.chainMap F₂ F₂ (Specs.projection B)).f q) _)
    rw [P202.SingularChains.chainMap_single]
    rfl

  erw [← hz, ← compareCycles_class (bundleGrid B) Z (q+d),
    ← compareCycles_class (baseGrid B) Y q]
  simp only [ModuleCat.comp_apply]
  change homologyMap totalF (q+d)
    ((((Tot (baseGrid B)).extendHomologyIso r (j := q) (j' := q+d) rfl).inv ≫
      homologyMap (reindexTotal K d) (q+d)) ((Tot (baseGrid B)).homologyπ q a₀)) = _
  -- The reindexing isomorphism carries the original cycle to the same
  -- representative with its vertical degree raised.
  erw [← homology_reindex_on_cycle K d q a₀]
  have hn := congrArg (fun f => f a₂) (homologyπ_naturality totalF (q+d))
  simp only [ModuleCat.comp_apply] at hn
  exact hn.trans (congrArg (fun c => (Tot (bundleGrid B)).homologyπ (q+d) c) hcompare)

/-- The total comparison turns the column quasi-isomorphisms into the global
cup isomorphism. The column condition concerns the explicit bundle grid map. -/
theorem cupIsomorphism_of_columns
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (hcol : ∀ p, QuasiIso ((bundleCupGrid B b).f p)) (q : ℕ) :
    Function.Bijective (multiply B q ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b)) := by
  let V := chartCover B
  let U := coverOverBase B V
  let K := (baseGrid B).grid
  let F := bundleCupGrid B b
  let Y := Classical.choice (Geo0702.CoverComparison.relativeComparison F₂
    (P := AbsolutePair (TopCat.of M)) V (baseGrid B))
  let Z := Classical.choice (Geo0702.CoverComparison.relativeComparison F₂
    (P := bundlePair B) U (bundleGrid B))
  let r := embeddingUp'Add (1 : ℕ) d
  let G := total.map F (up ℕ)
  let g := homologyMap G (q+d)
  have : QuasiIso G := Geo0702.TotalComparison.columnComparison F hcol
  have : IsIso g := (quasiIsoAt_iff_isIso_homologyMap G (q+d)).mp (QuasiIso.quasiIsoAt (f := G) (q+d))
  have := reindexTotal_isIso K d
  let eT := (Tot (baseGrid B)).extendHomologyIso r (j := q) (j' := q+d) rfl
  let e := (relativeClassIso Y q) ≪≫ eT.symm ≪≫
    ((HomologicalComplex.homologyFunctor _ _ (q+d)).mapIso (asIso (reindexTotal K d))) ≪≫
      asIso g ≪≫ (relativeClassIso Z (q+d)).symm
  let e₀ : Relative F₂ (AbsolutePair (TopCat.of M)) q ≃ₗ[F₂]
      Relative F₂ (bundlePair B) ((q+d : ℕ) : ℤ) :=
    (ULift.moduleEquiv.symm.trans e.toLinearEquiv).trans ULift.moduleEquiv
  have he (x : Relative F₂ (AbsolutePair (TopCat.of M)) q) :
      e₀ x = projectedCup (bundlePair B) (punctured_open B) (Specs.projection B) q d x
        ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b) := by
    obtain ⟨a, rfl⟩ :=
      (ModuleCat.epi_iff_surjective
        ((relativeCochains F₂ F₂ (AbsolutePair (TopCat.of M))).homologyπ (q : ℤ))).mp
          inferInstance x
    have h := bundleCupGrid_total_class B b Y Z q a
    have h' := congrArg (fun x => ((relativeClassIso Z (q+d)).inv x).down) h
    exact h'.trans (congrArg ULift.down (Iso.hom_inv_id_apply (relativeClassIso Z (q+d)) _))
  have he₀ : (fun x => projectedCup (bundlePair B) (punctured_open B) (Specs.projection B) q d x
        ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b)) =
      (e₀ : Relative F₂ (AbsolutePair (TopCat.of M)) q → _) := funext fun x => (he x).symm
  have h := e₀.bijective.comp (absoluteLift_bijective (TopCat.of M) q)
  rw [← he₀] at h
  exact h

end TotalCupComparison

end JointGeometry.ThomIso
