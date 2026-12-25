import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EulerBundle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomIso
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.TransverseThomProduct
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite Topology Set
open scoped TensorProduct
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair zeroSection eulerClass)
open Geo0702.Cohomology.Spec (Absolute Relative pullback relativePullback forgetRelative
  productSubspaces relativeExterior)
open JointGeometry.ThomIso.Specs (F₂ Normalized mem_punctured)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.AlexanderWhitney (firstProjection secondProjection)
open P202Specs.CohomologyPairs (ordinaryCohomologyFunctor restriction)
open P202Specs.CupProduct (hPullback)
open HomologicalComplex (homologyMap)
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.ThomClass (modelPair)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open P202Specs.TransverseThomProduct (orderedModelProductIso modelExternalProduct
  orderedModelHomeomorph)
open Geo0702.ThomData.Spec (fiberSimplex simplexClass)
open Geo0702.Cohomology.Spec (relativeEval)
open Bundle (TotalSpace)
open _root_.Specs.Geo0702.Spin.Lines (Sign RealMetricLine dual UnitTransitions)

namespace JointGeometry.EulerBundle

open JointGeometry.EulerBundle.Specs
open private forget_natural_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
open private sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines

open private continuous_fiberBasis from
  MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData
open private standardModelSimplex modelBasisSimplex modelBasisSimplex_homologyIso simplexClassLinear_bijective
  simplexClassLinear relativeEvaluation_pullback relativePullback_comp from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

universe u v w z

private theorem pullback_comp_apply {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : ℤ) (a : Absolute F₂ Z k) :
    pullback F₂ (f ≫ g) k a = pullback F₂ f k (pullback F₂ g k a) := by
  rw [pullback, op_comp, Functor.map_comp]
  rfl

private theorem pullback_product {X Y : TopCat.{u}} (f : X ⟶ Y) (p q : ℕ)
    (a : Absolute F₂ Y p) (b : Absolute F₂ Y q) :
    pullback F₂ f (p + q : ℕ) ((cupRing.ring Y).product p q a b) =
      (cupRing.ring X).product p q (pullback F₂ f p a) (pullback F₂ f q b) :=
  P202.CupProduct.represented_product_natural F₂ (fun X => (cupRing.ring X).product)
    (fun X => (cupRing.ring X).represents) f p q a b

private def exteriorMap {P Q P' Q' : Pair.{u}} (f : P ⟶ P') (g : Q ⟶ Q') :
    (productSubspaces P Q).Map (productSubspaces P' Q') where
  map := TopCat.ofHom
    ⟨fun x => (f.map x.1, g.map x.2),
      (f.map.hom.continuous.comp continuous_fst).prodMk
        (g.map.hom.continuous.comp continuous_snd)⟩
  left _ hx := f.mapsTo hx
  right _ hx := g.mapsTo hx

private theorem relativeExterior_natural {P Q P' Q' : Pair.{u}}
    (f : P ⟶ P') (g : Q ⟶ Q') (h : (productSubspaces P Q).IsOpen)
    (h' : (productSubspaces P' Q').IsOpen) (p q : ℕ)
    (a : Relative F₂ P' p) (b : Relative F₂ Q' q) :
    relativePullback F₂ (exteriorMap f g).unionMap (p + q : ℕ)
      (relativeExterior F₂ relativeProduct h' p q a b) =
      relativeExterior F₂ relativeProduct h p q
        (relativePullback F₂ f p a) (relativePullback F₂ g q b) := by
  unfold relativeExterior
  let first (A B : Pair.{u}) : (productSubspaces A B).leftPair ⟶ A :=
    ⟨firstProjection _ _, fun _ hx => hx⟩
  let second (A B : Pair.{u}) : (productSubspaces A B).rightPair ⟶ B :=
    ⟨secondProjection _ _, fun _ hx => hx⟩
  have hnat := relativeProduct.naturality _ _ h h' (exteriorMap f g) p q
    (relativePullback F₂ (first P' Q') p a) (relativePullback F₂ (second P' Q') q b)
  change relativePullback F₂ (exteriorMap f g).unionMap (p + q : ℕ)
    (relativeProduct.product _ h' p q
      (relativePullback F₂ (first P' Q') p a ⊗ₜ[F₂] relativePullback F₂ (second P' Q') q b)) =
    _ at hnat
  rw [hnat]
  let l := (exteriorMap f g).leftMap
  let r := (exteriorMap f g).rightMap
  have hl : l ≫ first P' Q' = first P Q ≫ f := rfl
  have hr : r ≫ second P' Q' = second P Q ≫ g := rfl
  change relativeProduct.product _ h p q
    (relativePullback F₂ l p (relativePullback F₂ (first P' Q') p a) ⊗ₜ[F₂]
      relativePullback F₂ r q (relativePullback F₂ (second P' Q') q b)) = _
  rw [relativePullback_comp, relativePullback_comp, hl, hr]
  rw [← relativePullback_comp F₂ (first P Q) f, ← relativePullback_comp F₂ (second P Q) g]

private def fiberModel {X : Type u} [TopologicalSpace X] {p : ℕ} {I : Type v}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)] (B : RealBundleAtlas p I E)
    (x : X) (L : Euclidean p ≃ₗ[ℝ] E x) : modelPair.{u} p ⟶ bundlePair B :=
  ⟨TopCat.ofHom ⟨fun z => ⟨x, L z.down⟩,
    (continuous_fiberBasis B x ((Pi.basisFun ℝ (Fin p)).map L)).comp continuous_uliftDown
      |>.congr (fun z => by
        change (⟨x, ((Pi.basisFun ℝ (Fin p)).map L).equivFun.symm z.down⟩ :
          (bundlePair B).space) = ⟨x, L z.down⟩
        simp)⟩,
    fun z hz => (mem_punctured B _).2 (L.map_ne_zero_iff.mpr hz)⟩

private theorem modelBasisSimplex_fiberModel {X : Type u} [TopologicalSpace X]
    {p : ℕ} {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)] (B : RealBundleAtlas p I E)
    (x : X) (L : Euclidean p ≃ₗ[ℝ] E x) (b : Module.Basis (Fin p) ℝ (E x)) :
    modelBasisSimplex (b.map L.symm) ≫ fiberModel B x L = fiberSimplex B x b := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  apply TopCat.ext
  intro z
  change (⟨x, L ((b.map L.symm).equivFun.symm _)⟩ : (bundlePair B).space) =
    ⟨x, b.equivFun.symm _⟩
  congr 1
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  simp
  rfl

private theorem modelEvaluation_bijective {p : ℕ}
    (b : Module.Basis (Fin p) ℝ (Euclidean p)) :
    Function.Bijective (fun c : Relative F₂ (modelPair.{u} p) p =>
      relativeEval F₂ (modelPair.{u} p) p c
        ((P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (p : ℤ)).map
          (modelBasisSimplex b) (simplexClass F₂ p))) := by
  let P := modelPair.{u} p
  let F := P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (p : ℤ)
  let := modelBasisSimplex_homologyIso.{u} F₂ b (p : ℤ)
  let eH : F₂ ≃ₗ[F₂] F.obj P :=
    LinearEquiv.ofBijective ((F.map (modelBasisSimplex b)).hom.comp (simplexClassLinear F₂ p))
      ((ConcreteCategory.bijective_of_isIso (f := F.map (modelBasisSimplex b))).comp
        (simplexClassLinear_bijective F₂ p))
  obtain ⟨e⟩ := P202.TransverseThomProduct.modelRelativeHomotopyEquiv_all.{0,u} F₂ p
  let eC : Relative F₂ P p ≃ₗ[F₂] F₂ :=
    P202.TransverseThomProduct.evaluationOnSingleEquiv F₂ _ (p : ℤ) e
  let ev := (LinearEquiv.arrowCongr eH.symm (LinearEquiv.refl F₂ F₂)).trans
    (LinearMap.ringLmapEquivSelf F₂ F₂ F₂)
  have hsurj := (P202.UniversalCoefficientsCohomology.all_degrees F₂ F₂).2 P p
  obtain ⟨α, σ, hα, hexact, hs, hσ⟩ := hsurj
  change Function.Bijective (ev ∘ relativeEval F₂ P p)
  have hS : Function.Surjective (ev ∘ relativeEval F₂ P p) := by
    intro r
    obtain ⟨a, ha⟩ := hs (ev.symm r)
    exact ⟨a, (congrArg ev ha).trans (ev.apply_symm_apply r)⟩
  have hb := Finite.surjective_iff_bijective.mp (hS.comp eC.symm.surjective)
  refine ⟨fun a b he => eC.injective (hb.injective ?_), hS⟩
  simpa only [Function.comp_apply, LinearEquiv.symm_apply_apply] using he

private theorem fiberModel_evaluates {X : Type u} [TopologicalSpace X]
    {p : ℕ} {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)] (B : RealBundleAtlas p I E)
    (x : X) (L : Euclidean p ≃ₗ[ℝ] E x) (b : Module.Basis (Fin p) ℝ (E x))
    (a : Relative F₂ (bundlePair B) p) :
    relativeEval F₂ (modelPair.{u} p) p (relativePullback F₂ (fiberModel B x L) p a)
      ((P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (p : ℤ)).map
        (modelBasisSimplex (b.map L.symm)) (simplexClass F₂ p)) =
    relativeEval F₂ (bundlePair B) p a
      ((P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (p : ℤ)).map
        (fiberSimplex B x b) (simplexClass F₂ p)) := by
  erw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp,
    modelBasisSimplex_fiberModel]

private theorem model_generates_iff_ne_zero {p : ℕ} (a : Relative F₂ (modelPair.{u} p) p) :
    Function.Surjective (fun r : F₂ => r • a) ↔ a ≠ 0 := by
  obtain ⟨e⟩ := P202.TransverseThomProduct.modelRelativeHomotopyEquiv_all.{0,u} F₂ p
  let c : Relative F₂ (modelPair.{u} p) p ≃ₗ[F₂] F₂ :=
    P202.TransverseThomProduct.evaluationOnSingleEquiv F₂ _ (p : ℤ) e
  constructor
  · rintro hs rfl
    obtain ⟨r, hr⟩ := hs (c.symm 1)
    exact one_ne_zero (by simpa only [smul_zero, map_zero, LinearEquiv.apply_symm_apply] using
      (congrArg c hr).symm)
  · intro ha b
    have h : c a ≠ 0 := fun hz => ha (c.injective (hz.trans c.map_zero.symm))
    refine ⟨c b * (c a)⁻¹, c.injective ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ h, mul_one]

private theorem fiberModel_generates {X : Type u} [TopologicalSpace X]
    {p : ℕ} {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)] (B : RealBundleAtlas p I E)
    (x : X) (b : Module.Basis (Fin p) ℝ (E x)) (a : Relative F₂ (bundlePair B) p)
    (ha : Normalized B a) :
    Function.Surjective (fun r : F₂ => r • relativePullback F₂
      (fiberModel B x b.equivFun.symm) p a) := by
  apply (model_generates_iff_ne_zero _).2
  intro he
  have hv := fiberModel_evaluates B x b.equivFun.symm b a
  rw [ha x b trivial] at hv
  exact zero_ne_one (by simpa only [he, map_zero, LinearMap.zero_apply] using hv)

private def splitCoordinates (p q : ℕ) : Euclidean (p + q) ≃ₗ[ℝ] Euclidean p × Euclidean q where
  toEquiv := (Fin.appendHomeomorph (X := ℝ) p q).symm.toEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem normalized_of_fiberModel_ne_zero {X : Type u} [TopologicalSpace X]
    {p : ℕ} {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)] (B : RealBundleAtlas p I E)
    (a : Relative F₂ (bundlePair B) p)
    (L : ∀ x, Euclidean p ≃ₗ[ℝ] E x)
    (h : ∀ x, relativePullback F₂ (fiberModel B x (L x)) p a ≠ 0) :
    Normalized B a := by
  intro x b _
  rw [← fiberModel_evaluates B x (L x) b a]
  let ev := fun c : Relative F₂ (modelPair.{u} p) p =>
    relativeEval F₂ (modelPair.{u} p) p c
      ((P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (p : ℤ)).map
        (modelBasisSimplex (b.map (L x).symm)) (simplexClass F₂ p))
  change ev _ = 1
  have hz : ev (relativePullback F₂ (fiberModel B x (L x)) p a) ≠ 0 := fun he =>
    h x ((modelEvaluation_bijective (b.map (L x).symm)).injective
      (he.trans (by simp)))
  have hF : ∀ r : F₂, r = 0 ∨ r = 1 := by decide
  exact (hF _).resolve_left hz

theorem thomDirectSum : Specs.thomDirectSum_type.{u,v,w,z} := by
  intro X _ p q I J K E F _ _ _ _ _ _ _ B C D h a b ha hb
  let bp (x : X) : Module.Basis (Fin p) ℝ (E x) :=
    let i := (B.covers x).choose
    (Pi.basisFun ℝ (Fin p)).map (B.fiberCoordinates i x (B.covers x).choose_spec).symm
  let bq (x : X) : Module.Basis (Fin q) ℝ (F x) :=
    let j := (C.covers x).choose
    (Pi.basisFun ℝ (Fin q)).map (C.fiberCoordinates j x (C.covers x).choose_spec).symm
  let L (x : X) := (splitCoordinates p q).trans
    ((bp x).equivFun.symm.prodCongr (bq x).equivFun.symm)
  apply normalized_of_fiberModel_ne_zero D _ L
  intro x hz
  let f := fiberModel B x (bp x).equivFun.symm
  let g := fiberModel C x (bq x).equivFun.symm
  let e : (productSubspaces (modelPair.{u} p) (modelPair.{u} q)).unionPair ≅
      modelPair.{u} (p + q) := orderedModelProductIso p q
  have hs : (e.hom ≫ fiberModel D x (L x)) ≫ whitneyPairMap B C D h =
      (exteriorMap f g).unionMap := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.ext
    intro z
    have hd : splitCoordinates p q (orderedModelHomeomorph p q z).down =
        (z.1.down, z.2.down) :=
      (Fin.appendHomeomorph (X := ℝ) p q).symm_apply_apply _
    change ((⟨x, ((L x) (orderedModelHomeomorph p q z).down).1⟩ : (bundlePair B).space),
      (⟨x, ((L x) (orderedModelHomeomorph p q z).down).2⟩ : (bundlePair C).space)) =
      (⟨x, (bp x).equivFun.symm z.1.down⟩, ⟨x, (bq x).equivFun.symm z.2.down⟩)
    simp only [L, LinearEquiv.trans_apply, hd, LinearEquiv.prodCongr_apply]
  have he := congrArg (relativePullback F₂ e.hom (p + q : ℕ)) hz
  rw [map_zero, whitneyProduct, relativePullback_comp, relativePullback_comp, hs] at he
  have hfopen : (productSubspaces (modelPair.{u} p) (modelPair.{u} q)).IsOpen :=
    ⟨(P202Specs.TransverseThomProduct.modelPair_isOpen p).preimage continuous_fst,
      (P202Specs.TransverseThomProduct.modelPair_isOpen q).preimage continuous_snd⟩
  have he' := (relativeExterior_natural f g hfopen (productOpen B C) p q a b).symm.trans he
  have hn := (P202.TransverseThomProduct.modelExternalProduct_generates F₂ relativeProduct p q
    (relativePullback F₂ f p a) (relativePullback F₂ g q b)
    (fiberModel_generates B x (bp x) a ha) (fiberModel_generates C x (bq x) b hb)).injective
  apply (zero_ne_one : (0 : F₂) ≠ 1)
  apply hn
  dsimp only
  rw [zero_smul, one_smul]
  exact he'.symm

/-- The zero-section formula for the explicit relative product, for arbitrary
input classes. When the inputs are Thom classes, normalization of their
relative product identifies this formula with the Euler class of the sum. -/
theorem eulerWhitneyProduct
    {X : Type u} [TopologicalSpace X] {p q : ℕ}
    {I : Type v} {J : Type w} {K : Type z} {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean p) E)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean q) F)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean (p + q))
      fun x => E x × F x)]
    (B : RealBundleAtlas p I E) (C : RealBundleAtlas q J F)
    (D : RealBundleAtlas (p + q) K fun x => E x × F x) (h : IsWhitneyTopology B C D)
    (a : Relative F₂ (bundlePair B) p) (b : Relative F₂ (bundlePair C) q) :
    eulerClass F₂ D (whitneyProduct B C D h a b) =
      (cupRing.ring (TopCat.of X)).product p q (eulerClass F₂ B a) (eulerClass F₂ C b) := by
  let W := productSubspaces (bundlePair B) (bundlePair C)
  let f : W.leftPair ⟶ bundlePair B := ⟨firstProjection _ _, fun _ hs => hs⟩
  let g : W.rightPair ⟶ bundlePair C := ⟨secondProjection _ _, fun _ hs => hs⟩
  let j := (whitneyPairMap B C D h).map
  have hf : (zeroSection D ≫ j) ≫ f.map = zeroSection B := rfl
  have hg : (zeroSection D ≫ j) ≫ g.map = zeroSection C := rfl
  unfold eulerClass whitneyProduct
  rw [forget_natural_apply, ← pullback_comp_apply]
  change pullback F₂ (zeroSection D ≫ j) (p + q : ℕ)
    (forgetRelative F₂ W.unionPair (p + q : ℕ)
      (relativeProduct.product W (productOpen B C) p q
        (relativePullback F₂ f p a ⊗ₜ[F₂] relativePullback F₂ g q b))) = _
  have hp := relativeProduct.absolute W (productOpen B C) p q
    (relativePullback F₂ f p a) (relativePullback F₂ g q b) (cupRing.ring W.space)
  change forgetRelative F₂ W.unionPair (p + q : ℕ) _ =
    (cupRing.ring W.space).product p q
      (forgetRelative F₂ W.leftPair p (relativePullback F₂ f p a))
      (forgetRelative F₂ W.rightPair q (relativePullback F₂ g q b)) at hp
  rw [hp, pullback_product, forget_natural_apply, forget_natural_apply,
    ← pullback_comp_apply, ← pullback_comp_apply, hf, hg]

theorem eulerDirectSum : Specs.eulerDirectSum_type.{u,v,w,z} := by
  intro X _ p q I J K E F _ _ _ _ _ _ _ B C D h a b t ha hb ht
  obtain ⟨τ, _, hτ⟩ := JointGeometry.ThomIso.thomClass_existsUnique D
  rw [hτ t ht, ← hτ _ (thomDirectSum B C D h a b ha hb)]
  exact eulerWhitneyProduct B C D h a b

private def realModelMap : modelPair.{u} 1 ⟶ realPair.{u} :=
  ⟨TopCat.ofHom ⟨fun z => ULift.up (z.down 0),
    continuous_uliftUp.comp ((continuous_apply 0).comp continuous_uliftDown)⟩,
    fun z hz he => hz (by
      funext i
      fin_cases i
      exact congrArg ULift.down he)⟩

private theorem realModelMap_generates (s : Relative F₂ realPair.{u} 1)
    (hs : IsLineGenerator s) :
    Function.Surjective (fun r : F₂ => r • relativePullback F₂ realModelMap 1 s) := by
  apply (model_generates_iff_ne_zero _).2
  intro hz
  let b := Pi.basisFun ℝ (Fin 1)
  have he : modelBasisSimplex.{u} b ≫ realModelMap = unitIntervalGeneratorMap := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.ext
    intro x
    change ULift.up (b.equivFun.symm
      (P202Specs.ComplexProjectiveRing.positiveSimplexCoordinates 1 x.down) 0) = _
    rfl
  let F := P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (1 : ℤ)
  have hh : F.map realModelMap (F.map (modelBasisSimplex b) (simplexClass F₂ 1)) =
      F.map unitIntervalGeneratorMap (simplexClass F₂ 1) := by
    have hcomp := F.map_comp (modelBasisSimplex b) realModelMap
    rw [he] at hcomp
    exact (congrArg (fun k => k (simplexClass F₂ 1)) hcomp).symm
  have h := relativeEvaluation_pullback F₂ realModelMap 1 s
    (F.map (modelBasisSimplex b) (simplexClass F₂ 1))
  change relativeEval F₂ (modelPair.{u} 1) (1 : ℤ)
    ((relativePullback F₂ realModelMap (1 : ℤ)) s) _ =
    relativeEval F₂ realPair (1 : ℤ) s
      (F.map realModelMap (F.map (modelBasisSimplex b) (simplexClass F₂ 1))) at h
  rw [hz, hh] at h
  have hz' : (0 : F₂) = relativeEval F₂ realPair (1 : ℤ) s
      (F.map unitIntervalGeneratorMap (simplexClass F₂ 1)) := by
    simpa only [map_zero, LinearMap.zero_apply] using h
  exact zero_ne_one (hz'.trans hs)

theorem thomStabilization : Specs.thomStabilization_type.{u,v,w} := by
  intro X _ p I J E _ _ _ _ B D h a s ha hs
  let bp (x : X) : Module.Basis (Fin p) ℝ (E x) :=
    let i := (B.covers x).choose
    (Pi.basisFun ℝ (Fin p)).map (B.fiberCoordinates i x (B.covers x).choose_spec).symm
  let l : Euclidean 1 ≃ₗ[ℝ] ULift.{u} ℝ :=
    lineCoordinates.symm.trans ULift.moduleEquiv.symm
  let L (x : X) := (splitCoordinates p 1).trans ((bp x).equivFun.symm.prodCongr l)
  apply normalized_of_fiberModel_ne_zero D _ L
  intro x hz
  let f := fiberModel B x (bp x).equivFun.symm
  let e : (productSubspaces (modelPair.{u} p) (modelPair.{u} 1)).unionPair ≅
      modelPair.{u} (p + 1) := orderedModelProductIso p 1
  have hm : (e.hom ≫ fiberModel D x (L x)) ≫ stabilizationPairMap B D h =
      (exteriorMap f realModelMap).unionMap := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.ext
    intro z
    have hd : splitCoordinates p 1 (orderedModelHomeomorph p 1 z).down =
        (z.1.down, z.2.down) :=
      (Fin.appendHomeomorph (X := ℝ) p 1).symm_apply_apply _
    change ((⟨x, ((L x) (orderedModelHomeomorph p 1 z).down).1⟩ : (bundlePair B).space),
      ((L x) (orderedModelHomeomorph p 1 z).down).2) =
      (⟨x, (bp x).equivFun.symm z.1.down⟩, l z.2.down)
    simp only [L, LinearEquiv.trans_apply, hd, LinearEquiv.prodCongr_apply]
  have he := congrArg (relativePullback F₂ e.hom (p + 1 : ℕ)) hz
  rw [map_zero, suspendClass, relativePullback_comp, relativePullback_comp, hm] at he
  have ho : (productSubspaces (modelPair.{u} p) (modelPair.{u} 1)).IsOpen :=
    ⟨(P202Specs.TransverseThomProduct.modelPair_isOpen p).preimage continuous_fst,
      (P202Specs.TransverseThomProduct.modelPair_isOpen 1).preimage continuous_snd⟩
  have ht : (productSubspaces (bundlePair B) realPair).IsOpen :=
    ⟨(JointGeometry.ThomIso.Specs.punctured_open B).preimage continuous_fst,
      (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ULift.{u} ℝ)))).preimage
        continuous_snd⟩
  have he' := (relativeExterior_natural f realModelMap ho ht p 1 a s).symm.trans he
  have hn := (P202.TransverseThomProduct.modelExternalProduct_generates F₂ relativeProduct p 1
    (relativePullback F₂ f p a) (relativePullback F₂ realModelMap 1 s)
    (fiberModel_generates B x (bp x) a ha) (realModelMap_generates s hs)).injective
  apply (zero_ne_one : (0 : F₂) ≠ 1)
  apply hn
  dsimp only
  rw [zero_smul, one_smul]
  exact he'.symm

private theorem restriction_forget {P : Pair.{u}} (n : ℤ)
    (a : Relative F₂ P n) :
    pullback F₂ P.inclusion n (forgetRelative F₂ P n a) = 0 := by
  have hz : homologyMap (P202Specs.CohomologyPairs.relativeToAbsolute F₂ F₂ P) n ≫
      homologyMap (restriction F₂ F₂ P) n = 0 := by
    rw [← HomologicalComplex.homologyMap_comp]
    have hh : P202Specs.CohomologyPairs.relativeToAbsolute F₂ F₂ P ≫
        restriction F₂ F₂ P = 0 :=
      (P202Specs.CohomologyPairs.cochainSequence F₂ F₂ P).zero
    rw [hh, HomologicalComplex.homologyMap_zero]
  exact congrArg (fun f => f a) hz

theorem eulerStabilization : Specs.eulerStabilization_type.{u,v,w} := by
  intro X _ p I J E _ _ _ _ B D h t _
  let H : C(unitInterval × X, (bundlePair D).space) :=
    ⟨fun y => ⟨y.2, (0, ULift.up y.1.val)⟩, h.continuous_iff.mpr
      ((zeroSection B).hom.continuous.comp continuous_snd |>.prodMk
        (continuous_uliftUp.comp (continuous_subtype_val.comp continuous_fst)))⟩
  let s : TopCat.of X ⟶ (bundlePair D).sub := TopCat.ofHom
    ⟨fun x => ⟨H (1, x), (mem_punctured D _).2 (fun he => by
      have hh := congrArg (fun x : E _ × ULift.{u} ℝ => x.2.down) he
      exact one_ne_zero hh)⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H' : TopCat.Homotopy (zeroSection D) (s ≫ (bundlePair D).inclusion) :=
    { toContinuousMap := H
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  have he := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1 H' ((p + 1 : ℕ) : ℤ)
  have ht := congrArg (fun f => f (forgetRelative F₂ (bundlePair D) (p + 1 : ℕ) t)) he
  unfold eulerClass
  change pullback F₂ (zeroSection D) (p + 1 : ℕ) _ =
    pullback F₂ (s ≫ (bundlePair D).inclusion) (p + 1 : ℕ) _ at ht
  rw [ht, pullback_comp_apply, restriction_forget, map_zero]

private theorem dual_transitions_eq {X : Type u} [TopologicalSpace X] {I : Type v}
    (T : RealMetricLine X I) : dual T = T := by
  have hg (s : Sign) : s⁻¹ = s := by
    rcases sign_cases s with rfl | rfl
    · exact inv_one
    · exact (inv_eq_of_mul_eq_one_right (by
        apply Subtype.ext
        change (-1 : ℝ) * (-1) = 1
        norm_num))
  cases T with
  | mk V hV hcover g hgcont hself hcomp =>
    simp only [dual, hg]

theorem dualEuler : Specs.dualEuler_type.{u,v} := by
  intro X _ I T
  unfold dualEulerStatement
  rw [dual_transitions_eq]
  intro a b ha hb
  obtain ⟨t, _, h⟩ := JointGeometry.ThomIso.thomClass_existsUnique (lineAtlas T)
  rw [h b hb, h a ha]

section Line

open _root_.Specs.Geo0702.Spin.OrientationClass (SignBundle cochain discrepancy w1)
open _root_.Specs.Geo0702.Spin.Lines (UnitVectorChoice chooseUnitVectors signBit edgePath)
open Geo0702.Cohomology.Spec (simplexValue relativeSimplexValue)
open P202Specs.SingularChains (Simplex simplexEquiv face)
open P202Specs.CohomologyPairs (ordinaryCochains ordinaryCochainFunctor ordinaryCochainsEquiv
  relativeCochains relativeToAbsolute vanishingCochains)
open P202.RelativeCupProduct (cycleOfElement iCycles_cycleOfElement relativeValueLinear)
open JointGeometry.ThomIso.Specs (FiberNorm)

open private scale continuous_scale length_scale punctured_length_pos
  relativeValueEquiv relativeValueEquiv_val from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
open private fiberSign fiberSign_spec action_injective discrepancy_from_lift
  edge_face_vertex edge_postcomp cochain_value class_eq cocycleOf bit_mul from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass
open private signBit_neg from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open private absolute_ext d_simplexValue pullback_simplexValue from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
open private evaluate_simplexClass transportedSimplex from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

variable {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean 1) E)]
  (B : RealBundleAtlas 1 I E) (m : FiberNorm B)
  (P : SignBundle X (UnitVectors B m)) (hP : IsUnitCover B m P)

private def toUnitVector : C((bundlePair B).sub, UnitVectors B m) := by
  let n (x : (bundlePair B).sub) := scale B (m.length x.val)⁻¹ x.val
  have h (x : (bundlePair B).sub) : m.length (n x) = 1 := by
    have hx := punctured_length_pos B m x
    exact (length_scale B m _ _ (inv_nonneg.mpr hx.le)).trans (inv_mul_cancel₀ hx.ne')
  have hn : Continuous n := (continuous_scale B).comp
    (((m.continuous_length.comp continuous_subtype_val).inv₀
      (fun x => (punctured_length_pos B m x).ne')).prodMk continuous_subtype_val)
  exact ⟨fun x => ⟨n x, h x⟩, hn.subtype_mk _⟩

include hP in
private theorem toUnitVector_over (x : (bundlePair B).sub) :
    P.proj (toUnitVector B m x) = x.val.proj :=
  hP.1 _

private def unitSign (s : UnitVectorChoice P) (x : (bundlePair B).sub) : ULift.{u} Sign :=
  fiberSign P (s.vector x.val.proj) (toUnitVector B m x)
    ((toUnitVector_over B m P hP x).trans (s.over x.val.proj).symm)

private def vectorBit (s : UnitVectorChoice P) (x : (bundlePair B).space) : F₂ := by
  classical
  exact if hx : x ∈ (bundlePair B).subspace then signBit (unitSign B m P hP s ⟨x, hx⟩).down else 0

private def bitCochain (s : UnitVectorChoice P) :
    (ordinaryCochains F₂ F₂ (bundlePair B).space).X 0 :=
  (ordinaryCochainsEquiv F₂ F₂ (bundlePair B).space 0).symm
    (Finsupp.llift F₂ F₂ F₂ _ fun e =>
      vectorBit B m P hP s (simplexEquiv _ 0 e (Convexity.StdSimplex.single 0)))

private theorem bitCochain_value (s : UnitVectorChoice P) (e : Simplex (bundlePair B).space 0) :
    simplexValue (bundlePair B).space 0 (bitCochain B m P hP s) e =
      vectorBit B m P hP s (simplexEquiv _ 0 e (Convexity.StdSimplex.single 0)) := by
  simp [simplexValue, bitCochain]

private theorem bitCochain_coboundary (s : UnitVectorChoice P)
    (e : Simplex (bundlePair B).space 1) :
    simplexValue (bundlePair B).space 1
      ((ordinaryCochains F₂ F₂ (bundlePair B).space).d 0 1 (bitCochain B m P hP s)) e =
    vectorBit B m P hP s (edgePath e 1) - vectorBit B m P hP s (edgePath e 0) := by
  erw [d_simplexValue]
  rw [Fin.sum_univ_two, bitCochain_value, bitCochain_value]
  erw [edge_face_vertex e 0, edge_face_vertex e 1]
  norm_num [sub_eq_add_neg]

private def correctedCochain (s : UnitVectorChoice P) :
    (ordinaryCochains F₂ F₂ (bundlePair B).space).X 1 :=
  ((ordinaryCochainFunctor F₂ F₂).map (JointGeometry.ThomIso.Specs.projection B).op).f 1
    (cochain P s) -
    (ordinaryCochains F₂ F₂ (bundlePair B).space).d 0 1 (bitCochain B m P hP s)

private theorem correctedCochain_closed (s : UnitVectorChoice P) :
    (ordinaryCochains F₂ F₂ (bundlePair B).space).d 1 2 (correctedCochain B m P hP s) = 0 := by
  have hs := Geo0702.Spin.OrientationClass.cocycle P s
  unfold _root_.Specs.Geo0702.Spin.OrientationClass.IsCocycle at hs
  rw [ComplexShape.next_eq' _ (ComplexShape.up_mk (1 : ℤ) 2 rfl)] at hs
  change (ordinaryCochains F₂ F₂ (TopCat.of X)).d 1 2 (cochain P s) = 0 at hs
  let f := (ordinaryCochainFunctor F₂ F₂).map (JointGeometry.ThomIso.Specs.projection B).op
  have hh : (ordinaryCochains F₂ F₂ (bundlePair B).space).d 1 2 (f.f 1 (cochain P s)) = 0 := by
    have hcomm := f.comm (1 : ℤ) (2 : ℤ)
    change f.f 1 ≫ (ordinaryCochains F₂ F₂ (bundlePair B).space).d 1 2 =
      (ordinaryCochains F₂ F₂ (TopCat.of X)).d 1 2 ≫ f.f 2 at hcomm
    rw [← ModuleCat.comp_apply, hcomm, ModuleCat.comp_apply, hs, map_zero]
  rw [correctedCochain, map_sub, hh, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  simp

private theorem correctedCochain_value (s : UnitVectorChoice P)
    (e : Simplex (bundlePair B).space 1) :
    simplexValue (bundlePair B).space 1 (correctedCochain B m P hP s) e =
      discrepancy P s ((TopCat.toSSet.map
        (JointGeometry.ThomIso.Specs.projection B)).app _ e) -
          (vectorBit B m P hP s (edgePath e 1) - vectorBit B m P hP s (edgePath e 0)) := by
  unfold correctedCochain
  have he (a b : (ordinaryCochains F₂ F₂ (bundlePair B).space).X 1) :
      simplexValue (bundlePair B).space 1 (a - b) e =
      simplexValue (bundlePair B).space 1 a e - simplexValue (bundlePair B).space 1 b e := by
    unfold simplexValue
    rw [map_sub, LinearMap.sub_apply]
  rw [he, bitCochain_coboundary]
  have hp := pullback_simplexValue (JointGeometry.ThomIso.Specs.projection B) 1 (cochain P s) e
  exact congrArg (· - _) (hp.trans (cochain_value P s _))

private theorem correctedCochain_vanishes (s : UnitVectorChoice P) :
    ordinaryCochainsEquiv F₂ F₂ (bundlePair B).space 1 (correctedCochain B m P hP s) ∈
      vanishingCochains F₂ F₂ (bundlePair B) 1 := by
  rw [P202.CohomologyPairs.vanishing_on_simplices]
  intro e he
  let z := edgePath e
  have hz (t : unitInterval) : z t ∈ (bundlePair B).subspace :=
    he _
  let L : C(unitInterval, UnitVectors B m) :=
    (toUnitVector B m).comp ⟨fun t => ⟨z t, hz t⟩, z.continuous.subtype_mk _⟩
  let f := JointGeometry.ThomIso.Specs.projection B
  let e' := (TopCat.toSSet.map f).app _ e
  have hbase (t : unitInterval) : edgePath e' t = (z t).proj := by
    have hh := congrArg (fun c : C(unitInterval, X) => c t) (edge_postcomp f.hom e)
    exact hh
  have hb : P.proj ∘ L = edgePath e' := funext fun t =>
    (toUnitVector_over B m P hP ⟨z t, hz t⟩).trans (hbase t).symm
  have hl (t : unitInterval) :
      L t = P.action.act (s.vector (edgePath e' t)) (unitSign B m P hP s ⟨z t, hz t⟩) := by
    rw [hbase]
    exact fiberSign_spec P _ _ _
  change simplexValue (bundlePair B).space 1 (correctedCochain B m P hP s) e = 0
  rw [correctedCochain_value]
  have hdisc := discrepancy_from_lift P s e' L hb _ _ (hl 0) (hl 1)
  change discrepancy P s e' = _ at hdisc
  change discrepancy P s e' - (vectorBit B m P hP s (z 1) - vectorBit B m P hP s (z 0)) = 0
  rw [hdisc]
  simp only [vectorBit, dite_eq_left (hz 0), dite_eq_left (hz 1), sub_self]

private def lineThomRepresentative (s : UnitVectorChoice P) :
    (relativeCochains F₂ F₂ (bundlePair B)).cycles 1 := by
  let A := bundlePair B
  let c := correctedCochain B m P hP s
  let r := (relativeValueEquiv A 1).symm
    ⟨ordinaryCochainsEquiv F₂ F₂ A.space 1 c, correctedCochain_vanishes B m P hP s⟩
  have hv : relativeValueLinear F₂ A 1 r = ordinaryCochainsEquiv F₂ F₂ A.space 1 c :=
    (relativeValueEquiv_val A 1 r).symm.trans
      (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _))
  have hr : (relativeCochains F₂ F₂ A).d (1 : ℤ) (2 : ℤ) r = 0 := by
    apply JointGeometry.ThomIso.relativeValue_injective A 2
    have hd := P202.RelativeCupProduct.relativeValueLinear_d F₂ A 1 r
    change relativeValueLinear F₂ A 2 ((relativeCochains F₂ F₂ A).d (1 : ℤ) (2 : ℤ) r) = _ at hd
    rw [hd, hv, map_zero]
    have hh := (P202.CupProduct.ordinaryCochainsEquiv_d F₂ A.space 1 c).symm
    rw [hh]
    change ordinaryCochainsEquiv F₂ F₂ A.space 2
      ((ordinaryCochains F₂ F₂ A.space).d (1 : ℤ) (2 : ℤ) c) = 0
    rw [correctedCochain_closed B m P hP s, map_zero]
  exact cycleOfElement F₂ _ 1 r hr

private theorem lineThomRepresentative_forget (s : UnitVectorChoice P) :
    (relativeToAbsolute F₂ F₂ (bundlePair B)).f 1
      ((relativeCochains F₂ F₂ (bundlePair B)).iCycles 1 (lineThomRepresentative B m P hP s)) =
    correctedCochain B m P hP s := by
  unfold lineThomRepresentative
  erw [iCycles_cycleOfElement]
  apply (ordinaryCochainsEquiv F₂ F₂ (bundlePair B).space 1).injective
  change relativeValueLinear F₂ (bundlePair B) 1 _ = _
  rw [← relativeValueEquiv_val]
  exact congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)

private theorem lineThomRepresentative_value (s : UnitVectorChoice P)
    (e : Simplex (bundlePair B).space 1) :
    relativeSimplexValue (bundlePair B) 1
      ((relativeCochains F₂ F₂ (bundlePair B)).iCycles 1 (lineThomRepresentative B m P hP s)) e =
    simplexValue (bundlePair B).space 1 (correctedCochain B m P hP s) e := by
  unfold relativeSimplexValue
  rw [P202.CohomologyPairs.quotient_identification]
  change simplexValue _ _ ((relativeToAbsolute F₂ F₂ _).f _ _) e = _
  exact congrArg (fun c => simplexValue _ _ c e) (lineThomRepresentative_forget B m P hP s)

private theorem vectorBit_opposite (s : UnitVectorChoice P)
    (x : X) (v : E x) (hv : v ≠ 0) :
    vectorBit B m P hP s ⟨x, -v⟩ = vectorBit B m P hP s ⟨x, v⟩ + 1 := by
  let y : (bundlePair B).sub := ⟨⟨x, v⟩, (mem_punctured B _).2 hv⟩
  let z : (bundlePair B).sub := ⟨⟨x, -v⟩, (mem_punctured B _).2 (neg_ne_zero.mpr hv)⟩
  let g : ULift.{u} Sign := ULift.up (-1)
  have hlen : m.length z.val = m.length y.val := by
    change m.length ⟨x, -v⟩ = m.length ⟨x, v⟩
    simpa using m.smul (-1) x v
  have hneg : toUnitVector B m z = P.action.act (toUnitVector B m y) g := by
    apply Subtype.ext
    rw [hP.2]
    change (⟨x, (m.length z.val)⁻¹ • (-v)⟩ : (bundlePair B).space) =
      ⟨x, (-1 : ℝ) • ((m.length y.val)⁻¹ • v)⟩
    rw [hlen, smul_neg, neg_one_smul]
  have he : unitSign B m P hP s z = unitSign B m P hP s y * g := by
    apply action_injective P (s.vector x)
    have h₁ : toUnitVector B m y = P.action.act (s.vector x) (unitSign B m P hP s y) :=
      fiberSign_spec P _ _ _
    have h₂ : toUnitVector B m z = P.action.act (s.vector x) (unitSign B m P hP s z) :=
      fiberSign_spec P _ _ _
    rw [← h₂, ← P.action.act_mul, ← h₁]
    exact hneg
  have hn : ∀ a : (bundlePair B).sub,
      vectorBit B m P hP s a.val = signBit (unitSign B m P hP s a).down := by
    intro a
    simp only [vectorBit, dite_eq_left a.property]
  change vectorBit B m P hP s z.val = vectorBit B m P hP s y.val + 1
  rw [hn, hn, he, bit_mul]
  exact congrArg (_ + ·) signBit_neg

private theorem constant_edge_discrepancy (s : UnitVectorChoice P) (e : Simplex (TopCat.of X) 1)
    (x : X) (he : ∀ t, edgePath e t = x) : discrepancy P s e = 0 := by
  classical
  unfold discrepancy
  rw [ite_eq_left]
  refine ⟨ContinuousMap.const _ (s.vector x), ?_, ?_, ?_⟩
  · funext t
    exact (s.over x).trans (he t).symm
  · rw [he 0]; rfl
  · rw [he 1]; rfl

private theorem lineThomRepresentative_normalized (s : UnitVectorChoice P) :
    Normalized B ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ 1
      (lineThomRepresentative B m P hP s)) := by
  intro x b _
  erw [evaluate_simplexClass, lineThomRepresentative_value, correctedCochain_value]
  let e := transportedSimplex 1 (fiberSimplex B x b)
  have he (z : Convexity.StdSimplex ℝ (Fin 2)) :
      simplexEquiv _ 1 e z =
        ⟨x, b.equivFun.symm (P202Specs.ComplexProjectiveRing.positiveSimplexCoordinates 1 z)⟩ := by
    dsimp only [e, transportedSimplex]
    rw [P202.SingularChains.simplexEquiv_postcomp]
    simp [P202.Homology.DiskBridge.simplexTransport, P202Specs.SpheresDisks.affineSimplex,
      fiberSimplex, Module.Basis.equivFun_symm_apply]
    rfl
  let f := JointGeometry.ThomIso.Specs.projection B
  have hc : ∀ t, edgePath ((TopCat.toSSet.map f).app _ e) t = x := by
    intro t
    have hp := congrArg (fun c : C(unitInterval, X) => c t) (edge_postcomp f.hom e)
    refine hp.trans ?_
    change (simplexEquiv _ 1 e (Convexity.StdSimplex.homeomorphI.symm t)).proj = x
    rw [he]
  have h0 : edgePath e 0 = ⟨x, -(b 0)⟩ := by
    change simplexEquiv _ 1 e (Convexity.StdSimplex.homeomorphI.symm 0) = _
    rw [Convexity.StdSimplex.homeomorphI_symm_zero, he]
    congr 1
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_one]
    simp [P202Specs.ComplexProjectiveRing.positiveSimplexCoordinates, Convexity.StdSimplex.weights_single]
  have h1 : edgePath e 1 = ⟨x, b 0⟩ := by
    change simplexEquiv _ 1 e (Convexity.StdSimplex.homeomorphI.symm 1) = _
    rw [Convexity.StdSimplex.homeomorphI_symm_one, he]
    congr 1
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_one]
    simp [P202Specs.ComplexProjectiveRing.positiveSimplexCoordinates, Convexity.StdSimplex.weights_single]
  change discrepancy P s ((TopCat.toSSet.map f).app _ e) -
    (vectorBit B m P hP s (edgePath e 1) - vectorBit B m P hP s (edgePath e 0)) = 1
  rw [constant_edge_discrepancy B m P s _ x hc, h0, h1,
    vectorBit_opposite B m P hP s x (b 0) (b.ne_zero 0)]
  abel

private theorem correctedCochain_zeroSection (s : UnitVectorChoice P) :
    ((ordinaryCochainFunctor F₂ F₂).map (zeroSection B).op).f 1
      (correctedCochain B m P hP s) = cochain P s := by
  apply absolute_ext (n := 1)
  intro e
  erw [pullback_simplexValue, correctedCochain_value, cochain_value]
  let e' := (TopCat.toSSet.map (zeroSection B)).app _ e
  let f := JointGeometry.ThomIso.Specs.projection B
  have hid : zeroSection B ≫ f = 𝟙 _ := rfl
  have hmap : (TopCat.toSSet.map f).app _ e' = e := by
    change ((TopCat.toSSet.map (zeroSection B)).app _ ≫ (TopCat.toSSet.map f).app _) e = e
    rw [← NatTrans.comp_app, ← Functor.map_comp, hid]
    have hh := congrArg (fun n => n.app (op (SimplexCategory.mk 1)))
      (TopCat.toSSet.map_id (TopCat.of X))
    exact congrArg (fun k => k e) hh
  have hz (t : unitInterval) : vectorBit B m P hP s (edgePath e' t) = 0 := by
    have he := congrArg (fun c : C(unitInterval, (bundlePair B).space) => c t)
      (edge_postcomp (zeroSection B).hom e)
    change edgePath e' t = (zeroSection B) (edgePath e t) at he
    rw [he]
    unfold vectorBit
    rw [dite_eq_right]
    exact fun hn => (mem_punctured B _).1 hn rfl
  change discrepancy P s ((TopCat.toSSet.map f).app _ e') -
    (vectorBit B m P hP s (edgePath e' 1) - vectorBit B m P hP s (edgePath e' 0)) =
      discrepancy P s e
  rw [hmap, hz, hz, sub_zero, sub_zero]

private theorem lineThomRepresentative_euler (s : UnitVectorChoice P) :
    eulerClass F₂ B ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ 1
      (lineThomRepresentative B m P hP s)) =
    _root_.Specs.Geo0702.Spin.OrientationClass.classFromChoice P s := by
  let K := relativeCochains F₂ F₂ (bundlePair B)
  let C := ordinaryCochains F₂ F₂ (TopCat.of X)
  let f := relativeToAbsolute F₂ F₂ (bundlePair B) ≫
    (ordinaryCochainFunctor F₂ F₂).map (zeroSection B).op
  let r := lineThomRepresentative B m P hP s
  change homologyMap ((ordinaryCochainFunctor F₂ F₂).map (zeroSection B).op) 1
    (homologyMap (relativeToAbsolute F₂ F₂ (bundlePair B)) 1 (K.homologyπ 1 r)) = _
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp]
  change (K.homologyπ 1 ≫ homologyMap f 1) r = _
  rw [HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply, class_eq,
    P202.UniversalCoefficientsCohomology.cycleClass_eq]
  congr 1
  apply (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  change ((ordinaryCochainFunctor F₂ F₂).map (zeroSection B).op).f 1
    ((relativeToAbsolute F₂ F₂ (bundlePair B)).f 1 (K.iCycles 1 r)) =
      C.iCycles 1 ((C.sc 1).moduleCatCyclesIso.inv (cocycleOf P s))
  rw [lineThomRepresentative_forget, correctedCochain_zeroSection]
  exact (congrArg (fun g => g (cocycleOf P s)) (C.sc 1).moduleCatCyclesIso_inv_iCycles).symm

theorem realLineEuler : Specs.realLineEuler_type.{u,v} := by
  intro X _ I E _ _ _ B m P hP t ht
  let s := chooseUnitVectors P
  obtain ⟨a, _, hu⟩ := JointGeometry.ThomIso.thomClass_existsUnique B
  rw [hu t ht, ← hu _ (lineThomRepresentative_normalized B m P hP s)]
  exact lineThomRepresentative_euler B m P hP s

end Line

section LineTransitions

open _root_.Specs.Geo0702.Core.Principal (PrincipalBundle PrincipalChart RightAction)
open _root_.Specs.Geo0702.Spin.Lines (lineCore lineVectorCore lineLength
  liftTransitions frameCore FramePrincipalFormula FramePrincipalType UnitVectorSpace tensor)
open _root_.Specs.Geo0702.Spin.OrientationClass (w1)
open Geo0702.Spin.Lines (frameUnitHomeomorph liftedFrameComparison)
open JointGeometry.ThomIso.Specs (FiberNorm)

private def transportPrincipal {G X Y Z : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (P : PrincipalBundle G X Y) (e : Y ≃ₜ Z) : PrincipalBundle G X Z := by
  let π : Z → X := P.proj ∘ e.symm
  let a : RightAction G Z :=
    { act := fun z g => e (P.action.act (e.symm z) g)
      act_one := by intro z; simp [P.action.act_one]
      act_mul := by intro z g h; simp [P.action.act_mul] }
  let chart (c : PrincipalChart P.proj P.action) : PrincipalChart π a :=
    { baseSet := c.baseSet
      isOpen_baseSet := c.isOpen_baseSet
      trivialization := (e.symm.subtype (fun _ => Iff.rfl)).trans c.trivialization
      over_base := fun x => c.over_base _
      equivariant := by
        intro x g hx
        have he : e.symm (a.act x.val g) = P.action.act (e.symm x.val) g :=
          e.symm_apply_apply _
        change (c.trivialization ⟨e.symm (a.act x.val g), hx⟩).2 =
          (c.trivialization ⟨e.symm x.val, x.property⟩).2 * g
        have hz : P.proj (P.action.act (e.symm x.val) g) ∈ c.baseSet := by
          rw [P.proj_act]
          exact x.property
        have hs : (⟨e.symm (a.act x.val g), hx⟩ : P.proj ⁻¹' c.baseSet) =
            ⟨P.action.act (e.symm x.val) g, hz⟩ := Subtype.ext he
        rw [hs]
        exact c.equivariant ⟨e.symm x.val, x.property⟩ g hz }
  exact
    { group_topology := P.group_topology
      proj := π
      continuous_proj := P.continuous_proj.comp e.symm.continuous
      action := a
      continuous_action := e.continuous.comp
        (P.continuous_action.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
      proj_act := by intro x g; simpa [a, π] using P.proj_act (e.symm x) g
      charts := chart '' P.charts
      covers := fun x => by
        obtain ⟨c, hc, hx⟩ := P.covers x
        exact ⟨chart c, ⟨c, hc, rfl⟩, hx⟩ }

private theorem continuous_lineLength {X : Type u} [TopologicalSpace X]
    {I : Type v} (T : RealMetricLine X I) : Continuous (lineLength T) := by
  rw [continuous_iff_continuousAt]
  intro x
  let Z := lineCore T
  let i := Z.indexAt x.proj
  let e := Z.localTriv i
  have hx : x ∈ e.source := e.mem_source.mpr (Z.mem_baseSet_at x.proj)
  have hc : ContinuousAt (fun y : Z.TotalSpace => ‖(e y).2‖) x :=
    (e.continuousAt hx).snd.norm
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y _
  symm
  change ‖(Z.localTriv i y).2‖ = ‖(show ℝ from y.snd)‖
  rw [FiberBundleCore.localTriv_apply]
  change ‖(T.g i (Z.indexAt y.proj) y.proj : ℝ) * (show ℝ from y.snd)‖ =
    ‖(show ℝ from y.snd)‖
  rw [norm_mul, mem_sphere_zero_iff_norm.mp (T.g i (Z.indexAt y.proj) y.proj).property, one_mul]

private def transitionNorm {X : Type u} [TopologicalSpace X]
    {I : Type v} (T : RealMetricLine X I) : FiberNorm (lineAtlas T) where
  length x := ‖(show ULift.{u} ℝ from x.snd).down‖
  continuous_length := (continuous_lineLength T).comp
    ((lineTotalEquiv T).toHomeomorphOfIsInducing ⟨rfl⟩).continuous
  nonnegative _ := norm_nonneg _
  zero_iff x := norm_eq_zero.trans ⟨ULift.ext, congrArg ULift.down⟩
  smul c x v := by
    change ‖c * (show ULift.{u} ℝ from v).down‖ = |c| * ‖(show ULift.{u} ℝ from v).down‖
    rw [norm_mul, Real.norm_eq_abs]

theorem transitionLineEuler : Specs.transitionLineEuler_type.{u,v} := by
  intro X _ I T P hP t ht
  let m := transitionNorm T
  let a := liftedFrameComparison T
  let b := frameUnitHomeomorph T
  let c : UnitVectors (lineAtlas T) m ≃ₜ UnitVectorSpace T :=
    ((lineTotalEquiv T).toHomeomorphOfIsInducing ⟨rfl⟩).subtype (fun _ => Iff.rfl)
  let e := a.val.trans (b.val.trans c.symm)
  let Q := transportPrincipal P e
  have he (y : (frameCore (liftTransitions T)).TotalSpace) :
      (e y).val.proj = y.proj ∧
      ((e y).val.snd : ULift.{u} ℝ).down = ((show ULift.{u} Sign from y.snd).down : ℝ) :=
    ⟨(b.property (a.val y)).1.trans (a.property y).1,
      (b.property (a.val y)).2.trans (congrArg (fun v : Sign => (v : ℝ)) (a.property y).2)⟩
  have hQ : IsUnitCover (lineAtlas T) m Q := by
    constructor
    · intro x
      change P.proj (e.symm x) = x.val.proj
      rw [hP.1, ← (he (e.symm x)).1, e.apply_symm_apply]
    · intro x g
      obtain ⟨y, rfl⟩ := e.surjective x
      change (e (P.action.act (e.symm (e y)) g)).val =
        ⟨(e y).val.proj, (g.down : ℝ) • (e y).val.snd⟩
      rw [e.symm_apply_apply]
      have hp : (e (P.action.act y g)).val.proj = (e y).val.proj := by
        rw [(he _).1, (he y).1, hP.2.1]
      cases heq : e (P.action.act y g) with
      | mk z hz =>
        cases hy : e y with
        | mk w hw =>
          rw [heq, hy] at hp
          change z = ⟨w.proj, (g.down : ℝ) • w.snd⟩
          cases z with
          | mk zp zv =>
            cases w with
            | mk wp wv =>
              change zp = wp at hp
              subst zp
              congr 1
              apply ULift.ext
              have hh := (he (P.action.act y g)).2
              rw [heq] at hh
              have hy' := (he y).2
              rw [hy] at hy'
              change zv.down = (g.down : ℝ) * wv.down
              change wv.down = _ at hy'
              rw [hy']
              rw [hP.2.1] at hh
              exact hh.trans (mul_comm _ _)
  have h := realLineEuler (lineAtlas T) m Q hQ t ht
  have hn := Geo0702.Spin.OrientationClass.natural (ContinuousMap.id X) P Q
    ⟨e.symm, e.symm.continuous⟩ (fun _ => rfl) (fun x g => e.symm_apply_apply _)
  change lineEuler T t = w1 P
  rw [lineEuler, h, hn]
  change pullback F₂ (𝟙 (TopCat.of X)) 1 _ = _
  have hId := (ordinaryCohomologyFunctor F₂ F₂ (1 : ℤ)).map_id (op (TopCat.of X))
  exact congrArg (fun f => f (w1 P)) hId

theorem tensorEuler : Specs.tensorEuler_type.{u,v,w} := by
  intro X _ I J T U a b c ha hb hc
  obtain ⟨P, hP⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions T)
  obtain ⟨Q, hQ⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions U)
  obtain ⟨R, hR⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions (tensor T U))
  rw [transitionLineEuler (tensor T U) R hR c hc,
    transitionLineEuler T P hP a ha, transitionLineEuler U Q hQ b hb]
  exact Geo0702.Spin.OrientationClass.tensor T U P Q R hP hQ hR

end LineTransitions

section StabilizedCup

open HomologicalComplex CategoryTheory.Limits
open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.RelativeSingularChains (inclusion projection)
open P202Specs.CohomologyPairs (relativeCochains relativeCochainFunctor dualComplexFunctor
  relativeToAbsolute vanishingCochains)
open P202Specs.CupProduct (Cochain cup delta castCochain)
open P202Specs.RelativeCupProduct (relativeCocycleValue sumCocycleValue unionComparison
  sumCochains sumProjection sumInclusion sumQuotient sumToAbsolute)
open P202.RelativeCupProduct (sumValueLinear sumCochainOfVanishing
  sumCochainOfVanishing_value sumValueLinear_d sumCycleValueLinear relativeValue_vanishes relativeValueLinear
  sum_class_zero_of_primitive relativeCocycleValue_pullback relativePullback_class)
open P202Specs.GoodPairQuotient (emptyPair)
open JointGeometry.ThomIso (projectedCup)
open private projectedCup_natural from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

set_option maxHeartbeats 650000 in
private theorem sumValue_vanishes (P : TwoSubspaces.{u}) (n : ℕ)
    (c : (sumCochains F₂ P).X (n : ℤ)) :
    sumValueLinear F₂ P n c ∈ vanishingCochains F₂ F₂ P.leftPair n ∧
    sumValueLinear F₂ P n c ∈ vanishingCochains F₂ F₂ P.rightPair n := by
  let left := inclusion (ordinaryFunctor F₂ F₂) P.leftPair
  let right := inclusion (ordinaryFunctor F₂ F₂) P.rightPair
  have hl : left ≫ sumProjection F₂ P = 0 := by
    rw [← Limits.biprod.inl_desc left right, Category.assoc]
    change Limits.biprod.inl ≫ sumInclusion F₂ P ≫ sumProjection F₂ P = _
    rw [Limits.cokernel.condition, comp_zero]
  have hr : right ≫ sumProjection F₂ P = 0 := by
    rw [← Limits.biprod.inr_desc left right, Category.assoc]
    change Limits.biprod.inr ≫ sumInclusion F₂ P ≫ sumProjection F₂ P = _
    rw [Limits.cokernel.condition, comp_zero]
  let fl := Limits.cokernel.desc left (sumProjection F₂ P) hl
  let fr := Limits.cokernel.desc right (sumProjection F₂ P) hr
  let D := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  have el : D.map fl.op ≫ relativeToAbsolute F₂ F₂ P.leftPair = sumToAbsolute F₂ P := by
    let π := projection (ordinaryFunctor F₂ F₂) P.leftPair
    have hπ : π ≫ fl = sumProjection F₂ P := Limits.cokernel.π_desc left _ hl
    have hm : fl.op ≫ π.op = (sumProjection F₂ P).op :=
      congrArg Quiver.Hom.op hπ
    exact (D.map_comp fl.op π.op).symm.trans (congrArg D.map hm)
  have er : D.map fr.op ≫ relativeToAbsolute F₂ F₂ P.rightPair = sumToAbsolute F₂ P := by
    let π := projection (ordinaryFunctor F₂ F₂) P.rightPair
    have hπ : π ≫ fr = sumProjection F₂ P := Limits.cokernel.π_desc right _ hr
    have hm : fr.op ≫ π.op = (sumProjection F₂ P).op :=
      congrArg Quiver.Hom.op hπ
    exact (D.map_comp fr.op π.op).symm.trans (congrArg D.map hm)
  have evl : relativeValueLinear F₂ P.leftPair n ((D.map fl.op).f (n : ℤ) c) =
      sumValueLinear F₂ P n c :=
    congrArg (fun f => P202Specs.CohomologyPairs.ordinaryCochainsEquiv F₂ F₂ P.space n
      (f.f (n : ℤ) c)) el
  have evr : relativeValueLinear F₂ P.rightPair n ((D.map fr.op).f (n : ℤ) c) =
      sumValueLinear F₂ P n c :=
    congrArg (fun f => P202Specs.CohomologyPairs.ordinaryCochainsEquiv F₂ F₂ P.space n
      (f.f (n : ℤ) c)) er
  exact ⟨evl ▸ relativeValue_vanishes F₂ P.leftPair n _,
    evr ▸ relativeValue_vanishes F₂ P.rightPair n _⟩

private theorem sumValue_comparison (W : TwoSubspaces.{u}) (n : ℕ)
    (r : (relativeCochains F₂ F₂ W.unionPair).cycles (n : ℤ)) :
    sumCocycleValue F₂ W n (cyclesMap (unionComparison F₂ W) (n : ℤ) r) =
      relativeCocycleValue F₂ W.unionPair n r := by
  unfold sumCocycleValue relativeCocycleValue
  have h := congrArg (fun f => f r) (cyclesMap_i (unionComparison F₂ W) (n : ℤ))
  change (sumCochains F₂ W).iCycles _ (cyclesMap (unionComparison F₂ W) _ r) =
    (unionComparison F₂ W).f _ ((relativeCochains F₂ F₂ W.unionPair).iCycles _ r) at h
  rw [h]
  exact congrArg (fun f => P202Specs.CohomologyPairs.ordinaryCochainsEquiv F₂ F₂ W.space n
    (f.f (n : ℤ) ((relativeCochains F₂ F₂ W.unionPair).iCycles _ r)))
    (P202.RelativeCupProduct.comparison_absolute F₂ W)

private theorem cup_sumDelta (W : TwoSubspaces.{u}) (k p : ℕ)
    (a : Cochain F₂ W.space k) (ha : delta F₂ W.space k a = 0)
    (r : (sumCochains F₂ W).X (p : ℤ)) :
    ∃ r' : (sumCochains F₂ W).X ((k + p : ℕ) : ℤ),
      delta F₂ W.space (k+p) (sumValueLinear F₂ W (k+p) r') =
      cup F₂ W.space k (p+1) a (delta F₂ W.space p (sumValueLinear F₂ W p r)) := by
  let b := sumValueLinear F₂ W p r
  obtain ⟨hl, hr⟩ := sumValue_vanishes W p r
  let c := cup F₂ W.space k p a b
  let r' := sumCochainOfVanishing F₂ W (k+p) c
    (P202.RelativeCupProduct.cup_vanishes_right F₂ W.leftPair k p a b hl)
    (P202.RelativeCupProduct.cup_vanishes_right F₂ W.rightPair k p a b hr)
  have he : sumValueLinear F₂ W (k+p) r' = c :=
    sumCochainOfVanishing_value F₂ W (k+p) c _ _
  refine ⟨r', ?_⟩
  rw [he]
  have hd := P202.CupProduct.cup_leibniz F₂ W.space k p a b
  have hsign (z : Cochain F₂ W.space (k+p+1)) : (-1 : ℤ)^k • z = z := by
    rw [← Int.cast_smul_eq_zsmul F₂]
    have hn : (-1 : F₂) = 1 := by decide
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, hn, one_pow, one_smul]
  have cast_zero (i j : ℕ) (h : i = j) :
      castCochain F₂ (X := W.space) h 0 = 0 := by cases h; rfl
  rw [ha, map_zero, LinearMap.zero_apply, cast_zero, zero_add] at hd
  change delta F₂ W.space (k+p) c =
    (-1 : ℤ)^k • (cup F₂ W.space k (p+1) a (delta F₂ W.space p b)) at hd
  exact hd.trans (hsign _)

private theorem sumClass_eq_of_value_difference (W : TwoSubspaces.{u}) (n : ℕ)
    (a b : (sumCochains F₂ W).cycles ((n+1 : ℕ) : ℤ))
    (r : (sumCochains F₂ W).X (n : ℤ))
    (hr : sumCocycleValue F₂ W (n+1) a - sumCocycleValue F₂ W (n+1) b =
      delta F₂ W.space n (sumValueLinear F₂ W n r)) :
    (sumCochains F₂ W).homologyπ ((n+1 : ℕ) : ℤ) a =
      (sumCochains F₂ W).homologyπ ((n+1 : ℕ) : ℤ) b := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply sum_class_zero_of_primitive F₂ W (n+1) n rfl (a-b) r
  change (sumCycleValueLinear F₂ W (n+1)) (a-b) = _
  rw [map_sub]
  exact hr

private theorem sumValue_difference_of_class_eq (W : TwoSubspaces.{u}) (n : ℕ)
    (a b : (sumCochains F₂ W).cycles ((n+1 : ℕ) : ℤ))
    (h : (sumCochains F₂ W).homologyπ ((n+1 : ℕ) : ℤ) a =
      (sumCochains F₂ W).homologyπ ((n+1 : ℕ) : ℤ) b) :
    ∃ r : (sumCochains F₂ W).X (n : ℤ),
    sumCocycleValue F₂ W (n+1) a - sumCocycleValue F₂ W (n+1) b =
      delta F₂ W.space n (sumValueLinear F₂ W n r) := by
  let C := sumCochains F₂ W
  have h' : C.homologyπ ((n+1 : ℕ) : ℤ) (a-b) = 0 := by rw [map_sub, h, sub_self]
  have hE : ∃ r : C.X (((ComplexShape.down ℤ).symm).prev ((n+1 : ℕ) : ℤ)),
      C.d _ ((n+1 : ℕ) : ℤ) r = C.iCycles ((n+1 : ℕ) : ℤ) (a-b) :=
    (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff F₂
      (C.sc ((n+1 : ℕ) : ℤ)) (a-b)).mp h'
  have hp : ((ComplexShape.down ℤ).symm).prev ((n+1 : ℕ) : ℤ) = (n : ℤ) :=
    ((ComplexShape.down ℤ).symm).prev_eq' (by simp)
  rw [hp] at hE
  obtain ⟨r, hr⟩ := hE
  refine ⟨r, ?_⟩
  rw [← sumValueLinear_d]
  change _ - _ = sumValueLinear F₂ W (n+1) (C.d (n : ℤ) ((n+1 : ℕ) : ℤ) r)
  rw [hr]
  exact ((sumCycleValueLinear F₂ W (n+1)).map_sub a b).symm

private theorem sumClass_comparison (W : TwoSubspaces.{u}) (n : ℕ)
    (r : (relativeCochains F₂ F₂ W.unionPair).cycles (n : ℤ)) :
    (sumCochains F₂ W).homologyπ (n : ℤ) (cyclesMap (unionComparison F₂ W) (n : ℤ) r) =
      homologyMap (unionComparison F₂ W) (n : ℤ)
        ((relativeCochains F₂ F₂ W.unionPair).homologyπ (n : ℤ) r) :=
  (congrArg (fun f => f r) (homologyπ_naturality (unionComparison F₂ W) (n : ℤ))).symm

set_option maxHeartbeats 850000 in
private theorem projectedCup_relativeCup (W : TwoSubspaces.{u}) (hW : W.IsOpen)
    {X : TopCat.{u}} (f : W.space ⟶ X) (k p : ℕ)
    (x : Relative F₂ (emptyPair X) k) (a : Relative F₂ W.leftPair p)
    (b : Relative F₂ W.rightPair 1) :
    projectedCup W.unionPair (hW.1.union hW.2) f k (p+1) x
      (relativeProduct.product W hW p 1 (a ⊗ₜ[F₂] b)) =
    relativeProduct.product W hW (k+p) 1
      (projectedCup W.leftPair hW.1 f k p x a ⊗ₜ[F₂] b) := by
  obtain ⟨xr, rfl⟩ := (P202.RelativeCupProduct.relativeClassMap_surjective F₂ (emptyPair X) k) x
  obtain ⟨ar, rfl⟩ := (P202.RelativeCupProduct.relativeClassMap_surjective F₂ W.leftPair p) a
  obtain ⟨br, rfl⟩ := (P202.RelativeCupProduct.relativeClassMap_surjective F₂ W.rightPair 1) b
  let ab := relativeProduct.product W hW p 1
    ((relativeCochains F₂ F₂ W.leftPair).homologyπ (p : ℤ) ar ⊗ₜ[F₂]
      (relativeCochains F₂ F₂ W.rightPair).homologyπ 1 br)
  obtain ⟨c, hc⟩ := (P202.RelativeCupProduct.relativeClassMap_surjective F₂ W.unionPair (p+1)) ab
  change (relativeCochains F₂ F₂ W.unionPair).homologyπ ((p+1 : ℕ) : ℤ) c = ab at hc
  obtain ⟨z₁, hz₁, he₁⟩ := relativeProduct.represents W hW p 1 ar br
  obtain ⟨l, hl, hel⟩ := JointGeometry.ThomIso.projectedCup_representative W.leftPair hW.1 f
    k p xr ar
  obtain ⟨d, hd, hed⟩ := JointGeometry.ThomIso.projectedCup_representative W.unionPair
    (hW.1.union hW.2) f k (p+1) xr c
  obtain ⟨z₂, hz₂, he₂⟩ := relativeProduct.represents W hW (k+p) 1 l br
  let g := unionComparison F₂ W
  let c' := cyclesMap g ((p+1 : ℕ) : ℤ) c
  let d' := cyclesMap g ((k+p+1 : ℕ) : ℤ) d
  have hc' : (sumCochains F₂ W).homologyπ ((p+1 : ℕ) : ℤ) c' =
      (sumCochains F₂ W).homologyπ ((p+1 : ℕ) : ℤ) z₁ :=
    (sumClass_comparison W (p+1) c).trans
      ((congrArg (homologyMap g ((p+1 : ℕ) : ℤ)) hc).trans he₁)
  obtain ⟨r, hr⟩ := sumValue_difference_of_class_eq W p c' z₁ hc'
  let x₀ := P202Specs.CupProduct.pullback F₂ f k
    (relativeCocycleValue F₂ (emptyPair X) k xr)
  have hx₀ : delta F₂ W.space k x₀ = 0 := by
    let fmap : emptyPair W.space ⟶ emptyPair X := ⟨f, fun _ h => h⟩
    let y := cyclesMap ((relativeCochainFunctor F₂ F₂).map fmap.op) (k : ℤ) xr
    have hv : relativeCocycleValue F₂ (emptyPair W.space) k y = x₀ :=
      relativeCocycleValue_pullback F₂ fmap k xr
    exact (congrArg (delta F₂ W.space k) hv.symm).trans
      (P202.RelativeCupProduct.relativeCocycleValue_delta F₂ (emptyPair W.space) k y)
  obtain ⟨r', hr'⟩ := cup_sumDelta W k p x₀ hx₀ r
  have hAssoc := P202.CupProduct.cup_associative F₂ W.space k p 1 x₀
    (relativeCocycleValue F₂ W.leftPair p ar) (relativeCocycleValue F₂ W.rightPair 1 br)
  change cup F₂ W.space (k+p) 1
    (cup F₂ W.space k p x₀ (relativeCocycleValue F₂ W.leftPair p ar))
    (relativeCocycleValue F₂ W.rightPair 1 br) = _ at hAssoc
  have hD : sumCocycleValue F₂ W (k+p+1) d' - sumCocycleValue F₂ W (k+p+1) z₂ =
      delta F₂ W.space (k+p) (sumValueLinear F₂ W (k+p) r') := by
    rw [hr', ← hr, map_sub, hz₂, hl, hAssoc]
    change sumCocycleValue F₂ W (k+p+1) (cyclesMap g _ d) - _ = _
    have hd' : relativeCocycleValue F₂ W.unionPair (k+p+1) d =
        cup F₂ W.space k (p+1) x₀ (relativeCocycleValue F₂ W.unionPair (p+1) c) := hd
    rw [sumValue_comparison, hd']
    change _ - _ = cup F₂ W.space k (p+1) x₀ (sumCocycleValue F₂ W (p+1) (cyclesMap g _ c)) - _
    rw [sumValue_comparison, hz₁]
  have hprod := sumClass_eq_of_value_difference W (k+p) d' z₂ r' hD
  have : IsIso (homologyMap g ((k+p+1 : ℕ) : ℤ)) :=
    P202.RelativeCupProduct.comparison F₂ W hW _
  apply (ConcreteCategory.bijective_of_isIso (f := homologyMap g ((k+p+1 : ℕ) : ℤ))).injective
  change homologyMap g ((k+p+1 : ℕ) : ℤ)
    (projectedCup W.unionPair (hW.1.union hW.2) f k (p+1) _ ab) = _
  have hed' : (relativeCochains F₂ F₂ W.unionPair).homologyπ ((k+p+1 : ℕ) : ℤ) d =
      projectedCup W.unionPair (hW.1.union hW.2) f k (p+1)
        ((relativeCochains F₂ F₂ (emptyPair X)).homologyπ (k : ℤ) xr)
        ((relativeCochains F₂ F₂ W.unionPair).homologyπ ((p+1 : ℕ) : ℤ) c) := hed
  rw [← hc, ← hed', ← hel]
  exact (sumClass_comparison W (k+p+1) d).symm.trans (hprod.trans he₂.symm)

theorem thomCupStabilization : Specs.thomCupStabilization_type.{u,v,w} := by
  intro X _ p I J E _ _ _ _ B D h a s _ _ k x
  let W := productSubspaces (bundlePair B) realPair.{u}
  have hW : W.IsOpen :=
    ⟨(JointGeometry.ThomIso.Specs.punctured_open B).preimage continuous_fst,
      (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ULift.{u} ℝ)))).preimage
        continuous_snd⟩
  let j := stabilizationPairMap B D h
  let l : W.leftPair ⟶ bundlePair B := ⟨firstProjection _ _, fun _ hs => hs⟩
  let r : W.rightPair ⟶ realPair.{u} := ⟨secondProjection _ _, fun _ hs => hs⟩
  let f := JointGeometry.ThomIso.Specs.projection B
  let f' := l.map ≫ f
  let u := JointGeometry.ThomIso.FoundationSpecs.absoluteLift (TopCat.of X) k x
  have hj : j.map ≫ f' = JointGeometry.ThomIso.Specs.projection D := rfl
  change relativePullback F₂ j (k+p+1 : ℕ)
    (relativeProduct.product W hW (k+p) 1
      (relativePullback F₂ l (k+p : ℕ)
        (projectedCup (bundlePair B) (JointGeometry.ThomIso.Specs.punctured_open B) f k p u a) ⊗ₜ[F₂] relativePullback F₂ r 1 s)) =
    projectedCup (bundlePair D) (JointGeometry.ThomIso.Specs.punctured_open D)
      (JointGeometry.ThomIso.Specs.projection D) k (p+1) u
      (relativePullback F₂ j (p+1 : ℕ)
        (relativeProduct.product W hW p 1
          (relativePullback F₂ l p a ⊗ₜ[F₂] relativePullback F₂ r 1 s)))
  rw [projectedCup_natural hW.1 (JointGeometry.ThomIso.Specs.punctured_open B) l]
  rw [← projectedCup_relativeCup W hW f' k p]
  let b := relativeProduct.product W hW p 1
    (relativePullback F₂ l p a ⊗ₜ[F₂] relativePullback F₂ r 1 s)
  have hn := projectedCup_natural (JointGeometry.ThomIso.Specs.punctured_open D)
    (hW.1.union hW.2) j f' k (p+1) u b
  rw [hj] at hn
  exact hn

end StabilizedCup

end JointGeometry.EulerBundle
