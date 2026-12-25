import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.AbstractTubular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Fundamental
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ZeroLocus_Duality
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ZeroLocus_NormalGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ZeroLocus_RelativeCap
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_NormalGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_RelativeCap
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JointGeometry.ZeroLocus.Duality

open CategoryTheory
open JointGeometry.ZeroLocus.Specs (graph zeros zeroPair sectionPairMap IsTransverse inclusion)
open JointGeometry.Smooth (Manifold IsClosedManifold IsSmoothMap IsSmoothEmbedding)
open JointGeometry.Homology.Specs (H homologyFunctor)
open JointGeometry.ThomIso.Specs (F₂)
open _root_.Specs.JointGeometry.GEO13_Fundamental (closedClassValue)
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.BundleData (SmoothVectorBundle)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair ofSmoothBundle eulerClass)
open Geo0702.Cohomology.Spec (Absolute Relative relativePullback forgetRelative)
open Bundle (TotalSpace)

universe u v

open private Geo0702.Thom.relativeEvaluation_pullback Geo0702.Thom.relativePullback_comp from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

variable {M : Type u} [TopologicalSpace M] {r n : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {a : ModelKind} {S : Manifold n a M}

private theorem euler_eq_zero_of_zeros_eq_empty
    (forgetPullback : JointGeometry.ZeroLocus.RelativeCap.Specs.forgetSectionPullback_type.{u, v})
    (A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (hs : Continuous (graph (r := r) s)) (he : zeros s = ∅)
    (t : Relative F₂ (bundlePair A) (r : ℤ)) :
    eulerClass F₂ A t = 0 := by
  have hz : Limits.IsZero (Relative F₂ (zeroPair s) (r : ℤ)) :=
    P202.TransverseThomProduct.emptySupport_cohomology F₂ (TopCat.of M) (zeros s) he (r : ℤ)
  let := ModuleCat.isZero_iff_subsingleton.mp hz
  rw [← forgetPullback A s hs t]
  rw [Subsingleton.elim (relativePullback F₂ (sectionPairMap A s hs) (r : ℤ) t) 0, map_zero]

/-- If the zero set is empty, the pushforward and the Euler cap class both vanish. -/
theorem zeroLocusEulerDuality_of_empty
    (forgetPullback : JointGeometry.ZeroLocus.RelativeCap.Specs.forgetSectionPullback_type.{u, v})
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (he : zeros s = ∅)
    (T : Manifold (n - r) a (zeros s)) (hT : IsClosedManifold T)
    (t : Relative F₂ (bundlePair (ofSmoothBundle B)) (r : ℤ))
    (D : ∀ q : ℤ, Absolute F₂ (TopCat.of M) q ≃ₗ[F₂] H F₂ (TopCat.of M) ((n : ℤ) - q)) :
    (∀ h : r ≤ n, D (r : ℤ) (eulerClass F₂ (ofSmoothBundle B) t) =
      (by
        rw [← Int.ofNat_sub h]
        exact (homologyFunctor F₂ ((n - r : ℕ) : ℤ)).map (inclusion s)
          (closedClassValue T hT))) ∧ eulerClass F₂ (ofSmoothBundle B) t = 0 := by
  have hz := euler_eq_zero_of_zeros_eq_empty forgetPullback (ofSmoothBundle B) s
    (continuous_iff_continuousAt.mpr fun p => (hs p).1) he t
  refine ⟨?_, hz⟩
  intro h
  rw [hz, map_zero]
  have : IsEmpty (zeros s) := ⟨fun p => by
    have hp := p.property
    simp only [he, Set.mem_empty_iff_false] at hp⟩
  have hH : Limits.IsZero (H F₂ (TopCat.of (zeros s)) ((n - r : ℕ) : ℤ)) :=
    P202.SingularDegreeZero.emptyOrdinary F₂ F₂ (TopCat.of (zeros s)) _
  let := ModuleCat.isZero_iff_subsingleton.mp hH
  have hclass : closedClassValue T hT = 0 := Subsingleton.elim _ _
  simp only [hclass, map_zero]
  have transportZero (i j : ℤ) (e : i = j) :
      0 = cast (congrArg (fun k => (H F₂ (TopCat.of M) k : Type u)) e)
        (0 : H F₂ (TopCat.of M) i) := by
    subst j
    rfl
  exact transportZero _ _ (Int.ofNat_sub h)


section LocalEvaluation

open P202Specs.LocalOrientation (IsGenerator localPair)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)
open P202Specs.RelativeSingularChains (projection projection_map relativeMap
  relativeHomologyFunctor)
open Geo0702.Cohomology.Spec (relativeEval)
open HomologicalComplex
open JointGeometry.Homology.Specs (chains)



/-- The pair over the complement of a fiber maps to the point-local pair. -/
def retractPointPairMap {U Z : Type u} [TopologicalSpace U] [TopologicalSpace Z]
    (f : TopCat.of U ⟶ TopCat.of Z) (x : Z) :
    Geo0702.Cohomology.Spec.pair U (f ⁻¹' {x})ᶜ ⟶ localPair Z x :=
  ⟨f, fun _ h => h⟩

/-- Pulling back a local test class along a retraction tests the
localization of the pushed-forward ordinary class. -/
theorem evaluate_absoluteLocalValues_map {U Z : Type u} [TopologicalSpace U]
    [TopologicalSpace Z] (f : TopCat.of U ⟶ TopCat.of Z) (x : Z) (q : ℕ)
    (b : Relative F₂ (localPair Z x) (q : ℤ))
    (g : H F₂ (TopCat.of U) (q : ℤ)) :
    let k := retractPointPairMap f x
    relativeEval F₂ (localPair Z x) (q : ℤ) b
      (absoluteLocalValues F₂ q ((homologyFunctor F₂ (q : ℤ)).map f g) x) =
    relativeEval F₂ _ (q : ℤ) (relativePullback F₂ k (q : ℤ) b)
      (homologyMap (projection (chains F₂) _) (q : ℤ) g) := by
  dsimp only
  rw [P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection]
  erw [Geo0702.Thom.relativeEvaluation_pullback F₂ (retractPointPairMap f x) q]
  let k := retractPointPairMap f x
  have h := congrArg (fun m => homologyMap m (q : ℤ)) (projection_map (chains F₂) k)
  rw [homologyMap_comp, homologyMap_comp] at h
  exact congrArg (relativeEval F₂ (localPair Z x) (q : ℤ) b)
    (congrArg (fun m => m g) h.symm)

/-- A local evaluation of one at each point identifies the pushforward. -/
theorem map_eq_closedClass_of_evaluations {U Z : Type u} [TopologicalSpace U]
    [TopologicalSpace Z] {q : ℕ} {a : ModelKind}
    (T : Manifold q a Z) (hT : IsClosedManifold T)
    (f : TopCat.of U ⟶ TopCat.of Z) (g : H F₂ (TopCat.of U) (q : ℤ))
    (htest : ∀ x : Z, ∃ b : Relative F₂ (localPair Z x) (q : ℤ),
      let k := retractPointPairMap f x
      relativeEval F₂ _ (q : ℤ) (relativePullback F₂ k (q : ℤ) b)
        (homologyMap (projection (chains F₂) _) (q : ℤ) g) = 1) :
    (homologyFunctor F₂ (q : ℤ)).map f g = closedClassValue T hT := by
  obtain ⟨hgen, huniq⟩ := JointGeometry.Fundamental.closedClass_spec T hT
  apply huniq
  intro x
  obtain ⟨b, hb⟩ := htest x
  have h := (evaluate_absoluteLocalValues_map f x q b g).trans hb
  exact P202.TransverseThomProduct.generates_of_evaluation_one
    (P202.LocalOrientation.generatorEquiv F₂ _ (hgen x)).symm
    (relativeEval F₂ (localPair Z x) (q : ℤ) b) _ h

end LocalEvaluation


section CapAssembly

open HomologicalComplex
open P202Specs.LocalOrientation (localPair)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open P202Specs.RelativeSingularChains (ordinary projection relativeHomologyFunctor)
open Geo0702.Cohomology.Spec (relativeEval)
open JointGeometry.CohomologyRing.Specs (naturalRelativeProduct)
open JointGeometry.Homology.Specs (chains)
open P202.CapProducts (relativeSystem)
open P202.CompactSupport (ordinaryMap)
open scoped TensorProduct

/-- The ambient pushforward of a supported cap is the pushforward of the
fundamental class once the mixed relative products evaluate to one. -/
theorem pushforward_cap_of_local_products
    (capCup : JointGeometry.ZeroLocus.RelativeCap.Specs.relativeCapCupEvaluation_type.{u})
    {U Z X : Type u} [TopologicalSpace U] [TopologicalSpace Z] [TopologicalSpace X]
    {p q : ℕ} {a : ModelKind}
    (T : Manifold q a Z) (hT : IsClosedManifold T)
    (f : TopCat.of U ⟶ TopCat.of Z) (i : TopCat.of Z ⟶ TopCat.of X)
    (j : TopCat.of U ⟶ TopCat.of X) (hj : TopCat.Homotopy j (f ≫ i))
    (A : Set U) (hA : IsOpen A) [T1Space Z]
    (c : Relative F₂ (Geo0702.Cohomology.Spec.pair U A) (p : ℤ))
    (z : (ordinary F₂ F₂ (Geo0702.Cohomology.Spec.pair U A)).homology ((p + q : ℕ) : ℤ))
    (htest : ∀ x : Z, ∃ b : Relative F₂ (localPair Z x) (q : ℤ),
      let P : TwoSubspaces.{u} := ⟨TopCat.of U, A, (f ⁻¹' {x})ᶜ⟩
      let hP : P.IsOpen := ⟨hA, (isClosed_singleton.preimage f.hom.continuous).isOpen_compl⟩
      let k : P.leftPair ⟶ P.unionPair := ⟨𝟙 P.space, Set.subset_union_left⟩
      relativeEval F₂ P.unionPair ((p + q : ℕ) : ℤ)
        (naturalRelativeProduct.product P hP p q
          (c ⊗ₜ[F₂] relativePullback F₂ (retractPointPairMap f x) (q : ℤ) b))
        ((relativeHomologyFunctor F₂ F₂ ((p + q : ℕ) : ℤ)).map k z) = 1) :
    let v := (relativeSystem F₂ (Geo0702.Cohomology.Spec.pair U A)).homologyOp
      p ((p + q : ℕ) : ℤ) c z
    let g : H F₂ (TopCat.of U) (q : ℤ) :=
      cast (congrArg (fun k : ℤ => ↥(H F₂ (TopCat.of U) k))
        (by omega : ((p + q : ℕ) : ℤ) - (p : ℤ) = (q : ℤ))) v
    (homologyFunctor F₂ (q : ℤ)).map j g =
      (homologyFunctor F₂ (q : ℤ)).map i (closedClassValue T hT) := by
  dsimp only
  have hhom : (homologyFunctor F₂ (q : ℤ)).map j =
      (homologyFunctor F₂ (q : ℤ)).map (f ≫ i) :=
    ((P202.PrismHomotopy.ordinaryPrism F₂ F₂ hj).homologyMap_eq (q : ℤ)).symm
  rw [hhom, Functor.map_comp, ModuleCat.comp_apply]
  congr 1
  apply map_eq_closedClass_of_evaluations T hT
  intro x
  obtain ⟨b, hb⟩ := htest x
  let P : TwoSubspaces.{u} := ⟨TopCat.of U, A, (f ⁻¹' {x})ᶜ⟩
  let hP : P.IsOpen := ⟨hA, (isClosed_singleton.preimage f.hom.continuous).isOpen_compl⟩
  refine ⟨b, ?_⟩
  exact (capCup P hP p q c (relativePullback F₂ (retractPointPairMap f x) (q : ℤ) b) z).trans hb

end CapAssembly


section NormalEvaluation

open Geo0702.Cohomology.Spec (relativeEval)
open Geo0702.ThomData.Spec (liftedSimplex fiberSimplex simplexClass)
open P202Specs.LocalOrientation (supportedPair)
open P202.LocalOrientation (openSupportInclusion)
open P202Specs.RelativeSingularChains (PairMap relativeHomologyFunctor)
open JointGeometry.ThomIso.Specs (Normalized)
open JointGeometry.Smooth (boundary)

/-- In every open neighborhood of a zero the excised cohomology class has a
relative cycle with evaluation one. -/
theorem neighborhood_section_evaluation
    (normalSimplex : JointGeometry.ZeroLocus_NormalGeometry.Specs.normalSimplexHomotopyType.{u, v})
    (evaluatesOne : JointGeometry.ZeroLocus.RelativeCap.Specs.sectionPullback_evaluates_one_type.{u, v})
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : IsTransverse B s)
    (hS : boundary S = ∅) (p : zeros s) (U : Set M) (hU : IsOpen U) (hpU : p.val ∈ U)
    (t : Relative F₂ (bundlePair (ofSmoothBundle B)) (r : ℤ))
    (htom : Normalized (ofSmoothBundle B) t) :
    let hsc : Continuous (graph (r := r) s) :=
      continuous_iff_continuousAt.mpr fun x => (hs x).1
    let f := openSupportInclusion U (zeros s)
    let P := supportedPair U (Subtype.val ⁻¹' zeros s)
    ∃ z : P202Specs.RelativeSingularChains.relativeHomology F₂ F₂ P (r : ℤ),
      relativeEval F₂ P (r : ℤ)
        (relativePullback F₂ (f ≫ sectionPairMap (ofSmoothBundle B) s hsc) (r : ℤ) t)
        z = 1 := by
  dsimp only
  let hsc : Continuous (graph (r := r) s) :=
    continuous_iff_continuousAt.mpr fun x => (hs x).1
  let A := ofSmoothBundle B
  obtain ⟨b, d, hd, _, ⟨H⟩⟩ := normalSimplex B s hs ht hS p U hU hpU
  let P := supportedPair U (Subtype.val ⁻¹' zeros s)
  let f := openSupportInclusion U (zeros s)
  let e : liftedSimplex.{u} r ⟶ P :=
    ⟨TopCat.ofHom ⟨fun x => ⟨d.map x, hd x⟩, d.map.hom.continuous.subtype_mk _⟩,
      fun x hx => d.mapsTo hx⟩
  have he : e ≫ f = d := PairMap.ext _ _ (by
    ext x
    rfl)
  refine ⟨(relativeHomologyFunctor F₂ F₂ (r : ℤ)).map e (simplexClass F₂ r), ?_⟩
  rw [← Geo0702.Thom.relativeEvaluation_pullback F₂ e r,
    Geo0702.Thom.relativePullback_comp, ← Category.assoc, he]
  rw [← Geo0702.Thom.relativePullback_comp, Geo0702.Thom.relativeEvaluation_pullback]
  exact evaluatesOne A s hsc t htom p b d H

end NormalEvaluation


section RankZero

open HomologicalComplex
open P202Specs.SingularChains (Chains ordinaryNonnegativeIso)
open P202Specs.CupProduct (oneCochain cocycleValue)
open P202.CapProducts (capAt_single castOrdinary_injective cap_degree_formula)
open P202Specs.CapProducts (capAt cap castOrdinary)
open P202.CupProduct (hOne unitCycle)
open JointGeometry.CompactDuality.Specs (RepresentsCap)
open JointGeometry.ThomIso.Specs (Normalized)

open private JointGeometry.ThomIso.rankZero_fiber JointGeometry.ThomIso.rankZero_normalized_iff
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

theorem zeros_eq_univ_of_rank_zero
    {E₀ : M → Type u} [∀ p, AddCommGroup (E₀ p)] [∀ p, Module ℝ (E₀ p)]
    [TopologicalSpace (TotalSpace (Euclidean 0) E₀)]
    (A : RealBundleAtlas 0 ι E₀) (s : ∀ p, E₀ p) : zeros s = Set.univ := by
  ext p
  let := JointGeometry.ThomIso.rankZero_fiber A p
  exact ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩

theorem euler_rank_zero
    {E₀ : M → Type u} [∀ p, AddCommGroup (E₀ p)] [∀ p, Module ℝ (E₀ p)]
    [TopologicalSpace (TotalSpace (Euclidean 0) E₀)]
    (A : RealBundleAtlas 0 ι E₀) (t : Relative F₂ (bundlePair A) 0) (ht : Normalized A t) :
    eulerClass F₂ A t = hOne F₂ (TopCat.of M) := by
  change Geo0702.Cohomology.Spec.pullback F₂ (Geo0702.ThomData.Spec.zeroSection A) 0
    (forgetRelative F₂ (bundlePair A) 0 t) = _
  rw [(JointGeometry.ThomIso.rankZero_normalized_iff A t).mp ht]
  exact P202.CupProduct.represented_unit_natural F₂ (hOne F₂)
    (fun X => ⟨unitCycle F₂ X, P202.CupProduct.cocycleValue_unitCycle F₂ X, rfl⟩)
    (Geo0702.ThomData.Spec.zeroSection A)

private theorem capAt_zero_unit (X : TopCat.{u}) (n : ℕ) (c : Chains F₂ X n) :
    capAt F₂ X 0 n n (Nat.zero_add n) (oneCochain F₂ X) c = c := by
  have h : capAt F₂ X 0 n n (Nat.zero_add n) (oneCochain F₂ X) = LinearMap.id := by
    apply Finsupp.basisSingleOne.ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.id_coe, id_eq, capAt_single, one_mul]
    unfold oneCochain
    rw [P202.SingularChains.augmentationLinear_single, one_smul,
      P202.AlexanderWhitney.interval_self]
  exact LinearMap.congr_fun h c

theorem representsCap_unit (X : TopCat.{u}) (n : ℕ) (μ : H F₂ X (n : ℤ))
    (D : ∀ q : ℤ, Absolute F₂ X q ≃ₗ[F₂] H F₂ X ((n : ℤ) - q)) (hD : RepresentsCap X n μ D) :
    D 0 (hOne F₂ X) = μ := by
  open JointGeometry.Homology.Specs in
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (((chains F₂).obj X).homologyπ (n : ℤ))).mp
    inferInstance μ
  obtain ⟨w, hw, he⟩ := hD 0 (unitCycle F₂ X) z hz
  have hcap : cap F₂ X 0 (n : ℤ) (cocycleValue F₂ X 0 (unitCycle F₂ X))
      (((JointGeometry.Homology.Specs.chains F₂).obj X).iCycles (n : ℤ) z) =
      ((JointGeometry.Homology.Specs.chains F₂).obj X).iCycles (n : ℤ) z := by
    apply castOrdinary_injective F₂ (sub_zero (n : ℤ))
    erw [cap_degree_formula F₂ X 0 (n : ℤ) n n rfl (sub_zero _),
      P202.CupProduct.cocycleValue_unitCycle, capAt_zero_unit]
    simp [castOrdinary]
    rfl
  rw [hcap] at hw
  have hwz : w = z :=
    (ModuleCat.mono_iff_injective (((JointGeometry.Homology.Specs.chains F₂).obj X).iCycles _)).mp
      inferInstance hw
  exact he.trans ((congrArg (fun w => ((JointGeometry.Homology.Specs.chains F₂).obj X).homologyπ
    (n : ℤ) w) hwz).trans hz)

end RankZero


section Homeomorphism

open HomologicalComplex
open JointGeometry.Homology.Specs (chains)
open P202Specs.LocalOrientation (localPair IsGenerator)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)
open P202Specs.RelativeSingularChains (PairMap projection projection_map relativeHomologyFunctor)

theorem homeomorphism_map_closedClass {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {a b : ModelKind} (T : Manifold k a X) (S : Manifold k b Y)
    (hT : IsClosedManifold T) (hS : IsClosedManifold S) (e : X ≃ₜ Y) :
    (homologyFunctor F₂ (k : ℤ)).map (TopCat.isoOfHomeo e).hom (closedClassValue T hT) =
      closedClassValue S hS := by
  apply (JointGeometry.Fundamental.closedClass_spec S hS).2
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  let f := P202.LocalOrientation.localPairIsoOfHomeomorph e x
  let g := closedClassValue T hT
  have h := congrArg (fun m => homologyMap m (k : ℤ)) (projection_map (chains F₂) f.hom)
  rw [homologyMap_comp, homologyMap_comp] at h
  change IsGenerator F₂ (absoluteLocalValues F₂ k
    ((homologyFunctor F₂ (k : ℤ)).map (TopCat.isoOfHomeo e).hom g) (e x))
  rw [P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection]
  have he := congrArg (fun m => m g) h
  simp only [ModuleCat.comp_apply] at he
  have he' : (relativeHomologyFunctor F₂ F₂ (k : ℤ)).map f.hom
      (homologyMap (projection (chains F₂) (localPair X x)) (k : ℤ) g) =
    homologyMap (projection (chains F₂) (localPair Y (e x))) (k : ℤ)
      ((homologyFunctor F₂ (k : ℤ)).map (TopCat.isoOfHomeo e).hom g) := by
    exact he
  erw [← he']
  erw [← P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection]
  exact (P202.LocalOrientation.generator_map_iff F₂
    (((relativeHomologyFunctor F₂ F₂ (k : ℤ)).mapIso f).toLinearEquiv) _).mpr
      ((JointGeometry.Fundamental.closedClass_spec T hT).1 x)

end Homeomorphism


section DegenerateCases

open JointGeometry.ThomIso.Specs (Normalized)
open JointGeometry.CompactDuality.Specs (RepresentsCap)

theorem zeroLocusEulerDuality_rankZero
    {E₀ : M → Type u} [∀ p, AddCommGroup (E₀ p)] [∀ p, Module ℝ (E₀ p)]
    [TopologicalSpace (TotalSpace (Euclidean 0) E₀)]
    (B : SmoothVectorBundle S 0 ι E₀) (s : ∀ p, E₀ p)
    (hS : IsClosedManifold S) (T : Manifold n a (zeros s)) (hT : IsClosedManifold T)
    (t : Relative F₂ (bundlePair (ofSmoothBundle B)) 0) (ht : Normalized (ofSmoothBundle B) t)
    (D : ∀ q : ℤ, Absolute F₂ (TopCat.of M) q ≃ₗ[F₂] H F₂ (TopCat.of M) ((n : ℤ) - q))
    (hD : RepresentsCap (TopCat.of M) n (closedClassValue S hS) D) :
    D 0 (eulerClass F₂ (ofSmoothBundle B) t) =
      (homologyFunctor F₂ (n : ℤ)).map (inclusion s) (closedClassValue T hT) := by
  let e : zeros s ≃ₜ M :=
    (Homeomorph.setCongr (zeros_eq_univ_of_rank_zero (ofSmoothBundle B) s)).trans
      (Homeomorph.Set.univ M)
  have he : (TopCat.isoOfHomeo e).hom = inclusion s := by
    ext x
    rfl
  rw [euler_rank_zero (ofSmoothBundle B) t ht, representsCap_unit _ _ _ D hD, ← he]
  exact (homeomorphism_map_closedClass T S hT hS e).symm

/-- The rank bound forces the zero locus to be empty, and the Euler class
vanishes because its relative section pullback has empty support. -/
theorem euler_eq_zero_of_dim_lt_rank
    (normalGeometry : JointGeometry.ZeroLocus.Specs.transverseZeroManifoldType.{u, v})
    (forgetPullback : JointGeometry.ZeroLocus.RelativeCap.Specs.forgetSectionPullback_type.{u, v})
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hS : IsClosedManifold S) (hs : IsSmoothMap S B.totalManifold (graph s))
    (ht : IsTransverse B s) (hr : n < r)
    (t : Relative F₂ (bundlePair (ofSmoothBundle B)) (r : ℤ)) :
    eulerClass F₂ (ofSmoothBundle B) t = 0 :=
  euler_eq_zero_of_zeros_eq_empty forgetPullback (ofSmoothBundle B) s
    (continuous_iff_continuousAt.mpr fun p => (hs p).1)
    ((normalGeometry S B s hS hs ht).1 hr) t

end DegenerateCases


section Tube

open SmoothManifolds.AbstractTubularData (TubularNeighborhood normalBundle normalTopology
  normalScale normalZero NormalTotal)
open SmoothManifolds.BundleOperationsData (NormalBundle)
open Geo0702.ThomData.Spec (ofSmoothBundle)

open private JointGeometry.ThomIso.continuous_scale JointGeometry.ThomIso.scale from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

attribute [local instance] normalTopology

/-- Retraction along normal fibers of the chosen tube. -/
def tubularRetraction {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {T : Manifold m .euclidean X} {S : Manifold n .euclidean Y} {i : X → Y}
    {N : NormalBundle T S i} (K : TubularNeighborhood N) :
    TopCat.of K.target ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun y => (K.homeomorph.symm y).val.proj,
    (continuous_iff_continuousAt.mpr fun z => ((normalBundle N).projection_smooth z).1).comp
      (continuous_subtype_val.comp K.homeomorph.symm.continuous)⟩

/-- In the ambient space the neighborhood inclusion is homotopic to the
tubular retraction followed by the original embedding. -/
def tubularInclusionHomotopy {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {T : Manifold m .euclidean X} {S : Manifold n .euclidean Y} {i : X → Y}
    (hi : Continuous i) {N : NormalBundle T S i} (K : TubularNeighborhood N) :
    TopCat.Homotopy (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (tubularRetraction K ≫ TopCat.ofHom ⟨i, hi⟩) := by
  let scaleInTube (t : unitInterval) (y : K.target) : K.domain :=
    ⟨normalScale N (1 - (t : ℝ)) (K.homeomorph.symm y).val,
      K.star _ (K.homeomorph.symm y).property _ ⟨sub_nonneg.mpr t.property.2,
        sub_le_self _ t.property.1⟩⟩
  have hScale : Continuous (fun z : ℝ × NormalTotal N => normalScale N z.1 z.2) :=
    JointGeometry.ThomIso.continuous_scale (ofSmoothBundle (normalBundle N))
  refine
    { toFun := fun z => (K.homeomorph (scaleInTube z.1 z.2)).val
      continuous_toFun := continuous_subtype_val.comp (K.homeomorph.continuous.comp
        ((hScale.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (K.homeomorph.symm.continuous.comp continuous_snd)))).subtype_mk _))
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro y
    have he : scaleInTube 0 y = K.homeomorph.symm y := by
      apply Subtype.ext
      simp [scaleInTube, normalScale]
    change (K.homeomorph (scaleInTube 0 y)).val = y.val
    rw [he, K.homeomorph.apply_symm_apply]
  · intro y
    have he : scaleInTube 1 y =
        ⟨normalZero N (K.homeomorph.symm y).val.proj, K.zero_mem _⟩ := by
      apply Subtype.ext
      simp [scaleInTube, normalScale, normalZero]
    change (K.homeomorph (scaleInTube 1 y)).val = i (K.homeomorph.symm y).val.proj
    rw [he, K.zero_eq]

end Tube


section GeneratorEvaluation

open P202Specs.RelativeSingularChains (Pair ordinary relativeHomology)
open P202Specs.LocalOrientation (IsGenerator)
open Geo0702.Cohomology.Spec (relativeEval)

/-- A nonzero cohomology class evaluates to one on a generator of its mod-two
homology group. -/
theorem relativeEval_one_of_nonzero_of_generator (P : Pair.{u}) (n : ℤ)
    (c : Relative F₂ P n) (hc : c ≠ 0)
    (z : relativeHomology F₂ F₂ P n) (hz : IsGenerator F₂ z) :
    relativeEval F₂ P n c z = 1 := by
  by_contra hn
  have h0 : relativeEval F₂ P n c z = 0 := by
    have binary : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
    exact (binary _).resolve_right hn
  apply hc
  apply (P202.UniversalCoefficients.evaluation_bijective F₂ (ordinary F₂ F₂ P) n).injective
  change relativeEval F₂ P n c = relativeEval F₂ P n 0
  ext x
  obtain ⟨k, rfl⟩ := hz.2 x
  simp only [map_zero, LinearMap.zero_apply, map_smul, h0, smul_zero]

/-- There is a local test class dual to any generator over the field F₂. -/
theorem exists_relativeEval_one_of_generator (P : Pair.{u}) (n : ℤ)
    (z : relativeHomology F₂ F₂ P n) (hz : IsGenerator F₂ z) :
    ∃ c : Relative F₂ P n, relativeEval F₂ P n c z = 1 := by
  let e := P202.LocalOrientation.generatorEquiv F₂ z hz
  obtain ⟨c, hc⟩ := (P202.UniversalCoefficients.evaluation_bijective F₂
    (ordinary F₂ F₂ P) n).surjective e.symm.toLinearMap
  refine ⟨c, ?_⟩
  change relativeEval F₂ P n c = e.symm.toLinearMap at hc
  rw [hc]
  have he : e 1 = z := by rw [P202.LocalOrientation.generatorEquiv_apply, one_smul]
  rw [← he, LinearEquiv.coe_coe, e.symm_apply_apply]

end GeneratorEvaluation


section ProductEvaluation

open P202Specs.RelativeSingularChains (relativeHomology relativeHomologyFunctor)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open P202Specs.LocalOrientation (IsGenerator)
open P202Specs.ThomClass (modelPair)
open P202Specs.TransverseThomProduct (productSubspaces productSubspaces_isOpen
  productLeftProjection productRightProjection modelExternalProduct modelPair_isOpen)
open P202.TransverseThomProduct (modelExternalProduct_generates)
open JointGeometry.CohomologyRing.Specs (naturalRelativeProduct)
open Geo0702.Cohomology.Spec (relativeEval)
open scoped TensorProduct

/-- Transport the model cup evaluation through a chart of the two support
conditions. The ambient local class is the image of a model generator. -/
theorem relativeCup_one_of_model_chart (P : TwoSubspaces.{u}) (hP : P.IsOpen) (p q : ℕ)
    (c : Relative F₂ P.leftPair (p : ℤ)) (d : Relative F₂ P.rightPair (q : ℤ))
    (z : relativeHomology F₂ F₂ P.unionPair ((p + q : ℕ) : ℤ))
    (c₀ : Relative F₂ (modelPair.{u} p) (p : ℤ)) (d₀ : Relative F₂ (modelPair.{u} q) (q : ℤ))
    (hc₀ : IsGenerator F₂ c₀) (hd₀ : IsGenerator F₂ d₀)
    (f : (productSubspaces (modelPair.{u} p).space (modelPair.{u} q).space
      (modelPair.{u} p).subspace (modelPair.{u} q).subspace).Map P)
    (hc : relativePullback F₂ f.leftMap (p : ℤ) c =
      relativePullback F₂ (productLeftProjection _ _ _ _) (p : ℤ) c₀)
    (hd : relativePullback F₂ f.rightMap (q : ℤ) d =
      relativePullback F₂ (productRightProjection _ _ _ _) (q : ℤ) d₀)
    (z₀ : relativeHomology F₂ F₂ _ ((p + q : ℕ) : ℤ))
    (hz₀ : IsGenerator F₂ z₀)
    (hz : (relativeHomologyFunctor F₂ F₂ ((p + q : ℕ) : ℤ)).map f.unionMap z₀ = z) :
    relativeEval F₂ P.unionPair ((p + q : ℕ) : ℤ)
      (naturalRelativeProduct.product P hP p q (c ⊗ₜ[F₂] d)) z = 1 := by
  let A := modelPair.{u} p
  let B := modelPair.{u} q
  let Q := productSubspaces A.space B.space A.subspace B.subspace
  let hQ : Q.IsOpen :=
    productSubspaces_isOpen _ _ _ _ (modelPair_isOpen p) (modelPair_isOpen q)
  have hn := naturalRelativeProduct.naturality Q P hQ hP f p q c d
  have hcp : relativePullback F₂ f.unionMap ((p + q : ℕ) : ℤ)
      (naturalRelativeProduct.product P hP p q (c ⊗ₜ[F₂] d)) =
      modelExternalProduct F₂ naturalRelativeProduct p q c₀ d₀ := by
    erw [hn, hc, hd]
    rfl
  rw [← hz, ← Geo0702.Thom.relativeEvaluation_pullback F₂ f.unionMap (p + q), hcp]
  apply relativeEval_one_of_nonzero_of_generator _ _ _ _ z₀ hz₀
  have hgen := modelExternalProduct_generates F₂ naturalRelativeProduct p q c₀ d₀
    hc₀.2 hd₀.2
  intro hzero
  apply (one_ne_zero : (1 : F₂) ≠ 0)
  apply hgen.1
  simp [hzero]

end ProductEvaluation


section TubularExistence

open SmoothManifolds (differential_diffeomorph differential differential_spec differential_comp
  manifoldContDiff_comp)
open SmoothManifolds.TangentData (TangentSpace)
open SmoothManifolds.DifferentialData (IsDifferential)
open SmoothManifolds.BundleOperationsData (NormalBundle)
open SmoothManifolds.AbstractTubularData (TubularNeighborhood)

/-- Changing the two closed atlases through identity diffeomorphisms
preserves the original embedded map and its full tangent rank. -/
theorem embedding_of_closed_atlas_replacement
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {a b a' b' : ModelKind}
    {T : Manifold m a X} {S : Manifold n b Y} {T' : Manifold m a' X} {S' : Manifold n b' Y}
    (e : JointGeometry.Smooth.Diffeomorph T' T) (f : JointGeometry.Smooth.Diffeomorph S S')
    (he : e.toEquiv = Equiv.refl X) (hf : f.toEquiv = Equiv.refl Y)
    {i : X → Y} (hi : IsSmoothEmbedding T S i) : IsSmoothEmbedding T' S' i := by
  have he_id : (e.toEquiv : X → X) = id := congrArg (fun g : X ≃ X => (g : X → X)) he
  have hf_id : (f.toEquiv : Y → Y) = id := congrArg (fun g : Y ≃ Y => (g : Y → Y)) hf
  have h_e : IsSmoothMap T' T id := he_id ▸ e.contDiff_toFun
  have h_f : IsSmoothMap S S' id := hf_id ▸ f.contDiff_toFun
  have h_ei : IsSmoothMap T' S i :=
    manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 _ _ h_e hi.1
  have h_eif : IsSmoothMap T' S' i :=
    manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ h_ei h_f
  refine ⟨h_eif, hi.2.1, ?_, hi.2.2.2⟩
  intro x
  obtain ⟨E, hE⟩ := differential_diffeomorph T' T e x
  obtain ⟨F, hF⟩ := differential_diffeomorph S S' f (i x)
  revert E hE F hF
  rw [he_id, hf_id]
  intro E hE F hF
  let L (x : X) := differential T S i hi.1 x
  have hL (x : X) : IsDifferential T S i x (L x) := differential_spec T S i hi.1 x
  have hLi := (SmoothManifolds.BundleOperations.embedding_differential_injective T S i hi L hL x).1
  have hcomp := differential_comp T' T S id i h_e hi.1 x E.toLinearMap (L x) hE (hL x)
  have hfinal := differential_comp T' S S' i id h_ei h_f x
    ((L x).comp E.toLinearMap) F.toLinearMap hcomp hF
  exact (SmoothManifolds.MapClasses.smooth_tangent_invariants T' S' i h_eif x _ hfinal).2.1.mpr
    (F.injective.comp (hLi.comp E.injective))

/-- A tube on the actual zero subtype via the Euclidean atlases supplied by
closedness. The original ambient and embedded spaces are unchanged. -/
theorem exists_closed_embedding_tube
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {a b : ModelKind} (T : Manifold m a X) (S : Manifold n b Y)
    (hT : IsClosedManifold T) (hS : IsClosedManifold S)
    (i : X → Y) (hi : IsSmoothEmbedding T S i) :
    ∃ (T' : Manifold m .euclidean X) (S' : Manifold n .euclidean Y)
      (N : NormalBundle T' S' i), Nonempty (TubularNeighborhood N) := by
  obtain ⟨T', e, he⟩ := JointGeometry.Smooth.closedEuclidean T hT
  obtain ⟨S', f, hf⟩ := JointGeometry.Smooth.closedEuclidean S hS
  let e' : JointGeometry.Smooth.Diffeomorph T' T :=
    ⟨e.toEquiv.symm, e.contDiff_invFun, e.contDiff_toFun⟩
  have he' : e'.toEquiv = Equiv.refl X := by
    change e.toEquiv.symm = _
    rw [he, Equiv.refl_symm]
  obtain ⟨N, K⟩ := SmoothManifolds.AbstractTubular.abstract_tubular T' S' i
    (embedding_of_closed_atlas_replacement e' f he' hf hi)
  exact ⟨T', S', N, K⟩

end TubularExistence


section ProductProjection

open P202Specs.RelativeSingularChains (Pair)
open P202Specs.PrismHomotopy (PairHomotopy)
open P202Specs.TransverseThomProduct (productSubspaces productLeftProjection)
open P202Specs.ThomClass (modelPair)
open P202Specs.CohomologyPairs (relativeCohomologyFunctor)

/-- Contract the horizontal model to its origin, keeping the normal coordinate
and its relative support condition fixed. -/
theorem modelLeftProjection_pullback_surjective (p q : ℕ) (k : ℤ) :
    let A := modelPair.{u} p
    let B := modelPair.{u} q
    Function.Surjective (relativePullback F₂
      (productLeftProjection A.space B.space A.subspace B.subspace) k) := by
  dsimp only
  let A := modelPair.{u} p
  let B := modelPair.{u} q
  let Q := (productSubspaces A.space B.space A.subspace B.subspace).leftPair
  let f := productLeftProjection A.space B.space A.subspace B.subspace
  let s : A ⟶ Q :=
    ⟨TopCat.ofHom ⟨fun x => (x, ULift.up (0 : Euclidean q)), continuous_id.prodMk continuous_const⟩,
      fun _ hx => hx⟩
  let H : PairHomotopy (f ≫ s) (𝟙 Q) :=
    { homotopy :=
        { toFun := fun z => (z.2.1, ULift.up ((z.1 : ℝ) • z.2.2.down))
          continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
            (continuous_uliftUp.comp ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_uliftDown.comp (continuous_snd.comp continuous_snd))))
          map_zero_left := fun z => by
            change (z.1, ULift.up ((0 : ℝ) • z.2.down)) = (z.1, ULift.up (0 : Euclidean q))
            rw [zero_smul]
          map_one_left := fun z => by
            change (z.1, ULift.up ((1 : ℝ) • z.2.down)) = z
            rw [one_smul]
            rfl }
      preserves := fun _ z => z.property }
  intro c
  refine ⟨relativePullback F₂ s k c, ?_⟩
  rw [Geo0702.Thom.relativePullback_comp]
  have he := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).2 H k
  change ((relativeCohomologyFunctor F₂ F₂ k).map (f ≫ s).op) c = c
  rw [he]
  change ((relativeCohomologyFunctor F₂ F₂ k).map (𝟙 (Opposite.op Q))) c = c
  exact congrArg (fun m => m c) ((relativeCohomologyFunctor F₂ F₂ k).map_id (Opposite.op Q))

end ProductProjection


section TubeChart

open SmoothManifolds.AbstractTubularData (TubularNeighborhood normalBundle normalTopology
  normalZero NormalTotal)
open SmoothManifolds.BundleOperationsData (NormalBundle)
open SmoothManifolds.BundleData (bundleChart bundleChart_val mem_bundleChart_source)
open SmoothManifolds.ModelData (ModelChart)
open P202.ThomClass (normalProductChart normalProductChart_zero normalProductChart_source
  normalProductChart_apply normalProductChart_snd_eq_zero_iff)
open P202Specs.ThomClass (tubular_mem_range_iff)
open Set Topology

attribute [local instance] normalTopology

private theorem openEmbedding_codRestrict {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf : IsOpenEmbedding f) {V : Set B}
    (hV : ∀ x, f x ∈ V) : IsOpenEmbedding (fun x => (⟨f x, hV x⟩ : V)) := by
  refine ⟨hf.isEmbedding.codRestrict V hV, ?_⟩
  have he : Set.range (fun x => (⟨f x, hV x⟩ : V)) = Subtype.val ⁻¹' Set.range f := by
    ext v
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩,
      fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  rw [he]
  exact hf.isOpen_range.preimage continuous_subtype_val

private theorem normalProductChart_fst {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {T : Manifold m .euclidean X} {S : Manifold n .euclidean Y} {i : X → Y}
    (N : NormalBundle T S i) (a : X) (c : ModelChart m .euclidean X) (z : NormalTotal N)
    (hz : z ∈ (normalProductChart N a c).source) :
    (normalProductChart N a c z).1 = (c z.proj).val := by
  rw [normalProductChart_source] at hz
  rw [normalProductChart_apply, bundleChart_val _ _ _ _
    ((mem_bundleChart_source _ _ _ _).mp hz).1, ContinuousLinearEquiv.symm_apply_apply]

/-- Near each point of the zero section a tube contains a product of open
coordinate balls. The first model factor is normal and the second horizontal. -/
theorem exists_tubular_open_product {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {T : Manifold m .euclidean X} {S : Manifold n .euclidean Y} {i : X → Y}
    {N : NormalBundle T S i} (K : TubularNeighborhood N) (x : X) :
    ∃ (φ : ULift.{u} (Euclidean (n - m)) × ULift.{u} (Euclidean m) → K.target)
      (ψ : ULift.{u} (Euclidean m) → X),
      IsOpenEmbedding φ ∧ IsOpenEmbedding ψ ∧ ψ (ULift.up 0) = x ∧
      ∀ w, (tubularRetraction K) (φ w) = ψ w.2 ∧
        ((φ w).val ∈ Set.range i ↔ w.1.down = 0) := by
  obtain ⟨c, _, hx⟩ := T.smoothStructure.property.1.1 x
  obtain ⟨a, ha⟩ := (normalBundle N).covers x
  let e := normalProductChart N a c
  have hz : normalZero N x ∈ e.source := by
    change normalZero N x ∈ (normalProductChart N a c).source
    rw [normalProductChart_source]
    exact (mem_bundleChart_source _ _ _ _).mpr
      ⟨(normalBundle N).trivialization_baseSet a |>.symm ▸ ha, hx⟩
  have hezero : e (normalZero N x) = ((c x).val, 0) := normalProductChart_zero N a x ha c
  let W := e.target ∩ e.symm ⁻¹' K.domain
  have hW : IsOpen W := e.symm.isOpen_inter_preimage K.isOpen_domain
  have hxW : ((c x).val, 0) ∈ W := by
    rw [← hezero]
    refine ⟨e.map_source hz, ?_⟩
    change e.symm (e (normalZero N x)) ∈ K.domain
    rw [e.left_inv hz]
    exact K.zero_mem x
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW _ hxW
  let h := OpenPartialHomeomorph.univBall (c x).val δ
  let v := OpenPartialHomeomorph.univBall (0 : Euclidean (n - m)) δ
  have hhr (y : Euclidean m) : h y ∈ Metric.ball (c x).val δ := by
    rw [← OpenPartialHomeomorph.univBall_target _ hδ]
    exact h.map_source (by simp [h, OpenPartialHomeomorph.univBall_source])
  have hvr (z : Euclidean (n - m)) : v z ∈ Metric.ball 0 δ := by
    rw [← OpenPartialHomeomorph.univBall_target _ hδ]
    exact v.map_source (by simp [v, OpenPartialHomeomorph.univBall_source])
  let β (w : ULift.{u} (Euclidean (n - m)) × ULift.{u} (Euclidean m)) :=
    (h w.2.down, v w.1.down)
  have hβ (w) : β w ∈ W := hδW (by
    rw [← ball_prod_same]
    exact ⟨hhr _, hvr _⟩)
  have hβemb : IsOpenEmbedding β :=
    (((h.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)).comp
      (Homeomorph.ulift : ULift.{u} (Euclidean m) ≃ₜ Euclidean m).isOpenEmbedding).prodMap
      ((v.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)).comp
        (Homeomorph.ulift : ULift.{u} (Euclidean (n - m)) ≃ₜ Euclidean (n - m)).isOpenEmbedding)).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding
  let η (w) : K.domain := ⟨e.symm (β w), (hβ w).2⟩
  have hηproj (w) : (c (η w).val.proj).val = h w.2.down := by
    have hf := normalProductChart_fst N a c _ (e.symm.map_source (hβ w).1)
    exact hf.symm.trans (congrArg Prod.fst (e.right_inv (hβ w).1))
  have hηsrc (w) : (η w).val.proj ∈ c.source := by
    have he : (η w).val ∈ (normalProductChart N a c).source := e.symm.map_source (hβ w).1
    rw [normalProductChart_source] at he
    exact ((mem_bundleChart_source _ _ _ _).mp he).2
  let φ (w) := K.homeomorph (η w)
  let ψ (y : ULift.{u} (Euclidean m)) := c.symm ⟨h y.down, trivial⟩
  have hφ : IsOpenEmbedding φ := by
    have hcod : IsOpenEmbedding (fun w => (⟨β w, (hβ w).1⟩ : e.target)) :=
      openEmbedding_codRestrict hβemb (fun w => (hβ w).1)
    have hcomp := e.symm.isOpenEmbedding_restrict.comp hcod
    have hη : IsOpenEmbedding η :=
      openEmbedding_codRestrict hcomp (fun w => (hβ w).2)
    exact K.homeomorph.isOpenEmbedding.comp hη
  have hψ : IsOpenEmbedding ψ := by
    let g (y : ULift.{u} (Euclidean m)) : c.target := ⟨⟨h y.down, trivial⟩, by
      have hmem := c.map_source (hηsrc (ULift.up 0, y))
      have he : c (η (ULift.up 0, y)).val.proj = ⟨h y.down, trivial⟩ :=
        Subtype.ext (hηproj (ULift.up 0, y))
      exact he ▸ hmem⟩
    have hg : IsOpenEmbedding g := by
      apply openEmbedding_codRestrict
      exact (Homeomorph.Set.univ (Euclidean m)).symm.isOpenEmbedding.comp
        ((h.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)).comp
          (Homeomorph.ulift : ULift.{u} (Euclidean m) ≃ₜ Euclidean m).isOpenEmbedding)
    exact c.symm.isOpenEmbedding_restrict.comp hg
  refine ⟨φ, ψ, hφ, hψ, ?_, ?_⟩
  · change c.symm ⟨h 0, trivial⟩ = x
    simp only [h, OpenPartialHomeomorph.univBall_apply_zero]
    exact c.left_inv hx
  · intro w
    constructor
    · change (K.homeomorph.symm (K.homeomorph (η w))).val.proj = ψ w.2
      rw [K.homeomorph.symm_apply_apply]
      have hc : c (η w).val.proj = ⟨h w.2.down, trivial⟩ := Subtype.ext (hηproj w)
      exact (c.left_inv (hηsrc w)).symm.trans (congrArg c.symm hc)
    · have hzero : (e (η w).val).2 = v w.1.down :=
        congrArg Prod.snd (e.right_inv (hβ w).1)
      have hz0 := (normalProductChart_snd_eq_zero_iff N a c (η w).val
        (e.symm.map_source (hβ w).1)).symm
      change _ ↔ _
      rw [tubular_mem_range_iff N K (η w).val.proj ⟨(η w).val, rfl, (η w).property⟩]
      rw [hz0, hzero]
      have hv0 : v 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
      have hinj := (v.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)).injective
      exact ⟨fun h => hinj (h.trans hv0.symm), fun h => (congrArg v h).trans hv0⟩

end TubeChart


section LocalExcision

open P202Specs.RelativeSingularChains (PairMap ordinary relativeHomology relativeHomologyFunctor)
open P202Specs.LocalOrientation (IsGenerator localPair)
open P202.LocalOrientation (openLocalInclusion openLocalInclusion_isIso localPairIsoOfHomeomorph)
open P202Specs.ThomClass (modelPair)
open Geo0702.Cohomology.Spec (relativeEval)

/-- The local pair map along an open embedding is excision at the given point. -/
def openEmbeddingLocalMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Topology.IsOpenEmbedding f) (x : X) : localPair X x ⟶ localPair Y (f x) :=
  ⟨TopCat.ofHom ⟨f, hf.continuous⟩, fun _ h he => h (hf.injective he)⟩

theorem openEmbeddingLocalMap_isIso {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Topology.IsOpenEmbedding f) (x : X) (d : ℕ) :
    IsIso ((relativeHomologyFunctor F₂ F₂ (d : ℤ)).map (openEmbeddingLocalMap f hf x)) := by
  let e := hf.isEmbedding.toHomeomorph
  have he : (e x).val = f x := rfl
  let k := openLocalInclusion (Set.range f) (e x)
  have := openLocalInclusion_isIso F₂ (Set.range f) hf.isOpen_range (e x) d
  have h : openEmbeddingLocalMap f hf x = (localPairIsoOfHomeomorph e x).hom ≫ k :=
    PairMap.ext _ _ (by ext y; rfl)
  rw [h, Functor.map_comp]
  infer_instance

/-- Each nonzero cohomology class on the Euclidean model in its top relative
degree generates the mod-two orientation line. -/
theorem modelCohomology_isGenerator (d : ℕ) (c : Relative F₂ (modelPair.{u} d) (d : ℤ))
    (hc : c ≠ 0) : IsGenerator F₂ c := by
  obtain ⟨h⟩ := P202.TransverseThomProduct.modelRelativeHomotopyEquiv_all.{0,u} F₂ d
  let e : Relative F₂ (modelPair.{u} d) (d : ℤ) ≃ₗ[F₂] F₂ :=
    P202.TransverseThomProduct.evaluationOnSingleEquiv F₂ _ _ h
  have hnonzero : e c ≠ 0 := fun h0 => hc (e.injective (h0.trans e.map_zero.symm))
  have binary : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  apply P202.TransverseThomProduct.generates_of_evaluation_one e e.toLinearMap c
  exact (binary _).resolve_left hnonzero

end LocalExcision


section OpenNormalEvaluation

open P202Specs.RelativeSingularChains (Pair PairMap)
open P202Specs.LocalOrientation (supportedPair)
open P202.LocalOrientation (openSupportInclusion)
open Geo0702.Cohomology.Spec (relativeEval)
open JointGeometry.Smooth (boundary)
open JointGeometry.ThomIso.Specs (Normalized)

/-- A chart whose relative subspace is the exact inverse image of the
complement of the zeros inherits the nonzero section class. -/
theorem openEmbedding_sectionPullback_ne_zero
    (normalSimplex : JointGeometry.ZeroLocus_NormalGeometry.Specs.normalSimplexHomotopyType.{u, v})
    (evaluatesOne : JointGeometry.ZeroLocus.RelativeCap.Specs.sectionPullback_evaluates_one_type.{u, v})
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : IsTransverse B s)
    (hS : boundary S = ∅) (p : zeros s)
    (t : Relative F₂ (bundlePair (ofSmoothBundle B)) (r : ℤ))
    (htom : Normalized (ofSmoothBundle B) t)
    {P : Pair.{u}} (f : P ⟶ zeroPair s) (hf : Topology.IsOpenEmbedding f.map)
    (hmem : ∀ x, f.map x ∉ zeros s ↔ x ∈ P.subspace)
    (hp : p.val ∈ Set.range f.map) :
    let hsc : Continuous (graph (r := r) s) :=
      continuous_iff_continuousAt.mpr fun x => (hs x).1
    relativePullback F₂ (f ≫ sectionPairMap (ofSmoothBundle B) s hsc) (r : ℤ) t ≠ 0 := by
  dsimp only
  let U : Set M := Set.range f.map
  let e := hf.isEmbedding.toHomeomorph
  let Q := supportedPair U (Subtype.val ⁻¹' zeros s)
  let g : Q ⟶ P := ⟨TopCat.ofHom ⟨e.symm, e.symm.continuous⟩, fun x hx =>
    (hmem (e.symm x)).mp (by
      have hh : f.map (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
      rwa [hh])⟩
  have hgf : g ≫ f = openSupportInclusion U (zeros s) := PairMap.ext _ _ (by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply x))
  obtain ⟨z, hz⟩ := neighborhood_section_evaluation normalSimplex evaluatesOne
    B s hs ht hS p U hf.isOpen_range hp t htom
  intro h
  have h' := congrArg (fun c => relativePullback F₂ g (r : ℤ) c) h
  erw [map_zero, Geo0702.Thom.relativePullback_comp, ← Category.assoc, hgf] at h'
  rw [h', map_zero, LinearMap.zero_apply] at hz
  exact zero_ne_one hz

end OpenNormalEvaluation


section LocalProduct

open P202Specs.RelativeSingularChains (Pair PairMap ordinary relativeHomology relativeHomologyFunctor)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open P202Specs.LocalOrientation (IsGenerator localPair supportedPair pointMap restrictPoint)
open P202.LocalOrientation (openSupportInclusion)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)
open P202Specs.TransverseThomProduct (productSubspaces productRightProjection)
open P202Specs.ThomClass (modelPair)
open JointGeometry.CohomologyRing.Specs (naturalRelativeProduct)
open Geo0702.Cohomology.Spec (relativeEval)
open JointGeometry.Smooth (boundary)
open JointGeometry.ThomIso.Specs (Normalized)
open scoped TensorProduct

private def identityPairIso (X : TopCat.{u}) (A B : Set X)
    (h : ∀ x, x ∈ A ↔ x ∈ B) : (⟨X, A⟩ : Pair) ≅ (⟨X, B⟩ : Pair) where
  hom := ⟨𝟙 X, fun x hx => (h x).mp hx⟩
  inv := ⟨𝟙 X, fun x hx => (h x).mpr hx⟩
  hom_inv_id := PairMap.ext _ _ (Category.id_comp _)
  inv_hom_id := PairMap.ext _ _ (Category.id_comp _)

/-- Calculation at one zero. Local excision identifies the fundamental
generator with the model generator, and the two support conditions restrict
to the two product faces of the actual tubular chart. -/
theorem tubular_local_cup_evaluation
    (normalSimplex : JointGeometry.ZeroLocus_NormalGeometry.Specs.normalSimplexHomotopyType.{u, v})
    (evaluatesOne : JointGeometry.ZeroLocus.RelativeCap.Specs.sectionPullback_evaluates_one_type.{u, v})
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : IsTransverse B s) (hS : boundary S = ∅)
    (t : Relative F₂ (bundlePair (ofSmoothBundle B)) (r : ℤ))
    (htom : Normalized (ofSmoothBundle B) t)
    [T2Space M] {q : ℕ} (T : Manifold q a (zeros s)) (hT : IsClosedManifold T)
    (U : Set M) (hU : IsOpen U) (hZ : IsClosed (zeros s))
    (f : TopCat.of U ⟶ TopCat.of (zeros s))
    (z : relativeHomology F₂ F₂ (supportedPair U (Subtype.val ⁻¹' zeros s)) ((r+q : ℕ) : ℤ))
    (x : zeros s) (xU : U) (hxU : xU.val = x.val)
    (hpoint : ∀ y : U, (y.val ∈ zeros s ∧ f y = x) ↔ y = xU)
    (hz : IsGenerator F₂ (restrictPoint F₂ (K := Subtype.val ⁻¹' zeros s) (x := xU)
      (show xU.val ∈ zeros s from hxU ▸ x.property)
      (r + q) z))
    (φ : ULift.{u} (Euclidean r) × ULift.{u} (Euclidean q) → U)
    (ψ : ULift.{u} (Euclidean q) → zeros s)
    (hφ : Topology.IsOpenEmbedding φ) (hψ : Topology.IsOpenEmbedding ψ)
    (hψx : ψ (ULift.up 0) = x)
    (hchart : ∀ w, f (φ w) = ψ w.2 ∧ ((φ w).val ∈ zeros s ↔ w.1.down = 0)) :
    let P : TwoSubspaces.{u} := ⟨TopCat.of U, (Subtype.val ⁻¹' zeros s)ᶜ, (f ⁻¹' {x})ᶜ⟩
    let hP : P.IsOpen := ⟨(hZ.preimage continuous_subtype_val).isOpen_compl,
      (isClosed_singleton.preimage f.hom.continuous).isOpen_compl⟩
    let hsc : Continuous (graph (r := r) s) :=
      continuous_iff_continuousAt.mpr fun x => (hs x).1
    let c := relativePullback F₂ (openSupportInclusion U (zeros s) ≫
      sectionPairMap (ofSmoothBundle B) s hsc) (r : ℤ) t
    let k : P.leftPair ⟶ P.unionPair := ⟨𝟙 P.space, Set.subset_union_left⟩
    ∃ b : Relative F₂ (localPair (zeros s) x) (q : ℤ),
      relativeEval F₂ P.unionPair ((r + q : ℕ) : ℤ)
        (naturalRelativeProduct.product P hP r q
          (c ⊗ₜ[F₂] relativePullback F₂ (retractPointPairMap f x) (q : ℤ) b))
        ((relativeHomologyFunctor F₂ F₂ ((r + q : ℕ) : ℤ)).map k z) = 1 := by
  subst x
  let x := ψ (ULift.up 0)
  let hsc : Continuous (graph (r := r) s) :=
    continuous_iff_continuousAt.mpr fun x => (hs x).1
  let P : TwoSubspaces.{u} := ⟨TopCat.of U, (Subtype.val ⁻¹' zeros s)ᶜ, (f ⁻¹' {x})ᶜ⟩
  let hP : P.IsOpen := ⟨(hZ.preimage continuous_subtype_val).isOpen_compl,
    (isClosed_singleton.preimage f.hom.continuous).isOpen_compl⟩
  let k : P.leftPair ⟶ P.unionPair := ⟨𝟙 P.space, Set.subset_union_left⟩
  let c := relativePullback F₂ (openSupportInclusion U (zeros s) ≫
    sectionPairMap (ofSmoothBundle B) s hsc) (r : ℤ) t
  let A := modelPair.{u} r
  let B₀ := modelPair.{u} q
  let Q := productSubspaces A.space B₀.space A.subspace B₀.subspace
  let o := (ULift.up (0 : Euclidean r), ULift.up (0 : Euclidean q))
  have ho : φ o = xU := (hpoint _).mp ⟨(hchart o).2.mpr rfl, (hchart o).1⟩
  let j : Q.Map P :=
    ⟨TopCat.ofHom ⟨φ, hφ.continuous⟩,
      fun w hw => fun h => hw ((hchart w).2.mp h),
      fun w hw => fun h => hw (by
        have he : ψ w.2 = x := (hchart w).1.symm.trans h
        exact congrArg ULift.down (hψ.injective he))⟩
  let eB : B₀ ≅ localPair (ULift.{u} (Euclidean q)) (ULift.up 0) :=
    identityPairIso _ _ _ (fun w => by
      change w.down ≠ 0 ↔ w ≠ ULift.up 0
      exact not_congr ⟨ULift.ext, congrArg ULift.down⟩)
  let iψ : B₀ ⟶ localPair (zeros s) x := eB.hom ≫ openEmbeddingLocalMap ψ hψ (ULift.up 0)
  let dF := relativeHomologyFunctor F₂ F₂ (q : ℤ)
  have := openEmbeddingLocalMap_isIso ψ hψ (ULift.up 0) q
  have : IsIso (dF.map iψ) := by
    dsimp only [iψ]
    rw [Functor.map_comp]
    infer_instance
  let g := absoluteLocalValues F₂ q (closedClassValue T hT) x
  have hg : IsGenerator F₂ g := (JointGeometry.Fundamental.closedClass_spec T hT).1 x
  obtain ⟨b, hb⟩ := exists_relativeEval_one_of_generator _ _ g hg
  let b₀ := relativePullback F₂ iψ (q : ℤ) b
  obtain ⟨g₀, hg₀⟩ := (ConcreteCategory.bijective_of_isIso (dF.map iψ)).2 g
  have hb₀ : b₀ ≠ 0 := by
    have he : relativeEval F₂ B₀ (q : ℤ) b₀ g₀ = 1 := by
      dsimp only [b₀]
      rw [Geo0702.Thom.relativeEvaluation_pullback F₂ iψ q]
      exact (congrArg (relativeEval F₂ _ (q : ℤ) b) hg₀).trans hb
    intro h
    rw [h, map_zero, LinearMap.zero_apply] at he
    exact zero_ne_one he
  have hr : j.rightMap ≫ retractPointPairMap f x = productRightProjection _ _ _ _ ≫ iψ :=
    PairMap.ext _ _ (by ext w; exact (hchart w).1)
  let l := j.leftMap ≫ openSupportInclusion U (zeros s)
  have hl : Topology.IsOpenEmbedding l.map :=
    hU.isOpenEmbedding_subtypeVal.comp hφ
  have hlmem (w) : l.map w ∉ zeros s ↔ w ∈ Q.leftPair.subspace :=
    not_congr (hchart w).2
  have hox : l.map o = x.val := (congrArg Subtype.val ho).trans hxU
  have hleft : relativePullback F₂ j.leftMap (r : ℤ) c ≠ 0 := by
    dsimp only [c]
    erw [Geo0702.Thom.relativePullback_comp, ← Category.assoc]
    exact openEmbedding_sectionPullback_ne_zero normalSimplex evaluatesOne B s hs ht
      hS x t htom l hl hlmem ⟨o, hox⟩
  obtain ⟨c₀, hc₀⟩ := modelLeftProjection_pullback_surjective r q (r : ℤ)
    (relativePullback F₂ j.leftMap (r : ℤ) c)
  have hc₀' : c₀ ≠ 0 := by
    intro h
    rw [h, map_zero] at hc₀
    exact hleft hc₀.symm
  have hpSupport : xU ∈ Subtype.val ⁻¹' zeros s := by
    change xU.val ∈ zeros s
    rw [hxU]
    exact x.property
  have hQl (w : Q.space) : w ∈ Q.unionPair.subspace ↔ w ≠ o := by
    change w.1.down ≠ 0 ∨ w.2.down ≠ 0 ↔ w ≠ o
    constructor
    · rintro (h | h) rfl <;> exact h rfl
    · intro h
      by_contra hn
      push Not at hn
      exact h (Prod.ext (ULift.ext hn.1) (ULift.ext hn.2))
  have hPl (w : U) : w ∈ P.unionPair.subspace ↔ w ≠ xU := by
    change w.val ∉ zeros s ∨ f w ≠ x ↔ w ≠ xU
    rw [← not_and_or, hpoint w]
  let eQ : Q.unionPair ≅ localPair Q.space o := identityPairIso _ _ _ hQl
  let eP : P.unionPair ≅ localPair U xU := identityPairIso _ _ _ hPl
  have heQ : eQ.hom.map = 𝟙 Q.space := rfl
  have heP : eP.hom.map = 𝟙 P.space := rfl
  have hj : j.unionMap ≫ eP.hom = eQ.hom ≫ (ho ▸ openEmbeddingLocalMap φ hφ o) := by
    subst xU
    apply PairMap.ext
    change j.map ≫ eP.hom.map = eQ.hom.map ≫ (openEmbeddingLocalMap φ hφ o).map
    rw [heP, heQ, Category.comp_id, Category.id_comp]
    rfl
  let F := relativeHomologyFunctor F₂ F₂ ((r + q : ℕ) : ℤ)
  have hloc : IsIso (F.map (ho ▸ openEmbeddingLocalMap φ hφ o :
      localPair Q.space o ⟶ localPair U xU)) := by
    subst xU
    exact openEmbeddingLocalMap_isIso φ hφ o (r + q)
  have : IsIso (F.map j.unionMap) := by
    have : IsIso (F.map (j.unionMap ≫ eP.hom)) := by rw [hj, Functor.map_comp]; infer_instance
    rw [Functor.map_comp] at this
    exact IsIso.of_isIso_comp_right _ (F.map eP.hom)
  let zj := F.map k z
  have hzj : IsGenerator F₂ zj := by
    have hk : k ≫ eP.hom = pointMap hpSupport := PairMap.ext _ _ (by
      change 𝟙 P.space ≫ eP.hom.map = 𝟙 P.space
      rw [heP, Category.comp_id])
    have h := congrArg (fun k => F.map k z) hk
    rw [Functor.map_comp, ModuleCat.comp_apply] at h
    change IsGenerator F₂ (F.map (pointMap hpSupport) z) at hz
    rw [← h] at hz
    exact (P202.LocalOrientation.generator_map_iff F₂ (F.mapIso eP).toLinearEquiv zj).mp hz
  obtain ⟨z₀, hz₀⟩ := (ConcreteCategory.bijective_of_isIso (F.map j.unionMap)).2 zj
  have hz₀' : IsGenerator F₂ z₀ :=
    (P202.LocalOrientation.generator_map_iff F₂ (asIso (F.map j.unionMap)).toLinearEquiv z₀).mp
      (by change IsGenerator F₂ (F.map j.unionMap z₀); rwa [hz₀])
  refine ⟨b, relativeCup_one_of_model_chart P hP r q c _ zj c₀ b₀
    (modelCohomology_isGenerator _ _ hc₀') (modelCohomology_isGenerator _ _ hb₀)
    j hc₀.symm ?_ z₀ hz₀' hz₀⟩
  rw [Geo0702.Thom.relativePullback_comp, hr, ← Geo0702.Thom.relativePullback_comp]
  rfl

end LocalProduct


section Assembly

open HomologicalComplex
open SmoothManifolds.AbstractTubularData (TubularNeighborhood normalBundle normalTopology
  normalZero NormalTotal)
open SmoothManifolds.BundleOperationsData (NormalBundle)
open P202Specs.LocalOrientation (supportedPair)
open P202.LocalOrientation (openSupportInclusion)
open P202.CompactSupport (ordinaryMap)
open P202.CapProducts (relativeSystem)
open JointGeometry.ThomIso.Specs (Normalized)
open JointGeometry.CompactDuality.Specs (RepresentsCap)
open P202Specs.ThomClass (tubular_mem_range_iff)

attribute [local instance] normalTopology

private theorem tube_point_support
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {T : Manifold m .euclidean X} {S : Manifold n .euclidean Y} {i : X → Y}
    {N : NormalBundle T S i} (K : TubularNeighborhood N)
    (x : X) (y : K.target) :
    (y.val ∈ Set.range i ∧ tubularRetraction K y = x) ↔
      y = K.homeomorph ⟨normalZero N x, K.zero_mem x⟩ := by
  let w := K.homeomorph.symm y
  have hw : K.homeomorph w = y := K.homeomorph.apply_symm_apply y
  have hz : w.val = normalZero N w.val.proj ↔ y.val ∈ Set.range i := by
    have h := (tubular_mem_range_iff N K w.val.proj ⟨w.val, rfl, w.property⟩).symm
    exact h.trans (iff_of_eq (congrArg (fun z : K.target => z.val ∈ Set.range i) hw))
  constructor
  · rintro ⟨hy, hp⟩
    change w.val.proj = x at hp
    have he : w = ⟨normalZero N x, K.zero_mem x⟩ :=
      Subtype.ext ((hz.mpr hy).trans (congrArg (normalZero N) hp))
    exact hw.symm.trans (congrArg K.homeomorph he)
  · rintro rfl
    constructor
    · exact ⟨x, (K.zero_eq x).symm⟩
    · change (K.homeomorph.symm (K.homeomorph ⟨normalZero N x, K.zero_mem x⟩)).val.proj = x
      rw [K.homeomorph.symm_apply_apply]
      rfl

private theorem map_homology_degree_cast {U X : TopCat.{u}} (j : U ⟶ X)
    {d e : ℤ} (h : d = e) (v : H F₂ U d) :
    cast (congrArg (fun k : ℤ => ↥(H F₂ X k)) h) ((homologyFunctor F₂ d).map j v) =
      (homologyFunctor F₂ e).map j (cast (congrArg (fun k : ℤ => ↥(H F₂ U k)) h) v) := by
  subst e
  rfl

private theorem eulerCap_eq_pushforward_in_sum_degree
    (normalSimplex : JointGeometry.ZeroLocus_NormalGeometry.Specs.normalSimplexHomotopyType.{u, v})
    (isClosedZeros : JointGeometry.ZeroLocus_NormalGeometry.Specs.isClosed_zerosType.{u, v})
    (evaluatesOne : JointGeometry.ZeroLocus.RelativeCap.Specs.sectionPullback_evaluates_one_type.{u, v})
    (capNeighborhood : JointGeometry.ZeroLocus.RelativeCap.Specs.eulerCap_in_neighborhood_type.{u, v})
    (localGenerator : JointGeometry.ZeroLocus.RelativeCap.Specs.openZeroClass_isGenerator_type.{u})
    (capCup : JointGeometry.ZeroLocus.RelativeCap.Specs.relativeCapCupEvaluation_type.{u})
    {q : ℕ} {S : Manifold (r + q) a M} (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hS : IsClosedManifold S) (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : IsTransverse B s)
    (T : Manifold q a (zeros s)) (hT : IsClosedManifold T)
    (hi : IsSmoothEmbedding T S Subtype.val)
    (t : Relative F₂ (bundlePair (ofSmoothBundle B)) (r : ℤ))
    (htom : Normalized (ofSmoothBundle B) t)
    (D : ∀ d : ℤ, Absolute F₂ (TopCat.of M) d ≃ₗ[F₂]
      H F₂ (TopCat.of M) (((r + q : ℕ) : ℤ) - d))
    (hD : RepresentsCap (TopCat.of M) (r + q) (closedClassValue S hS) D) :
    cast (congrArg (fun d : ℤ => ↥(H F₂ (TopCat.of M) d))
      (by omega : ((r + q : ℕ) : ℤ) - (r : ℤ) = (q : ℤ)))
      (D (r : ℤ) (eulerClass F₂ (ofSmoothBundle B) t)) =
        (homologyFunctor F₂ (q : ℤ)).map (inclusion s) (closedClassValue T hT) := by
  let : T2Space M := S.topologicalManifold.hausdorff
  let A := ofSmoothBundle B
  let hsc : Continuous (graph (r := r) s) :=
    continuous_iff_continuousAt.mpr fun x => (hs x).1
  have hZ := isClosedZeros A s hsc
  obtain ⟨T', S', N, ⟨K⟩⟩ := exists_closed_embedding_tube T S hT hS Subtype.val hi
  let U := K.target
  have hrange : Set.range (Subtype.val : zeros s → M) = zeros s := Subtype.range_coe
  have hZU : zeros s ⊆ U := hrange ▸ K.inclusion_mem
  let μ := closedClassValue S hS
  obtain ⟨z, hz, hcap⟩ := capNeighborhood A s hsc U K.isOpen_target hZ hZU
    (r + q) μ D hD t
  let f := tubularRetraction K
  let w := openSupportInclusion U (zeros s)
  let c := relativePullback F₂ (w ≫ sectionPairMap A s hsc) (r : ℤ) t
  let j := w.map
  have hj : TopCat.Homotopy j (f ≫ inclusion s) :=
    tubularInclusionHomotopy continuous_subtype_val K
  have hfinal := pushforward_cap_of_local_products capCup T hT f (inclusion s) j hj
    (Subtype.val ⁻¹' zeros s)ᶜ (hZ.preimage continuous_subtype_val).isOpen_compl c z
  have hall := hfinal (by
    intro x
    let xU := K.homeomorph ⟨normalZero N x, K.zero_mem x⟩
    have hxU : xU.val = x.val := K.zero_eq x
    have hpoint (y : U) : (y.val ∈ zeros s ∧ f y = x) ↔ y = xU := by
      have he : y.val ∈ Set.range (Subtype.val : zeros s → M) ↔ y.val ∈ zeros s :=
        congrArg (fun R : Set M => y.val ∈ R) hrange |>.to_iff
      exact (and_congr_left' he.symm).trans (tube_point_support K x y)
    have hgen := localGenerator s U K.isOpen_target (r + q) μ
      ((JointGeometry.Fundamental.closedClass_spec S hS).1) z hz xU
      (show xU.val ∈ zeros s from hxU ▸ x.property)
    have hcharts (k : ℕ) (hk : r + q - q = k) :
        ∃ (φ : ULift.{u} (Euclidean k) × ULift.{u} (Euclidean q) → U)
          (ψ : ULift.{u} (Euclidean q) → zeros s),
          Topology.IsOpenEmbedding φ ∧ Topology.IsOpenEmbedding ψ ∧ ψ (ULift.up 0) = x ∧
            ∀ w, f (φ w) = ψ w.2 ∧
              ((φ w).val ∈ Set.range (Subtype.val : zeros s → M) ↔ w.1.down = 0) := by
      subst k
      exact exists_tubular_open_product K x
    obtain ⟨φ, ψ, hφ, hψ, hψx, hchart⟩ := hcharts r (Nat.add_sub_cancel r q)
    have hchart' (w) := (hchart w).imp_right (fun h => (congrArg (fun R : Set M =>
      (φ w).val ∈ R) hrange.symm |>.to_iff).trans h)
    exact tubular_local_cup_evaluation normalSimplex evaluatesOne B s hs ht hS.2 t htom
      T hT U K.isOpen_target hZ f z x xU hxU hpoint hgen φ ψ hφ hψ hψx hchart')
  rw [hcap]
  exact (map_homology_degree_cast j
    (by omega : ((r + q : ℕ) : ℤ) - (r : ℤ) = (q : ℤ)) _).trans hall

end Assembly

private theorem eq_cast_of_cast_eq {A B : Type u} (h : A = B) (a : A) (b : B)
    (hab : cast h a = b) : a = cast h.symm b := by
  subst B
  exact hab

/-- The mod-two Euler cap formula, conditional on the frozen geometric and
relative cap obligations. -/
theorem zeroLocusEulerDuality_conditional
    (normalGeometry : JointGeometry.ZeroLocus.Specs.transverseZeroManifoldType.{u, v})
    (forgetPullback : JointGeometry.ZeroLocus.RelativeCap.Specs.forgetSectionPullback_type.{u, v})
    (normalSimplex : JointGeometry.ZeroLocus_NormalGeometry.Specs.normalSimplexHomotopyType.{u, v})
    (isClosedZeros : JointGeometry.ZeroLocus_NormalGeometry.Specs.isClosed_zerosType.{u, v})
    (evaluatesOne : JointGeometry.ZeroLocus.RelativeCap.Specs.sectionPullback_evaluates_one_type.{u, v})
    (capNeighborhood : JointGeometry.ZeroLocus.RelativeCap.Specs.eulerCap_in_neighborhood_type.{u, v})
    (localGenerator : JointGeometry.ZeroLocus.RelativeCap.Specs.openZeroClass_isGenerator_type.{u})
    (capCup : JointGeometry.ZeroLocus.RelativeCap.Specs.relativeCapCupEvaluation_type.{u}) :
    Specs.zeroLocusEulerDualityType.{u, v} := by
  intro n r a M _ S ι E _ _ _ B s hS hs ht T hT hi t htom D hD
  refine ⟨?_, fun hr => euler_eq_zero_of_dim_lt_rank normalGeometry forgetPullback B s hS hs ht hr t⟩
  intro h
  by_cases he : zeros s = ∅
  · exact (zeroLocusEulerDuality_of_empty forgetPullback B s hs he T hT t D).1 h
  by_cases hr : r = 0
  · subst r
    exact zeroLocusEulerDuality_rankZero B s hS T hT t htom D hD
  have hAux (q : ℕ) (hq : n = r + q) (T' : Manifold q a (zeros s))
      (hT' : IsClosedManifold T') (hi' : IsSmoothEmbedding T' S Subtype.val) :
      cast (congrArg (fun d : ℤ => ↥(H F₂ (TopCat.of M) d))
        (by omega : (n : ℤ) - (r : ℤ) = (q : ℤ)))
        (D (r : ℤ) (eulerClass F₂ (ofSmoothBundle B) t)) =
          (homologyFunctor F₂ (q : ℤ)).map (inclusion s) (closedClassValue T' hT') := by
    subst n
    exact eulerCap_eq_pushforward_in_sum_degree normalSimplex isClosedZeros
      evaluatesOne capNeighborhood localGenerator capCup B s hS hs ht T' hT' hi' t htom D hD
  exact eq_cast_of_cast_eq _ _ _ (hAux (n - r) (by omega) T hT hi)

end JointGeometry.ZeroLocus.Duality

universe v8_closure_55c0f55d16671867_u0 v8_closure_55c0f55d16671867_u1
theorem _root_.«JointGeometry».«ZeroLocus».«Duality».«zeroLocusEulerDuality» : _root_.«JointGeometry».«ZeroLocus».«Duality».«Specs».«zeroLocusEulerDualityType».{v8_closure_55c0f55d16671867_u0, v8_closure_55c0f55d16671867_u1} :=
  @_root_.«JointGeometry».«ZeroLocus».«Duality».«zeroLocusEulerDuality_conditional».{v8_closure_55c0f55d16671867_u0, v8_closure_55c0f55d16671867_u1} (@_root_.«JointGeometry».«ZeroLocus_NormalGeometry».«transverseZeroManifold».{v8_closure_55c0f55d16671867_u0, v8_closure_55c0f55d16671867_u1}) (@_root_.«JointGeometry».«ZeroLocus».«RelativeCap».«forgetSectionPullback».{v8_closure_55c0f55d16671867_u0, v8_closure_55c0f55d16671867_u1}) (@_root_.«JointGeometry».«ZeroLocus_NormalGeometry».«exists_normalSimplex_homotopy_in».{v8_closure_55c0f55d16671867_u0, v8_closure_55c0f55d16671867_u1}) (@_root_.«JointGeometry».«ZeroLocus_NormalGeometry».«isClosed_zeros».{v8_closure_55c0f55d16671867_u0, v8_closure_55c0f55d16671867_u1}) (@_root_.«JointGeometry».«ZeroLocus».«RelativeCap».«sectionPullback_evaluates_one».{v8_closure_55c0f55d16671867_u0, v8_closure_55c0f55d16671867_u1}) (@_root_.«JointGeometry».«ZeroLocus».«RelativeCap».«eulerCap_in_neighborhood».{v8_closure_55c0f55d16671867_u0, v8_closure_55c0f55d16671867_u1}) (@_root_.«JointGeometry».«ZeroLocus».«RelativeCap».«openZeroClass_isGenerator».{v8_closure_55c0f55d16671867_u0}) (@_root_.«JointGeometry».«ZeroLocus».«RelativeCap».«relativeCapCupEvaluation».{v8_closure_55c0f55d16671867_u0})
