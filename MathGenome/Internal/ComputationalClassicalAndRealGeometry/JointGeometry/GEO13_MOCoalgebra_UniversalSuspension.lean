import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension_AtlasPrismProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomIso
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension_AtlasPrismProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension_DiskGeometry
noncomputable section

open CategoryTheory Opposite HomologicalComplex
open scoped DirectSum unitInterval

namespace JointGeometry.MOCoalgebra

open JointGeometry.MOCoalgebra.Specs Spectra.Specs MO.Specs
open EMSpaces.Specs (F₂)
open SpaceCofibers.Specs (pullback)
open MOClasses.Specs (evaluate pointPair pointPairToReduced)
open P202Specs.CupProduct (H hPullback)
open UniversalBundle
open Homology.Specs (Pair HCR HR relativeChainFunctor
  relativeCohomologyFunctor relativeHomologyFunctor relativeKronecker)
open DiskGeometry.Specs (StabilizationFormula PairMapFormula universalDiskPair
  diskCylinderPair universalDiskCollapse)
open AtlasPrismProduct.Specs (reflectCylinder)
open P202Specs.ChainLES (cycleClass)
open P202Specs.RelativeSingularChains (ordinary)
open P202Specs.RelativeFundamentalClass.PrismLift (quotientChain)
open P202Specs.RelativeFundamentalClass.PrismLiftGeneric (prismChain)

private theorem evaluate_step (W : StableModel)
    (h : ∀ k, convenientStableEquivalence (Telescope.Specs.tailInclusion W.E k))
    (n : ℕ) (q : ℤ) (x : W.M q) :
    Telescope.Specs.step W.E n h ≫ evaluate W.E (EM.Specs.spectrum W.D) (n + 1) q x =
      evaluate W.E (EM.Specs.spectrum W.D) n q x := by
  unfold evaluate
  rw [← Category.assoc, Telescope.approximation_compatible]

private theorem normalizedSuspension_of_basedCW (W : StableModel) (C : BasedCW.{0})
    {X : BasedSpace.{0}} (h : C.toBasedSpace = X) (k : ℤ) :
    ∃ s, IsSuspension W X k s := by
  subst X
  exact ⟨(W.D.suspensionIso C k).toLinearEquiv, C, rfl, fun _ => rfl⟩

private theorem comparison_zero (W : StableModel) (n : ℕ) (q : ℤ) :
    let := W.preadditive
    W.b n q 0 = 0 := by
  let := W.preadditive
  have h := W.additive n q 0 0
  rw [add_zero] at h
  exact add_left_cancel (show W.b n q 0 + W.b n q 0 = W.b n q 0 + 0 by
    rw [add_zero, ← h])

private theorem universalSuspension_negative (W : StableModel) (n : ℕ) (q : ℤ) (hq : q < 0) :
    ∃ s, IsSuspension W (thomStage n) ((n : ℤ) + q) s ∧
      ∀ x : W.M q,
        s (W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x)) =
          pullback F₂ ((n : ℤ) + q + 1) (W.maps n)
            (degreeCast (thomStage (n + 1)) (by omega)
              (W.b (n + 1) q (evaluate W.E (EM.Specs.spectrum W.D) (n + 1) q x))) := by
  obtain ⟨X, hX, _, _⟩ := W.normalized
  obtain ⟨s, hs⟩ := normalizedSuspension_of_basedCW W (X n) (hX n) ((n : ℤ) + q)
  let := W.preadditive
  let : Subsingleton (W.M q) := W.negative q hq
  refine ⟨s, hs, fun x => ?_⟩
  rw [Subsingleton.elim x 0]
  unfold evaluate
  simp only [CategoryTheory.Limits.comp_zero, comparison_zero, map_zero]

private abbrev DegreeZeroPartition := _root_.Specs.JointGeometry.GEO13.Partition 0

private theorem spans_of_singletonBasis {V : Type*} [AddCommGroup V] [Module F₂ V]
    (B : Module.Basis DegreeZeroPartition F₂ V) {u : V} (hu : u ≠ 0) (x : V) :
    ∃ t : F₂, x = t • u := by
  have hu' : B.repr u default ≠ 0 := by
    intro h
    apply hu
    apply B.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    simpa only [Subsingleton.elim i (default : DegreeZeroPartition), Finsupp.zero_apply] using h
  refine ⟨B.repr x default / B.repr u default, B.repr.injective ?_⟩
  rw [map_smul]
  apply Finsupp.ext
  intro i
  rw [Subsingleton.elim i (default : DegreeZeroPartition), Finsupp.smul_apply, smul_eq_mul]
  exact (div_mul_cancel₀ _ hu').symm

private theorem normalizedThomClass_ne_zero (W : StableModel)
    (B : Module.Basis DegreeZeroPartition F₂ (Grade W 0))
    (he : Function.Bijective (fun x => W.b 0 0 (evaluate W.E (EM.Specs.spectrum W.D) 0 0 x))) :
    W.u ≠ 0 := by
  let := W.preadditive
  intro hu
  have hunit := W.uNormalized 0
  rw [hu] at hunit
  unfold evaluate at hunit
  rw [CategoryTheory.Limits.comp_zero, comparison_zero] at hunit
  have hunitZero : Flags.Specs.cohomologyUnit (MOClasses.Specs.base 0) = 0 :=
    (W.thom 0 0).injective (hunit.symm.trans (map_zero _).symm)
  let X := MOClasses.Specs.base 0
  let := (Flags.Specs.cupRing.ring X).gradedRing
  have hOne : (1 : ⨁ d : ℕ, H F₂ X d) = 0 := by
    change DirectSum.of (H F₂ X) 0 (Flags.Specs.cohomologyUnit X) = _
    rw [hunitZero, map_zero]
  let y := B default
  let a := (W.thom 0 0).symm (W.b 0 0 (evaluate W.E (EM.Specs.spectrum W.D) 0 0 y))
  have ha : a = 0 := by
    apply DirectSum.of_injective (β := H F₂ X) 0
    rw [map_zero, ← one_mul (DirectSum.of (H F₂ X) 0 a), hOne, zero_mul]
  have hy : W.b 0 0 (evaluate W.E (EM.Specs.spectrum W.D) 0 0 y) = 0 := by
    rw [← (W.thom 0 0).apply_symm_apply
      (W.b 0 0 (evaluate W.E (EM.Specs.spectrum W.D) 0 0 y))]
    exact (congrArg (W.thom 0 0) ha).trans (map_zero _)
  have hzero : W.b 0 0 (evaluate W.E (EM.Specs.spectrum W.D) 0 0 0) = 0 := by
    unfold evaluate
    rw [CategoryTheory.Limits.comp_zero, comparison_zero]
  exact B.ne_zero default (he.injective (hy.trans hzero.symm))

/-- The geometric square in Thom coordinates. Its statement uses only ordinary
cohomology classes on the bases and Thom spaces. -/
private def ThomSuspensionSquare (W : StableModel)
    (f : ∀ n, C(UniversalBundle.BO n, UniversalBundle.BO (n + 1))) : Prop :=
  ∀ n (d : ℕ), ∃ s, IsSuspension W (thomStage n) ((n : ℤ) + d) s ∧
    ∀ a : H F₂ (MOClasses.Specs.base (n + 1)) d,
      s (W.thom n d (hPullback F₂ (TopCat.ofHom (f n)) d a)) =
        pullback F₂ ((n : ℤ) + d + 1) (W.maps n)
          (degreeCast (thomStage (n + 1)) (by omega) (W.thom (n + 1) d a))

/-- A reduction to the geometric square. The model, its cohomology comparisons
and its Thom class all come from a single witness of `StableClasses`. -/
private theorem stableStageModel_of_thomSuspension
    (h : MOClasses.Specs.StableClasses)
    (geometry : ∀ (W : StableModel) (f : ∀ n, C(UniversalBundle.BO n, UniversalBundle.BO (n + 1))),
      (∀ n, BO.Specs.IsStabilization (f n)) → ThomSuspensionSquare W f) :
    Expected.stableStageModel := by
  obtain ⟨D, S, c, maps, hc, P, V, b, T, z, f, hTail, u, v, hMaps, hcOrd, _, hb, hThom,
    hAdd, _, hTransition, hBij, hNeg, hBasis, hu, _, _⟩ := h
  let W : StableModel :=
    { D := D
      S := S
      c := c
      maps := maps
      convenient := hc
      preadditive := P
      module := V
      b := b
      thom := T
      u := u
      geometricStructure := hMaps
      ordinary := hcOrd
      normalized := hb
      additive := hAdd
      thomNormalized := fun n => (hThom n).1
      uNormalized := hu
      negative := hNeg }
  have he (q : ℤ) (n : ℕ) (hn : q ≤ n) :
      Function.Bijective (fun x => W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x)) :=
    (b n q).bijective.comp (hBij q n hn).2.2
  obtain ⟨B, _⟩ := hBasis 0
  refine ⟨W, ?_, he, spans_of_singletonBasis B (normalizedThomClass_ne_zero W B (he 0 0 (by omega)))⟩
  intro n q
  by_cases hq : q < 0
  · exact universalSuspension_negative W n q hq
  lift q to ℕ using (le_of_not_gt hq)
  obtain ⟨s, hs, hGeom⟩ := geometry W f (fun n => (hThom n).2.2) n q
  refine ⟨s, hs, fun x => ?_⟩
  let a := (W.thom (n + 1) q).symm (W.b (n + 1) q (evaluate W.E (EM.Specs.spectrum W.D) (n + 1) q x))
  have ha : W.thom (n + 1) q a =
      W.b (n + 1) q (evaluate W.E (EM.Specs.spectrum W.D) (n + 1) q x) :=
    (W.thom (n + 1) q).apply_symm_apply _
  have heq : W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x) =
      W.thom n q (hPullback F₂ (TopCat.ofHom (f n)) q a) := by
    rw [← evaluate_step W hTail n q x]
    have hNext := congrArg (W.b (n + 1) q).symm ha
    rw [(W.b (n + 1) q).symm_apply_apply] at hNext
    rw [← hNext]
    exact hTransition n q a
  rw [heq, ← ha]
  exact hGeom a

open private dualCohomology_isIso adjoinedPair adjoin adjoin_homology_isIso
  adjoinedGoodPair quotientPairIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
open P202Specs.SingularChains (reducedFunctor)
open P202Specs.RelativeSingularChains (projection)

private theorem pointPairToReduced_isIso (X : BasedSpace.{0}) (k : ℤ) :
    IsIso (pointPairToReduced X k) := by
  let P := pointPair X
  let : Unique P.sub :=
    ⟨⟨⟨X.point, rfl⟩⟩, fun x => Subtype.ext (Set.mem_singleton_iff.mp x.property)⟩
  let p := projection (reducedFunctor F₂ F₂) P
  let c := (P202.GoodPairQuotient.relativeComparison F₂ P).hom
  have : IsIso (homologyMap p k) := P202.GoodPairQuotient.reduced_projection_isIso F₂ P
    (P202.PrismHomotopy.contractible F₂ F₂ P.sub) k
  have : IsIso (homologyMap (p ≫ c) k) := by
    rw [homologyMap_comp]
    infer_instance
  exact dualCohomology_isIso (p ≫ c) k

open JointGeometry.MOClasses.ThomStabilization.ConePrism.Specs (PrismTests prismPairMap)

set_option backward.isDefEq.respectTransparency false in
/-- Read the collapse of the universal disk from the disk and quotient
homeomorphisms in the chosen Thom comparison. -/
private theorem universalDiskCollapse_homology_isIso (W : StableModel) (n k : ℕ) :
    IsIso ((relativeHomologyFunctor F₂ (k : ℤ)).map (universalDiskCollapse n)) := by
  obtain ⟨ι, V, a, m, top, B, norm, U, g, e, hU, hProjection, hLength, hZeros,
    hBase, hDisk, hComparison⟩ := W.thomNormalized n
  let := a
  let := m
  let := top
  let G : ThomIso.Specs.diskPair B norm ≅ universalDiskPair n :=
    P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ g (by
      intro x
      change norm.length x.val = 1 ↔ universalSquaredLength n (g x) = 1
      rw [hLength x, sq_eq_one_iff]
      exact ⟨Or.inl, fun h => h.resolve_right (by linarith [norm.nonnegative x.val])⟩)
  let E : ThomIso.Specs.thomPair B norm ≅ pointPair (thomStage n) :=
    P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ e (by
      intro x
      change x = Quot.mk _ (Sum.inl ()) ↔ e x = (thomStage n).point
      change e (Quot.mk _ (Sum.inl ())) = (thomStage n).point at hBase
      rw [← hBase]
      exact e.injective.eq_iff.symm)
  have hComm : G.hom ≫ universalDiskCollapse n = ThomIso.Specs.collapse B norm ≫ E.hom := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (hDisk x).symm
  let F := relativeHomologyFunctor F₂ (k : ℤ)
  let i := adjoin B norm
  let j := P202Specs.GoodPairQuotient.quotientPairMap (adjoinedPair B norm)
  let J := quotientPairIso B norm
  have hCollapse : ThomIso.Specs.collapse B norm = i ≫ j ≫ J.hom := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    rfl
  have : IsIso (F.map i) := adjoin_homology_isIso B norm k
  have : IsIso (F.map j) :=
    (P202.Homology.CoefficientExtension.ordinaryRelativeHomologyMap_isIso_iff F₂ F₂ j k).mpr
      (P202.GoodPairQuotient.relative_quotient_isIso_conditional P202.Excision.isomorphism
        P202.Excision.naturality F₂ (adjoinedGoodPair B norm) k)
  have : IsIso (F.map (G.hom ≫ universalDiskCollapse n)) := by
    rw [hComm, hCollapse, F.map_comp, F.map_comp, F.map_comp]
    infer_instance
  have : IsIso (F.map G.hom ≫ F.map (universalDiskCollapse n)) := by
    rw [← F.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map G.hom) (F.map (universalDiskCollapse n))

/-- Both reflected prism maps have the prescribed line stabilization on
each finite disk representative. -/
private theorem prismPairMap_eq_stabilization {lift pairMap}
    (hLift : StabilizationFormula lift) (hPair : PairMapFormula lift pairMap)
    (W : StableModel) (n : ℕ) :
    prismPairMap (universalDiskCollapse n) (W.maps n) =
      reflectCylinder n ≫ pairMap n ≫ universalDiskCollapse (n + 1) := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  rintro ⟨t, p⟩
  induction p using Quot.inductionOn with
  | _ p =>
    obtain ⟨N, p⟩ := p
    change W.maps n
        (suspMk (thomStage n) (unitInterval.symm t)
          (diskClass (universalOnSphere n) (ofStage (includeDisk n) N p))) =
      diskClass (universalOnSphere (n + 1))
        ((pairMap n).map (unitInterval.symm t, ofStage (includeDisk n) N p))
    have hDisk := (hPair n (unitInterval.symm t, ofStage (includeDisk n) N p)).trans
      (hLift n N (unitInterval.symm t) p)
    exact (W.geometricStructure n N (unitInterval.symm t) p).trans
      (congrArg (diskClass (universalOnSphere (n + 1))) hDisk).symm

private theorem relativeKronecker_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℤ)
    (a : HCR F₂ Q k) (z : HR F₂ P k) :
    relativeKronecker F₂ P k ((relativeCohomologyFunctor F₂ k).map f.op a) z =
      relativeKronecker F₂ Q k a ((relativeHomologyFunctor F₂ k).map f z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    ((relativeChainFunctor F₂).map f) LinearMap.id k a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The supplied atlas cup calculation gives the tests for the ordinary
cone comparison on the actual universal disk. -/
private theorem thomPrismTests
    (atlas : AtlasPrismProduct.Specs.evaluateStabilizedThomPrism_type)
    {lift pairMap} (hLift : StabilizationFormula lift) (hPair : PairMapFormula lift pairMap)
    (W : StableModel) (n d : ℕ) (f : C(BO n, BO (n + 1)))
    (hf : JointGeometry.BO.Specs.IsStabilization f) (a : H F₂ (MOClasses.Specs.base (n + 1)) d)
    (uRel : HCR F₂ (pointPair (thomStage n)) ((n + d : ℕ) : ℤ))
    (vRel : HCR F₂ (pointPair (thomStage (n + 1))) ((n + d + 1 : ℕ) : ℤ))
    (hu : pointPairToReduced (thomStage n) ((n + d : ℕ) : ℤ) uRel =
      degreeCast (thomStage n) (Nat.cast_add n d).symm
        (W.thom n d (hPullback F₂ (TopCat.ofHom f) d a)))
    (hv : pointPairToReduced (thomStage (n + 1)) ((n + d + 1 : ℕ) : ℤ) vRel =
      degreeCast (thomStage (n + 1)) (by omega) (W.thom (n + 1) d a)) :
    PrismTests (universalDiskCollapse n) (W.maps n) (n + d) uRel vRel := by
  intro c hc
  obtain ⟨hp, _⟩ := P202.RelativeFundamentalClass.PrismLiftGeneric.prismChain_connecting
    (R := F₂) (universalDiskPair n).subspace (n + d) c hc
  refine ⟨hp, ?_⟩
  let k := n + d
  let z := cycleClass (ordinary F₂ F₂ (diskCylinderPair n)) (k : ℤ)
    (by simp) (quotientChain F₂ (diskCylinderPair n) (k + 1) (prismChain F₂ k c)) hp
  let x := cycleClass (ordinary F₂ F₂ (universalDiskPair n))
    ((ComplexShape.down ℤ).next (k : ℤ)) rfl (quotientChain F₂ (universalDiskPair n) k c) hc
  let F := relativeHomologyFunctor F₂ ((k + 1 : ℕ) : ℤ)
  change relativeKronecker F₂ (pointPair (thomStage (n + 1))) ((k + 1 : ℕ) : ℤ) vRel
      (F.map (prismPairMap (universalDiskCollapse n) (W.maps n)) z) =
    relativeKronecker F₂ (pointPair (thomStage n)) (k : ℤ) uRel
      ((relativeHomologyFunctor F₂ (k : ℤ)).map (universalDiskCollapse n) x)
  have hMap := congrArg F.map (prismPairMap_eq_stabilization hLift hPair W n)
  rw [F.map_comp] at hMap
  rw [hMap]
  change relativeKronecker F₂ (pointPair (thomStage (n + 1))) ((k + 1 : ℕ) : ℤ) vRel
      (F.map (pairMap n ≫ universalDiskCollapse (n + 1)) (F.map (reflectCylinder n) z)) = _
  rw [← relativeKronecker_natural (pairMap n ≫ universalDiskCollapse (n + 1)),
    ← relativeKronecker_natural (universalDiskCollapse n)]
  exact atlas hLift hPair W n d f hf a uRel vRel hu hv c hc hp

/-- Transport the cone-prism comparison from the chosen based CW stage. -/
private theorem normalizedSuspension_of_prisms (W : StableModel) (C : BasedCW.{0})
    {X : BasedSpace.{0}} (h : C.toBasedSpace = X) (k : ℕ) :
    ∃ s, IsSuspension W X (k : ℤ) s ∧
      ∀ {Y : BasedSpace.{0}} (g : BasedMap (suspension X) Y) {P : Pair.{0}}
        (f : P ⟶ pointPair X), IsIso ((relativeHomologyFunctor F₂ (k : ℤ)).map f) →
        ∀ (u : HCR F₂ (pointPair X) (k : ℤ)) (v : HCR F₂ (pointPair Y) ((k : ℤ) + 1)),
          PrismTests f g k u v →
            s (pointPairToReduced X (k : ℤ) u) =
              pullback F₂ ((k : ℤ) + 1) g (pointPairToReduced Y ((k : ℤ) + 1) v) := by
  subst X
  refine ⟨(W.D.suspensionIso C k).toLinearEquiv, ⟨C, rfl, fun _ => rfl⟩, ?_⟩
  intro Y g P f hf u v hp
  exact (MOClasses.ThomStabilization.ConePrism.pullback_eq_suspension_of_prisms
    W.D C g k f hf u v hp).symm

set_option backward.isDefEq.respectTransparency false in
private theorem thomSuspensionSquare_of_prisms
    (atlas : AtlasPrismProduct.Specs.evaluateStabilizedThomPrism_type)
    {lift pairMap} (hLift : StabilizationFormula lift) (hPair : PairMapFormula lift pairMap)
    (W : StableModel) (f : ∀ n, C(BO n, BO (n + 1)))
    (hf : ∀ n, JointGeometry.BO.Specs.IsStabilization (f n)) :
    ThomSuspensionSquare W f := by
  intro n d
  let k := n + d
  obtain ⟨X, hX, _, _⟩ := W.normalized
  obtain ⟨s, hs, hCone⟩ := normalizedSuspension_of_prisms W (X n) (hX n) k
  refine ⟨s, hs, fun a => ?_⟩
  let u := W.thom n d (hPullback F₂ (TopCat.ofHom (f n)) d a)
  let v := degreeCast (thomStage (n + 1))
    (by omega : ((n + 1 : ℕ) : ℤ) + (d : ℤ) = ((k + 1 : ℕ) : ℤ)) (W.thom (n + 1) d a)
  let := pointPairToReduced_isIso (thomStage n) (k : ℤ)
  let := pointPairToReduced_isIso (thomStage (n + 1)) ((k + 1 : ℕ) : ℤ)
  obtain ⟨uRel, hu⟩ := (ConcreteCategory.bijective_of_isIso
    (pointPairToReduced (thomStage n) (k : ℤ))).surjective
    (degreeCast (thomStage n) (Nat.cast_add n d).symm u)
  obtain ⟨vRel, hv⟩ := (ConcreteCategory.bijective_of_isIso
    (pointPairToReduced (thomStage (n + 1)) ((k + 1 : ℕ) : ℤ))).surjective v
  have hTests := thomPrismTests atlas hLift hPair W n d (f n) (hf n) a uRel vRel hu hv
  have h := hCone (W.maps n) (universalDiskCollapse n)
    (universalDiskCollapse_homology_isIso W n k) uRel vRel hTests
  exact (congrArg s hu).symm.trans (h.trans
    (congrArg (fun b => pullback F₂ ((k + 1 : ℕ) : ℤ) (W.maps n) b) hv))

/-- Assemble the stable-stage model from the actual stable Thom classes
and the relative prism computation for the disk stabilization. -/
theorem stableStageModel_conditional
    (atlas : AtlasPrismProduct.Specs.evaluateStabilizedThomPrism_type)
    (maps : DiskGeometry.Specs.Expected.diskStabilizationMaps) :
    Specs.Expected.stableStageModel := by
  obtain ⟨lift, hLift, pairMap, hPair⟩ := maps
  exact stableStageModel_of_thomSuspension MOClasses.stableClasses
    (thomSuspensionSquare_of_prisms atlas hLift hPair)

end JointGeometry.MOCoalgebra

theorem _root_.«JointGeometry».«MOCoalgebra».«stableStageModel» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«Expected».«stableStageModel» :=
  @_root_.«JointGeometry».«MOCoalgebra».«stableStageModel_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«AtlasPrismProduct».«evaluateStabilizedThomPrism») (@_root_.«JointGeometry».«MOCoalgebra».«DiskGeometry».«diskStabilizationMaps»)
