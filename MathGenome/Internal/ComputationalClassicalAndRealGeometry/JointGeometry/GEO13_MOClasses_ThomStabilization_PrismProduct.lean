import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_ThomStabilization_PrismProduct
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeExternalProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass

noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct unitInterval
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.AlexanderWhitney (Diagonal productSpace productMap postSimplex)
open P202.ShuffleModel (shuffle shuffleComponent)
open P202Specs.ShuffleModel (shuffleGenerator castChains)
open P202Specs.RelativeFundamentalClass.PrismLift (quotientChain)
open P202Specs.RelativeFundamentalClass.PrismLiftGeneric (positiveInterval downProduct)
open P202.RelativeFundamentalClass.PrismLift (quotientChain_coordinates quotientChain_naturality
  cycleClass_congr cycleClass_map)
open P202.Homology.CoefficientExtension
open JointGeometry.ThomIso.Specs (F₂)
open JointGeometry.EulerBundle.Specs (realPair relativeProduct IsLineGenerator unitIntervalGeneratorMap)
open Geo0702.Cohomology.Spec (Relative relativeEval relativeExterior relativePullback productSubspaces)
open Top03Specs.HomologyCrossProduct

namespace JointGeometry.MOClasses.ThomStabilization.PrismProduct

open JointGeometry.MOClasses.ThomStabilization.PrismProduct.Specs
open private shuffle_project tensorMap_entry from
  MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct

set_option backward.isDefEq.respectTransparency false

private theorem extension_degree (P : Pair.{0}) (n : ℕ) :
    (ordinaryRelativeExtensionIso F₂ F₂ P).hom.f (n : ℤ) ≫
      ((nonnegative F₂ F₂ P).extendXIso (degreeEmbedding 0)
        (show (degreeEmbedding 0).f n = (n : ℤ) by simp [degreeEmbedding])).hom =
    (ordinaryDegreeIso F₂ F₂ P n).hom := by
  apply (cancel_epi ((projection (ordinaryFunctor F₂ F₂) P).f (n : ℤ))).mp
  rw [← Category.assoc, ← comp_f, ordinaryRelativeExtensionIso_projection]
  rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by simp [degreeEmbedding])]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (P202.RelativeSingularChains.ordinary_degree F₂ F₂ P n).symm

private theorem quotient_cycle_lowers (P : Pair.{0}) (n : ℕ)
    (c : Chains F₂ P.space n) {j : ℤ} (hj : (ComplexShape.down ℤ).next (n : ℤ) = j)
    (hc : (ordinary F₂ F₂ P).d (n : ℤ) j (quotientChain F₂ P n c) = 0) :
    ∃ a : (nonnegative F₂ F₂ P).cycles n,
      (nonnegative F₂ F₂ P).iCycles n a = (projection (chainFunctor F₂ F₂) P).f n c ∧
      (homologyIso F₂ P n).inv ((nonnegative F₂ F₂ P).homologyπ n a) =
        cycleClass (ordinary F₂ F₂ P) j hj (quotientChain F₂ P n c) hc := by
  let K := nonnegative F₂ F₂ P
  let C := ordinary F₂ F₂ P
  let e := degreeEmbedding 0
  have he : e.f n = (n : ℤ) := by simp [e, degreeEmbedding]
  let f := (ordinaryRelativeExtensionIso F₂ F₂ P).hom
  let v := C.cyclesMk (quotientChain F₂ P n c) j hj hc
  let w := cyclesMap f (n : ℤ) v
  let a := (K.extendCyclesIso e he).hom w
  refine ⟨a, ?_, ?_⟩
  · change ((K.extendCyclesIso e he).hom ≫ K.iCycles n) w = _
    rw [extendCyclesIso_hom_iCycles]
    change (cyclesMap f (n : ℤ) ≫ (K.extend e).iCycles (n : ℤ) ≫
      (K.extendXIso e he).hom) v = _
    rw [cyclesMap_i_assoc, ← Category.assoc, Category.assoc (C.iCycles _) _ _,
      extension_degree]
    change (ordinaryDegreeIso F₂ F₂ P n).hom (C.iCycles _ v) = _
    rw [show C.iCycles _ v = quotientChain F₂ P n c from C.i_cyclesMk ..,
      quotientChain_coordinates]
  · apply (ModuleCat.mono_iff_injective (homologyIso F₂ P n).hom).mp inferInstance
    change ((homologyIso F₂ P n).inv ≫ (homologyIso F₂ P n).hom) _ = _
    rw [Iso.inv_hom_id]
    change K.homologyπ n a = (homologyMap f (n : ℤ) ≫
      (K.extendHomologyIso e he).hom) (C.homologyπ _ v)
    change K.homologyπ n a = (C.homologyπ _ ≫ homologyMap f _ ≫
      (K.extendHomologyIso e he).hom) v
    rw [homologyπ_naturality_assoc]
    change K.homologyπ n a = ((K.extend e).homologyπ _ ≫
      (K.extendHomologyIso e he).hom) w
    rw [homologyπ_extendHomologyIso_hom]
    rfl

private theorem shuffle_entry (X Y : TopCat.{0}) (p q : ℕ)
    (c : Chains F₂ X p) (d : Chains F₂ Y q) :
    shuffle F₂ X Y (p + q) (tensorEntry F₂ (K := complex F₂ F₂ X) (L := complex F₂ F₂ Y) p q c d) =
      shuffleComponent F₂ X Y p q (c ⊗ₜ[F₂] d) := by
  classical
  unfold tensorEntry
  rw [P202.ShuffleModel.total_formula, Finset.sum_eq_single
    (⟨(p,q), rfl⟩ : Diagonal (p+q))]
  · simp [castChains]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

private theorem shuffle_quotient_class (P Q : Pair.{0}) (p q : ℕ)
    (c : Chains F₂ P.space p) (d : Chains F₂ Q.space q)
    {jp jq jz : ℤ} (hp : (ComplexShape.down ℤ).next (p : ℤ) = jp)
    (hq : (ComplexShape.down ℤ).next (q : ℤ) = jq)
    (ht : (ComplexShape.down ℤ).next ((p+q : ℕ) : ℤ) = jz)
    (hc : (ordinary F₂ F₂ P).d (p : ℤ) jp
      (quotientChain F₂ P p c) = 0)
    (hd : (ordinary F₂ F₂ Q).d (q : ℤ) jq
      (quotientChain F₂ Q q d) = 0)
    (hz : (ordinary F₂ F₂ (unionPair P Q)).d ((p + q : ℕ) : ℤ) jz
      (quotientChain F₂ (unionPair P Q) (p+q)
        (shuffle F₂ P.space Q.space (p+q) (tensorEntry F₂ (K := complex F₂ F₂ P.space)
          (L := complex F₂ F₂ Q.space) p q c d))) = 0) :
    homologyCrossProduct F₂ P Q p q
      (cycleClass (ordinary F₂ F₂ P) jp hp (quotientChain F₂ P p c) hc ⊗ₜ[F₂]
       cycleClass (ordinary F₂ F₂ Q) jq hq (quotientChain F₂ Q q d) hd) =
      cycleClass (ordinary F₂ F₂ (unionPair P Q)) jz ht
        (quotientChain F₂ (unionPair P Q) (p+q)
          (shuffle F₂ P.space Q.space (p+q) (tensorEntry F₂ (K := complex F₂ F₂ P.space)
          (L := complex F₂ F₂ Q.space) p q c d))) hz := by
  obtain ⟨e⟩ := (Top03.Products.relativeEZ F₂).1
  obtain ⟨a, ha, hca⟩ := quotient_cycle_lowers P p c hp hc
  obtain ⟨b, hb, hcb⟩ := quotient_cycle_lowers Q q d hq hd
  obtain ⟨z, hz', heval⟩ := Top03.Products.homologyCrossProduct_represents F₂ e P Q p q a b
  obtain ⟨z', hz'', hcz⟩ := quotient_cycle_lowers (unionPair P Q) (p+q)
    (shuffle F₂ P.space Q.space (p+q) (tensorEntry F₂ (K := complex F₂ F₂ P.space)
          (L := complex F₂ F₂ Q.space) p q c d)) ht hz
  have hzz : z = z' := by
    apply (ModuleCat.mono_iff_injective ((nonnegative F₂ F₂ (unionPair P Q)).iCycles (p+q))).mp
      inferInstance
    rw [hz', hz'', ha, hb]
    have h := congrArg (fun f => f.f (p+q) (tensorEntry F₂ (K := complex F₂ F₂ P.space)
          (L := complex F₂ F₂ Q.space) p q c d))
      (shuffle_project F₂ (Top03.Products.relativeEZ) e P Q)
    change (shuffleNonnegative F₂ e P Q).f (p+q)
      ((Top03Specs.TensorQuotient.tensorProjection F₂ P Q).f (p+q)
        (tensorEntry F₂ (K := complex F₂ F₂ P.space)
          (L := complex F₂ F₂ Q.space) p q c d)) = _ at h
    rw [tensorMap_entry] at h
    exact h
  rw [← hca, ← hcb, heval, hzz, hcz]

private abbrev LiftedInterval : TopCat.{0} := TopCat.of (ULift.{0} unitInterval)

private def reflectedLine : LiftedInterval ⟶ realPair.space :=
  TopCat.ofHom ⟨fun t => ULift.up (2 * (unitInterval.symm t.down : ℝ) - 1),
    continuous_uliftUp.comp
      ((continuous_const.mul
        (continuous_subtype_val.comp (unitInterval.symmHomeomorph.continuous.comp
          continuous_uliftDown))).sub continuous_const)⟩

private abbrev lineSimplex : Simplex realPair.space 1 :=
  postSimplex reflectedLine 1 positiveInterval

private theorem prism_image {P Q : Pair.{0}} (i : P ⟶ Q) (k : ℕ)
    (c : Chains F₂ P.space k) :
    (chainMap F₂ F₂ (reflectedPrismMap i).map).f (k+1)
      (P202Specs.RelativeFundamentalClass.PrismLiftGeneric.prismChain F₂ k c) =
    shuffle F₂ Q.space realPair.space (k+1)
      (tensorEntry F₂ (K := complex F₂ F₂ Q.space) (L := complex F₂ F₂ realPair.space)
        k 1 ((chainMap F₂ F₂ i.map).f k c) (Finsupp.single lineSimplex 1)) := by
  classical
  let L := LiftedInterval
  let f := (reflectedPrismMap i).map
  let s := P202.ShuffleBoundary.swapMap L P.space
  have hf : downProduct ≫ f = s ≫ productMap i.map reflectedLine := rfl
  change (chainMap F₂ F₂ f).f (k+1)
    ((chainMap F₂ F₂ downProduct).f (k+1)
      (shuffle F₂ L P.space (k+1) (Pi.single (⟨(1,k), by omega⟩ : Diagonal (k+1))
        (Finsupp.single positiveInterval 1 ⊗ₜ[F₂] c)))) = _
  have hcomp := congrArg (fun g => ((chainFunctor F₂ F₂).map g).f (k+1)) hf
  simp only [Functor.map_comp, comp_f] at hcomp
  change (((chainFunctor F₂ F₂).map downProduct).f (k+1) ≫
    ((chainFunctor F₂ F₂).map f).f (k+1)) _ = _
  rw [hcomp]
  change (chainMap F₂ F₂ (productMap i.map reflectedLine)).f (k+1)
    ((chainMap F₂ F₂ s).f (k+1)
      (shuffle F₂ L P.space (k+1) (Pi.single (⟨(1,k), by omega⟩ : Diagonal (k+1))
        (Finsupp.single positiveInterval 1 ⊗ₜ[F₂] c)))) = _
  have hentry : shuffle F₂ L P.space (k+1)
      (Pi.single (⟨(1,k), by omega⟩ : Diagonal (k+1))
        (Finsupp.single positiveInterval 1 ⊗ₜ[F₂] c)) =
      castChains F₂ (Nat.add_comm 1 k)
        (shuffleComponent F₂ L P.space 1 k (Finsupp.single positiveInterval 1 ⊗ₜ[F₂] c)) := by
    rw [P202.ShuffleModel.total_formula, Finset.sum_eq_single
      (⟨(1,k), Nat.add_comm 1 k⟩ : Diagonal (k+1))]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  rw [hentry, shuffle_entry]
  let left : Chains F₂ P.space k →ₗ[F₂] Chains F₂ (productSpace Q.space realPair.space) (k+1) :=
    ((chainMap F₂ F₂ (productMap i.map reflectedLine)).f (k+1)).hom ∘ₗ
      ((chainMap F₂ F₂ s).f (k+1)).hom ∘ₗ
      castChains F₂ (Nat.add_comm 1 k) ∘ₗ
      shuffleComponent F₂ L P.space 1 k ∘ₗ
      TensorProduct.mk F₂ _ _ (Finsupp.single positiveInterval 1)
  let right : Chains F₂ P.space k →ₗ[F₂] Chains F₂ (productSpace Q.space realPair.space) (k+1) :=
    shuffleComponent F₂ Q.space realPair.space k 1 ∘ₗ
      ((TensorProduct.mk F₂ _ _).flip (Finsupp.single lineSimplex 1)) ∘ₗ
      ((chainMap F₂ F₂ i.map).f k).hom
  suffices h : left = right from LinearMap.congr_fun h c
  apply (Finsupp.basisSingleOne : Module.Basis (Simplex P.space k) F₂ _).ext
  intro simplex
  change (chainMap F₂ F₂ (productMap i.map reflectedLine)).f (k+1)
    ((chainMap F₂ F₂ s).f (k+1)
      (castChains F₂ (Nat.add_comm 1 k)
        (shuffleComponent F₂ L P.space 1 k (Finsupp.single positiveInterval 1 ⊗ₜ[F₂]
          Finsupp.single simplex 1)))) =
    shuffleComponent F₂ Q.space realPair.space k 1
      ((chainMap F₂ F₂ i.map).f k (Finsupp.single simplex 1) ⊗ₜ[F₂] Finsupp.single lineSimplex 1)
  rw [P202.ShuffleModel.component_basis, P202.SingularChains.chainMap_single,
    P202.ShuffleModel.component_basis, P202.ShuffleBoundary.transpose_shuffleGenerator F₂ simplex positiveInterval]
  have hsign (x : Chains F₂ (productSpace Q.space realPair.space) (k+1)) : (-1 : ℤ)^(k*1) • x = x := by
    rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow]
    have hneg : ((-1 : ℤ) : F₂) = 1 := by decide
    rw [hneg, one_pow, one_smul]
  simp only [map_zsmul]
  rw [P202.ShuffleBoundary.chainMap_swapMap_twice, hsign]
  exact P202.ShuffleModel.generator_natural F₂ i.map reflectedLine simplex positiveInterval

open P202Specs.ThomClass (modelPair)
open Geo0702.ThomData.Spec (simplexClass)
open private simplexClass_map transportedSimplex modelBasisSimplex modelBasisSimplex_homologyIso
  simplexClassLinear simplexClassLinear_bijective
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

private def lineNegation : realPair.{0} ≅ realPair.{0} :=
  P202.GoodPairQuotient.pairIsoOfHomeomorph _ _
    (ContinuousLinearEquiv.neg ℝ : ULift.{0} ℝ ≃L[ℝ] ULift.{0} ℝ).toHomeomorph
    (fun x => by
      let t : ULift.{0} ℝ := x
      change t ≠ (0 : ULift.{0} ℝ) ↔ -t ≠ (0 : ULift.{0} ℝ)
      simp)

private def modelLineIso : modelPair.{0} 1 ≅ realPair.{0} :=
  P202.GoodPairQuotient.pairIsoOfHomeomorph _ _
    (Homeomorph.ulift.trans ((Homeomorph.funUnique (Fin 1) ℝ).trans Homeomorph.ulift.symm))
    (fun x => by
      change x.down ≠ 0 ↔ (ULift.up (x.down 0) : ULift ℝ) ≠ 0
      constructor
      · intro h he
        apply h
        funext j
        fin_cases j
        exact congrArg ULift.down he
      · intro h he
        apply h
        exact congrArg (fun v => ULift.up (v 0)) he)

private theorem lineHomology_nonzero_unique
    {x y : relativeHomology F₂ F₂ realPair.{0} 1} (hx : x ≠ 0) (hy : y ≠ 0) :
    x = y := by
  let b := Pi.basisFun ℝ (Fin 1)
  let H := relativeHomologyFunctor F₂ F₂ (1 : ℤ)
  have := modelBasisSimplex_homologyIso.{0} F₂ b (1 : ℤ)
  let e₁ := LinearEquiv.ofBijective (simplexClassLinear.{0} F₂ 1)
    (simplexClassLinear_bijective F₂ 1)
  let e₂ := LinearEquiv.ofBijective (H.map (modelBasisSimplex.{0} b)).hom
    (ConcreteCategory.bijective_of_isIso (H.map (modelBasisSimplex.{0} b)))
  let e₃ := (H.mapIso modelLineIso).toLinearEquiv
  let e := e₁.trans (e₂.trans e₃)
  have hu (z : relativeHomology F₂ F₂ realPair.{0} 1) (hz : z ≠ 0) : e.symm z = 1 := by
    have hn : e.symm z ≠ 0 := by
      intro he
      apply hz
      exact (e.apply_symm_apply z).symm.trans ((congrArg e he).trans (map_zero e))
    generalize e.symm z = r at hn ⊢
    fin_cases r <;> simp_all
  exact e.symm.injective ((hu _ hx).trans (hu _ hy).symm)

private theorem lineSimplex_eq :
    lineSimplex = transportedSimplex 1 (unitIntervalGeneratorMap ≫ lineNegation.hom) := by
  apply (simplexEquiv _ _).injective
  ext z
  change simplexEquiv _ _ (postSimplex reflectedLine _ positiveInterval) z =
    simplexEquiv _ _ (postSimplex (unitIntervalGeneratorMap ≫ lineNegation.hom).map _
      (P202.Homology.DiskBridge.simplexTransport Homeomorph.ulift.symm _
        (P202Specs.SpheresDisks.affineSimplex 1))) z
  simp only [postSimplex, P202.SingularChains.simplexEquiv_postcomp,
    positiveInterval, P202.Homology.DiskBridge.simplexTransport,
    P202Specs.SpheresDisks.affineSimplex, Equiv.trans_apply, Equiv.apply_symm_apply]
  change ULift.up (2 * (unitInterval.symm ⟨z.weights 1, z.weights_nonneg 1, z.weights_apply_le_one 1⟩ : ℝ) - 1) =
    ULift.up (-(z.weights 1 - z.weights 0))
  congr 1
  rw [unitInterval.coe_symm_eq]
  have hw := z.total
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hw
  change z.weights 0 + z.weights 1 = 1 at hw
  change 2 * (1 - z.weights 1) - 1 = -(z.weights 1 - z.weights 0)
  linarith

private def lineChain : Chains F₂ realPair.space 1 := Finsupp.single lineSimplex 1

private theorem line_normalization (l : Relative F₂ realPair.{0} 1) (hl : IsLineGenerator l) :
    ∃ h : (ordinary F₂ F₂ realPair).d 1 0 (quotientChain F₂ realPair 1 lineChain) = 0,
      relativeEval F₂ realPair 1 l
        (cycleClass (ordinary F₂ F₂ realPair) 0 (by simp)
          (quotientChain F₂ realPair 1 lineChain) h) = 1 := by
  let H := relativeHomologyFunctor F₂ F₂ (1 : ℤ)
  let z := H.map unitIntervalGeneratorMap (simplexClass F₂ 1)
  have hz : z ≠ 0 := by
    intro he
    have hh : relativeEval F₂ realPair 1 l z = 1 := hl
    rw [he, map_zero] at hh
    exact zero_ne_one hh
  have hn : H.map lineNegation.hom z ≠ 0 := by
    intro he
    apply hz
    exact (ConcreteCategory.bijective_of_isIso (H.map lineNegation.hom)).1
      (he.trans (map_zero (H.map lineNegation.hom).hom).symm)
  have hsame := lineHomology_nonzero_unique hn hz
  obtain ⟨hc, he⟩ := simplexClass_map F₂ 1 (unitIntervalGeneratorMap ≫ lineNegation.hom)
  have hq : P202Specs.CellularDegrees.relativeSimplexChain F₂ F₂ realPair 1
      (transportedSimplex 1 (unitIntervalGeneratorMap ≫ lineNegation.hom)) 1 =
      quotientChain F₂ realPair 1 lineChain := by
    rw [← lineSimplex_eq]
    apply (ModuleCat.mono_iff_injective (ordinaryDegreeIso F₂ F₂ realPair 1).hom).mp inferInstance
    rw [quotientChain_coordinates]
    change (((projection (ordinaryFunctor F₂ F₂) realPair).f (1 : ℤ)) ≫
      (ordinaryDegreeIso F₂ F₂ realPair 1).hom)
      ((ordinaryNonnegativeIso F₂ F₂ realPair.space 1).inv lineChain) = _
    have hdegree := congrArg
      (fun f : (ordinaryComplex F₂ F₂ realPair.space).X 1 ⟶
          (nonnegative F₂ F₂ realPair).X 1 =>
        f ((ordinaryNonnegativeIso F₂ F₂ realPair.space 1).inv lineChain))
      (P202.RelativeSingularChains.ordinary_degree F₂ F₂ realPair 1)
    exact hdegree.trans (by simp)
  have hc' : (ordinary F₂ F₂ realPair).d 1 0 (quotientChain F₂ realPair 1 lineChain) = 0 :=
    hq ▸ hc
  refine ⟨hc', ?_⟩
  have hm := (congrArg (fun f => f (simplexClass F₂ 1))
    (H.map_comp unitIntervalGeneratorMap lineNegation.hom))
  change H.map (unitIntervalGeneratorMap ≫ lineNegation.hom) (simplexClass F₂ 1) =
    H.map lineNegation.hom z at hm
  have he' := (cycleClass_congr (ordinary F₂ F₂ realPair) (by simp : (ComplexShape.down ℤ).next 1 = 0)
    _ _ hc hc' hq)
  exact (congrArg (relativeEval F₂ realPair 1 l)
    (he'.symm.trans (he.symm.trans (hm.trans hsame)))).trans hl

private theorem map_quotient_cycle {P Q : Pair.{0}} (f : P ⟶ Q) (n : ℕ) (c : Chains F₂ P.space n)
    {j : ℤ} (hj : (ComplexShape.down ℤ).next (n : ℤ) = j)
    (hc : (ordinary F₂ F₂ P).d (n : ℤ) j (quotientChain F₂ P n c) = 0) :
    ∃ hm : (ordinary F₂ F₂ Q).d (n : ℤ) j
        (quotientChain F₂ Q n ((chainMap F₂ F₂ f.map).f n c)) = 0,
      (relativeHomologyFunctor F₂ F₂ (n : ℤ)).map f
        (cycleClass (ordinary F₂ F₂ P) j hj (quotientChain F₂ P n c) hc) =
      cycleClass (ordinary F₂ F₂ Q) j hj
        (quotientChain F₂ Q n ((chainMap F₂ F₂ f.map).f n c)) hm := by
  let g := relativeMap (ordinaryFunctor F₂ F₂) f
  have he := quotientChain_naturality f n c
  have h₁ : (ordinary F₂ F₂ Q).d (n : ℤ) j (g.f (n : ℤ) (quotientChain F₂ P n c)) = 0 := by
    change (g.f (n : ℤ) ≫ (ordinary F₂ F₂ Q).d (n : ℤ) j) (quotientChain F₂ P n c) = 0
    rw [g.comm, ModuleCat.comp_apply, hc, map_zero]
  have h₂ := he ▸ h₁
  exact ⟨h₂, (cycleClass_map g hj _ hc).trans
    (cycleClass_congr _ hj _ _ h₁ h₂ he)⟩

theorem evaluateOnReflectedPrism : Specs.evaluateOnReflectedPrism_type := by
  intro P Q i hQ k a l hl c hc hp
  obtain ⟨hd, heval⟩ := line_normalization l hl
  obtain ⟨hc', hi⟩ := map_quotient_cycle i k c rfl hc
  obtain ⟨hp', hj⟩ := map_quotient_cycle (reflectedPrismMap i) (k+1)
    (P202Specs.RelativeFundamentalClass.PrismLiftGeneric.prismChain F₂ k c)
    (by simp) hp
  let U := unionPair Q realPair
  let c' := (chainMap F₂ F₂ i.map).f k c
  let w := shuffle F₂ Q.space realPair.space (k+1)
    (tensorEntry F₂ (K := complex F₂ F₂ Q.space) (L := complex F₂ F₂ realPair.space)
      k 1 c' lineChain)
  have hchain : (chainMap F₂ F₂ (reflectedPrismMap i).map).f (k+1)
      (P202Specs.RelativeFundamentalClass.PrismLiftGeneric.prismChain F₂ k c) = w :=
    prism_image i k c
  have hp'' : (ordinary F₂ F₂ U).d ((k+1 : ℕ) : ℤ) (k : ℤ)
      (quotientChain F₂ U (k+1) w) = 0 := hchain ▸ hp'
  have hj' := hj.trans (cycleClass_congr (ordinary F₂ F₂ U)
    (by simp : (ComplexShape.down ℤ).next ((k+1 : ℕ) : ℤ) = (k : ℤ))
    _ _ hp' hp'' (congrArg (quotientChain F₂ U (k+1)) hchain))
  let x := cycleClass (ordinary F₂ F₂ Q) _ rfl (quotientChain F₂ Q k c') hc'
  let y := cycleClass (ordinary F₂ F₂ realPair) 0 (by simp)
    (quotientChain F₂ realPair 1 lineChain) hd
  have hw : homologyCrossProduct F₂ Q realPair k 1 (x ⊗ₜ[F₂] y) =
      cycleClass (ordinary F₂ F₂ U) (k : ℤ) (by simp) (quotientChain F₂ U (k+1) w) hp'' :=
    shuffle_quotient_class Q realPair k 1 c' lineChain rfl (by simp) (by simp) hc' hd hp''
  have hreal : IsOpen realPair.{0}.subspace :=
    isOpen_ne_fun continuous_id (continuous_const (y := (0 : ULift ℝ)))
  have he := Top03.Products.relativeExternalProducts.pairing.matching F₂ Q realPair
    hQ hreal k 1 a l x y
  change relativeEval F₂ U ((k+1 : ℕ) : ℤ)
    (relativeExterior F₂ relativeProduct (productOpen Q hQ) k 1 a l)
      (homologyCrossProduct F₂ Q realPair k 1 (x ⊗ₜ[F₂] y)) =
    relativeEval F₂ Q (k : ℤ) a x * relativeEval F₂ realPair 1 l y at he
  rw [show relativeEval F₂ realPair 1 l y = 1 from heval, mul_one] at he
  exact (congrArg (relativeEval F₂ U ((k+1 : ℕ) : ℤ)
    (relativeExterior F₂ relativeProduct (productOpen Q hQ) k 1 a l))
    (hj'.trans hw.symm)).trans (he.trans (congrArg (relativeEval F₂ Q (k : ℤ) a) hi.symm))

end JointGeometry.MOClasses.ThomStabilization.PrismProduct
