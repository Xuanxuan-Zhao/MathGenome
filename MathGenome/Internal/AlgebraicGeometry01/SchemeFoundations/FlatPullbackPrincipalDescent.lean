import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackPrincipalDescent
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackLocalLengths
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.TensorProduct.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

set_option linter.style.haveILetI false

universe u

namespace SchemeFoundations.FlatPullbackPrincipalDescent

open ChowCycleSpecs Specs.SchemeFoundations.FlatPullbackPrincipalDescent
open Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)
open FlatCycleFunctoriality
open FlatPullbackLocalLengthSpecs

noncomputable section

open private pointDim_closedImmersion eq_of_generic_specializes
  mem_genericPoints_of_specializes flat_generalizing pointDim_add_fiber
  residueFieldMap_bijective pointDim_residue_trdeg from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private genericPointsIn_range from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private chartIdealStalk_comap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality
open private quotientLength_of_surjective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackLocalLengths

private theorem reducedClosure_genericImage {W : Scheme.{u}} (w : W)
    [IsIntegral (reducedClosure w)] :
    reducedClosureι w (genericPoint (reducedClosure w)) = w := by
  let i := reducedClosureι w
  have hw : IsGenericPoint (i (genericPoint (reducedClosure w))) (closure ({w} : Set W)) := by
    change closure ({i (genericPoint (reducedClosure w))} : Set W) = closure {w}
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq, genericPoint_closure,
      Set.image_univ]
    exact (reducedClosureIdeal w).range_subschemeι.trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  exact hw.eq rfl

private theorem reducedComponentDominant {W Z : Scheme.{u}} [IsIntegral Z]
    (q : W ⟶ Z) [Flat q] (w : W) (hw : w ∈ genericPoints W) :
    IsDominant (reducedClosureι w ≫ q) := by
  letI := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral w
  have hq : q w = genericPoint Z := by
    have h := genericMapsToGeneric q (flat_generalizing q) w hw
    rw [genericPoints_eq_singleton] at h
    exact h
  rw [isDominant_iff, denseRange_iff_closure_range, ← Set.univ_subset_iff]
  rw [← genericPoint_closure Z]
  apply closure_mono
  intro z hz
  have he : z = genericPoint Z := hz
  subst z
  exact ⟨genericPoint (reducedClosure w), by
    rw [Scheme.Hom.comp_apply, reducedClosure_genericImage w, hq]⟩

open DivisorSpecs in
private def componentPrincipalCycle {W Z X : Scheme.{u}} [IsNoetherian X] [IsIntegral Z]
    (i : W ⟶ X) [IsClosedImmersion i] (q : W ⟶ Z) [Flat q] (r : ℤ)
    (a : Z.functionFieldˣ) (w : genericPoints W) : Cycles X r := by
  letI := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral w.1
  let c := reducedClosureι w.1 ≫ i
  let g := reducedClosureι w.1 ≫ q
  letI := reducedComponentDominant q w.1 w.2
  letI := LocallyOfFiniteType.isLocallyNoetherian c
  let b := Units.map (functionFieldPullback g).toMonoidHom a
  exact principalImage r c
    (SchemeFoundations.CartierAndWeilDivisors.principalWeil _ (Additive.ofMul b))

private theorem componentPrincipalCycle_mem {W Z X : Scheme.{u}} [IsNoetherian X] [IsIntegral Z]
    (i : W ⟶ X) [IsClosedImmersion i] (q : W ⟶ Z) [Flat q] (r : ℤ)
    (a : Z.functionFieldˣ) (w : genericPoints W)
    (hw : HasDimension (pointDim w.1) (r + 1)) :
    componentPrincipalCycle i q r a w ∈ RationalEquivalence X r := by
  letI := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral w.1
  unfold componentPrincipalCycle
  have hdim : HasDimension (topologicalKrullDim (reducedClosure w.1)) (r + 1) := by
    rwa [SchemeFoundations.ChowCycleGroups.reducedClosureDimension]
  exact SchemeFoundations.ChowCycleGroups.principalWeil_mem_rationalEquivalence _ r hdim _

private theorem weightedComponentPrincipalCycle_mem {W Z X : Scheme.{u}}
    [IsNoetherian X] [IsIntegral Z] (i : W ⟶ X) [IsClosedImmersion i]
    (q : W ⟶ Z) [Flat q] (r : ℤ) (a : Z.functionFieldˣ)
    (s : Finset (genericPoints W))
    (h : ∀ w ∈ s, HasDimension (pointDim w.1) (r + 1)) :
    (∑ w ∈ s, ((Module.length (W.presheaf.stalk w.1)
      (W.presheaf.stalk w.1)).toNat : ℤ) • componentPrincipalCycle i q r a w) ∈
      RationalEquivalence X r := by
  apply (RationalEquivalence X r).sum_mem
  intro w hw
  exact (RationalEquivalence X r).zsmul_mem
    (componentPrincipalCycle_mem i q r a w (h w hw)) _

private theorem componentDimension {k : Type u} [Field k] {W Z : Scheme.{u}}
    [IsIntegral Z] (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (q : W ⟶ Z) [Flat q] [LocallyOfFiniteType q] [QuasiCompact q]
    (e : ℕ) (hq : PureRelativeDimension q e)
    (r : ℤ) (hdim : HasDimension (topologicalKrullDim Z) (r + 1))
    (w : genericPoints W) : HasDimension (pointDim w.1) ((r + (e : ℤ)) + 1) := by
  have hy := genericMapsToGeneric q (flat_generalizing q) w.1 w.2
  have hZ : pointDim (q w.1) = ((r + 1).toNat : WithBot ℕ∞) := by
    rw [genericPoints_eq_singleton] at hy
    change q w.1 = genericPoint Z at hy
    rw [hy, pointDim, genericPoint_closure]
    exact ((Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq _).trans hdim.2
  have hW := pointDim_add_fiber p q w.1 hZ
    (hq (q w.1) (q.asFiber w.1) (asFiber_generic q w.1 w.2))
  refine ⟨by have := hdim.1; omega, hW.trans ?_⟩
  congr 1
  have := hdim.1
  omega

private def PrincipalComponentComparison : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z]
      (r : ℤ), HasDimension (topologicalKrullDim Z) (r + 1) →
      letI := LocallyOfFiniteType.isLocallyNoetherian i
      ∀ (a : Z.functionFieldˣ) (s : Finset (genericPoints ↥(Limits.pullback f i : Scheme.{u}))),
        (∀ w, w ∈ s) →
        flatPull f r e he (principalImage r i
          (SchemeFoundations.CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a))) =
        ∑ w ∈ s, ((Module.length ((Limits.pullback f i).presheaf.stalk w.1)
          ((Limits.pullback f i).presheaf.stalk w.1)).toNat : ℤ) •
          componentPrincipalCycle (pullback.fst f i) (pullback.snd f i) (r + (e : ℤ)) a w

open DivisorSpecs in
private theorem principalPullback_of_componentFormula
    (comparison : PrincipalComponentComparison.{u}) : principalPullbackType.{u} := by
  classical
  intro k _ X Y p _ _ f _ _ _ e he Z i _ _ r hdim D hD
  letI := noetherianSource p
  letI := noetherianSource f
  letI := noetherianSource i
  let W := Limits.pullback f i
  let j := pullback.fst f i
  let q := pullback.snd f i
  letI : IsNoetherian W := noetherianSource j
  have hfinite := genericPoints.finite (α := W) NoetherianSpace.finite_irreducibleComponents
  letI : Fintype (genericPoints W) := hfinite.fintype
  obtain ⟨a, ha⟩ := hD
  have hD' : D = SchemeFoundations.CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a) :=
    Subtype.ext (by ext z; exact ha z)
  rw [hD', comparison p f e he i r hdim a Finset.univ (fun w ↦ Finset.mem_univ w)]
  apply weightedComponentPrincipalCycle_mem j q (r + (e : ℤ)) a
  intro w _
  have hq := pureRelativeDimension_of_preimmersion_baseChange
    (IsPullback.of_hasPullback f i) e he
  exact componentDimension (i ≫ p) q e hq r hdim w

/-- The local contribution of a numerator or denominator after flat base change. -/
private theorem flatPrincipalQuotientLength {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] (a : A) :
    Module.length B (B ⧸ Ideal.span {algebraMap A B a}) =
      Module.length A (A ⧸ Ideal.span {a}) *
        Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
  have he := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
    (Ideal.span {a})).toLinearEquiv.length_eq
  rw [Ideal.map_span, Set.image_singleton] at he
  exact he.trans (IsLocalRing.length_baseChange A B (A ⧸ Ideal.span {a}))

private theorem flatPullSingle_zero_of_image_ne {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] (r : ℤ) (e : ℕ) (he : PureRelativeDimension f e)
    (y : CyclePoint Y r) (x : CyclePoint X (r + (e : ℤ))) (hx : f x.1 ≠ y.1) :
    flatPull f r e he (Finsupp.single y 1) x = 0 := by
  classical
  rw [SchemeFoundations.ChowCycleGroups.flatPullSingle]
  let j := (inverseImageClosure f y.1).subschemeι
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule j))) then
    ((Module.length _ (ModuleStalk (closedModule j) x.1)).toNat : ℤ) else 0) = 0
  rw [SchemeFoundations.ChowCycleGroups.closedModuleSupport,
    j.isClosedEmbedding.isClosed_range.closure_eq, genericPointsIn_range]
  refine ite_eq_right (fun h ↦ ?_)
  obtain ⟨w, hw, hwx⟩ := h
  exact hx (hwx ▸ inverseImageDominates f y.1 w hw)

open Classical in
private theorem flatPull_apply {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] (r : ℤ) (e : ℕ) (he : PureRelativeDimension f e)
    (c : Cycles Y r) (x : CyclePoint X (r + (e : ℤ))) :
    flatPull f r e he c x =
      if h : HasDimension (pointDim (f x.1)) r then
        c ⟨f x.1, h⟩ * flatPull f r e he (Finsupp.single ⟨f x.1, h⟩ 1) x
      else 0 := by
  classical
  have hformula : flatPull f r e he c x = ∑ y ∈ c.support,
      c y * flatPull f r e he (Finsupp.single y 1) x := by
    conv_lhs => rw [show c = c.sum (fun y m ↦ m • Finsupp.single y 1) from by
      simp only [Finsupp.smul_single_one, Finsupp.sum_single]]
    simp only [Finsupp.sum, map_sum, map_zsmul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]
  rw [hformula]
  by_cases h : HasDimension (pointDim (f x.1)) r
  · rw [dite_eq_left h]
    let y : CyclePoint Y r := ⟨f x.1, h⟩
    apply Finset.sum_eq_single y
    · intro z _ hz
      rw [flatPullSingle_zero_of_image_ne f r e he z x
        (fun hz' ↦ hz (Subtype.ext hz'.symm)), mul_zero]
    · intro hy
      rw [Finsupp.notMem_support_iff.mp hy, zero_mul]
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro y _
    rw [flatPullSingle_zero_of_image_ne f r e he y x (fun hy ↦ h (hy ▸ y.2)), mul_zero]

open DivisorSpecs in
private theorem principalImage_apply {Z X : Scheme.{u}} [CompactSpace X]
    (i : Z ⟶ X) [IsClosedImmersion i] (r : ℤ) (D : WeilDiv Z)
    (z : Z) (h : HasDimension (pointDim (i z)) r) :
    principalImage r i D ⟨i z, h⟩ = weilCoefficient D z := by
  classical
  simp only [principalImage, cutCycle_apply, AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  have hz : i ⁻¹' ({i z} : Set X) = {z} := by
    ext w
    exact i.isEmbedding.injective.eq_iff
  rw [hz, finsum_mem_singleton]
  have hd : i.residueDegree z = 1 := by
    let R := X.residueField (i z)
    let S := Z.residueField z
    letI : Algebra R S := (i.residueFieldMap z).hom.toAlgebra
    let E : R ≃ₗ[R] S :=
      LinearEquiv.ofBijective (Algebra.linearMap R S) (residueFieldMap_bijective i z)
    exact E.finrank_eq.symm.trans (CommSemiring.finrank_self _)
  change D.val z * (AlgebraicCycle.mapCoeff i pointDim pointDim z : ℤ) = D.val z
  rw [AlgebraicCycle.mapCoeff, ite_eq_left (pointDim_closedImmersion i z).symm, hd,
    Nat.cast_one, mul_one]

open DivisorSpecs in
private theorem principalImage_zero_off_range {Z X : Scheme.{u}} [CompactSpace X]
    (i : Z ⟶ X) [IsClosedImmersion i] (r : ℤ) (D : WeilDiv Z)
    (x : CyclePoint X r) (hx : x.1 ∉ Set.range i) :
    principalImage r i D x = 0 := by
  classical
  simp only [principalImage, cutCycle_apply, AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  have h : i ⁻¹' ({x.1} : Set X) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hx ⟨z, hz⟩
  rw [h, finsum_mem_empty]

open Specs.SchemeFoundations.ClosedSubschemes (idealStalk)

private theorem ker_stalkMap_eq_idealStalk {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (z : Z) :
    RingHom.ker (i.stalkMap z).hom = idealStalk i.ker (i z) := by
  obtain ⟨e, he⟩ := SchemeFoundations.ClosedSubschemes.structure_stalk_quotient i (i z)
  let g := TopCat.Presheaf.stalkPushforward CommRingCat i.base Z.presheaf z
  haveI : IsIso g :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _
      i.isClosedEmbedding.isInducing Z.presheaf z
  have hc : i.stalkMap z = CommRingCat.ofHom (Ideal.Quotient.mk _) ≫ e.hom ≫ g := by
    calc
      _ = _ ≫ g := rfl
      _ = (CommRingCat.ofHom (Ideal.Quotient.mk _) ≫ e.hom) ≫ g :=
        congrArg (· ≫ g) he.symm
      _ = _ := Category.assoc _ _ _
  ext a
  change i.stalkMap z a = 0 ↔ _
  rw [hc]
  change g (e.hom (Ideal.Quotient.mk _ a)) = 0 ↔ _
  have hinj := (ConcreteCategory.bijective_of_isIso g).injective.comp
    (ConcreteCategory.bijective_of_isIso e.hom).injective
  have hz : g (e.hom 0) = 0 := by
    exact (congrArg g (map_zero e.hom.hom)).trans (map_zero g.hom)
  exact ⟨fun h ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hinj (h.trans hz.symm)),
    fun h ↦ (congrArg (fun a ↦ g (e.hom a)) (Ideal.Quotient.eq_zero_iff_mem.mpr h)).trans hz⟩

private theorem cartesian_closed_immersion_ideal {W X Z Y : Scheme.{u}}
    {j : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y} [IsClosedImmersion i]
    (sq : IsPullback j q f i) (x : X) (U : Y.affineOpens) (hx : f x ∈ U.1) :
    idealStalk j.ker x = (idealStalk i.ker (f x)).map (f.stalkMap x).hom := by
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (U := f ⁻¹ᵁ U.1) (x := x) hx
  have hker : j.ker = i.ker.comap f := by
    rw [← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  rw [hker, CartierRestrictionStalks.idealStalk_eq_chart _ ⟨V, hV⟩ ⟨x, hxV⟩,
    CartierRestrictionStalks.idealStalk_eq_chart _ U ⟨f x, hx⟩]
  exact chartIdealStalk_comap i.ker f U ⟨V, hV⟩ hVU ⟨x, hxV⟩

private theorem generic_of_maximal_pointDim {W : Scheme.{u}} {n : ℕ}
    (h : ∀ z ∈ genericPoints W, pointDim z = (n : WithBot ℕ∞))
    (w : W) (hw : pointDim w = (n : WithBot ℕ∞)) :
    w ∈ genericPoints W := by
  let C : irreducibleComponents W :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents _⟩
  let η := genericPoints.ofComponent C
  have hη : η.1 ⤳ w :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  by_cases he : w = η.1
  · exact he ▸ η.2
  · have hs := CartierCycleLocality.pointDim_step hη he
    rw [hw, h η.1 η.2] at hs
    norm_cast at hs
    omega

private theorem comap_isPullback {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    IsPullback (I.comap f).subschemeι ((I.comapIso f).hom ≫ pullback.snd f I.subschemeι)
      f I.subschemeι := by
  refine (IsPullback.of_hasPullback f I.subschemeι).of_iso' (I.comapIso f)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ (by simp) (by simp) (by simp)
  exact (I.comapIso_hom_fst f).trans (Category.comp_id _).symm

private theorem length_closed_stalk_ideal {W V : Scheme.{u}}
    (i : W ⟶ V) [IsClosedImmersion i] (w : W) :
    Module.length (W.presheaf.stalk w) (W.presheaf.stalk w) =
      Module.length (V.presheaf.stalk (i w))
        ((V.presheaf.stalk (i w)) ⧸ idealStalk i.ker (i w)) := by
  letI : Algebra (V.presheaf.stalk (i w)) (W.presheaf.stalk w) := (i.stalkMap w).hom.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective
    (f := Algebra.ofId (V.presheaf.stalk (i w)) (W.presheaf.stalk w)) (i.stalkMap_surjective w)
  have h := e.toLinearEquiv.length_eq
  change Module.length (V.presheaf.stalk (i w))
    ((V.presheaf.stalk (i w)) ⧸ RingHom.ker (i.stalkMap w).hom) = _ at h
  rw [ker_stalkMap_eq_idealStalk i w] at h
  exact (Module.length_eq_of_surjective (i.stalkMap_surjective w)).symm.trans h.symm

private theorem reducedClosure_idealStalk_generic {Y : Scheme.{u}} (y : Y) :
    idealStalk (reducedClosureIdeal y) y = IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
  let I := reducedClosureIdeal y
  let j := I.subschemeι
  letI := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral y
  let z := genericPoint (reducedClosure y)
  have hz := reducedClosure_genericImage y
  have h := ker_stalkMap_eq_idealStalk j z
  change RingHom.ker (j.stalkMap z).hom = idealStalk I.subschemeι.ker (j z) at h
  rw [I.ker_subschemeι] at h
  have h' : RingHom.ker (j.stalkMap z).hom = IsLocalRing.maximalIdeal (Y.presheaf.stalk (j z)) :=
    @IsLocalRing.ker_eq_maximalIdeal (Y.presheaf.stalk (j z)) (reducedClosure y).functionField
      _ _ _ (j.stalkMap z).hom (j.stalkMap_surjective z)
  have hh := h.symm.trans h'
  change idealStalk I (reducedClosureι y z) = _ at hh
  rw [show reducedClosureι y z = y from hz] at hh
  exact hh

private theorem flatPullSingle_fiberLength {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e) (r : ℤ) (y : CyclePoint Y r)
    (x : X) (hx : HasDimension (pointDim x) (r + (e : ℤ))) (hxy : f x = y.1) :
    letI := noetherianSource p
    letI := noetherianSource f
    flatPull f r e he (Finsupp.single y 1) ⟨x, hx⟩ =
      ((Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x) ⧸
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)).toNat : ℤ) := by
  letI := noetherianSource p
  letI := noetherianSource f
  let I := reducedClosureIdeal y.1
  let j := (I.comap f).subschemeι
  have hr : x ∈ Set.range j := by
    rw [(I.comap f).range_subschemeι]
    change x ∈ (I.comap f).support
    rw [Scheme.IdealSheafData.support_comap]
    change f x ∈ I.support
    rw [hxy]
    exact subset_closure rfl
  obtain ⟨z, rfl⟩ := hr
  have hz : z ∈ genericPoints (I.comap f).subscheme := by
    apply generic_of_maximal_pointDim
    · intro w hw
      exact (SchemeFoundations.ChowCycleGroups.flatInverseImagePure p f e he r y w hw).2
    · exact (pointDim_closedImmersion j z).symm.trans hx.2
  obtain ⟨_, hd, hc⟩ := inverseImageMultiplicity p f e he r y z hz
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f (j z)) (by simp)
  have hmap := cartesian_closed_immersion_ideal (comap_isPullback I f) (j z) ⟨U, hU⟩ hxU
  have hI : idealStalk I.subschemeι.ker (f (j z)) =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk (f (j z))) := by
    rw [I.ker_subschemeι, hxy]
    exact reducedClosure_idealStalk_generic y.1
  rw [hc, length_closed_stalk_ideal j z, hmap, hI]

attribute [local instance] specializationOrder in
private theorem coheight_one_of_dimension {k : Type u} [Field k]
    {Z : Scheme.{u}} [IsIntegral Z] (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (r : ℤ) (hZ : HasDimension (topologicalKrullDim Z) (r + 1)) (z : Z)
    (hz : HasDimension (pointDim z) r) :
    Order.coheight z = 1 := by
  obtain ⟨d, h, t, hd, hh, ht, hsum⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k Z p z
  obtain ⟨n, hn, ht'⟩ := pointDim_residue_trdeg p z
  have hd' : d = (r + 1).toNat := by exact_mod_cast hd.symm.trans hZ.2
  have hn' : n = r.toNat := by exact_mod_cast hn.symm.trans hz.2
  have htn : n = t := by exact_mod_cast ht'.symm.trans ht
  have h1 : h = 1 := by have := hz.1; omega
  rw [ringKrullDim_stalk_eq_coheight, h1] at hh
  exact_mod_cast hh

open DivisorSpecs in
private theorem flatPrincipal_apply_over {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e) (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z]
    (r : ℤ) (x : CyclePoint X (r + (e : ℤ))) (z : Z) (hxz : f x.1 = i z)
    (hz : HasDimension (pointDim z) r) :
    letI := noetherianSource p
    letI := noetherianSource f
    letI := LocallyOfFiniteType.isLocallyNoetherian i
    ∀ a : Z.functionFieldˣ,
      flatPull f r e he (principalImage r i
        (SchemeFoundations.CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a))) x =
        Scheme.ord a.val z * ((Module.length (X.presheaf.stalk x.1)
          ((X.presheaf.stalk x.1) ⧸ (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x.1))).map
            (f.stalkMap x.1).hom)).toNat : ℤ) := by
  letI := noetherianSource p
  letI := noetherianSource f
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  intro a
  let D := SchemeFoundations.CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a)
  have hi : HasDimension (pointDim (i z)) r := by
    rwa [show pointDim (i z) = pointDim z from pointDim_closedImmersion i z]
  have hf : HasDimension (pointDim (f x.1)) r := hxz.symm ▸ hi
  have hy : (⟨f x.1, hf⟩ : CyclePoint Y r) = ⟨i z, hi⟩ := Subtype.ext hxz
  rw [flatPull_apply, dite_eq_left hf, hy,
    flatPullSingle_fiberLength p f e he r _ x.1 x.2 hxz,
    principalImage_apply i r D z hi]
  rfl

open DivisorSpecs in
private theorem flatPrincipal_zero_off_range {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e) (i : Z ⟶ Y) [IsClosedImmersion i]
    (r : ℤ) (x : CyclePoint X (r + (e : ℤ))) (hxz : f x.1 ∉ Set.range i) :
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ D : WeilDiv Z, flatPull f r e he (principalImage r i D) x = 0 := by
  letI := noetherianSource p
  letI := noetherianSource f
  intro D
  rw [flatPull_apply]
  split
  · rw [principalImage_zero_off_range i r D _ hxz, zero_mul]
  · rfl

private theorem flatDifferenceOfQuotientLengths {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] (a b : A) :
    ((Module.length B (B ⧸ Ideal.span {algebraMap A B a})).toNat : ℤ) -
      ((Module.length B (B ⧸ Ideal.span {algebraMap A B b})).toNat : ℤ) =
      (((Module.length A (A ⧸ Ideal.span {a})).toNat : ℤ) -
        ((Module.length A (A ⧸ Ideal.span {b})).toNat : ℤ)) *
        ((Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))).toNat : ℤ) := by
  rw [flatPrincipalQuotientLength a, flatPrincipalQuotientLength b, ENat.toNat_mul,
    ENat.toNat_mul, Nat.cast_mul, Nat.cast_mul, sub_mul]

private theorem componentPrincipalCycle_zero_off_range {W Z X : Scheme.{u}}
    [IsNoetherian X] [IsIntegral Z] (i : W ⟶ X) [IsClosedImmersion i]
    (q : W ⟶ Z) [Flat q] (r : ℤ) (a : Z.functionFieldˣ)
    (w : genericPoints W) (x : CyclePoint X r) (hx : x.1 ∉ Set.range i) :
    componentPrincipalCycle i q r a w x = 0 := by
  unfold componentPrincipalCycle
  apply principalImage_zero_off_range
  rintro ⟨z, hz⟩
  exact hx ⟨reducedClosureι w.1 z, hz⟩

open DivisorSpecs in
private theorem flatPrincipal_zero_over_generic {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e) (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z]
    (r : ℤ) (hZ : HasDimension (topologicalKrullDim Z) (r + 1)) (x : CyclePoint X (r + (e : ℤ)))
    (hxz : f x.1 = i (genericPoint Z)) :
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ D : WeilDiv Z, flatPull f r e he (principalImage r i D) x = 0 := by
  letI := noetherianSource p
  letI := noetherianSource f
  intro D
  have hdim : pointDim (f x.1) = topologicalKrullDim Z := by
    rw [hxz, show pointDim (i (genericPoint Z)) = pointDim (genericPoint Z) from
      pointDim_closedImmersion i _]
    unfold pointDim
    rw [genericPoint_closure]
    exact (Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq _
  have h : ¬ HasDimension (pointDim (f x.1)) r := by
    intro hr
    have H : (r + 1).toNat = r.toNat := by exact_mod_cast hZ.2.symm.trans (hdim.symm.trans hr.2)
    have := hr.1
    omega
  rw [flatPull_apply, dite_eq_right h]

open private functionFieldPullback_stalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

attribute [local instance] specializationOrder in
private theorem order_zero_of_stalk_unit {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) (a : X.presheaf.stalk x) (ha : IsUnit a) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x = 0 := by
  by_cases hx : Order.coheight x = 1
  · haveI : Ring.KrullDimLE 1 (X.presheaf.stalk x) :=
      krullDimLE_of_coheight_le hx.le
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    change Multiplicative.toAdd
      ((Ring.ordFrac (X.presheaf.stalk x) (algebraMap (X.presheaf.stalk x) X.functionField a)).unzeroD 1) = 0
    rw [Ring.ordFrac_of_isUnit ha]
    rfl
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

private theorem stalk_unit_over_generic {Z : Scheme.{u}} [IsIntegral Z]
    (z : Z) (hz : z = genericPoint Z) (a : Z.functionFieldˣ) :
    ∃ b : (Z.presheaf.stalk z)ˣ,
      algebraMap (Z.presheaf.stalk z) Z.functionField (b : Z.presheaf.stalk z) = (a : Z.functionField) := by
  subst z
  refine ⟨a, ?_⟩
  change Z.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint Z)) a.val = a.val
  exact ConcreteCategory.congr_hom (Z.presheaf.stalkSpecializes_refl _) a.val

open DivisorSpecs in
private theorem order_pullback_zero_over_generic {W Z : Scheme.{u}} [IsIntegral W] [IsIntegral Z]
    [IsLocallyNoetherian W] (q : W ⟶ Z) [IsDominant q] (w : W)
    (hw : q w = genericPoint Z) (a : Z.functionFieldˣ) :
    Scheme.ord (functionFieldPullback q a.val) w = 0 := by
  obtain ⟨b, hb⟩ := stalk_unit_over_generic (q w) hw a
  rw [← hb, functionFieldPullback_stalk]
  exact order_zero_of_stalk_unit w _ (b.isUnit.map (q.stalkMap w).hom)

open DivisorSpecs in
private theorem componentPrincipalCycle_zero_over_generic {W Z X : Scheme.{u}}
    [IsNoetherian X] [IsIntegral Z] (i : W ⟶ X) [IsClosedImmersion i]
    (q : W ⟶ Z) [Flat q] (r : ℤ) (a : Z.functionFieldˣ)
    (w : genericPoints W) (x : W) (hx : q x = genericPoint Z)
    (hi : HasDimension (pointDim (i x)) r) :
    componentPrincipalCycle i q r a w ⟨i x, hi⟩ = 0 := by
  classical
  letI := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral w.1
  let c := reducedClosureι w.1 ≫ i
  let g := reducedClosureι w.1 ≫ q
  letI := reducedComponentDominant q w.1 w.2
  letI := LocallyOfFiniteType.isLocallyNoetherian c
  let D := SchemeFoundations.CartierAndWeilDivisors.principalWeil (reducedClosure w.1)
    (Additive.ofMul (Units.map (functionFieldPullback g).toMonoidHom a))
  change principalImage r c D ⟨i x, hi⟩ = 0
  by_cases h : i x ∈ Set.range c
  · obtain ⟨z, hz⟩ := h
    have he : (⟨i x, hi⟩ : CyclePoint X r) = ⟨c z, hz.symm ▸ hi⟩ := Subtype.ext hz.symm
    rw [he, principalImage_apply]
    have hz' : g z = genericPoint Z := by
      change i (reducedClosureι w.1 z) = i x at hz
      change q (reducedClosureι w.1 z) = genericPoint Z
      rw [i.isEmbedding.injective hz, hx]
    exact order_pullback_zero_over_generic g z hz' a
  · exact principalImage_zero_off_range c r D _ h

private theorem pointDim_fiber_bound {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] (e : ℕ)
    (he : PureRelativeDimension f e) (x : X) (n : ℕ) (hy : pointDim (f x) = (n : WithBot ℕ∞)) :
    pointDim x ≤ (↑(n + e) : WithBot ℕ∞) := by
  let q := f.fiberToSpecResidueField (f x)
  let w := f.asFiber x
  haveI : LocallyOfFiniteType q := by
    change LocallyOfFiniteType (pullback.snd f (Y.fromSpecResidueField (f x))); infer_instance
  haveI : QuasiCompact q := by
    change QuasiCompact (pullback.snd f (Y.fromSpecResidueField (f x))); infer_instance
  obtain ⟨d, hd, _⟩ := pointDim_residue_trdeg (k := (Y.residueField (f x) : Type u)) q w
  have hbd : pointDim w ≤ (e : WithBot ℕ∞) :=
    (topologicalKrullDim_subspace_le _ _).trans
      (dimension_le_of_generic _ fun z hz ↦ (he (f x) z hz).le)
  have hdle : (d : WithBot ℕ∞) ≤ (e : WithBot ℕ∞) := hd ▸ hbd
  have hde : d ≤ e := by exact_mod_cast hdle
  have hdim := pointDim_add_fiber p f x hy hd
  rw [show pointDim x = (↑(n + d) : WithBot ℕ∞) from hdim]
  exact_mod_cast Nat.add_le_add_left hde n

private theorem fiberLength_of_cartesian_closedImmersion {W X Z Y : Scheme.{u}}
    {j : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
    [IsClosedImmersion i] (sq : IsPullback j q f i) (w : W) :
    Module.length (X.presheaf.stalk (j w))
      ((X.presheaf.stalk (j w)) ⧸
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f (j w)))).map (f.stalkMap (j w)).hom) =
      Module.length (W.presheaf.stalk w)
        ((W.presheaf.stalk w) ⧸
          (IsLocalRing.maximalIdeal (Z.presheaf.stalk (q w))).map (q.stalkMap w).hom) := by
  haveI : IsClosedImmersion j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      sq.flip inferInstance
  let b := j.stalkMap w
  let hxy : f (j w) = i (q w) := congrArg (fun g : W ⟶ Y ↦ g w) sq.w
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq hxy)
  let a := e.hom ≫ i.stalkMap (q w)
  let I := (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f (j w)))).map (f.stalkMap (j w)).hom
  obtain ⟨U, hU, hwU, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f (j w)) (by simp)
  have hk := cartesian_closed_immersion_ideal sq (j w) ⟨U, hU⟩ hwU
  have hker : RingHom.ker b.hom ≤ I := by
    rw [ker_stalkMap_eq_idealStalk j w, hk]
    apply Ideal.map_mono
    have hi : idealStalk i.ker (i (q w)) ≤
        IsLocalRing.maximalIdeal (Y.presheaf.stalk (i (q w))) := by
      rw [← ker_stalkMap_eq_idealStalk i (q w)]
      exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
    exact hxy.symm ▸ hi
  have hsq : f.stalkMap (j w) ≫ b = a ≫ q.stalkMap w := by
    have h := Scheme.Hom.stalkMap_congr_hom (j ≫ f) (q ≫ i) sq.w w
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h
    exact h.trans (Category.assoc _ _ _).symm
  have ha : Function.Surjective a :=
    (i.stalkMap_surjective (q w)).comp (ConcreteCategory.bijective_of_isIso e.hom).surjective
  haveI : IsLocalHom a.hom := by
    haveI : IsLocalHom e.hom.hom := isLocalHom_of_isIso e.hom
    change IsLocalHom ((i.stalkMap (q w)).hom.comp e.hom.hom)
    infer_instance
  have hI : I.map b.hom = (IsLocalRing.maximalIdeal (Z.presheaf.stalk (q w))).map (q.stalkMap w).hom := by
    have hmax := IsLocalRing.map_maximalIdeal_of_surjective a.hom ha
    change ((IsLocalRing.maximalIdeal _).map _).map b.hom = _
    rw [← hmax, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hsq]
  rw [quotientLength_of_surjective b.hom (j.stalkMap_surjective w) I hker, hI]

attribute [local instance] specializationOrder in
private theorem flatPrincipal_apply_as_quotientLength {k : Type u} [Field k]
    {W X Y Z : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e) (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z]
    {j : W ⟶ X} {q : W ⟶ Z} (sq : IsPullback j q f i)
    (r : ℤ) (hZ : HasDimension (topologicalKrullDim Z) (r + 1)) (w : W)
    (hw : HasDimension (pointDim (j w)) (r + (e : ℤ))) (hz : HasDimension (pointDim (q w)) r)
    (a b : nonZeroDivisors (Z.presheaf.stalk (q w))) (g : Z.functionFieldˣ)
    (hg : g.val = IsLocalization.mk' Z.functionField a.1 b) :
    letI := noetherianSource p
    letI := noetherianSource f
    letI := LocallyOfFiniteType.isLocallyNoetherian i
    flatPull f r e he (principalImage r i
      (SchemeFoundations.CartierAndWeilDivisors.principalWeil Z (Additive.ofMul g))) ⟨j w, hw⟩ =
      ((Module.length (W.presheaf.stalk w)
        ((W.presheaf.stalk w) ⧸ Ideal.span {q.stalkMap w a.1})).toNat : ℤ) -
      ((Module.length (W.presheaf.stalk w)
        ((W.presheaf.stalk w) ⧸ Ideal.span {q.stalkMap w b.1})).toNat : ℤ) := by
  letI := noetherianSource p
  letI := noetherianSource f
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  have hflat := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) sq
    (inferInstance : Flat f)
  letI := (q.stalkMap w).hom.toAlgebra
  letI : Module.Flat (Z.presheaf.stalk (q w)) (W.presheaf.stalk w) := Flat.stalkMap q w
  haveI : IsLocalHom (algebraMap (Z.presheaf.stalk (q w)) (W.presheaf.stalk w)) :=
    inferInstanceAs (IsLocalHom (q.stalkMap w).hom)
  have hco := coheight_one_of_dimension (i ≫ p) r hZ (q w) hz
  rw [flatPrincipal_apply_over p f e he i r ⟨j w, hw⟩ (q w)
    (congrArg (fun m : W ⟶ Y ↦ m w) sq.w) hz, fiberLength_of_cartesian_closedImmersion sq w,
    hg, SchemeFoundations.ChowCycleGroups.principalOrderLength (q w) hco a b]
  exact (flatDifferenceOfQuotientLengths (B := W.presheaf.stalk w) a.1 b.1).symm

private theorem principal_image_cases {k : Type u} [Field k] {W Z : Scheme.{u}} [IsIntegral Z]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (q : W ⟶ Z) [LocallyOfFiniteType q] [QuasiCompact q] (e : ℕ) (he : PureRelativeDimension q e)
    (r : ℤ) (hZ : HasDimension (topologicalKrullDim Z) (r + 1))
    (w : W) (hw : HasDimension (pointDim w) (r + (e : ℤ))) :
    q w = genericPoint Z ∨ HasDimension (pointDim (q w)) r := by
  obtain ⟨n, hn, _⟩ := pointDim_residue_trdeg p (q w)
  have hn_le : (n : WithBot ℕ∞) ≤ ((r + 1).toNat : WithBot ℕ∞) :=
    hn.symm.trans_le ((topologicalKrullDim_subspace_le _ _).trans_eq hZ.2)
  have hu : n ≤ (r + 1).toNat := by exact_mod_cast hn_le
  have hl' : ((r + (e : ℤ)).toNat : WithBot ℕ∞) ≤ (↑(n + e) : WithBot ℕ∞) :=
    hw.2.symm.trans_le (pointDim_fiber_bound p q e he w n hn)
  have hl : (r + (e : ℤ)).toNat ≤ n + e := by exact_mod_cast hl'
  have hh := hZ.1
  have hh' := hw.1
  by_cases heq : n = (r + 1).toNat
  · left
    have hg : q w ∈ genericPoints Z := by
      apply generic_of_maximal_pointDim (n := n) _ _ hn
      intro z hz
      rw [genericPoints_eq_singleton] at hz
      have hez : z = genericPoint Z := hz
      rw [hez, pointDim, genericPoint_closure]
      exact ((Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq _).trans
        (hZ.2.trans (congrArg (fun m : ℕ ↦ (m : WithBot ℕ∞)) heq.symm))
    rwa [genericPoints_eq_singleton] at hg
  · right
    refine ⟨by omega, hn.trans ?_⟩
    congr 1
    omega

/-- Coefficient comparison at a point mapping to codimension one on the base. -/
private def ComponentLengthComparison : Prop :=
  ∀ {k : Type u} [Field k] {X W Z : Scheme.{u}} [IsNoetherian X] [IsIntegral Z]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (j : W ⟶ X) [IsClosedImmersion j] (q : W ⟶ Z) [Flat q]
    [LocallyOfFiniteType q] [QuasiCompact q] (e : ℕ) (_ : PureRelativeDimension q e)
    (r : ℤ) (_ : HasDimension (topologicalKrullDim Z) (r + 1))
    (w : W) (hw : HasDimension (pointDim (j w)) (r + (e : ℤ))) (_ : HasDimension (pointDim (q w)) r)
    (a b : nonZeroDivisors (Z.presheaf.stalk (q w))) (g : Z.functionFieldˣ)
    (_ : g.val = IsLocalization.mk' Z.functionField a.1 b) (s : Finset (genericPoints W)),
      (∀ η, η ∈ s) →
      ((Module.length (W.presheaf.stalk w)
        ((W.presheaf.stalk w) ⧸ Ideal.span {q.stalkMap w a.1})).toNat : ℤ) -
      ((Module.length (W.presheaf.stalk w)
        ((W.presheaf.stalk w) ⧸ Ideal.span {q.stalkMap w b.1})).toNat : ℤ) =
      ∑ η ∈ s, ((Module.length (W.presheaf.stalk η.1) (W.presheaf.stalk η.1)).toNat : ℤ) *
        componentPrincipalCycle j q (r + (e : ℤ)) g η ⟨j w, hw⟩

open DivisorSpecs in
private theorem dominant_stalkMap_injective {C Z : Scheme.{u}} [IsIntegral C] [IsIntegral Z]
    (g : C ⟶ Z) [IsDominant g] (z : C) : Function.Injective (g.stalkMap z).hom := by
  intro a b hab
  have h := congrArg (algebraMap (C.presheaf.stalk z) C.functionField) hab
  change algebraMap (C.presheaf.stalk z) C.functionField (g.stalkMap z a) =
    algebraMap (C.presheaf.stalk z) C.functionField (g.stalkMap z b) at h
  rw [← functionFieldPullback_stalk, ← functionFieldPullback_stalk] at h
  exact IsFractionRing.injective _ _ ((functionFieldPullback g).injective h)

private theorem componentStalkMap_pullback {W Z : Scheme.{u}} (q : W ⟶ Z)
    (η : W) (z : reducedClosure η) (a : Z.presheaf.stalk (q (reducedClosureι η z))) :
    componentStalkMap η z (reducedClosureι η z) rfl (q.stalkMap (reducedClosureι η z) a) =
      (reducedClosureι η ≫ q).stalkMap z a := by
  change (reducedClosureι η).stalkMap z (q.stalkMap (reducedClosureι η z) a) = _
  exact (ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp (reducedClosureι η) q z) a).symm

private theorem componentStalkMap_pullback_ne_zero {W Z : Scheme.{u}} [IsIntegral Z]
    (q : W ⟶ Z) [Flat q] (η : genericPoints W) (z : reducedClosure η.1)
    (w : W) (hw : reducedClosureι η.1 z = w)
    (a : nonZeroDivisors (Z.presheaf.stalk (q w))) :
    componentStalkMap η.1 z w hw (q.stalkMap w a.1) ≠ 0 := by
  subst w
  letI := ChowCycleGroups.reducedClosureIntegral η.1
  letI := reducedComponentDominant q η.1 η.2
  rw [componentStalkMap_pullback]
  exact map_ne_zero_of_mem_nonZeroDivisors _ (dominant_stalkMap_injective (reducedClosureι η.1 ≫ q) z)
    a.2

open DivisorSpecs in
attribute [local instance] specializationOrder in
private theorem order_pullback_fraction {C Z : Scheme.{u}} [IsIntegral C] [IsIntegral Z]
    [IsLocallyNoetherian C] (g : C ⟶ Z) [IsDominant g] (z : C) (hz : Order.coheight z = 1)
    (a b : nonZeroDivisors (Z.presheaf.stalk (g z))) (v : Z.functionFieldˣ)
    (hv : v.val = IsLocalization.mk' Z.functionField a.1 b) :
    Scheme.ord (functionFieldPullback g v.val) z =
      ((Module.length (C.presheaf.stalk z)
        ((C.presheaf.stalk z) ⧸ Ideal.span {g.stalkMap z a.1})).toNat : ℤ) -
      ((Module.length (C.presheaf.stalk z)
        ((C.presheaf.stalk z) ⧸ Ideal.span {g.stalkMap z b.1})).toNat : ℤ) := by
  let a' : nonZeroDivisors (C.presheaf.stalk z) :=
    ⟨g.stalkMap z a.1, mem_nonZeroDivisors_of_ne_zero
      (map_ne_zero_of_mem_nonZeroDivisors (g.stalkMap z).hom (dominant_stalkMap_injective g z) a.2)⟩
  let b' : nonZeroDivisors (C.presheaf.stalk z) :=
    ⟨g.stalkMap z b.1, mem_nonZeroDivisors_of_ne_zero
      (map_ne_zero_of_mem_nonZeroDivisors (g.stalkMap z).hom (dominant_stalkMap_injective g z) b.2)⟩
  have hfrac : functionFieldPullback g v.val = IsLocalization.mk' C.functionField a'.1 b' := by
    rw [hv, IsFractionRing.mk'_eq_div, map_div₀, functionFieldPullback_stalk,
      functionFieldPullback_stalk, IsFractionRing.mk'_eq_div]
  rw [hfrac]
  exact ChowCycleGroups.principalOrderLength z hz a' b'

open DivisorSpecs in
private theorem componentPrincipalCycle_apply_as_quotientLengths
    {k : Type u} [Field k] {X W Z : Scheme.{u}} [IsNoetherian X] [IsIntegral Z]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (j : W ⟶ X) [IsClosedImmersion j] (q : W ⟶ Z) [Flat q]
    [LocallyOfFiniteType q] [QuasiCompact q] (r : ℤ) (η : genericPoints W)
    (hη : HasDimension (pointDim η.1) (r + 1))
    (w : W) (hw : HasDimension (pointDim (j w)) r)
    (a b : nonZeroDivisors (Z.presheaf.stalk (q w))) (v : Z.functionFieldˣ)
    (hv : v.val = IsLocalization.mk' Z.functionField a.1 b) :
    componentPrincipalCycle j q r v η ⟨j w, hw⟩ =
      ((componentQuotientLength η.1 w (q.stalkMap w a.1)).toNat : ℤ) -
      ((componentQuotientLength η.1 w (q.stalkMap w b.1)).toNat : ℤ) := by
  classical
  letI := ChowCycleGroups.reducedClosureIntegral η.1
  let c := reducedClosureι η.1 ≫ j
  let g := reducedClosureι η.1 ≫ q
  letI := reducedComponentDominant q η.1 η.2
  letI := LocallyOfFiniteType.isLocallyNoetherian c
  let D := CartierAndWeilDivisors.principalWeil (reducedClosure η.1)
    (Additive.ofMul (Units.map (functionFieldPullback g).toMonoidHom v))
  change principalImage r c D ⟨j w, hw⟩ = _
  by_cases h : w ∈ Set.range (reducedClosureι η.1)
  · obtain ⟨z, rfl⟩ := h
    have hwc : HasDimension (pointDim (c z)) r := hw
    have hx : (⟨j (reducedClosureι η.1 z), hw⟩ : CyclePoint X r) = ⟨c z, hwc⟩ :=
      Subtype.ext rfl
    rw [hx, principalImage_apply c r D z hwc, CartierAndWeilDivisors.principalWeil_apply]
    have hd : HasDimension (topologicalKrullDim (reducedClosure η.1)) (r + 1) := by
      rwa [ChowCycleGroups.reducedClosureDimension]
    have hz : HasDimension (pointDim z) r :=
      ⟨hwc.1, (pointDim_closedImmersion c z).symm.trans hwc.2⟩
    have hc := coheight_one_of_dimension (g ≫ p) r hd z hz
    rw [FlatPullbackLocalLengths.componentQuotientLength_at _ _ _ z rfl,
      FlatPullbackLocalLengths.componentQuotientLength_at _ _ _ z rfl,
      componentStalkMap_pullback, componentStalkMap_pullback]
    exact order_pullback_fraction g z hc a b v hv
  · have hx : (⟨j w, hw⟩ : CyclePoint X r).1 ∉ Set.range c := by
      rintro ⟨z, hz⟩
      exact h ⟨z, j.isEmbedding.injective hz⟩
    have hzero (t : W.presheaf.stalk w) : componentQuotientLength η.1 w t = 0 := by
      unfold componentQuotientLength
      rw [dite_eq_right h]
    rw [principalImage_zero_off_range c r D _ hx, hzero, hzero]
    simp

private theorem flat_stalkMap_mem_nonZeroDivisors {W Z : Scheme.{u}}
    (q : W ⟶ Z) [Flat q] (w : W) (a : nonZeroDivisors (Z.presheaf.stalk (q w))) :
    q.stalkMap w a.1 ∈ nonZeroDivisors (W.presheaf.stalk w) := by
  letI := (q.stalkMap w).hom.toAlgebra
  letI : Module.Flat (Z.presheaf.stalk (q w)) (W.presheaf.stalk w) := Flat.stalkMap q w
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := W.presheaf.stalk w) a.2
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  exact h (show q.stalkMap w a.1 * x = q.stalkMap w a.1 * 0 from
    hx.trans (mul_zero _).symm)

private theorem componentLengthComparison : ComponentLengthComparison.{u} := by
  intro k _ X W Z _ _ p _ _ j _ q _ _ _ e he r hZ w hw _ a b v hv s hs
  letI : IsNoetherian W := noetherianSource j
  have hη (η : genericPoints W) : HasDimension (pointDim η.1) ((r + (e : ℤ)) + 1) :=
    componentDimension p q e he r hZ η
  have hnat : ((r + (e : ℤ)) + 1).toNat = (r + (e : ℤ)).toNat + 1 := by
    have := hw.1
    omega
  have hdim (η : W) (h : η ∈ genericPoints W) :
      pointDim η = (((r + (e : ℤ)).toNat + 1 : ℕ) : WithBot ℕ∞) :=
    (hη ⟨η, h⟩).2.trans (congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) hnat)
  have hpoint : pointDim w = ((r + (e : ℤ)).toNat : WithBot ℕ∞) :=
    (pointDim_closedImmersion j w).symm.trans hw.2
  have hlength (t : nonZeroDivisors (Z.presheaf.stalk (q w))) :=
    (FlatPullbackLocalLengths.weightedQuotientLength _ w hpoint hdim
      (q.stalkMap w t.1) (flat_stalkMap_mem_nonZeroDivisors q w t)
      (fun η z hz ↦ componentStalkMap_pullback_ne_zero q η z w hz t) s hs).2.2
  rw [hlength a, hlength b, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro η _
  rw [← mul_sub, componentPrincipalCycle_apply_as_quotientLengths
    p j q _ η (hη η) w hw a b v hv]

private theorem principalComponentComparison_of_lengthComparison
    (hlocal : ComponentLengthComparison.{u}) : PrincipalComponentComparison.{u} := by
  classical
  intro k _ X Y p _ _ f _ _ _ e he Z i _ _ r hZ g s hs
  letI := noetherianSource p
  letI := noetherianSource f
  letI := noetherianSource i
  let W := Limits.pullback f i
  let j := pullback.fst f i
  let q := pullback.snd f i
  let D := SchemeFoundations.CartierAndWeilDivisors.principalWeil Z (Additive.ofMul g)
  have sq := IsPullback.of_hasPullback f i
  have hq := pureRelativeDimension_of_preimmersion_baseChange sq e he
  apply Finsupp.ext
  intro x
  change flatPull f r e he (principalImage r i D) x =
    (∑ η ∈ s, ((Module.length (W.presheaf.stalk η.1) (W.presheaf.stalk η.1)).toNat : ℤ) •
      componentPrincipalCycle j q (r + (e : ℤ)) g η) x
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]
  by_cases hx : x.1 ∈ Set.range j
  · obtain ⟨w, hw⟩ := hx
    have hd : HasDimension (pointDim (j w)) (r + (e : ℤ)) := hw.symm ▸ x.2
    have hde : HasDimension (pointDim w) (r + (e : ℤ)) :=
      ⟨hd.1, (pointDim_closedImmersion j w).symm.trans hd.2⟩
    have hxz : f (j w) = i (q w) := congrArg (fun m : W ⟶ Y ↦ m w) sq.w
    have hsubst : x = (⟨j w, hd⟩ : CyclePoint X (r + (e : ℤ))) := Subtype.ext hw.symm
    rw [hsubst]
    rcases principal_image_cases (i ≫ p) (pullback.snd f i) e hq r hZ w hde with h | h
    · rw [flatPrincipal_zero_over_generic p f e he i r hZ ⟨j w, hd⟩ (hxz.trans (congrArg i h))]
      symm
      apply Finset.sum_eq_zero
      intro η _
      rw [componentPrincipalCycle_zero_over_generic j q _ g η w h hd, mul_zero]
    · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective
        (nonZeroDivisors (Z.presheaf.stalk (q w))) (g.val : Z.functionField)
      have ha : a ∈ nonZeroDivisors (Z.presheaf.stalk (q w)) := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro ha0
        change IsLocalization.mk' Z.functionField a b = g.val at hab
        rw [IsFractionRing.mk'_eq_div, ha0, map_zero, zero_div] at hab
        exact g.ne_zero hab.symm
      have hfrac : g.val = IsLocalization.mk' Z.functionField a b := hab.symm
      rw [flatPrincipal_apply_as_quotientLength p f e he i sq r hZ w hd h ⟨a, ha⟩ b g hfrac]
      exact hlocal (i ≫ p) j (pullback.snd f i) e hq r hZ w hd h ⟨a, ha⟩ b g hfrac s hs
  · have hxz : f x.1 ∉ Set.range i := by
      intro hf
      apply hx
      change x.1 ∈ Set.range (pullback.fst f i)
      rwa [Scheme.Pullback.range_fst]
    rw [flatPrincipal_zero_off_range p f e he i r x hxz]
    symm
    apply Finset.sum_eq_zero
    intro η _
    rw [componentPrincipalCycle_zero_off_range j q _ g η x hx, mul_zero]

/-- The scheme-theoretic flat pullback of a principal cycle is rationally equivalent to zero. -/
theorem principalPullback : principalPullbackType.{u} :=
  principalPullback_of_componentFormula
    (principalComponentComparison_of_lengthComparison componentLengthComparison)

end
end SchemeFoundations.FlatPullbackPrincipalDescent
