import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DivisorOrdersAndNorms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMapsOfNormalCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped nonZeroDivisors

universe u v w

namespace SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

open Specs.PrincipalDivisorsOnProperIntegralCurves
open Specs.IntegralSchemeDimension (functionFieldAlgebra)
open DivisorOrderSpecs
open Specs.IntegralCurves (NormalProperCurve genericStalkMap map_genericPoint)
open _root_.Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
open _root_.Specs.SchemeFoundations.GluedAffineLines
open SchemeFoundations.GluedAffineLines (charts_are_open_and_cover gluing_is_pushout)
open _root_.Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace StandardCharts lineIndex)
open private inclusion_appLE_top lineChart_appLE from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private integralClosureMap integralClosureMap_tower integralClosureMap_isLocalization
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DivisorOrdersAndNorms
open private germToFunctionField_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMapsOfNormalCurves

noncomputable section

set_option linter.style.haveILetI false

attribute [local instance] specializationOrder

set_option backward.isDefEq.respectTransparency false

private theorem coheight_le_one {C : Scheme.{u}} (hd : topologicalKrullDim C = 1)
    (x : C) : Order.coheight x ≤ 1 := by
  have h := Order.coheight_le_krullDim x
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C))] at h
  change (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim C at h
  rw [hd] at h
  exact WithBot.coe_le_coe.mp h

private theorem coheight_eq_one_of_ne_generic {C : Scheme.{u}} [IsIntegral C]
    (hd : topologicalKrullDim C = 1) {x : C} (hx : x ≠ genericPoint C) :
    Order.coheight x = 1 := by
  refine (coheight_le_one hd x).antisymm ?_
  have hle : x ≤ genericPoint C := genericPoint_specializes x
  exact (le_add_of_nonneg_left (zero_le : 0 ≤ Order.coheight (genericPoint C))).trans
    (Order.coheight_add_one_le (lt_of_le_of_ne hle hx))

private theorem pointDim_eq_zero_of_coheight_one {C : Scheme.{u}} [IsIntegral C]
    (hd : topologicalKrullDim C = 1) {x : C} (hx : Order.coheight x = 1) :
    ChowCycleSpecs.pointDim x = 0 := by
  have hne : x ≠ genericPoint C := by
    intro he
    subst x
    have hm : IsMax (genericPoint C) := fun y _ ↦ genericPoint_specializes y
    exact one_ne_zero (hx.symm.trans (Order.IsMax.coheight_eq_zero hm))
  have hc := IntegralCurves.isClosed_singleton_of_ne_genericPoint hd hne
  unfold ChowCycleSpecs.pointDim
  rw [hc.closure_eq]
  haveI : Subsingleton ({x} : Set C) := inferInstance
  haveI : Nonempty ({x} : Set C) := ⟨⟨x, rfl⟩⟩
  apply le_antisymm (topologicalKrullDim_zero_of_discreteTopology _)
  let z : ({x} : Set C) := ⟨x, rfl⟩
  haveI : Nonempty (IrreducibleCloseds ({x} : Set C)) :=
    ⟨⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

private theorem degree_cut_eq_finsum {k : Type u} [Field k] {C : Scheme.{u}} [CompactSpace C]
    (p : C ⟶ Spec (.of k)) (D : AlgebraicCycle C ℤ)
    (hD : D.support ⊆ {x | ChowCycleSpecs.HasDimension (ChowCycleSpecs.pointDim x) 0}) :
    ChowCycleSpecs.degree p (ChowCycleSpecs.cutCycle 0 D) =
      ∑ᶠ x : C, (p.residueDegree x : ℤ) * D x := by
  classical
  let c := ChowCycleSpecs.cutCycle 0 D
  let v : C → ℤ := fun x ↦ (p.residueDegree x : ℤ) * D x
  let e : ChowCycleSpecs.CyclePoint C 0 ↪ C := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : v.support ⊆ (↑(c.support.map e) : Set C) := by
    intro x hx
    have hd : D x ≠ 0 := fun he ↦ hx (by simp [v, he])
    let y : ChowCycleSpecs.CyclePoint C 0 := ⟨x, hD hd⟩
    exact Finset.mem_map.mpr ⟨y, Finsupp.mem_support_iff.mpr hd, rfl⟩
  rw [finsum_eq_finsetSum_of_support_subset v hs, Finset.sum_map]
  simp only [ChowCycleSpecs.degree, Finsupp.liftAddHom_apply, Finsupp.sum, zmultiplesHom_apply,
    zsmul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- A nonzero rational function algebraic over the ground field has order zero.
The function and its inverse are integral over every stalk, even on a
nonnormal curve. They are therefore units after local normalization. -/
theorem order_eq_zero_of_isAlgebraic {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (a : C.functionFieldˣ)
    (ha : letI := functionFieldAlgebra p; IsAlgebraic k a.val) (x : C) :
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
    Scheme.ord a.val x = 0 := by
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  by_cases hx : Order.coheight x = 1
  · let R := C.presheaf.stalk x
    let K := C.functionField
    let S := integralClosure R K
    letI : Algebra k R :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ C.presheaf.germ ⊤ x trivial).hom.toAlgebra
    letI := functionFieldAlgebra p
    haveI : IsScalarTower k R K := by
      apply IsScalarTower.of_algebraMap_eq
      intro c
      letI : Nonempty (⊤ : C.Opens) := ⟨⟨x, trivial⟩⟩
      let z := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) c
      exact (C.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial z).symm
    let b : S := ⟨a.val, ha.isIntegral.tower_top⟩
    let b' : S := ⟨(a.val : K)⁻¹, ha.isIntegral.inv.tower_top⟩
    have hb : IsUnit b := IsUnit.of_mul_eq_one b' (Subtype.ext (mul_inv_cancel₀ a.ne_zero))
    obtain ⟨m, n, hmn⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) a.val
    have hm : m ∈ nonZeroDivisors R := by
      apply mem_nonZeroDivisors_of_ne_zero
      intro hm
      exact a.ne_zero (by rw [← hmn, hm, IsLocalization.mk'_zero])
    have he : b * algebraMap R S n = algebraMap R S m := by
      apply Subtype.ext
      change a.val * algebraMap R K n = algebraMap R K m
      rw [← hmn]
      exact IsLocalization.mk'_spec K m n
    rw [← hmn, (DivisorOrdersAndNorms.normalizationOrder p x hx ⟨m, hm⟩ n).2,
      weightedOrder]
    apply finsum_eq_zero_of_forall_eq_zero
    intro q
    letI : q.1.IsPrime := q.2.1
    let T := Localization.AtPrime q.1
    let φ : S →+* T := algebraMap S T
    have he' : φ b * φ (algebraMap R S n) = φ (algebraMap R S m) := by
      rw [← map_mul, he]
    change (q.1.inertiaDeg R : ℤ) *
      (((Ring.ord T (φ (algebraMap R S m))).toNat : ℤ) -
        ((Ring.ord T (φ (algebraMap R S n))).toNat : ℤ)) = 0
    rw [← he', Ring.ord_mul_of_isUnit_left (hb.map φ), sub_self, mul_zero]
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

/-- Pass from the weighted sum of orders to the degree on zero-cycles. -/
theorem principalCycleDegreeZero_of_sum (h : principalDegreeZeroType.{u}) :
    principalCycleDegreeZeroType.{u} := by
  intro k _ C _ p _ hd
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p
  intro D hD
  obtain ⟨a, ha⟩ := hD
  have hs : D.val.support ⊆
      {x | ChowCycleSpecs.HasDimension (ChowCycleSpecs.pointDim x) 0} := by
    intro x hx
    refine ⟨le_rfl, ?_⟩
    exact pointDim_eq_zero_of_coheight_one hd (D.property hx)
  rw [degree_cut_eq_finsum p D.val hs]
  have hcoeff (x : C) : D.val x = Scheme.ord a.val x := ha x
  simp only [hcoeff]
  exact h p hd a

private theorem flat_fromSpecStalk (Y : Scheme.{u}) (y : Y) : Flat (Y.fromSpecStalk y) := by
  obtain ⟨_, ⟨U : Y.Opens, hU, rfl⟩, hy, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hy]
  unfold IsAffineOpen.fromSpecStalk
  have : Flat (Spec.map (Y.presheaf.germ U y hy)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hy⟩ : U)
    let M := (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    haveI : IsLocalization M (Y.presheaf.stalk y) := hU.isLocalization_stalk ⟨y, hy⟩
    exact IsLocalization.flat _ M
  infer_instance

private theorem isIso_stalkMap_of_flat_preimmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [IsPreimmersion f] (x : X) : IsIso (f.stalkMap x) := by
  algebraize [(f.stalkMap x).hom]
  haveI : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    f.toLRSHom.prop x
  haveI : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨FaithfulSMul.algebraMap_injective _ _, f.stalkMap_surjective x⟩

private theorem genericStalkMap_algebraMap {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (x : X) (a : Y.presheaf.stalk (f x)) :
    genericStalkMap f (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) := by
  have h : Y.presheaf.stalkSpecializes (genericPoint_specializes (f x)) ≫
      (Y.presheaf.stalkCongr (Inseparable.of_eq (map_genericPoint f).symm)).hom =
      Y.presheaf.stalkSpecializes (f.base.hom.map_specializes (genericPoint_specializes x)) := by
    change Y.presheaf.stalkSpecializes (genericPoint_specializes (f x)) ≫
      Y.presheaf.stalkSpecializes (show f (genericPoint X) ⤳ genericPoint Y from
        (map_genericPoint f).symm ▸ specializes_rfl) = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
  have hh := f.stalkSpecializes_stalkMap (genericPoint X) x (genericPoint_specializes x)
  change (Y.presheaf.stalkSpecializes (genericPoint_specializes (f x)) ≫ genericStalkMap f) a = _
  rw [genericStalkMap, ← Category.assoc, h, hh]
  rfl

private theorem residueDegree_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  letI := (f.residueFieldMap x).hom.toAlgebra
  letI := (g.residueFieldMap (f x)).hom.toAlgebra
  letI : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f.residueFieldMap x).hom.comp (g.residueFieldMap (f x)).hom).toAlgebra
  haveI : IsScalarTower (Z.residueField (g (f x))) (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  change (letI : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
    Module.finrank (Z.residueField (g (f x))) (X.residueField x)) = _
  rw [Scheme.residueFieldMap_comp]
  exact (Module.finrank_mul_finrank _ _ _).symm

private theorem coe_primesOver_iff {C : Scheme.{u}} {y : C} {S : Type u} [CommRing S]
    [Algebra (C.presheaf.stalk y) S] (q : Spec (CommRingCat.of S)) :
    q.asIdeal ∈ (maximalIdeal (C.presheaf.stalk y)).primesOver S ↔
      Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk y) S)) q =
        closedPoint (C.presheaf.stalk y) := by
  change _ ↔ PrimeSpectrum.comap (algebraMap (C.presheaf.stalk y) S) q = _
  rw [PrimeSpectrum.ext_iff]
  change (q.asIdeal.IsPrime ∧ q.asIdeal.LiesOver (maximalIdeal (C.presheaf.stalk y))) ↔ _
  rw [and_iff_right q.isPrime]
  exact ⟨fun h ↦ h.over.symm, fun h ↦ ⟨h.symm⟩⟩

/-- A point of a stalk model above its closed point is precisely a point of
the original fibre. The projection from the stalk model is a preimmersion. -/
private def branchesEquivFiber {N C : Scheme.{u}} (f : N ⟶ C) (y : C)
    {S : Type u} [CommRing S] [Algebra (C.presheaf.stalk y) S]
    (i : Spec (CommRingCat.of S) ⟶ N)
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk y) S)))
      f (C.fromSpecStalk y)) : Branches (C.presheaf.stalk y) S ≃ {x : N // f x = y} := by
  letI : IsPreimmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  let g : Branches (C.presheaf.stalk y) S → {x : N // f x = y} := fun q ↦
    ⟨i ⟨q.1, q.2.1⟩, by
      have he := congrArg (fun m : Spec (CommRingCat.of S) ⟶ C ↦ m ⟨q.1, q.2.1⟩) h.w
      have hd := (coe_primesOver_iff (⟨q.1, q.2.1⟩ : Spec (CommRingCat.of S))).mp q.2
      change f (i ⟨q.1, q.2.1⟩) =
        (C.fromSpecStalk y) (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk y) S)) ⟨q.1, q.2.1⟩) at he
      exact he.trans ((congrArg (C.fromSpecStalk y) hd).trans Scheme.fromSpecStalk_closedPoint)⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro q q' e
    have hh := i.isEmbedding.injective (congrArg Subtype.val e)
    exact Subtype.ext (congrArg PrimeSpectrum.asIdeal hh)
  · intro x
    have hr : x.val ∈ Set.range i := by
      have hr' : x.val ∈ Set.range (pullback.fst f (C.fromSpecStalk y)) := by
        rw [Scheme.Pullback.range_fst]
        exact ⟨closedPoint _, Scheme.fromSpecStalk_closedPoint.trans x.property.symm⟩
      obtain ⟨z, hz⟩ := hr'
      have he : h.isoPullback.inv ≫ i = pullback.fst f (C.fromSpecStalk y) := by
        exact (Iso.inv_comp_eq _).mpr h.isoPullback_hom_fst.symm
      exact ⟨h.isoPullback.inv z,
        (congrArg (fun m : pullback f (C.fromSpecStalk y) ⟶ N ↦ m z) he).trans hz⟩
    obtain ⟨q, hq⟩ := hr
    refine ⟨⟨q.asIdeal, (coe_primesOver_iff q).mpr ?_⟩, Subtype.ext hq⟩
    apply (C.fromSpecStalk y).isEmbedding.injective
    calc
      _ = f (i q) := (congrArg (fun m : Spec (CommRingCat.of S) ⟶ C ↦ m q) h.w).symm
      _ = y := (congrArg f hq).trans x.property
      _ = _ := Scheme.fromSpecStalk_closedPoint.symm

private theorem ord_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (r : R) : Ring.ord S (e r) = Ring.ord R r := by
  let I : Ideal R := Ideal.span {r}
  let J : Ideal S := Ideal.span {e r}
  have hIJ : J = I.map e.toRingHom := by simp [I, J, Ideal.map_span]
  let q := Ideal.quotientEquiv I J e hIJ
  let E : (R ⧸ I) →ₛₗ[e.toRingHom] (S ⧸ J) :=
    ⟨q.toAddMonoidHom, by
      intro a b
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change q (Ideal.Quotient.mk I (a * b)) = Ideal.Quotient.mk J (e a * e b)
      rw [Ideal.quotientEquiv_mk, map_mul]⟩
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  change Module.length S (S ⧸ J) = Module.length R (R ⧸ I)
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective E q.bijective)]

private theorem stalkClosedPointTo_eq_of_factorization {X Y : Scheme.{u}} (f : X ⟶ Y)
    {T : CommRingCat.{u}} [IsLocalRing T] (j : Spec T ⟶ X)
    (y : Y) (r : Y.presheaf.stalk y ⟶ T)
    (h : j ≫ f = Spec.map r ≫ Y.fromSpecStalk y) (hy : f (j (closedPoint T)) = y) :
    (Y.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom ≫
      f.stalkMap (j (closedPoint T)) ≫ Scheme.stalkClosedPointTo j = r := by
  let c := (Y.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom
  have hc : Spec.map c ≫ Y.fromSpecStalk y = Y.fromSpecStalk (f (j (closedPoint T))) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hy)
  apply Spec.map_injective
  apply (cancel_mono (Y.fromSpecStalk y)).mp
  rw [Spec.map_comp, Category.assoc, hc]
  rw [← Scheme.stalkClosedPointTo_comp]
  exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (j ≫ f)).trans h


private theorem spec_atPrime_closedPoint {S : Type u} [CommRing S] (q : Ideal S) [q.IsPrime] :
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime q)))
      (closedPoint (Localization.AtPrime q)) = (⟨q, inferInstance⟩ : Spec (CommRingCat.of S)) :=
  PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal _ _)

/-- Localization at a branch recovers the original stalk and its structural
map from the target stalk. -/
private theorem branchStalkIsomorphism {N C : Scheme.{u}} (f : N ⟶ C) (y : C)
    {S : Type u} [CommRing S] [Algebra (C.presheaf.stalk y) S]
    (i : Spec (CommRingCat.of S) ⟶ N)
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk y) S)))
      f (C.fromSpecStalk y))
    (q : Branches (C.presheaf.stalk y) S) :
    letI : q.1.IsPrime := q.2.1
    let x := branchesEquivFiber f y i h q
    ∃ e : N.presheaf.stalk x.val ≅ CommRingCat.of (Localization.AtPrime q.1),
      (C.presheaf.stalkCongr (Inseparable.of_eq x.property.symm)).hom ≫ f.stalkMap x.val ≫ e.hom =
        CommRingCat.ofHom ((algebraMap S (Localization.AtPrime q.1)).comp
          (algebraMap (C.presheaf.stalk y) S)) := by
  letI : q.1.IsPrime := q.2.1
  let x := branchesEquivFiber f y i h q
  let T := Localization.AtPrime q.1
  let R := C.presheaf.stalk y
  let m : Spec (.of T) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S T))
  let j : Spec (.of T) ⟶ N := m ≫ i
  let r : R ⟶ CommRingCat.of T := CommRingCat.ofHom ((algebraMap S T).comp (algebraMap R S))
  have hm : m (closedPoint T) = ⟨q.1, q.2.1⟩ := spec_atPrime_closedPoint q.1
  have hj : j (closedPoint T) = x.val := congrArg i hm
  have H : j ≫ f = Spec.map r ≫ C.fromSpecStalk y := by
    rw [show j = m ≫ i from rfl, Category.assoc, h.w, ← Category.assoc, ← Spec.map_comp]
    rfl
  letI : Flat (C.fromSpecStalk y) := flat_fromSpecStalk C y
  letI : Flat i := MorphismProperty.of_isPullback h.flip inferInstance
  letI : IsPreimmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  letI : Flat m := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T q.1.primeCompl))
  letI : IsPreimmersion m := IsPreimmersion.of_isLocalization q.1.primeCompl
  letI : IsIso (j.stalkMap (closedPoint T)) := isIso_stalkMap_of_flat_preimmersion j _
  letI : IsIso (Scheme.stalkClosedPointTo j) := by
    unfold Scheme.stalkClosedPointTo
    infer_instance
  let c := N.presheaf.stalkCongr (Inseparable.of_eq hj.symm)
  refine ⟨c ≪≫ asIso (Scheme.stalkClosedPointTo j), ?_⟩
  have hfac := stalkClosedPointTo_eq_of_factorization f j y r H
    ((congrArg f hj).trans x.property)
  have hH : ∀ (z : N) (hz : j (closedPoint T) = z) (hy : f z = y),
      (C.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom ≫ f.stalkMap z ≫
        (N.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ Scheme.stalkClosedPointTo j = r := by
    intro z hz hy
    subst z
    simpa using hfac
  exact hH x.val hj x.property

private theorem residueFinrank_congr {A B R S : Type u} [CommRing A] [CommRing B]
    [CommRing R] [CommRing S] [IsLocalRing A] [IsLocalRing B] [IsLocalRing R] [IsLocalRing S]
    (f : A →+* B) [IsLocalHom f] (g : R →+* S) [IsLocalHom g]
    (e : A ≃+* R) (d : B ≃+* S) (h : g.comp e.toRingHom = d.toRingHom.comp f) :
    letI := (ResidueField.map f).toAlgebra
    letI := (ResidueField.map g).toAlgebra
    Module.finrank (ResidueField A) (ResidueField B) =
      Module.finrank (ResidueField R) (ResidueField S) := by
  letI := (ResidueField.map f).toAlgebra
  letI := (ResidueField.map g).toAlgebra
  letI : IsLocalHom e.toRingHom := inferInstanceAs (IsLocalHom (e : A →+* R))
  letI : IsLocalHom d.toRingHom := inferInstanceAs (IsLocalHom (d : B →+* S))
  refine Algebra.finrank_eq_of_equiv_equiv (ResidueField.mapEquiv e) (ResidueField.mapEquiv d) ?_
  change (ResidueField.map g).comp (ResidueField.map e.toRingHom) =
    (ResidueField.map d.toRingHom).comp (ResidueField.map f)
  rw [← ResidueField.map_comp, ← ResidueField.map_comp]
  congr

private theorem residueFinrank_eq_inertiaDeg {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] (q : Branches R S) :
    letI : q.1.IsPrime := q.2.1
    let φ := (algebraMap S (Localization.AtPrime q.1)).comp (algebraMap R S)
    ∃ h : IsLocalHom φ,
      letI := h
      @Module.finrank (ResidueField R) (ResidueField (Localization.AtPrime q.1)) _ _
        ((ResidueField.map φ).toAlgebra.toModule) =
        q.1.inertiaDeg R := by
  let p := maximalIdeal R
  letI : q.1.IsPrime := q.2.1
  letI : q.1.LiesOver p := q.2.2
  let T := Localization.AtPrime q.1
  let P := Localization.AtPrime p
  letI := Localization.AtPrime.algebraOfLiesOver p q.1
  let e : R ≃ₐ[R] P := IsLocalization.atUnits R p.primeCompl fun x hx ↦
    notMem_maximalIdeal.mp hx
  let φ := (algebraMap S T).comp (algebraMap R S)
  have h : (algebraMap P T).comp e.toRingEquiv.toRingHom = φ := by
    ext x
    change algebraMap P T (e x) = algebraMap S T (algebraMap R S x)
    rw [show e x = algebraMap R P x from e.commutes x,
      ← IsScalarTower.algebraMap_apply R P T, IsScalarTower.algebraMap_apply R S T]
  haveI : IsLocalHom (algebraMap P T) := by
    rw [Localization.AtPrime.algebraMap_eq p q.1]
    infer_instance
  have hφ : IsLocalHom φ := by
    rw [← h]
    exact ⟨fun a ha ↦ (isUnit_map_iff e.toRingEquiv a).mp (isUnit_of_map_unit (algebraMap P T) _ ha)⟩
  letI := hφ
  letI := (ResidueField.map φ).toAlgebra
  refine ⟨hφ, ?_⟩
  change @Module.finrank (ResidueField R) (ResidueField T) _ _
    ((ResidueField.map φ).toAlgebra.toModule) = q.1.inertiaDeg R
  rw [Ideal.inertiaDeg_eq p q.1]
  letI : IsLocalHom e.toRingEquiv.toRingHom := inferInstanceAs (IsLocalHom (e.toRingEquiv : R →+* P))
  refine Algebra.finrank_eq_of_equiv_equiv
    (ResidueField.mapEquiv e.toRingEquiv) (RingEquiv.refl (ResidueField T)) ?_
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  change algebraMap (ResidueField P) (ResidueField T)
      (ResidueField.map e.toRingEquiv.toRingHom (residue R x)) =
    ResidueField.map φ (residue R x)
  rw [ResidueField.map_residue, ResidueField.algebraMap_residue, ResidueField.map_residue]
  exact congrArg (residue T) (congrArg (fun g : R →+* T ↦ g x) h)


private theorem stalkFractionOrder {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) (hx : Order.coheight x = 1)
    {r s : X.presheaf.stalk x} (hr : r ≠ 0) (hs : s ≠ 0) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField r /
      algebraMap (X.presheaf.stalk x) X.functionField s) x =
      ((Ring.ord (X.presheaf.stalk x) r).toNat : ℤ) -
      ((Ring.ord (X.presheaf.stalk x) s).toNat : ℤ) := by
  let n : nonZeroDivisors (X.presheaf.stalk x) := ⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩
  let d : nonZeroDivisors (X.presheaf.stalk x) := ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩
  have h := ChowCycleGroups.principalOrderLength x hx n d
  simpa only [IsFractionRing.mk'_eq_div, Ring.ord, n, d] using h

private theorem branchOrder_eq_schemeOrder {N C : Scheme.{u}}
    [IsIntegral N] [IsIntegral C] [IsLocallyNoetherian N]
    (f : N ⟶ C) [IsDominant f] (y : C)
    {S : Type u} [CommRing S] [Algebra (C.presheaf.stalk y) S]
    (i : Spec (CommRingCat.of S) ⟶ N)
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk y) S)))
      f (C.fromSpecStalk y))
    (q : Branches (C.presheaf.stalk y) S)
    (hx : Order.coheight (branchesEquivFiber f y i h q).val = 1)
    (r s : nonZeroDivisors (C.presheaf.stalk y)) :
    let x := (branchesEquivFiber f y i h q).val
    let R := C.presheaf.stalk y
    Scheme.ord (genericStalkMap f (IsLocalization.mk' C.functionField r.val s)) x =
      branchOrder q (algebraMap R S r.val) - branchOrder q (algebraMap R S s.val) := by
  letI : q.1.IsPrime := q.2.1
  let R := C.presheaf.stalk y
  let T := Localization.AtPrime q.1
  let x := branchesEquivFiber f y i h q
  let c := (C.presheaf.stalkCongr (Inseparable.of_eq x.property.symm)).hom
  let d := c ≫ f.stalkMap x.val
  obtain ⟨e, he⟩ := branchStalkIsomorphism f y i h q
  have hd (a : R) : genericStalkMap f (algebraMap R C.functionField a) =
      algebraMap (N.presheaf.stalk x.val) N.functionField (d a) := by
    have H : ∀ (y' : C) (hy' : f x.val = y') (a : C.presheaf.stalk y'),
        genericStalkMap f (algebraMap (C.presheaf.stalk y') C.functionField a) =
        algebraMap (N.presheaf.stalk x.val) N.functionField
          (((C.presheaf.stalkCongr (Inseparable.of_eq hy'.symm)).hom ≫ f.stalkMap x.val) a) := by
      intro y' hy' a
      subst y'
      simpa using genericStalkMap_algebraMap f x.val a
    exact H y x.property a
  have hdinj : Function.Injective d := by
    intro a b hab
    apply IsFractionRing.injective R C.functionField
    apply (genericStalkMap f).hom.injective
    rw [hd, hd, hab]
  have heq (a : R) : Ring.ord T (algebraMap S T (algebraMap R S a)) =
      Ring.ord (N.presheaf.stalk x.val) (d a) := by
    rw [← ord_ringEquiv e.commRingCatIsoToRingEquiv (d a)]
    apply congrArg (Ring.ord T)
    exact (congrArg (fun g : R ⟶ CommRingCat.of T ↦ g a) he).symm
  change Scheme.ord _ x.val =
    ((Ring.ord T (algebraMap S T (algebraMap R S r.val))).toNat : ℤ) -
    ((Ring.ord T (algebraMap S T (algebraMap R S s.val))).toNat : ℤ)
  rw [IsFractionRing.mk'_eq_div, map_div₀, hd, hd, heq, heq]
  exact stalkFractionOrder x.val hx
    ((map_ne_zero_iff d.hom hdinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp r.2))
    ((map_ne_zero_iff d.hom hdinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2))

private theorem branch_residueDegree {N C : Scheme.{u}} (f : N ⟶ C) (y : C)
    {S : Type u} [CommRing S] [Algebra (C.presheaf.stalk y) S]
    (i : Spec (CommRingCat.of S) ⟶ N)
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk y) S)))
      f (C.fromSpecStalk y))
    (q : Branches (C.presheaf.stalk y) S) :
    f.residueDegree ((branchesEquivFiber f y i h q).val) = q.1.inertiaDeg (C.presheaf.stalk y) := by
  letI : q.1.IsPrime := q.2.1
  let x := branchesEquivFiber f y i h q
  let R := C.presheaf.stalk y
  let T := Localization.AtPrime q.1
  let g := (algebraMap S T).comp (algebraMap R S)
  obtain ⟨hg, hfin⟩ := residueFinrank_eq_inertiaDeg q
  letI : IsLocalHom g := hg
  obtain ⟨e, he⟩ := branchStalkIsomorphism f y i h q
  let c := C.presheaf.stalkCongr (Inseparable.of_eq x.property.symm)
  have he' : g.comp c.symm.commRingCatIsoToRingEquiv.toRingHom =
      e.commRingCatIsoToRingEquiv.toRingHom.comp (f.stalkMap x.val).hom := by
    have H : c.inv ≫ CommRingCat.ofHom g = f.stalkMap x.val ≫ e.hom := by
      rw [← he]
      exact c.inv_hom_id_assoc _
    exact congrArg CommRingCat.Hom.hom H
  exact (residueFinrank_congr (f.stalkMap x.val).hom g
    c.symm.commRingCatIsoToRingEquiv e.commRingCatIsoToRingEquiv he').trans hfin

private theorem affineSections_isIntegrallyClosed {N : Scheme.{u}} [IsIntegral N]
    (hN : _root_.Specs.SchemeFoundations.NormalSchemes.isNormal N)
    (V : N.Opens) [Nonempty V] (hV : IsAffineOpen V) : IsIntegrallyClosed Γ(N, V) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  let z : PrimeSpectrum Γ(N, V) := ⟨P, hP.isPrime⟩
  have hz : hV.fromSpec z ∈ V := by
    change hV.fromSpec z ∈ (V : Set N)
    rw [← hV.range_fromSpec]
    exact ⟨z, rfl⟩
  let B := Γ(N, V)
  let T := N.presheaf.stalk (hV.fromSpec z)
  letI : Algebra B T := TopCat.Presheaf.algebra_section_stalk N.presheaf ⟨hV.fromSpec z, hz⟩
  letI : IsLocalization.AtPrime T P := hV.isLocalization_stalk' z hz
  haveI : IsIntegrallyClosed T := (hN _).2
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv P.primeCompl T
    (Localization.AtPrime P)).toRingEquiv

/-- A finite dominant map from a normal integral scheme becomes the spectrum
of the integral closure of the target stalk in the source function field. -/
private theorem finiteNormalStalkModel {N C : Scheme.{u}} [IsIntegral N] [IsIntegral C]
    (hN : _root_.Specs.SchemeFoundations.NormalSchemes.isNormal N)
    (f : N ⟶ C) [IsFinite f] [IsDominant f] (y : C) :
    letI : Algebra C.functionField N.functionField := (genericStalkMap f).hom.toAlgebra
    let R := C.presheaf.stalk y
    letI : Algebra R N.functionField := Algebra.compHom N.functionField
      (algebraMap R C.functionField)
    let S := CommRingCat.of (integralClosure R N.functionField)
    ∃ i : Spec S ⟶ N,
      IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap R S))) f (C.fromSpecStalk y) := by
  obtain ⟨_, ⟨U : C.Opens, hU, rfl⟩, hy, _⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  letI : Nonempty U := ⟨⟨y, hy⟩⟩
  have hη : f (genericPoint N) ∈ U := (map_genericPoint f).symm ▸
    (genericPoint_specializes y).mem_open U.isOpen hy
  letI : Nonempty V := ⟨⟨genericPoint N, hη⟩⟩
  let A := Γ(C, U)
  let B := Γ(N, V)
  let K := C.functionField
  let L := N.functionField
  let R := C.presheaf.stalk y
  let φ : A ⟶ B := f.app U
  letI : Algebra A B := φ.hom.toAlgebra
  letI : Algebra K L := (genericStalkMap f).hom.toAlgebra
  letI : Algebra A L := Algebra.compHom L (algebraMap A K)
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra R L := Algebra.compHom L (algebraMap R K)
  letI : Algebra A R := TopCat.Presheaf.algebra_section_stalk C.presheaf ⟨y, hy⟩
  haveI : IsScalarTower A R K := functionField_isScalarTower C U ⟨y, hy⟩
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K L (algebraMap A K c) =
      algebraMap K L (algebraMap R K (algebraMap A R c))
    rw [IsScalarTower.algebraMap_apply A R K]
  haveI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (germToFunctionField_naturality f U))
  haveI : Module.Finite A B := f.finite_app U hU
  haveI : IsFractionRing B L := functionField_isFractionRing_of_isAffineOpen N V hV
  haveI : IsIntegrallyClosed B := affineSections_isIntegrallyClosed hN V hV
  haveI : IsIntegralClosure B A L := by
    refine ⟨IsFractionRing.injective B L, fun {x} ↦ ?_⟩
    refine ⟨fun hx ↦ (IsIntegrallyClosed.isIntegral_iff (R := B)).mp hx.tower_top, ?_⟩
    rintro ⟨a, rfl⟩
    exact (Algebra.IsIntegral.isIntegral a).map (IsScalarTower.toAlgHom A B L)
  let B₀ := integralClosure A L
  let S := integralClosure R L
  let M := (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
  haveI : IsLocalization M R := hU.isLocalization_stalk ⟨y, hy⟩
  letI : Algebra B₀ S := (integralClosureMap A R L).toAlgebra
  haveI : IsScalarTower A B₀ S := integralClosureMap_tower A R L
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B₀ M) S :=
    integralClosureMap_isLocalization L M
  haveI : Algebra.IsPushout A B₀ R S := Algebra.isPushout_of_isLocalization M R B₀ S
  let e : B₀ ≃ₐ[A] B := IsIntegralClosure.equiv A B₀ L B
  let E : Spec (.of B₀) ≅ Spec B := Scheme.Spec.mapIso
    e.symm.toRingEquiv.toCommRingCatIso.op
  let a : Spec (.of B₀) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A B₀))
  let b : Spec R ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A R))
  let c : Spec (.of S) ⟶ Spec (.of B₀) := Spec.map (CommRingCat.ofHom (algebraMap B₀ S))
  let d : Spec (.of S) ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have h₁ : IsPullback c d a b :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout A B₀ R S)
  have ha : E.hom ≫ Spec.map φ = a := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫ Spec.map φ = a
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e.symm (algebraMap A B x) = algebraMap A B₀ x
    exact e.symm.commutes x
  have h₂ : IsPullback hV.fromSpec (Spec.map φ) f hU.fromSpec := by
    apply IsPullback.flip
    refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
    · simpa only [φ, Scheme.Hom.app_eq_appLE] using
        (hU.SpecMap_appLE_fromSpec f hV (le_rfl : V ≤ f ⁻¹ᵁ U)).symm
    · rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec]
  have h₃ : IsPullback (E.hom ≫ hV.fromSpec) a f hU.fromSpec := by
    apply h₂.of_iso E.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simp
    · simp [← ha]
    · simp
    · simp
  have hb : b ≫ hU.fromSpec = C.fromSpecStalk y := hU.fromSpecStalk_eq_fromSpecStalk hy
  exact ⟨c ≫ E.hom ≫ hV.fromSpec, hb ▸ h₁.paste_horiz h₃⟩

private theorem projectiveLineModel_isIntegral (k : Type u) [Field k] :
    IsIntegral (projectiveLineModel k) := by
  let D := glueData k .inversion
  let j₀ := chart k .inversion false
  let j₁ := chart k .inversion true
  let η := genericPoint (laurentSpectrum k)
  let w := (punctureInclusion k ≫ j₀) η
  have hcomm : punctureInclusion k ≫ j₀ = (overlapIso k .inversion).hom ≫ punctureInclusion k ≫ j₁ :=
    gluing_is_pushout k .inversion |>.w
  have he₀ : w = j₀ (genericPoint (affineLine k)) := by
    change j₀ (punctureInclusion k η) = _
    rw [genericPoint_eq_of_isOpenImmersion (punctureInclusion k)]
  have he₁ : w = j₁ (genericPoint (affineLine k)) := by
    change (punctureInclusion k ≫ j₀) η = _
    rw [hcomm]
    change j₁ (((overlapIso k .inversion).hom ≫ punctureInclusion k) η) = _
    rw [genericPoint_eq_of_isOpenImmersion
      ((overlapIso k .inversion).hom ≫ punctureInclusion k)]
  have hw : IsGenericPoint w Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, z, rfl⟩ := (charts_are_open_and_cover k .inversion).2 x
    cases i
    · exact specializes_iff_mem_closure.mp (he₀.symm ▸
        (genericPoint_specializes z).map j₀.continuous)
    · exact specializes_iff_mem_closure.mp (he₁.symm ▸
        (genericPoint_specializes z).map j₁.continuous)
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · exact (irreducibleSpace_def _).mpr (by change IsIrreducible Set.univ; rw [← hw.def]; exact isIrreducible_singleton.closure)
  · change IsReduced D.glued
    letI : ∀ a, IsReduced (D.openCover.X a) := fun _ ↦ inferInstanceAs
      (IsReduced (affineLine k))
    exact IsReduced.of_openCover _ D.openCover

private theorem projectiveLineModel_isNormal (k : Type u) [Field k] :
    _root_.Specs.SchemeFoundations.NormalSchemes.isNormal (projectiveLineModel k) := by
  letI := projectiveLineModel_isIntegral k
  intro x
  refine ⟨inferInstance, ?_⟩
  obtain ⟨b, z, rfl⟩ := (charts_are_open_and_cover k .inversion).2 x
  let i := chart k .inversion b
  letI : IsOpenImmersion i := (charts_are_open_and_cover k .inversion).1 b
  let A := Polynomial k
  let R := (affineLine k).presheaf.stalk z
  letI : Algebra A R := (StructureSheaf.toStalk A z).hom.toAlgebra
  letI : IsLocalization.AtPrime R z.asIdeal := StructureSheaf.IsLocalization.to_stalk A z
  haveI : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R z.asIdeal.primeCompl z.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv (asIso (i.stalkMap z)).commRingCatIsoToRingEquiv.symm

private theorem projectiveLineModel_dimension (k : Type u) [Field k]
    (p : projectiveLineModel k ⟶ Spec (.of k)) [IsProper p] :
    topologicalKrullDim (projectiveLineModel k) = 1 := by
  letI := projectiveLineModel_isIntegral k
  let j := chart k .inversion false
  letI : IsOpenImmersion j := (charts_are_open_and_cover k .inversion).1 false
  let U := j.opensRange
  let e : affineLine k ≅ U.toScheme := IsOpenImmersion.isoOfRangeEq j U.ι (by simp [U])
  letI : Nonempty U := ⟨⟨j (origin k), ⟨origin k, rfl⟩⟩⟩
  rw [← IntegralSchemeDimension.open_dimension k _ p U,
    ← e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Polynomial k)).trans
    (IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial k) (Polynomial.not_isField k))

private theorem origin_maximal (k : Type u) [Field k] : (origin k).asIdeal.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X

private theorem lineChart_stalkCoordinate {k : Type u} [Field k]
    (C : StandardCharts (Spec (CommRingCat.of k)) 1) (b : Bool)
    (a : affineLine k ≅ (C.opens (lineIndex b)).toScheme)
    (ha : a.hom.appTop
        ((C.opens (lineIndex b)).topIso.inv (C.coord (lineIndex b) (lineIndex (!b)))) =
      (Scheme.ΓSpecIso _).inv Polynomial.X)
    (z : affineLine k) :
    let P := (projectiveSpace (Spec (CommRingCat.of k)) 1).left
    let U := C.opens (lineIndex b)
    let j := a.hom ≫ U.ι
    let x := j z
    let hx : x ∈ U := (a.hom z).property
    j.stalkMap z (P.presheaf.germ U x hx (C.coord (lineIndex b) (lineIndex (!b)))) =
      StructureSheaf.toStalk (Polynomial k) z Polynomial.X := by
  let P := (projectiveSpace (Spec (CommRingCat.of k)) 1).left
  let U := C.opens (lineIndex b)
  let j := a.hom ≫ U.ι
  let x := j z
  have hx : x ∈ U := (a.hom z).property
  have hpre : (⊤ : (affineLine k).Opens) ≤ j ⁻¹ᵁ U := by simp [j]
  have hcomp : P.presheaf.germ U x hx ≫ j.stalkMap z =
      j.appLE U ⊤ hpre ≫ (affineLine k).presheaf.germ ⊤ z trivial := by
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc,
      TopCat.Presheaf.germ_res]
  have H := congrArg (fun m : Γ(P, U) ⟶ (affineLine k).presheaf.stalk z ↦
    m (C.coord (lineIndex b) (lineIndex (!b)))) hcomp
  change _ = (affineLine k).presheaf.germ ⊤ z trivial
    (j.appLE U ⊤ hpre (C.coord (lineIndex b) (lineIndex (!b)))) at H
  rw [lineChart_appLE C b a ha hpre] at H
  exact H

open scoped Classical in
private theorem affineLine_order_coordinate (k : Type u) [Field k] (z : affineLine k) :
    Ring.ord ((affineLine k).presheaf.stalk z)
      (StructureSheaf.toStalk (Polynomial k) z Polynomial.X) =
        if z = origin k then 1 else 0 := by
  classical
  let R := (affineLine k).presheaf.stalk z
  letI : Algebra (Polynomial k) R := (StructureSheaf.toStalk (Polynomial k) z).hom.toAlgebra
  letI : IsLocalization.AtPrime R z.asIdeal := StructureSheaf.IsLocalization.to_stalk _ _
  change Ring.ord R (algebraMap (Polynomial k) R Polynomial.X) = _
  by_cases hz : z = origin k
  · rw [ite_eq_left hz, Ring.ord]
    have hp : (Ideal.span {(Polynomial.X : Polynomial k)}).map (algebraMap (Polynomial k) R) =
        IsLocalRing.maximalIdeal R := by
      have hn : Ideal.span {(Polynomial.X : Polynomial k)} = z.asIdeal :=
        congrArg PrimeSpectrum.asIdeal hz.symm
      exact (congrArg (Ideal.map (algebraMap (Polynomial k) R)) hn).trans
        (IsLocalization.AtPrime.map_eq_maximalIdeal z.asIdeal R)
    rw [Ideal.map_span, Set.image_singleton] at hp
    rw [hp]
    letI : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
    rw [Module.length_eq_of_surjective (R := R ⧸ IsLocalRing.maximalIdeal R)
      Ideal.Quotient.mk_surjective, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]
  · rw [ite_eq_right hz]
    apply Ring.ord_of_isUnit
    apply (IsLocalization.AtPrime.isUnit_to_map_iff R z.asIdeal _).mpr
    intro h
    have hle : (origin k).asIdeal ≤ z.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr h
    exact hz (PrimeSpectrum.ext ((origin_maximal k).eq_of_le z.isPrime.ne_top hle).symm)

private theorem finsum_eq_finsum_fibres {α : Type u} {β : Type v} {M : Type w}
    [AddCommMonoid M] (f : α → β) (v : α → M) (hv : v.HasFiniteSupport) :
    ∑ᶠ x, v x = ∑ᶠ y : β, ∑ᶠ x : {x : α // f x = y}, v x.val := by
  classical
  let s := hv.toFinset
  have hil (y : β) :
      (∑ᶠ x : {x : α // f x = y}, v x.val) = ∑ x ∈ s with f x = y, v x := by
    rw [← Finset.sum_subtype_eq_sum_filter (p := fun x ↦ f x = y)]
    apply finsum_eq_finsetSum_of_support_subset
    intro x hx
    exact Finset.mem_subtype.mpr ((Set.Finite.mem_toFinset _).mpr hx)
  simp_rw [hil]
  rw [finsum_eq_finsetSum_of_support_subset _ (s.support_of_fiberwise_sum_subset_image v f)]
  rw [finsum_eq_finsetSum_of_support_subset v (s := s) (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr hx)]
  exact (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem f hx) v).symm

private theorem finite_support_ord {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    [CompactSpace C] (a : C.functionFieldˣ) : (Scheme.ord a.val).HasFiniteSupport := by
  let d := CartierAndWeilDivisors.principalWeil C (Additive.ofMul a)
  exact d.val.finite_support

private theorem degree_eq_of_fibreOrders {k : Type u} [Field k] {C N : Scheme.{u}}
    [IsIntegral C] [IsIntegral N] [IsLocallyNoetherian C] [IsLocallyNoetherian N] [CompactSpace N]
    (f : N ⟶ C) (p : C ⟶ Spec (.of k))
    (a : N.functionFieldˣ) (b : C.functionFieldˣ)
    (h : ∀ y : C, Scheme.ord b.val y =
      ∑ᶠ x : {x : N // f x = y}, (f.residueDegree x.val : ℤ) * Scheme.ord a.val x.val) :
    (∑ᶠ x : N, ((f ≫ p).residueDegree x : ℤ) * Scheme.ord a.val x) =
      ∑ᶠ y : C, (p.residueDegree y : ℤ) * Scheme.ord b.val y := by
  have hv : Function.HasFiniteSupport (fun x : N ↦
      ((f ≫ p).residueDegree x : ℤ) * Scheme.ord a.val x) :=
    (finite_support_ord a).subset (fun x hx hzero ↦ hx (by simp [hzero]))
  rw [finsum_eq_finsum_fibres f _ hv]
  refine finsum_congr fun y ↦ ?_
  rw [h y, mul_finsum']
  · refine finsum_congr fun x ↦ ?_
    simp only [residueDegree_comp, Nat.cast_mul, mul_assoc]
    rw [x.property]
  · apply (finite_support_ord a |>.preimage Subtype.val_injective.injOn).subset
    intro x hx hzero
    exact hx (by simp [hzero])

private theorem closedPoint_not_generic {X : Scheme.{u}} [IsIntegral X]
    (hd : topologicalKrullDim X = 1) {x : X} (hx : IsClosed ({x} : Set X)) :
    x ≠ genericPoint X := by
  rintro rfl
  have h := hx.closure_eq.symm.trans (genericPoint_spec X).def
  haveI : Subsingleton X := ⟨fun x y ↦
    (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ x)).trans
      (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ y)).symm⟩
  have hd' := topologicalKrullDim_zero_of_discreteTopology X
  rw [hd] at hd'
  exact not_le_of_gt zero_lt_one hd'

private theorem generic_of_map_generic {N C : Scheme.{u}} [IsIntegral N] [IsIntegral C]
    (hdN : topologicalKrullDim N = 1) (hdC : topologicalKrullDim C = 1)
    (f : N ⟶ C) [IsProper f] (x : N) (hx : f x = genericPoint C) :
    x = genericPoint N := by
  by_contra h
  have hc := f.isClosedMap _ (IntegralCurves.isClosed_singleton_of_ne_genericPoint hdN h)
  rw [Set.image_singleton] at hc
  exact closedPoint_not_generic hdC hc hx

private theorem order_generic_eq_zero {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (a : X.functionField) : Scheme.ord a (genericPoint X) = 0 := by
  have hm : IsMax (genericPoint X) := fun x _ ↦ genericPoint_specializes x
  apply Scheme.ord_eq_zero_of_coheight_neq_one _ a
  rw [Order.IsMax.coheight_eq_zero hm]
  exact zero_ne_one

private theorem fibreOrders_eq_weightedOrder {N C : Scheme.{u}}
    [IsIntegral N] [IsIntegral C] [IsLocallyNoetherian N]
    (hdN : topologicalKrullDim N = 1)
    (f : N ⟶ C) [IsDominant f] (y : C) (hy : y ≠ genericPoint C)
    {S : Type u} [CommRing S] [Algebra (C.presheaf.stalk y) S]
    (i : Spec (CommRingCat.of S) ⟶ N)
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk y) S)))
      f (C.fromSpecStalk y))
    (r s : nonZeroDivisors (C.presheaf.stalk y)) :
    (∑ᶠ x : {x : N // f x = y}, (f.residueDegree x.val : ℤ) *
      Scheme.ord (genericStalkMap f (IsLocalization.mk' C.functionField r.val s)) x.val) =
      weightedOrder (R := C.presheaf.stalk y) (algebraMap _ S r.val) (algebraMap _ S s.val) := by
  let e := branchesEquivFiber f y i h
  rw [← finsum_comp e e.bijective, weightedOrder]
  refine finsum_congr fun q ↦ ?_
  have hxN : (e q).val ≠ genericPoint N := fun he ↦ hy
    (((e q).property.symm.trans (congrArg f he)).trans (map_genericPoint f))
  rw [branch_residueDegree f y i h q, branchOrder_eq_schemeOrder f y i h q
    (coheight_eq_one_of_ne_generic hdN hxN)]

private theorem normalization_fibreOrders {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [IsProper p] (hdC : topologicalKrullDim C = 1)
    (hdN : topologicalKrullDim (normalization C) = 1)
    [IsFinite (fromNormalization C)] [IsDominant (fromNormalization C)]
    (a : C.functionFieldˣ) :
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian (normalization C) :=
      LocallyOfFiniteType.isLocallyNoetherian (fromNormalization C ≫ p)
    ∀ y : C, Scheme.ord a.val y =
      ∑ᶠ x : {x : normalization C // fromNormalization C x = y},
        ((fromNormalization C).residueDegree x.val : ℤ) *
          Scheme.ord (genericStalkMap (fromNormalization C) a.val) x.val := by
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  let ν := fromNormalization C
  letI : IsLocallyNoetherian (normalization C) := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ p)
  intro y
  by_cases hy : y = genericPoint C
  · subst y
    rw [order_generic_eq_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    rw [generic_of_map_generic hdN hdC ν x.val x.property, order_generic_eq_zero, mul_zero]
  let R := C.presheaf.stalk y
  have hy' := coheight_eq_one_of_ne_generic hdC hy
  obtain ⟨i, hi⟩ := DivisorOrdersAndNorms.normalizationStalkModel p y
  obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) a.val
  have hr : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero fun hr ↦
    a.ne_zero (by rw [← hrs, hr, IsLocalization.mk'_zero])
  rw [← hrs, (DivisorOrdersAndNorms.normalizationOrder p y hy' ⟨r, hr⟩ s).2]
  exact (fibreOrders_eq_weightedOrder hdN ν y hy i hi ⟨r, hr⟩ s).symm

/-- The norm order gives the weighted sum on each fibre. In the application
to the projective-line parameter, the norm is the parameter raised to the
generic rank of the finite map. -/
private theorem finiteNorm_fibreOrders {k : Type u} [Field k] {N C : Scheme.{u}}
    [IsIntegral N] [IsIntegral C] (p : C ⟶ Spec (.of k)) [IsProper p]
    (hdC : topologicalKrullDim C = 1) (hdN : topologicalKrullDim N = 1)
    (hC : _root_.Specs.SchemeFoundations.NormalSchemes.isNormal C)
    (hN : _root_.Specs.SchemeFoundations.NormalSchemes.isNormal N)
    (f : N ⟶ C) [IsFinite f] [IsDominant f]
    (hfin : letI : Algebra C.functionField N.functionField := (genericStalkMap f).hom.toAlgebra
      Module.Finite C.functionField N.functionField)
    (a : C.functionFieldˣ) :
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
    letI : Algebra C.functionField N.functionField := (genericStalkMap f).hom.toAlgebra
    ∀ y : C, Scheme.ord (Algebra.norm C.functionField (genericStalkMap f a.val)) y =
      ∑ᶠ x : {x : N // f x = y}, (f.residueDegree x.val : ℤ) *
        Scheme.ord (genericStalkMap f a.val) x.val := by
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  letI : Algebra C.functionField N.functionField := (genericStalkMap f).hom.toAlgebra
  letI := hfin
  intro y
  by_cases hy : y = genericPoint C
  · subst y
    rw [order_generic_eq_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    rw [generic_of_map_generic hdN hdC f x.val x.property, order_generic_eq_zero, mul_zero]
  let R := C.presheaf.stalk y
  letI : Algebra R N.functionField := Algebra.compHom N.functionField (algebraMap R C.functionField)
  let S := integralClosure R N.functionField
  letI : IsIntegrallyClosed R := (hC y).2
  have hy' := coheight_eq_one_of_ne_generic hdC hy
  obtain ⟨i, hi⟩ := finiteNormalStalkModel hN f y
  obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) a.val
  have hr : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero fun hr ↦
    a.ne_zero (by rw [← hrs, hr, IsLocalization.mk'_zero])
  have hinj : Function.Injective (algebraMap R S) := by
    have h : Function.Injective (algebraMap R N.functionField) :=
      (genericStalkMap f).hom.injective.comp (IsFractionRing.injective R C.functionField)
    rw [IsScalarTower.algebraMap_eq R S N.functionField] at h
    exact Function.Injective.of_comp (show Function.Injective ((algebraMap S N.functionField) ∘ (algebraMap R S)) from h)
  have hnorm := DivisorOrdersAndNorms.normOrder p y hy' N.functionField
    (algebraMap R S r) (algebraMap R S s.val)
    ((map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hr))
    ((map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2))
  rw [← hrs, fibreOrders_eq_weightedOrder hdN f y hy i hi ⟨r, hr⟩ s]
  rw [← hnorm, IsFractionRing.mk'_eq_div, map_div₀]
  rfl

private theorem normalization_dimension {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [IsProper p] [IsFinite (fromNormalization C)]
    (hsurj : Function.Surjective (fromNormalization C)) :
    topologicalKrullDim (normalization C) = topologicalKrullDim C := by
  let U : C.Opens := ⟨C.normalLocus, NormalizationOnNormalLocus.isOpen_normalLocus k C p⟩
  let ν := fromNormalization C
  let V := ν ⁻¹ᵁ U
  have hη : genericPoint C ∈ U := NormalizationOnNormalLocus.genericPoint_mem_normalLocus C
  haveI : Nonempty U := ⟨⟨genericPoint C, hη⟩⟩
  obtain ⟨y, hy⟩ := hsurj (genericPoint C)
  have hyV : y ∈ V := by change ν y ∈ U; rwa [hy]
  haveI : Nonempty V := ⟨⟨y, hyV⟩⟩
  haveI : IsIso (ν ∣_ U) := NormalizationOnNormalLocus.isIso_restrict_normalLocus k C p U rfl
  rw [← IntegralSchemeDimension.open_dimension k _ (ν ≫ p) V,
      ← IntegralSchemeDimension.open_dimension k _ p U]
  exact (asIso (ν ∣_ U)).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _

private theorem ord_inv {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (a : C.functionField) (ha : a ≠ 0) (x : C) : Scheme.ord a⁻¹ x = -Scheme.ord a x := by
  have H := Scheme.ord_mul (x := x) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at H
  have H₁ := Scheme.ord_mul (x := x) (one_ne_zero : (1 : C.functionField) ≠ 0) one_ne_zero
  rw [one_mul] at H₁
  omega

private theorem ord_pow {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (a : C.functionFieldˣ) (x : C) (n : ℕ) :
    Scheme.ord (a.val ^ n) x = (n : ℤ) * Scheme.ord a.val x := by
  induction n with
  | zero =>
    have h := Scheme.ord_mul (x := x) (one_ne_zero : (1 : C.functionField) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n a.ne_zero) a.ne_zero, ih, Nat.cast_succ,
      add_mul, one_mul]

open scoped Classical in
private theorem lineChart_order_coordinate {k : Type u} [Field k]
    (C : StandardCharts (Spec (CommRingCat.of k)) 1) (b : Bool)
    (a : affineLine k ≅ (C.opens (lineIndex b)).toScheme)
    (ha : a.hom.appTop
        ((C.opens (lineIndex b)).topIso.inv (C.coord (lineIndex b) (lineIndex (!b)))) =
      (Scheme.ΓSpecIso _).inv Polynomial.X)
:
    let P := (projectiveSpace (Spec (CommRingCat.of k)) 1).left
    ∀ [IsIntegral P] [IsLocallyNoetherian P], topologicalKrullDim P = 1 →
    ∀ (z : affineLine k) [Nonempty (C.opens (lineIndex b))],
    Scheme.ord (P.germToFunctionField (C.opens (lineIndex b))
      (C.coord (lineIndex b) (lineIndex (!b)))) ((a.hom ≫ (C.opens (lineIndex b)).ι) z) =
      if z = origin k then 1 else 0 := by
  intro P _ _ hd z _
  let U := C.opens (lineIndex b)
  let j := a.hom ≫ U.ι
  let x := j z
  have hx : x ∈ U := (a.hom z).property
  have hnon (h : z = origin k) : x ≠ genericPoint P := by
    intro hη
    have he := j.isOpenEmbedding.injective
      (hη.trans (genericPoint_eq_of_isOpenImmersion j).symm)
    have hp : (origin k).asIdeal = ⊥ := by
      rw [← h, he, genericPoint_eq_bot_of_affine]
      rfl
    exact Polynomial.X_ne_zero (show (Polynomial.X : Polynomial k) ∈ (⊥ : Ideal (Polynomial k))
      from hp ▸ Ideal.mem_span_singleton_self _)
  by_cases hx' : Order.coheight x = 1
  · let v := C.coord (lineIndex b) (lineIndex (!b))
    have hv : v ≠ 0 := by
      intro hz
      have H := (map_ne_zero_iff _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv).1).mpr
        (Polynomial.X_ne_zero (R := k))
      exact H (by simpa [v, hz] using ha.symm)
    let r := P.presheaf.germ U x hx v
    have hr : r ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral P x hx)).mpr hv
    have hh := stalkFractionOrder x hx' hr (one_ne_zero : (1 : P.presheaf.stalk x) ≠ 0)
    rw [map_one, div_one, P.algebraMap_germ_eq_germToFunctionField hx v,
      Ring.ord_one] at hh
    rw [← ord_ringEquiv (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv r,
      show (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv r =
        StructureSheaf.toStalk (Polynomial k) z Polynomial.X from
          lineChart_stalkCoordinate C b a ha z,
      affineLine_order_coordinate k z] at hh
    by_cases hz : z = origin k <;> simpa [hz, U, x, j, v] using hh
  · have hz : z ≠ origin k := fun h ↦ hx' (coheight_eq_one_of_ne_generic hd (hnon h))
    rw [ite_eq_right hz]
    exact Scheme.ord_eq_zero_of_coheight_neq_one hx' _

private theorem residueDegree_openImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : f.residueDegree x = 1 := by
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  let d := ResidueField.mapEquiv e
  letI := (f.residueFieldMap x).hom.toAlgebra
  have h : Module.finrank (Y.residueField (f x)) (X.residueField x) =
      Module.finrank (Y.residueField (f x)) (Y.residueField (f x)) := by
    refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) d.symm ?_
    ext t
    exact (d.symm_apply_apply t).symm
  exact h.trans (Module.finrank_self _)

private theorem germToFunctionField_res_apply {P : Scheme.{u}} [IsIntegral P]
    {U V : P.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) (r : Γ(P, U)) :
    P.germToFunctionField V (P.presheaf.map (homOfLE h).op r) =
      P.germToFunctionField U r := by
  exact P.presheaf.germ_res_apply _ (genericPoint P) _ r

/-- The two chart origins have the same residue degree. The affine coordinate
has order one at the first origin and order minus one at the second. -/
private theorem lineParameter_degree {k : Type u} [Field k]
    (C : StandardCharts (Spec (CommRingCat.of k)) 1)
:
    let P := (projectiveSpace (Spec (CommRingCat.of k)) 1).left
    let p := (projectiveSpace (Spec (CommRingCat.of k)) 1).hom
    ∀ [IsIntegral P] [IsLocallyNoetherian P], topologicalKrullDim P = 1 →
    ∀ (e : projectiveLineModel k ≅ P)
    (a : (b : Bool) → affineLine k ≅ (C.opens (lineIndex b)).toScheme)
    (_ : ∀ b, (a b).hom ≫ (C.opens (lineIndex b)).ι = chart k .inversion b ≫ e.hom)
    (_ : ∀ b, (a b).hom ≫ (C.opens (lineIndex b)).ι ≫ p =
      Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
    (_ : ∀ b, (a b).hom.appTop
        ((C.opens (lineIndex b)).topIso.inv (C.coord (lineIndex b) (lineIndex (!b)))) =
      (Scheme.ΓSpecIso _).inv Polynomial.X)
    [Nonempty (C.opens 0)],
    ∑ᶠ x : P, (p.residueDegree x : ℤ) *
      Scheme.ord (P.germToFunctionField (C.opens 0) (C.coord 0 1)) x = 0 := by
  intro P p _ _ hd e a hchart hover hcoord _
  classical
  let U (b : Bool) := C.opens (lineIndex b)
  let j (b : Bool) := (a b).hom ≫ (U b).ι
  let o (b : Bool) := j b (origin k)
  have hne : o false ≠ o true := by
    intro h
    have h₁ : o false = e.hom (chart k .inversion false (origin k)) :=
      congrArg (fun m : affineLine k ⟶ P ↦ m (origin k)) (hchart false)
    have h₂ : o true = e.hom (chart k .inversion true (origin k)) :=
      congrArg (fun m : affineLine k ⟶ P ↦ m (origin k)) (hchart true)
    exact SchemeFoundations.GluedAffineLines.origins_distinct k .inversion
      (e.hom.homeomorph.injective (h₁.symm.trans (h.trans h₂)))
  letI (b : Bool) : Nonempty (U b) := ⟨(a b).hom (origin k)⟩
  let t (b : Bool) := P.germToFunctionField (U b) (C.coord (lineIndex b) (lineIndex (!b)))
  have hWη : genericPoint P ∈ U false ⊓ U true := by
    exact ⟨(genericPoint_spec P).mem_open_set_iff (U false).isOpen |>.mpr
      ⟨o false, trivial, (a false).hom (origin k) |>.property⟩,
      (genericPoint_spec P).mem_open_set_iff (U true).isOpen |>.mpr
      ⟨o true, trivial, (a true).hom (origin k) |>.property⟩⟩
  letI : Nonempty (C.opens 1) := ⟨(a true).hom (origin k)⟩
  letI : Nonempty (C.opens 0 ⊓ C.opens 1 : P.Opens) := ⟨⟨genericPoint P, hWη⟩⟩
  have hmul : t true * t false = 1 := by
    have H := congrArg (P.germToFunctionField (C.opens 0 ⊓ C.opens 1))
      (SchemeFoundations.RelativeProjectiveSpace.projectiveLine_reciprocal _ C)
    change P.germToFunctionField (C.opens 0 ⊓ C.opens 1) (_ * _) = _ at H
    rw [map_mul, map_one, germToFunctionField_res_apply, germToFunctionField_res_apply] at H
    exact H
  have ht_ne : t false ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)
  have hinv : t true = (t false)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  have hj (b : Bool) (z : affineLine k) :
      Scheme.ord (t b) (j b z) = if z = origin k then 1 else 0 :=
    lineChart_order_coordinate C b (a b) (hcoord b) hd z
  have hzi (b : Bool) :
      Scheme.ord (t false) (o b) = if b then -1 else 1 := by
    cases b
    · simpa [o] using hj false (origin k)
    · have H := hj true (origin k)
      rw [hinv, ord_inv _ ht_ne, ite_eq_left rfl] at H
      change Scheme.ord (t false) (j true (origin k)) = -1
      omega
  have hord (x : P) : Scheme.ord (t false) x =
      (if x = o false then 1 else 0) - (if x = o true then 1 else 0) := by
    by_cases h0 : x = o false
    · subst x
      simp [hzi, hne]
    by_cases h1 : x = o true
    · subst x
      simp [hzi, Ne.symm hne]
    obtain ⟨b, z, hz⟩ := (charts_are_open_and_cover k .inversion).2 (e.inv x)
    have hjx : j b z = x := by
      change ((a b).hom ≫ (U b).ι) z = x
      rw [hchart b]
      change e.hom (chart k .inversion b z) = x
      rw [hz]
      exact congrArg (fun m : P ⟶ P ↦ m x) e.inv_hom_id
    have hzo : z ≠ origin k := by
      intro h
      cases b
      · exact h0 (hjx.symm.trans (congrArg (j false) h))
      · exact h1 (hjx.symm.trans (congrArg (j true) h))
    have H := hj b z
    rw [hjx, ite_eq_right hzo] at H
    simp only [h0, h1, ite_false, sub_self]
    cases b
    · exact H
    · rw [hinv, ord_inv _ ht_ne] at H
      simpa using H
  have hdeg : p.residueDegree (o false) = p.residueDegree (o true) := by
    have H (b : Bool) : p.residueDegree (o b) = (j b ≫ p).residueDegree (origin k) := by
      rw [residueDegree_comp, residueDegree_openImmersion (j b), mul_one]
    have Hj (b : Bool) : j b ≫ p =
        Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) :=
      (Category.assoc _ _ _).trans (hover b)
    rw [H false, H true, Hj false, Hj true]
  let w (b : Bool) (x : P) : ℤ := (p.residueDegree x : ℤ) * if x = o b then 1 else 0
  have hw (b : Bool) : (w b).HasFiniteSupport :=
    (Set.finite_singleton (o b)).subset (by
      intro x hx
      apply Set.mem_singleton_iff.mpr
      by_contra h
      exact hx (by simp [w, h]))
  change ∑ᶠ x, (p.residueDegree x : ℤ) * Scheme.ord (t false) x = 0
  simp_rw [hord, mul_sub]
  change (∑ᶠ x, (w false x - w true x)) = 0
  rw [finsum_sub_distrib (hw false) (hw true),
    finsum_eq_single (w false) (o false) (fun x hx ↦ by simp [w, hx]),
    finsum_eq_single (w true) (o true) (fun x hx ↦ by simp [w, hx])]
  simp [w, hdeg]

private theorem coordinateFieldEmbedding {k : Type u} [Field k] {P N : Scheme.{u}}
    [IsIntegral P] [IsIntegral N] (p : P ⟶ Spec (.of k)) (q : N ⟶ Spec (.of k))
    (U : P.Opens) [Nonempty U] (a : affineLine k ≅ U.toScheme)
    (s : Γ(P, U))
    (hover : a.hom ≫ U.ι ≫ p = Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
    (hs : a.hom.appTop (U.topIso.inv s) = (Scheme.ΓSpecIso _).inv Polynomial.X)
    (z : N.functionField)
    (hz : letI := functionFieldAlgebra q; Transcendental k z) :
    letI := functionFieldAlgebra p
    letI := functionFieldAlgebra q
    ∃ e : P.functionField →ₐ[k] N.functionField, e (P.germToFunctionField U s) = z := by
  letI := functionFieldAlgebra p
  letI := functionFieldAlgebra q
  let R := Γ(P, U)
  let K := P.functionField
  let L := N.functionField
  let A := CommRingCat.of (Polynomial k)
  let e : R ≅ A := U.topIso.symm ≪≫ asIso a.hom.appTop ≪≫ Scheme.ΓSpecIso A
  let hU : IsAffineOpen U := by
    change IsAffine U.toScheme
    exact IsAffine.of_isIso a.inv
  haveI : IsFractionRing R K := functionField_isFractionRing_of_isAffineOpen P U hU
  letI : Algebra A K := ((algebraMap R K).comp e.symm.commRingCatIsoToRingEquiv.toRingHom).toAlgebra
  haveI : IsFractionRing A K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv K e.commRingCatIsoToRingEquiv).mp inferInstance
  have he (c : k) : algebraMap A K (Polynomial.C c) = algebraMap k K c := by
    let j := a.hom ≫ U.ι
    have h₁ : (j ≫ p).appTop ≫ (Scheme.ΓSpecIso A).hom =
        (Scheme.ΓSpecIso (.of k)).hom ≫ CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k) := by
      rw [Category.assoc, hover, Scheme.ΓSpecIso_naturality]
    have h₂ : p.appLE ⊤ U (by simp) ≫ e.hom =
        (j ≫ p).appTop ≫ (Scheme.ΓSpecIso A).hom := by
      have H := Scheme.Hom.appLE_comp_appLE j p ⊤ U ⊤ (by simp) (by simp [j])
      have Hj := Scheme.Hom.appLE_comp_appLE a.hom U.ι U ⊤ ⊤ (by simp) (by simp)
      have Htop {X Y : Scheme.{u}} (g : X ⟶ Y) :
          g.appLE ⊤ ⊤ (by simp) = g.appTop := by
        unfold Scheme.Hom.appLE Scheme.Hom.appTop
        simp
      rw [inclusion_appLE_top, Htop] at Hj
      rw [Htop] at H
      change p.appLE ⊤ U (by simp) ≫
        (U.topIso.inv ≫ a.hom.appTop ≫ (Scheme.ΓSpecIso A).hom) = _
      rw [← Category.assoc U.topIso.inv a.hom.appTop, Hj, ← Category.assoc, H]
    have h₃ : e.inv (Polynomial.C c) =
        p.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of k)).inv c) := by
      apply (ConcreteCategory.bijective_of_isIso e.hom).1
      have H := congrArg (fun g : Γ(Spec (.of k), ⊤) ⟶ A ↦
        g ((Scheme.ΓSpecIso (.of k)).inv c)) (h₂.trans h₁)
      have HC : ((Scheme.ΓSpecIso (.of k)).inv ≫ (Scheme.ΓSpecIso (.of k)).hom ≫
          CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) c = Polynomial.C c := by simp
      change e.hom (e.inv (Polynomial.C c)) = _
      rw [show e.hom (e.inv (Polynomial.C c)) = Polynomial.C c from
        congrArg (fun g : A ⟶ A ↦ g (Polynomial.C c)) e.inv_hom_id]
      exact HC.symm.trans H.symm
    change P.germToFunctionField U (e.inv (Polynomial.C c)) = _
    rw [h₃]
    letI : Nonempty (⊤ : P.Opens) := ⟨⟨genericPoint P, trivial⟩⟩
    change _ = P.germToFunctionField ⊤ (p.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
    have hp : p.appTop ≫ P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
        p.appLE ⊤ U (by simp) := by
      unfold Scheme.Hom.appLE Scheme.Hom.appTop
      rfl
    rw [← hp]
    exact germToFunctionField_res_apply le_top _
  let inj : Function.Injective ((Polynomial.aeval z).toRingHom : Polynomial k →+* L) :=
    transcendental_iff_injective.mp hz
  let ι := IsFractionRing.lift (A := A) (K := K) (L := L) inj
  have hι (c : k) : ι (algebraMap k K c) = algebraMap k L c := by
    rw [← he, IsFractionRing.lift_algebraMap]
    exact Polynomial.aeval_C z c
  refine ⟨⟨ι, hι⟩, ?_⟩
  have hes : e.hom s = Polynomial.X := by
    change (Scheme.ΓSpecIso A).hom (a.hom.appTop (U.topIso.inv s)) = _
    rw [hs]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso A).inv_hom_id) _
  have H : algebraMap A K Polynomial.X = P.germToFunctionField U s := by
    rw [← hes]
    change P.germToFunctionField U ((e.hom ≫ e.inv) s) = _
    rw [e.hom_inv_id]
    rfl
  rw [← H]
  exact (IsFractionRing.lift_algebraMap inj Polynomial.X).trans (Polynomial.aeval_X z)

private theorem normalCurvePrincipalDegree {k : Type u} [Field k]
    (X : NormalProperCurve k) (z : X.scheme.functionFieldˣ) :
    letI : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.structureMap
    ∑ᶠ x : X.scheme, (X.structureMap.residueDegree x : ℤ) * Scheme.ord z.val x = 0 := by
  letI : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.structureMap
  letI : CompactSpace X.scheme := QuasiCompact.compactSpace_of_compactSpace X.structureMap
  letI := functionFieldAlgebra X.structureMap
  by_cases hz : IsAlgebraic k z.val
  · exact finsum_eq_zero_of_forall_eq_zero fun x ↦
      mul_eq_zero_of_right _ (order_eq_zero_of_isAlgebraic X.structureMap z hz x)
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of k)) 1
  obtain ⟨e, ha⟩ := SchemeFoundations.RelativeProjectiveSpace.projectiveLine k C
  choose a hchart hover hcoord using ha
  let P := (projectiveSpace (Spec (.of k)) 1).left
  let p := (projectiveSpace (Spec (.of k)) 1).hom
  haveI : IsProper p := SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of k)) 1
  haveI : IsIntegral (projectiveLineModel k) := projectiveLineModel_isIntegral k
  haveI : IsIntegral P := IsIntegral.of_isIso e.hom
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI := functionFieldAlgebra p
  have hNor : _root_.Specs.SchemeFoundations.NormalSchemes.isNormal P := by
    intro x
    refine ⟨inferInstance, ?_⟩
    letI : IsIntegrallyClosed ((projectiveLineModel k).presheaf.stalk (e.inv x)) :=
      (projectiveLineModel_isNormal k (e.inv x)).2
    let r : (projectiveLineModel k).presheaf.stalk (e.inv x) ≅ P.presheaf.stalk x :=
      asIso (e.inv.stalkMap x)
    exact IsIntegrallyClosed.of_equiv r.commRingCatIsoToRingEquiv
  haveI : IsProper (e.hom ≫ p) := inferInstance
  have hd : topologicalKrullDim P = 1 :=
    (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans
      (projectiveLineModel_dimension k (e.hom ≫ p))
  let Y : NormalProperCurve k :=
    { scheme := P
      structureMap := p
      isCurve := ⟨inferInstance, inferInstance, inferInstance, hd⟩
      normal := hNor }
  let U := C.opens 0
  letI : Nonempty U := ⟨(a false).hom (origin k)⟩
  let t := P.germToFunctionField U (C.coord 0 1)
  obtain ⟨ι, hι⟩ := coordinateFieldEmbedding p X.structureMap U (a false)
    (C.coord 0 1) (hover false) (hcoord false) z.val hz
  change ι t = z.val at hι
  have ht : t ≠ 0 := by
    intro hzero
    exact z.ne_zero (by simpa [hzero] using hι.symm)
  let T := Units.mk0 t ht
  obtain ⟨g, hg, _⟩ :=
    SchemeFoundations.NormalCurveExtension.existsUniqueCurveHom k X Y ι
  let f := g.val
  letI : IsDominant f := g.property.2
  have hcomm : f ≫ p = X.structureMap := g.property.1
  have hnon : Specs.IntegralCurves.nonconstant f :=
    (IntegralCurves.dominant_iff_nonconstant X Y f hcomm).mp inferInstance
  obtain ⟨_, hfinite, _, _, hfield, _⟩ :=
    FiniteMapsOfNormalCurves.finiteLocallyFree_degree X Y f hcomm hnon
  letI : IsFinite f := hfinite
  letI : Algebra P.functionField X.scheme.functionField := (genericStalkMap f).hom.toAlgebra
  letI : Module.Finite P.functionField X.scheme.functionField := hfield
  have hf : genericStalkMap f t = z.val :=
    (congrArg (fun u : P.functionField →+* X.scheme.functionField ↦ u t) hg).trans hι
  let d := Module.finrank P.functionField X.scheme.functionField
  have H := degree_eq_of_fibreOrders f p (Units.map (genericStalkMap f).hom.toMonoidHom T)
    (T ^ d) (by
      intro y
      have h := finiteNorm_fibreOrders p hd X.isCurve.2.2.2 hNor X.normal f hfield T y
      rwa [show genericStalkMap f T.val =
          algebraMap P.functionField X.scheme.functionField T.val from rfl,
        Algebra.norm_algebraMap] at h)
  change (∑ᶠ x, ((f ≫ p).residueDegree x : ℤ) * Scheme.ord (genericStalkMap f t) x) =
    ∑ᶠ y, (p.residueDegree y : ℤ) * Scheme.ord (T.val ^ d) y at H
  rw [hcomm, hf] at H
  rw [H]
  simp_rw [ord_pow, mul_left_comm _ (d : ℤ)]
  rw [← mul_finsum']
  · exact mul_eq_zero_of_right _ (lineParameter_degree C hd e a hchart hover hcoord)
  · letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
    exact (finite_support_ord T).subset (fun x hx hzero ↦ hx (by simp [hzero]))

/-- The weighted degree of a principal divisor on a proper integral curve is zero. -/
theorem principalDegreeZero : principalDegreeZeroType.{u} := by
  intro k _ C _ p _ hd a
  let ν := fromNormalization C
  let N := normalization C
  obtain ⟨hN, hInt, hFin, hSurj, _⟩ := FiniteNormalizationTheorem.finiteNormalization k C p
  letI : IsIntegral N := hInt
  letI : IsFinite ν := hFin
  letI : IsDominant ν := ⟨hSurj.denseRange⟩
  let q := ν ≫ p
  letI : IsProper q := inferInstance
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian q
  letI : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace q
  have hdN : topologicalKrullDim N = 1 := (normalization_dimension p hSurj).trans hd
  let X : NormalProperCurve k :=
    { scheme := N
      structureMap := q
      isCurve := ⟨hInt, inferInstance, inferInstance, hdN⟩
      normal := hN }
  let aN := Units.map (genericStalkMap ν).hom.toMonoidHom a
  have hdegree := degree_eq_of_fibreOrders ν p aN a (normalization_fibreOrders p hd hdN a)
  exact hdegree.symm.trans (normalCurvePrincipalDegree X aN)

/-- The degree of the resulting zero-cycle vanishes over the specified field. -/
theorem principalCycleDegreeZero : principalCycleDegreeZeroType.{u} :=
  principalCycleDegreeZero_of_sum principalDegreeZero

end

end SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
