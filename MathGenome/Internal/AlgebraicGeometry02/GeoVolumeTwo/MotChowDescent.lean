import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Localization.BaseChange
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotChowDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Cycles
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.FieldTheory.Normal.Closure
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Limits

universe u

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open scoped TensorProduct AlgebraicGeometry

noncomputable section
namespace GeoVolumeTwo.MotChowDescent

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
variable {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X] {r : ℤ}

theorem weightedConjugateSum [IsAlgClosed K] [FiniteDimensional k L]
    {V : Type u} [AddCommGroup V] [Module ℚ V] (f : (L →ₐ[k] K) → V)
    (x : V) (h : ∀ i, f i = x) :
    (Field.finInsepDegree k L : ℚ) • (∑ᶠ i, f i) = (Module.finrank k L : ℚ) • x := by
  classical
  let := Fintype.ofFinite (L →ₐ[k] K)
  rw [finsum_eq_sum_of_fintype, ← Field.finSepDegree_mul_finInsepDegree,
    Field.finSepDegree_eq_of_isAlgClosed k L K, Nat.card_eq_fintype_card]
  simp only [h, Finset.sum_const, Finset.card_univ, Nat.cast_mul, mul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_comm]


variable (D : Diagram p K r)

theorem Transfer.leftInverse {E : Index k K} (T : Transfer D E) :
    Function.LeftInverse
      (fun y => (Module.finrank k E.val : ℚ)⁻¹ • rationalMap T.push y) (D.finite E).map := by
  intro x
  change (Module.finrank k E.val : ℚ)⁻¹ • rationalMap T.push ((D.finite E).map x) = x
  rw [T.degree, inv_smul_smul₀]
  exact_mod_cast Module.finrank_pos.ne'

theorem descendFixed [IsAlgClosure k K] {E : Index k K} (T : Transfer D E)
    (x : ChowQ (stage p E.val) r) (hx : Fixed D ((D.toClosure E).map x)) :
    D.base.map ((Module.finrank k E.val : ℚ)⁻¹ • rationalMap T.push x) =
      (D.toClosure E).map x := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  rw [map_smul, T.trace, weightedConjugateSum (fun i =>
    (D.action (T.conjugate i)).map ((D.toClosure E).map x)) _
      (fun i => hx (T.conjugate i)), inv_smul_smul₀]
  exact_mod_cast Module.finrank_pos.ne'

theorem descentOfTransfer [IsAlgClosure k K] (C : Continuity D)
    (T : ∀ E, Nonempty (Transfer D E)) (inv : ∀ x, Fixed D (D.base.map x)) :
    Descent D := by
  constructor
  · let E : Index k K := ⟨⊥, inferInstance⟩
    obtain ⟨t⟩ := T E
    intro x y h
    apply (Transfer.leftInverse D t).injective
    apply C.inject E
    rw [C.triangle, C.triangle, h]
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      exact inv x
    · intro hy
      obtain ⟨E, x, rfl⟩ := C.exhaustive y
      obtain ⟨t⟩ := T E
      exact ⟨_, descendFixed D t x hy⟩

theorem exhaustiveOfCycles
    (compat : ∀ E F h x,
      (D.toClosure F).map ((D.transition E F h).map x) = (D.toClosure E).map x)
    (cycles : ∀ c : Cycles (stage p K) r, ∃ (E : Index k K) (a : Cycles (stage p E.val) r),
      extendCycles (change p E.val.val) r a = c) :
    ∀ y, ∃ E x, (D.toClosure E).map x = y := by
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul q b =>
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence (stage p K) r) b
    obtain ⟨E, a, rfl⟩ := cycles c
    refine ⟨E, q ⊗ₜ[ℤ] (QuotientAddGroup.mk' (RationalEquivalence (stage p E.val) r) a), ?_⟩
    exact congrArg (fun z => q ⊗ₜ[ℤ] z) (DFunLike.congr_fun (D.toClosure E).lifts a)
  | add x y hx hy =>
    obtain ⟨E, a, rfl⟩ := hx
    obtain ⟨F, b, rfl⟩ := hy
    let G : Index k K := ⟨E.val ⊔ F.val, inferInstance⟩
    refine ⟨G, (D.transition E G le_sup_left).map a +
      (D.transition F G le_sup_right).map b, ?_⟩
    rw [map_add, compat, compat]


open scoped nonZeroDivisors

theorem rationalInjective {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (kill : ∀ a, f a = 0 → (1 : ℚ) ⊗ₜ[ℤ] a = 0) :
    Function.Injective (rationalMap f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨⟨a,n⟩, h⟩ := IsLocalizedModule.surj ℤ⁰ (TensorProduct.mk ℤ ℚ A 1) x
  change n.val • x = (1 : ℚ) ⊗ₜ[ℤ] a at h
  have hf : TensorProduct.mk ℤ ℚ B 1 (f a) = TensorProduct.mk ℤ ℚ B 1 0 := by
    rw [map_zero]
    change rationalMap f ((1 : ℚ) ⊗ₜ[ℤ] a) = 0
    rw [← h, map_zsmul, hx, smul_zero]
  obtain ⟨m,hm⟩ := IsLocalizedModule.exists_of_eq (S := ℤ⁰) hf
  change m.val • f a = m.val • (0 : B) at hm
  rw [smul_zero, ← map_zsmul] at hm
  have hh := kill _ hm
  rw [TensorProduct.tmul_smul, ← h,
    ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hh
  have nz (i : ℤ⁰) : (i.val : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero i.property
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (nz m))).resolve_left (nz n)

theorem Pull.apply_mk [IsNoetherian Y] {f : Y ⟶ X} (P : Pull f r) (c : Cycles X r) :
    P.integral (QuotientAddGroup.mk' (RationalEquivalence X r) c) =
      QuotientAddGroup.mk' (RationalEquivalence Y r) (extendCycles f r c) :=
  DFunLike.congr_fun P.lifts c

theorem injectOfRelations (E : Index k K)
    (inj : ∀ (F : Index k K) (h : E.val ≤ F.val), Function.Injective (D.transition E F h).map)
    (relations : ∀ a : Cycles (stage p E.val) r,
      extendCycles (change p E.val.val) r a ∈ RationalEquivalence (stage p K) r →
      ∃ (F : Index k K) (h : E.val ≤ F.val),
        extendCycles (change p (IntermediateField.inclusion h)) r a ∈
          RationalEquivalence (stage p F.val) r) :
    Function.Injective (D.toClosure E).map := by
  apply rationalInjective
  intro x hx
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence (stage p E.val) r) x
  rw [Pull.apply_mk] at hx
  obtain ⟨F, h, hf⟩ := relations a ((QuotientAddGroup.eq_zero_iff _).mp hx)
  apply inj F h
  rw [map_zero]
  change (1 : ℚ) ⊗ₜ[ℤ] ((D.transition E F h).integral _) = 0
  have he : QuotientAddGroup.mk' (RationalEquivalence (stage p F.val) r) _ = (0 : Chow (stage p F.val) r) := (QuotientAddGroup.eq_zero_iff _).mpr hf
  rw [Pull.apply_mk, he,
    TensorProduct.tmul_zero]


theorem extendEmbedding [IsAlgClosure k K] (E : Index k K) (i : E.val →ₐ[k] K) :
    ∃ σ : K ≃ₐ[k] K, ∀ x : E.val, σ x.val = i x := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k K := IsAlgClosure.isAlgebraic
  exact ⟨AlgEquiv.ofBijective (i.liftNormal K) (AlgHom.normal_bijective k K K _),
    fun x => i.liftNormal_commutes K x⟩

omit [AlgebraicGeometry.IsNoetherian X] in
theorem finiteProj (p : X ⟶ Spec (.of k)) (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] : IsFinite (proj p L) := by
  have : IsFinite (specMap k L) :=
    IsFinite.SpecMap_iff _ |>.mpr (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite k L))
  exact inferInstanceAs (IsFinite (pullback.fst _ _))


omit [AlgebraicGeometry.IsNoetherian X] in
theorem flatProj (p : X ⟶ Spec (.of k)) (L : Type u) [Field L] [Algebra k L] :
    Flat (proj p L) := by
  have : Flat (specMap k L) := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k L)
  exact inferInstanceAs (Flat (pullback.fst _ _))

omit [AlgebraicGeometry.IsNoetherian X] in
theorem pureZero (f : Y ⟶ X) [IsFinite f] : PureRelativeDimension f 0 := by
  intro x z _
  let S := closure ({z} : Set (f.fiber x))
  let w : S := ⟨z, subset_closure (Set.mem_singleton z)⟩
  have : Nonempty (TopologicalSpace.IrreducibleCloseds S) :=
    ⟨⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  simp only [Nat.cast_zero]
  exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology S) Order.krullDim_nonneg

def Pull.ofRelations [IsNoetherian Y] (f : Y ⟶ X) (r : ℤ)
    (h : RationalEquivalence X r ≤ (RationalEquivalence Y r).comap (extendCycles f r)) :
    Pull f r where
  integral := QuotientAddGroup.map _ _ _ h
  lifts := rfl

def finitePull (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : Y ⟶ X) [Flat f] [IsFinite f] [IsNoetherian Y] (r : ℤ) : Pull f r := by
  apply Pull.ofRelations
  have h := SchemeFoundations.FlatPullbackOnChow.preservesRelations p f 0 (pureZero f) r
  unfold Specs.SchemeFoundations.FlatPullbackOnChow.PreservesRelations flatPull at h
  rw [show r + ((0 : ℕ) : ℤ) = r from add_zero r] at h
  exact h

def pullFiniteStage (E : Index k K) : Pull (proj p E.val) r := by
  have := finiteProj p E.val
  have := flatProj p E.val
  exact finitePull p _ _


omit [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType p] [QuasiCompact p] in
theorem changeSquare (i : L →ₐ[k] K) :
    IsPullback (change p i) (pullback.snd p (specMap k K))
      (pullback.snd p (specMap k L)) (Spec.map (CommRingCat.ofHom i.toRingHom)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p (specMap k L))
  have h : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ specMap k L = specMap k K := by
    unfold specMap
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact i.commutes x
  unfold change
  rw [pullback.lift_fst, h]
  exact IsPullback.of_hasPullback _ _


omit [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType p] [QuasiCompact p] in
theorem flatChange (i : L →ₐ[k] K) : Flat (change p i) := by
  apply MorphismProperty.of_isPullback (P := @Flat) (changeSquare i).flip
  apply HasRingHomProperty.Spec_iff.mpr
  let : Algebra L K := i.toRingHom.toAlgebra
  exact inferInstanceAs (Module.Flat L K)

def pullChange (i : L →ₐ[k] K) (hi : i.toRingHom.Finite) :
    Pull (change p i) r := by
  have : IsFinite (change p i) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (changeSquare i).flip
      (IsFinite.SpecMap_iff _ |>.mpr hi)
  have := flatChange (p := p) i
  exact finitePull (pullback.snd p (specMap k L)) _ _

def pullTransition (E F : Index k K) (h : E.val ≤ F.val) :
    Pull (change p (IntermediateField.inclusion h)) r := by
  apply pullChange
  apply RingHom.Finite.of_comp_finite (f := algebraMap k E.val)
  rw [show (IntermediateField.inclusion h).toRingHom.comp (algebraMap k E.val) =
    algebraMap k F.val by apply RingHom.ext; exact (IntermediateField.inclusion h).commutes]
  exact RingHom.finite_algebraMap.mpr inferInstance

def pullAction (σ : K ≃ₐ[k] K) : Pull (change p σ.toAlgHom) r :=
  pullChange _ (RingHom.Finite.of_surjective _ σ.surjective)

def diagramOfRelations
    (base : RationalEquivalence X r ≤
      (RationalEquivalence (stage p K) r).comap (extendCycles (proj p K) r))
    (stages : ∀ E : Index k K, RationalEquivalence (stage p E.val) r ≤
      (RationalEquivalence (stage p K) r).comap (extendCycles (change p E.val.val) r)) :
    Diagram p K r where
  base := Pull.ofRelations _ _ base
  finite := pullFiniteStage
  toClosure E := Pull.ofRelations _ _ (stages E)
  transition := pullTransition
  action := pullAction


open private idealComap_isPullback genericDimensionOverFieldExtension_integral
  pureRelativeDimension_baseChange from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange

open SchemeFoundations
open TopologicalSpace

omit [AlgebraicGeometry.IsNoetherian X] in
theorem extensionDimension (K : Type u) [Field K] [Algebra k K] (x : CyclePoint X r) :
    topologicalKrullDim (inverseImageClosure (proj p K) x.val).subscheme ≤ dimBound r := by
  let I := reducedClosureIdeal x.val
  have : IsIntegral I.subscheme := ChowCycleGroups.reducedClosureIntegral x.val
  have sq := (idealComap_isPullback I (proj p K)).flip.paste_vert
    (IsPullback.of_hasPullback p (specMap k K))
  apply FlatCycleFunctoriality.dimension_le_of_generic
  intro z hz
  rw [genericDimensionOverFieldExtension_integral k K (I.subschemeι ≫ p) _ _ sq z hz]
  refine (topologicalKrullDim_subspace_le I.subscheme _).trans ?_
  change topologicalKrullDim (reducedClosure x.val) ≤ _
  rw [ChowCycleGroups.reducedClosureDimension, x.property.2, dimBound, ite_eq_left x.property.1]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem extendSingle [IsNoetherian Y] (f : Y ⟶ X) (x : CyclePoint X r) :
    extendCycles f r (Finsupp.single x 1) =
      closedCycle r (inverseImageClosure f x.val).subschemeι := by
  simp only [extendCycles, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]

theorem extendClosed [IsNoetherian Y] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : Y ⟶ X) [IsFinite f] [Flat f]
    (I : X.IdealSheafData) (h : topologicalKrullDim I.subscheme ≤ dimBound r) :
    extendCycles f r (closedCycle r I.subschemeι) =
      closedCycle r (I.comap f).subschemeι := by
  have e := SchemeFoundations.FlatPullbackOnChow.fundamentalCyclePullback p f 0
    (pureZero f) I r h
  unfold flatPull at e
  rw [show r + ((0 : ℕ) : ℤ) = r from add_zero r] at e
  exact e


omit [AlgebraicGeometry.IsNoetherian X] in
theorem cycleFixed (σ : K ≃ₐ[k] K) (c : Cycles X r) :
    extendCycles (change p σ.toAlgHom) r (extendCycles (proj p K) r c) =
      extendCycles (proj p K) r c := by
  have : IsFinite (change p σ.toAlgHom) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (changeSquare σ.toAlgHom).flip
      (IsFinite.SpecMap_iff _ |>.mpr (RingHom.Finite.of_surjective _ σ.surjective))
  have := flatChange (p := p) σ.toAlgHom
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single x m =>
    rw [← Finsupp.smul_single_one x m, map_zsmul, map_zsmul, extendSingle,
      extendClosed (pullback.snd p (specMap k K)) _ _ (extensionDimension K x (p := p))]
    unfold inverseImageClosure
    rw [← Scheme.IdealSheafData.comap_comp]
    unfold change proj
    rw [pullback.lift_fst]

theorem baseFixed (x : ChowQ X r) : Fixed D (D.base.map x) := by
  intro σ
  have e : (D.action σ).integral.comp D.base.integral = D.base.integral := by
    apply DFunLike.ext
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) y
    erw [AddMonoidHom.comp_apply, Pull.apply_mk, Pull.apply_mk, cycleFixed]
  change ((rationalMap (D.action σ).integral).comp (rationalMap D.base.integral)) x = _
  rw [← Cycles.rationalMap_comp, e]


theorem descentFromGeometry [IsAlgClosure k K] (C : Continuity D)
    (T : ∀ E, Nonempty (Transfer D E)) : Descent D :=
  descentOfTransfer D C T (baseFixed D)

open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open _root_.Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)

section Operations
variable {q : Y ⟶ Spec (.of k)} [LocallyOfFiniteType q] [QuasiCompact q]
  [IsNoetherian Y] (f : X ⟶ Y) (g : stage p K ⟶ stage q K)

theorem properComparison [IsProper f] [IsProper g]
    (B : Pull (proj q K) r) (A : Pull (proj p K) r)
    (h : ∀ c, extendCycles (proj q K) r (properPush f r c) =
      properPush g r (extendCycles (proj p K) r c)) :
    ∃ (P : Chow X r →+ Chow Y r) (Q : Chow (stage p K) r →+ Chow (stage q K) r),
      LiftsProperPush f r P ∧ LiftsProperPush g r Q ∧
      B.map.comp (rationalMap P) = (rationalMap Q).comp A.map := by
  obtain ⟨P,hP,_⟩ := Cycles.chowPushExists q f r
  obtain ⟨Q,hQ,_⟩ := Cycles.chowPushExists (pullback.snd q (specMap k K)) g r
  refine ⟨P,Q,hP,hQ,?_⟩
  unfold Pull.map
  erw [← Cycles.rationalMap_comp, ← Cycles.rationalMap_comp]
  apply congrArg rationalMap
  apply DFunLike.ext
  intro x
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) x
  have hp := DFunLike.congr_fun hP c
  have hq := DFunLike.congr_fun hQ (extendCycles (proj p K) r c)
  erw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at hp hq
  erw [AddMonoidHom.comp_apply, hp, Pull.apply_mk, AddMonoidHom.comp_apply,
    Pull.apply_mk, hq, h]
  rfl

theorem flatComparison [Flat f] [Flat g]
    (sq : IsPullback (proj p K) g f (proj q K)) (w : f ≫ q = p)
    (e : ℕ) (he : PureRelativeDimension f e)
    (B : Pull (proj q K) r) (A : Pull (proj p K) (r + (e : ℤ)))
    (h : ∀ (hg : PureRelativeDimension g e) c,
      extendCycles (proj p K) (r + (e : ℤ)) (flatPull f r e he c) =
      flatPull g r e hg (extendCycles (proj q K) r c)) :
    ∃ (hg : PureRelativeDimension g e) (a : PreservesRelations f r e he)
        (b : PreservesRelations g r e hg),
        A.map.comp (rationalMap (quotientPull f r e he a)) =
          (rationalMap (quotientPull g r e hg b)).comp B.map := by
  have : LocallyOfFiniteType (f ≫ q) := w.symm ▸ inferInstanceAs (LocallyOfFiniteType p)
  have := locallyOfFiniteType_of_comp f q
  have : LocallyOfFiniteType g :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have hg := pureRelativeDimension_baseChange sq e he
  have a := FlatPullbackOnChow.preservesRelations q f e he r
  have b := FlatPullbackOnChow.preservesRelations (pullback.snd q (specMap k K)) g e hg r
  refine ⟨hg, a, b, ?_⟩
  unfold Pull.map
  rw [← Cycles.rationalMap_comp, ← Cycles.rationalMap_comp]
  apply congrArg rationalMap
  apply DFunLike.ext
  intro x
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence Y r) x
  change A.integral (QuotientAddGroup.mk' (RationalEquivalence X _) (flatPull f r e he c)) =
    quotientPull g r e hg b (B.integral (QuotientAddGroup.mk' (RationalEquivalence Y r) c))
  rw [Pull.apply_mk, Pull.apply_mk, h hg]
  rfl

end Operations


def PreservesClosed {W Z : Scheme.{u}} [IsNoetherian W] [IsNoetherian Z] (f : W ⟶ Z) :=
  ∀ (I : Z.IdealSheafData) (n : ℤ), topologicalKrullDim I.subscheme ≤ dimBound n →
    extendCycles f n (closedCycle n I.subschemeι) = closedCycle n (I.comap f).subschemeι

section
variable {q : Y ⟶ Spec (.of k)} [LocallyOfFiniteType q] [QuasiCompact q]
  [IsNoetherian Y] (f : X ⟶ Y) (g : stage p K ⟶ stage q K)

omit [AlgebraicGeometry.IsNoetherian Y] in
theorem flatCycles [Flat f] [Flat g]
    (sq : IsPullback (proj p K) g f (proj q K)) (w : f ≫ q = p)
    (e : ℕ) (he : PureRelativeDimension f e) (hg : PureRelativeDimension g e)
    (closed : PreservesClosed (proj p K)) (c : Cycles Y r) :
    extendCycles (proj p K) (r + (e : ℤ)) (flatPull f r e he c) =
      flatPull g r e hg (extendCycles (proj q K) r c) := by
  have : LocallyOfFiniteType (f ≫ q) := w.symm ▸ inferInstanceAs (LocallyOfFiniteType p)
  have := locallyOfFiniteType_of_comp f q
  have : LocallyOfFiniteType g :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single y n =>
    have hd : topologicalKrullDim (inverseImageClosure f y.val).subscheme ≤
        dimBound (r + (e : ℤ)) := by
      apply FlatCycleFunctoriality.dimension_le_of_generic
      intro z hz
      obtain ⟨hn, hdim⟩ := ChowCycleGroups.flatInverseImagePure q f e he r y z hz
      rw [hdim, dimBound, ite_eq_left hn]
    rw [← Finsupp.smul_single_one y n, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      ChowCycleGroups.flatPullSingle, extendSingle, closed _ _ hd,
      FlatPullbackOnChow.fundamentalCyclePullback (pullback.snd q (specMap k K)) g e hg
        _ _ (extensionDimension K y (p := q))]
    unfold inverseImageClosure
    apply congrArg (fun I : (stage p K).IdealSheafData => n • closedCycle (r + (e : ℤ)) I.subschemeι)
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, sq.w]

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
theorem properCyclesFinite [IsProper f] [IsProper g] [FiniteDimensional k K]
    (sq : IsPullback (proj p K) g f (proj q K)) (c : Cycles X r) :
    extendCycles (proj q K) r (properPush f r c) =
      properPush g r (extendCycles (proj p K) r c) := by
  have := flatProj q K
  have := finiteProj q K
  obtain ⟨_, h⟩ := Cycles.cycleBaseChange q f (proj q K) (proj p K) g sq 0 (pureZero _)
  have t := DFunLike.congr_fun (h r) c
  unfold flatPull at t
  rw [show r + ((0 : ℕ) : ℤ) = r from add_zero r] at t
  exact t

end


open private range_inverseImageClosure genericPointsIn_range genericAt_topDimension
  pointDim_le_of_mem_closed supportDim_le_of_pointDim_le closedCycle_apply
  pullbackStalkLength flatPull_term_zero from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private closedModulePullbackStalkLength from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality

omit [AlgebraicGeometry.IsNoetherian X] in
theorem pointDim_proj_le {f : Y ⟶ X} {q : Y ⟶ Spec (.of K)}
    (b : IsPullback f q p (specMap k K)) (z : Y) :
    pointDim z ≤ pointDim (f z) := by
  let y := f z
  let I := reducedClosureIdeal y
  have : IsIntegral I.subscheme := ChowCycleGroups.reducedClosureIntegral y
  have sq := (idealComap_isPullback I f).flip.paste_vert
    b
  let j := (inverseImageClosure f y).subschemeι
  have hz : z ∈ Set.range j := by
    unfold j
    rw [range_inverseImageClosure]
    exact subset_closure (Set.mem_singleton y)
  refine (pointDim_le_of_mem_closed j.isClosedEmbedding.isClosed_range hz).trans ?_
  rw [← j.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _]
  apply FlatCycleFunctoriality.dimension_le_of_generic
  intro w hw
  rw [genericDimensionOverFieldExtension_integral k K (I.subschemeι ≫ p) _ _ sq w hw]
  exact (topologicalKrullDim_subspace_le I.subscheme _).trans
    (ChowCycleGroups.reducedClosureDimension y).le

omit [AlgebraicGeometry.IsNoetherian X] in
theorem preimageDim (f : Y ⟶ X) (h : ∀ z : Y, pointDim z ≤ pointDim (f z)) (I : X.IdealSheafData) :
    topologicalKrullDim (I.comap f).subscheme ≤ topologicalKrullDim I.subscheme := by
  let j := (I.comap f).subschemeι
  rw [j.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _,
    I.subschemeι.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _]
  refine supportDim_le_of_pointDim_le j.isClosedEmbedding.isClosed_range _ fun z hz =>
    (h z).trans (pointDim_le_of_mem_closed
      I.subschemeι.isClosedEmbedding.isClosed_range ?_)
  unfold j at hz
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap] at hz
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact hz

theorem closedAtDimension (I : X.IdealSheafData) (x : CyclePoint X r)
    (hd : topologicalKrullDim I.subscheme ≤ dimBound r)
    (hx : x.val ∈ Set.range I.subschemeι) :
    closedCycle r I.subschemeι x =
      ((Module.length (X.presheaf.stalk x.val)
        (ModuleStalk (closedModule I.subschemeι) x.val)).toNat : ℤ) := by
  classical
  rw [closedCycle_apply, ite_eq_left]
  rw [← genericPointsIn_range]
  apply genericAt_topDimension I.subschemeι.isClosedEmbedding.isClosed_range r.toNat _ hx x.property.2
  rw [← I.subschemeι.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _]
  rwa [dimBound, ite_eq_left x.property.1] at hd


theorem closedOff (I : X.IdealSheafData) (x : CyclePoint X r)
    (hx : x.val ∉ Set.range I.subschemeι) : closedCycle r I.subschemeι x = 0 := by
  classical
  rw [closedCycle_apply, ite_eq_right]
  exact fun h => hx (Set.image_subset_range _ _ h)

theorem preservesClosedOfDim [IsNoetherian Y] (f : Y ⟶ X) [Flat f]
    (d : ∀ z : Y, pointDim z ≤ pointDim (f z)) : PreservesClosed f := by
  classical
  intro I n hd


  ext z
  have hz : z.val ∈ Set.range (I.comap f).subschemeι ↔ f z.val ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
      Scheme.IdealSheafData.range_subschemeι]
    rfl
  simp only [extendCycles, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    zmultiplesHom_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]
  by_cases h : f z.val ∈ Set.range I.subschemeι
  · have hy : HasDimension (pointDim (f z.val)) n := by
      refine ⟨z.property.1, le_antisymm ?_ (z.property.2 ▸ d z.val)⟩
      refine (pointDim_le_of_mem_closed I.subschemeι.isClosedEmbedding.isClosed_range h).trans ?_
      rw [← I.subschemeι.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _]
      rwa [dimBound, ite_eq_left z.property.1] at hd
    let y : CyclePoint X n := ⟨f z.val, hy⟩
    have hi : z.val ∈ Set.range (inverseImageClosure f y.val).subschemeι := by
      rw [range_inverseImageClosure]
      exact subset_closure (Set.mem_singleton y.val)
    have hb : topologicalKrullDim (inverseImageClosure f y.val).subscheme ≤ dimBound n := by
      refine (preimageDim f d (reducedClosureIdeal y.val)).trans ?_
      change topologicalKrullDim (reducedClosure y.val) ≤ _
      rw [ChowCycleGroups.reducedClosureDimension, hy.2, dimBound, ite_eq_left hy.1]
    rw [Finset.sum_eq_single y]
    · rw [closedAtDimension I y hd h,
        closedAtDimension _ z hb hi,
        closedAtDimension _ z ((preimageDim f d I).trans hd) (hz.mpr h),
        ← closedModulePullbackStalkLength f I z.val,
        pullbackStalkLength f _ (ChowCycleGroups.closedModuleCoherent _) z.val,
        ENat.toNat_mul, Nat.cast_mul]
    · intro w _ hn
      rw [flatPull_term_zero f w z (fun e => hn (Subtype.ext e.symm)), mul_zero]
    · intro hm
      rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
  · rw [closedOff _ z (mt hz.mp h)]
    apply Finset.sum_eq_zero
    intro y hy
    have hm : f z.val ≠ y.val := by
      intro e
      exact Finsupp.mem_support_iff.mp hy (closedOff _ _ (e ▸ h))
    rw [flatPull_term_zero f y z hm, mul_zero]


theorem preservesClosed (K : Type u) [Field K] [Algebra k K] : PreservesClosed (proj p K) := by
  have := flatProj p K
  exact preservesClosedOfDim _ (pointDim_proj_le (IsPullback.of_hasPullback p (specMap k K)))

omit [AlgebraicGeometry.IsNoetherian X] in
theorem dimChange (i : L →ₐ[k] K) (z : stage p K) :
    pointDim z ≤ pointDim (change p i z) := by
  let : Algebra L K := i.toRingHom.toAlgebra
  exact pointDim_proj_le (k := L) (K := K) (p := pullback.snd p (specMap k L))
    (q := pullback.snd p (specMap k K)) (f := change p i) (changeSquare i) z

omit [AlgebraicGeometry.IsNoetherian X] in
theorem preservesChange (i : L →ₐ[k] K) : PreservesClosed (change p i) := by
  have := flatChange (p := p) i
  exact preservesClosedOfDim _ (dimChange i)

omit [AlgebraicGeometry.IsNoetherian X] in
theorem cycleComp {Z : Scheme.{u}} [IsNoetherian Y] [IsNoetherian Z]
    {f : Y ⟶ X} {g : Z ⟶ Y} {a : Z ⟶ X} (w : g ≫ f = a)
    (d : ∀ z : Y, pointDim z ≤ pointDim (f z)) (hg : PreservesClosed g)
    (c : Cycles X r) : extendCycles g r (extendCycles f r c) = extendCycles a r c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single y m =>
      have hd : topologicalKrullDim (inverseImageClosure f y.val).subscheme ≤ dimBound r := by
        refine (preimageDim f d (reducedClosureIdeal y.val)).trans ?_
        change topologicalKrullDim (reducedClosure y.val) ≤ _
        rw [ChowCycleGroups.reducedClosureDimension, y.property.2, dimBound, ite_eq_left y.property.1]
      rw [← Finsupp.smul_single_one y m, map_zsmul, map_zsmul, map_zsmul, extendSingle,
        extendSingle, hg _ _ hd]
      apply congrArg (fun I : Z.IdealSheafData => m • closedCycle r I.subschemeι)
      unfold inverseImageClosure
      rw [← Scheme.IdealSheafData.comap_comp, w]

theorem pullComp {Z : Scheme.{u}} [IsNoetherian Y] [IsNoetherian Z]
    {f : Y ⟶ X} {g : Z ⟶ Y} {a : Z ⟶ X} (w : g ≫ f = a)
    (d : ∀ z : Y, pointDim z ≤ pointDim (f z)) (hg : PreservesClosed g)
    (P : Pull f r) (Q : Pull g r) (R : Pull a r) (x : ChowQ X r) :
    Q.map (P.map x) = R.map x := by
  have hc := cycleComp (r := r) w d hg
  have he : Q.integral.comp P.integral = R.integral := by
    apply DFunLike.ext
    intro y
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) y
    erw [AddMonoidHom.comp_apply, Pull.apply_mk, Pull.apply_mk, hc, Pull.apply_mk]
  change ((rationalMap Q.integral).comp (rationalMap P.integral)) x = _
  rw [← Cycles.rationalMap_comp, he]

theorem triangle (E : Index k K) (x : ChowQ X r) :
    (D.toClosure E).map ((D.finite E).map x) = D.base.map x :=
  pullComp (pullback.lift_fst _ _ _) (pointDim_proj_le (IsPullback.of_hasPullback p
    (specMap k E.val))) (preservesChange E.val.val) _ _ _ x


omit [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType p] [QuasiCompact p] in
theorem changeTower (E F : Index k K) (h : E.val ≤ F.val) :
    change p F.val.val ≫ change p (IntermediateField.inclusion h) = change p E.val.val := by
  apply pullback.hom_ext
  · simp [change, proj]
  · simp only [change, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Spec.map_comp]
    rfl

theorem compat (E F : Index k K) (h : E.val ≤ F.val) (x : ChowQ (stage p E.val) r) :
    (D.toClosure F).map ((D.transition E F h).map x) = (D.toClosure E).map x :=
  pullComp (changeTower E F h) (dimChange (IntermediateField.inclusion h))
    (preservesChange F.val.val) _ _ _ x

theorem continuityOfGeometry
    (cycles : ∀ c : Cycles (stage p K) r, ∃ (E : Index k K) (a : Cycles (stage p E.val) r),
      extendCycles (change p E.val.val) r a = c)
    (relations : ∀ (E : Index k K) (a : Cycles (stage p E.val) r),
      extendCycles (change p E.val.val) r a ∈ RationalEquivalence (stage p K) r →
      ∃ (F : Index k K) (h : E.val ≤ F.val),
        extendCycles (change p (IntermediateField.inclusion h)) r a ∈
          RationalEquivalence (stage p F.val) r)
    (inj : ∀ E F h, Function.Injective (D.transition E F h).map) : Continuity D where
  cycles := cycles
  relations := relations
  inject E := injectOfRelations D E (inj E) (relations E)
  triangle := triangle D
  compat := compat D
  exhaustive := exhaustiveOfCycles D (compat D) cycles

theorem operationsOfProper
    (proper : ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosure k K]
      {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
      [LocallyOfFiniteType p] [QuasiCompact p] [LocallyOfFiniteType q] [QuasiCompact q]
      (f : X ⟶ Y) (g : stage p K ⟶ stage q K)
      (_ : IsPullback (proj p K) g f (proj q K)) (_ : f ≫ q = p)
      (_ : g ≫ pullback.snd q (specMap k K) = pullback.snd p (specMap k K))
      [IsProper f] [IsProper g] (r : ℤ) (c : Cycles X r),
      extendCycles (proj q K) r (properPush f r c) =
        properPush g r (extendCycles (proj p K) r c)) :
    _root_.Specs.GeoVolumeTwo.MotChowDescent.operationsType.{u} := by
  intro k K _ _ _ _ X Y p q _ _ _ _ f g sq w w' r B
  have := _root_.Specs.SchemeFoundations.CartierRestrictionOfCycles.noetherianSource p
  have := _root_.Specs.SchemeFoundations.CartierRestrictionOfCycles.noetherianSource q
  constructor
  · intro _ _ A
    exact properComparison f g B A (proper p q f g sq w w' r)
  · intro _ _ e h A
    exact flatComparison f g sq w e h B A fun hg => flatCycles f g sq w e h hg (preservesClosed K)


omit [AlgebraicGeometry.IsNoetherian X] in
theorem cycleCompat (E F : Index k K) (h : E.val ≤ F.val) (x : Cycles (stage p E.val) r) :
    extendCycles (change p F.val.val) r
      (extendCycles (change p (IntermediateField.inclusion h)) r x) =
        extendCycles (change p E.val.val) r x :=
  cycleComp (changeTower E F h) (dimChange (IntermediateField.inclusion h))
    (preservesChange F.val.val) x

omit [AlgebraicGeometry.IsNoetherian X] in
theorem cyclesOfSingles
    (single : ∀ z : CyclePoint (stage p K) r, ∃ (E : Index k K) (a : Cycles (stage p E.val) r),
      extendCycles (change p E.val.val) r a = Finsupp.single z 1)
    (c : Cycles (stage p K) r) :
    ∃ (E : Index k K) (a : Cycles (stage p E.val) r), extendCycles (change p E.val.val) r a = c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨⟨⊥, inferInstance⟩, 0, map_zero _⟩
  | single z n =>
    obtain ⟨E,a,ha⟩ := single z
    refine ⟨E,n • a,?_⟩
    rw [map_zsmul,ha,Finsupp.smul_single_one]
  | add x y hx hy =>
    obtain ⟨E,a,rfl⟩ := hx
    obtain ⟨F,b,rfl⟩ := hy
    let G : Index k K := ⟨E.val ⊔ F.val, inferInstance⟩
    refine ⟨G, extendCycles (change p (IntermediateField.inclusion
      (show E.val ≤ G.val from le_sup_left))) r a +
      extendCycles (change p (IntermediateField.inclusion
      (show F.val ≤ G.val from le_sup_right))) r b, ?_⟩
    rw [map_add, cycleCompat E G, cycleCompat F G]

theorem Pull.respects [IsNoetherian Y] {f : Y ⟶ X} (P : Pull f r)
    {c : Cycles X r} (h : c ∈ RationalEquivalence X r) :
    extendCycles f r c ∈ RationalEquivalence Y r := by
  have hx : QuotientAddGroup.mk' (RationalEquivalence X r) c = (0 : Chow X r) :=
    (QuotientAddGroup.eq_zero_iff _).mpr h
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact (P.apply_mk c).symm.trans ((congrArg P.integral hx).trans (map_zero _))

theorem relationsOfPrincipal
    (principal : ∀ {Z : Scheme.{u}} (i : Z ⟶ stage p K) [IsClosedImmersion i] [IsIntegral Z],
      HasDimension (topologicalKrullDim Z) (r + 1) →
      letI := LocallyOfFiniteType.isLocallyNoetherian i
      ∀ d ∈ DivisorSpecs.PrincipalWeil Z, ∃ (E : Index k K) (a : Cycles (stage p E.val) r),
        a ∈ RationalEquivalence (stage p E.val) r ∧
        extendCycles (change p E.val.val) r a = principalImage r i d)
    {c : Cycles (stage p K) r} (h : c ∈ RationalEquivalence (stage p K) r) :
    ∃ (E : Index k K) (a : Cycles (stage p E.val) r),
      a ∈ RationalEquivalence (stage p E.val) r ∧ extendCycles (change p E.val.val) r a = c := by
  unfold RationalEquivalence at h
  induction h using AddSubgroup.closure_induction with
  | mem c h =>
    obtain ⟨Z,i,hi,hZ,hd,d,hd',rfl⟩ := h
    exact principal i hd d hd'
  | zero => exact ⟨⟨⊥, inferInstance⟩, 0, zero_mem _, map_zero _⟩
  | neg x _ hx =>
    obtain ⟨E,a,ha,rfl⟩ := hx
    exact ⟨E, -a, neg_mem ha, map_neg _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨E,a,ha,rfl⟩ := hx
    obtain ⟨F,b,hb,rfl⟩ := hy
    let G : Index k K := ⟨E.val ⊔ F.val, inferInstance⟩
    refine ⟨G, _, add_mem ((pullTransition (p := p) E G le_sup_left).respects ha)
      ((pullTransition (p := p) F G le_sup_right).respects hb), ?_⟩
    rw [map_add, cycleCompat E G, cycleCompat F G]


open private genericRingFiniteLength from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality
open private pointDim_closedImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private exists_generic_specializes from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private quotientStalkAlgEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks

theorem genericCoefficient (I : X.IdealSheafData) (z : I.subscheme)
    (hz : z ∈ genericPoints I.subscheme) (d : HasDimension (pointDim (I.subschemeι z)) r) :
    closedCycle r I.subschemeι ⟨I.subschemeι z, d⟩ =
      ((Module.length (I.subscheme.presheaf.stalk z)
        (I.subscheme.presheaf.stalk z)).toNat : ℤ) := by
  classical
  let j := I.subschemeι
  rw [closedCycle_apply, ite_eq_left (Set.mem_image_of_mem _ hz)]
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset
    (Opens.mem_top (j z))
  let V : X.affineOpens := ⟨U, hU⟩
  let := (j.stalkMap z).hom.toAlgebra
  dsimp only
  rw [(CartierRestrictionStalks.closedSubschemeStalkLength I V ⟨j z, hu⟩).1,
      (quotientStalkAlgEquiv I z V hu).toLinearEquiv.length_eq,
      Module.length_eq_of_surjective (j.stalkMap_surjective z)]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem liftGeneric [IsNoetherian Y] {q : Y ⟶ Spec (.of K)} {f : Y ⟶ X}
    (sq : IsPullback f q p (specMap k K)) [Flat f] (y : CyclePoint X r) :
    ∃ x : CyclePoint Y r, f x.val = y.val ∧
      closedCycle r (inverseImageClosure f y.val).subschemeι x ≠ 0 := by
  let I := reducedClosureIdeal y.val
  let J := I.comap f
  have : IsIntegral I.subscheme := ChowCycleGroups.reducedClosureIntegral y.val
  have t := (idealComap_isPullback I f).flip.paste_vert sq
  let a := J.subschemeMap I f (I.le_map_comap f)
  have : Surjective a := MorphismProperty.of_isPullback (P := @Surjective) t.flip inferInstance
  obtain ⟨w, _⟩ := a.surjective (genericPoint I.subscheme)
  obtain ⟨z,hz,_⟩ := exists_generic_specializes w
  have hy : f (J.subschemeι z) = y.val :=
    FlatPullbackOnChow.inverseImageDominates f y.val z hz
  have e : I.subschemeι (a z) = y.val := by
    rw [← Scheme.Hom.comp_apply, show a ≫ I.subschemeι = _ from (idealComap_isPullback I f).w.symm,
      Scheme.Hom.comp_apply]
    exact hy
  have d : HasDimension (pointDim (J.subschemeι z)) r := by
    refine ⟨y.property.1, ?_⟩
    calc
      pointDim (J.subschemeι z) = pointDim z := pointDim_closedImmersion J.subschemeι z
      _ = pointDim (a z) := genericDimensionOverFieldExtension_integral k K
        (I.subschemeι ≫ p) _ _ t z hz
      _ = pointDim (I.subschemeι (a z)) := (pointDim_closedImmersion I.subschemeι (a z)).symm
      _ = _ := (congrArg (fun x : X => pointDim x) e).trans y.property.2
  refine ⟨⟨_, d⟩, hy, ?_⟩
  rw [genericCoefficient J z hz d]
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  exact Int.ofNat_ne_zero.mpr (ENat.toNat_pos Module.length_pos.ne'
    (Module.length_ne_top_iff.mpr (genericRingFiniteLength z hz))).ne'

omit [AlgebraicGeometry.IsNoetherian X] in
theorem cyclesInjective [IsNoetherian Y] {q : Y ⟶ Spec (.of K)} {f : Y ⟶ X}
    (sq : IsPullback f q p (specMap k K)) [Flat f] :
    Function.Injective (extendCycles f r) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  ext y
  obtain ⟨x,hx,hn⟩ := liftGeneric sq y
  have he := DFunLike.congr_fun hc x
  simp only [extendCycles, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    zmultiplesHom_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id, Finsupp.zero_apply] at he
  rw [Finset.sum_eq_single y] at he
  · exact (mul_eq_zero.mp he).resolve_right hn
  · intro a _ ha
    rw [flatPull_term_zero f a x (fun e => ha (Subtype.ext (e.symm.trans hx))), mul_zero]
  · intro ha
    rw [Finsupp.notMem_support_iff.mp ha, zero_mul]


omit [AlgebraicGeometry.IsNoetherian X] in
theorem changeInjective (i : L →ₐ[k] K) : Function.Injective (extendCycles (change p i) r) := by
  let : Algebra L K := i.toRingHom.toAlgebra
  have := flatChange (p := p) i
  exact cyclesInjective (k := L) (K := K) (p := pullback.snd p (specMap k L))
    (q := pullback.snd p (specMap k K)) (f := change p i) (changeSquare i)

omit [AlgebraicGeometry.IsNoetherian X] in
theorem detectRelations
    (lift : ∀ c ∈ RationalEquivalence (stage p K) r,
      ∃ (E : Index k K) (a : Cycles (stage p E.val) r),
        a ∈ RationalEquivalence (stage p E.val) r ∧ extendCycles (change p E.val.val) r a = c)
    (E : Index k K) (a : Cycles (stage p E.val) r)
    (ha : extendCycles (change p E.val.val) r a ∈ RationalEquivalence (stage p K) r) :
    ∃ (F : Index k K) (h : E.val ≤ F.val),
      extendCycles (change p (IntermediateField.inclusion h)) r a ∈
        RationalEquivalence (stage p F.val) r := by
  obtain ⟨F,b,hb,e⟩ := lift _ ha
  let G : Index k K := ⟨E.val ⊔ F.val, inferInstance⟩
  have h : E.val ≤ G.val := le_sup_left
  have j : F.val ≤ G.val := le_sup_right
  have eq : extendCycles (change p (IntermediateField.inclusion h)) r a =
      extendCycles (change p (IntermediateField.inclusion j)) r b := by
    apply changeInjective G.val.val
    rw [cycleCompat E G, cycleCompat F G, e]
  refine ⟨G,h,?_⟩
  rw [eq]
  exact (pullTransition (p := p) F G j).respects hb


open private reducedClosure_genericPoint from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange

theorem reducedCycle (x : CyclePoint X r) :
    closedCycle r (reducedClosureIdeal x.val).subschemeι = Finsupp.single x 1 := by
  classical
  let I := reducedClosureIdeal x.val
  have : IsIntegral I.subscheme := ChowCycleGroups.reducedClosureIntegral x.val
  let z := genericPoint I.subscheme
  have hz : z ∈ genericPoints I.subscheme := by rw [genericPoints_eq_singleton]; exact rfl
  have e : I.subschemeι z = x.val := reducedClosure_genericPoint x.val
  have d : HasDimension (pointDim (I.subschemeι z)) r := e.symm ▸ x.property
  have eq : (⟨I.subschemeι z,d⟩ : CyclePoint X r) = x := Subtype.ext e
  ext y
  by_cases hy : y = x
  · subst y
    rw [Finsupp.single_eq_same]
    have t := genericCoefficient I z hz d
    let : Field (I.subscheme.presheaf.stalk z) := inferInstanceAs (Field I.subscheme.functionField)
    rw [eq, Module.length_eq_one] at t
    exact t
  · rw [Finsupp.single_eq_of_ne hy, closedCycle_apply, ite_eq_right]
    rintro ⟨w,hw,hw'⟩
    rw [genericPoints_eq_singleton] at hw
    have hwz : w = z := hw
    exact hy (Subtype.ext (hw'.symm.trans ((congrArg I.subschemeι hwz).trans e)))

omit [AlgebraicGeometry.IsNoetherian X] in
theorem cyclesOfIdeals
    (ideals : ∀ x : CyclePoint (stage p K) r,
      ∃ (E : Index k K) (I : (stage p E.val).IdealSheafData),
        topologicalKrullDim I.subscheme ≤ dimBound r ∧
        I.comap (change p E.val.val) = reducedClosureIdeal x.val)
    (c : Cycles (stage p K) r) :
    ∃ (E : Index k K) (a : Cycles (stage p E.val) r), extendCycles (change p E.val.val) r a = c := by
  apply cyclesOfSingles _ c
  intro x
  obtain ⟨E,I,hd,he⟩ := ideals x
  refine ⟨E,closedCycle r I.subschemeι,?_⟩
  rw [preservesChange E.val.val I r hd, ← reducedCycle x]
  exact congrArg (fun J : (stage p K).IdealSheafData => closedCycle r J.subschemeι) he

end GeoVolumeTwo.MotChowDescent


end
end

/-! ## Proper base change and the degree formula -/

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace SchemeFoundations
open SchemeFoundations.ChowCycleSpecs
open scoped AlgebraicGeometry
noncomputable section
namespace GeoVolumeTwo.MotChowDescent
open private map_apply_eq_finsum residueDegree_preimmersion pointDim_map_le from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_comp from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private map_reducedClosureIdeal reducedClosure_genericPoint weightedStalkLengths_equalDimension
  genericDimensionOverFieldExtension_integral idealComap_isPullback from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange
open private pointDim_closedImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private genericPointsIn_range genericAt_topDimension flatPull_term_zero from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles

variable {X Y : Scheme.{u}} {r : ℤ}

theorem degreeThroughImmersions {V W : Scheme.{u}} (i : V ⟶ X) (j : W ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] (f : X ⟶ Y) (h : V ⟶ W)
    (w : h ≫ j = i ≫ f) (z : V) : f.residueDegree (i z) = h.residueDegree z := by
  have e := congrArg (fun a : V ⟶ Y => a.residueDegree z) w
  rw [residueDegree_comp, residueDegree_comp, residueDegree_preimmersion i,
    residueDegree_preimmersion j, one_mul, mul_one] at e
  exact e.symm

variable [IsNoetherian X] [IsNoetherian Y]

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
theorem pushVanish (f : X ⟶ Y) [IsProper f] (c : Cycles X r) (y : CyclePoint Y r)
    (off : ∀ x : CyclePoint X r, f x.val = y.val → c x = 0) :
    properPush f r c y = 0 := by
  classical
  simp only [properPush, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    zmultiplesHom_apply, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  have hne := mt (off x) (Finsupp.mem_support_iff.mp hx)
  unfold pushGenerator
  split
  · rw [Finsupp.single_eq_of_ne (fun h => hne (congrArg Subtype.val h.symm)), smul_zero]
  · simp


private theorem restrictFinsum {A B : Type u} (e : A → B) (hi : Function.Injective e)
    (t : B → ℤ) (hs : ∀ b, t b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, t b = ∑ᶠ a, t (e a) := by
  rw [← finsum_mem_range hi, ← finsum_mem_univ t]
  apply finsum_mem_inter_support_eq
  exact (Set.univ_inter _).trans (Set.inter_eq_right.mpr (show Function.support t ⊆ Set.range e
    from fun b hb => hs b hb)).symm

theorem pushClosedAt {W : Scheme.{u}} (I : X.IdealSheafData) (j : W ⟶ Y) [IsClosedImmersion j]
    (f : X ⟶ Y) [IsProper f] (h : I.subscheme ⟶ W) (w : h ≫ j = I.subschemeι ≫ f)
    (v : W) (d : HasDimension (pointDim (j v)) r)
    (gen : ∀ z, h z = v → z ∈ genericPoints I.subscheme)
    (pure : ∀ z ∈ genericPoints I.subscheme, HasDimension (pointDim (I.subschemeι z)) r) :
    properPush f r (closedCycle r I.subschemeι) ⟨j v, d⟩ =
      ∑ᶠ z : {z : I.subscheme // h z = v}, (h.residueDegree z.val : ℤ) *
        (Module.length (I.subscheme.presheaf.stalk z.val)
          (I.subscheme.presheaf.stalk z.val)).toNat := by
  classical
  let c := closedCycle r I.subschemeι
  let T := {x : X // f x = j v}
  let S := {z : I.subscheme // h z = v}
  have comm (z : I.subscheme) : j (h z) = f (I.subschemeι z) :=
    congrArg (fun a : I.subscheme ⟶ Y => a z) w
  let e : S → T := fun z => ⟨I.subschemeι z.val, (comm _).symm.trans (congrArg j z.property)⟩
  have inj : Function.Injective e := fun _ _ he =>
    Subtype.ext (I.subschemeι.isEmbedding.injective (congrArg (fun x : T => x.val) he))
  let t (x : T) := (AlgebraicCycle.mapCoeff f pointDim pointDim x.val : ℤ) * toCycle c x.val
  have hs : ∀ x, t x ≠ 0 → x ∈ Set.range e := by
    intro x hx
    have hn : toCycle c x.val ≠ 0 := fun ha => hx (mul_eq_zero_of_right _ ha)
    have dx : HasDimension (pointDim x.val) r := by
      by_contra hd
      exact hn (toCycle_apply_of_not_dim _ _ hd)
    have mem : x.val ∈ Set.range I.subschemeι := by
      by_contra hm
      exact hn ((toCycle_apply_of_dim c ⟨_,dx⟩).trans (closedOff I _ hm))
    obtain ⟨z,hz⟩ := mem
    have hv := j.isEmbedding.injective ((comm z).trans ((congrArg f hz).trans x.property))
    exact ⟨⟨z,hv⟩, Subtype.ext hz⟩
  rw [← toCycle_apply_of_dim, ChowCycleGroups.properPushMap, map_apply_eq_finsum]
  refine (restrictFinsum e inj t hs).trans (finsum_congr ?_)
  intro z
  have hz := gen z.val z.property
  have dz := pure z.val hz
  have eq : pointDim (I.subschemeι z.val) = pointDim (f (I.subschemeι z.val)) :=
    dz.2.trans (d.2.symm.trans (congrArg (fun y : Y => pointDim y) (e z).property.symm))
  change (AlgebraicCycle.mapCoeff f pointDim pointDim (I.subschemeι z.val) : ℤ) *
    toCycle c (I.subschemeι z.val) = _
  unfold AlgebraicCycle.mapCoeff
  rw [ite_eq_left eq, degreeThroughImmersions _ _ _ _ w,
    show toCycle c (I.subschemeι z.val) = _ from
      (toCycle_apply_of_dim c ⟨_,dz⟩).trans (genericCoefficient I z.val hz dz)]


variable {k K : Type u} [Field k] [Field K] [Algebra k K]

omit [AlgebraicGeometry.IsNoetherian Y] in
theorem genericOfTop (I : Y.IdealSheafData) (v : I.subscheme)
    (d : HasDimension (pointDim (I.subschemeι v)) r)
    (bound : topologicalKrullDim I.subscheme ≤ dimBound r) :
    v ∈ genericPoints I.subscheme := by
  have hb : topologicalKrullDim (Set.range I.subschemeι) ≤ (r.toNat : WithBot ℕ∞) := by
    rw [← I.subschemeι.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _]
    rwa [dimBound, ite_eq_left d.1] at bound
  have hm := genericAt_topDimension I.subschemeι.isClosedEmbedding.isClosed_range _ hb
    (Set.mem_range_self v) d.2
  rw [genericPointsIn_range] at hm
  obtain ⟨u,hu,e⟩ := hm
  exact I.subschemeι.isEmbedding.injective e ▸ hu

set_option maxHeartbeats 600000 in
theorem pushClosedDegree {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (h : V ⟶ W) [IsProper h] [IsDominant h] (hd : topologicalKrullDim V = topologicalKrullDim W)
    (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (f : X ⟶ Y) [IsProper f] {a : I.subscheme ⟶ V} {b : J.subscheme ⟶ W}
    {g : I.subscheme ⟶ J.subscheme} (sq : IsPullback a g h b)
    (comm : g ≫ J.subschemeι = I.subschemeι ≫ f)
    (over : ∀ v ∈ genericPoints J.subscheme, b v = h (genericPoint V))
    (pure : ∀ u ∈ genericPoints I.subscheme, HasDimension (pointDim (I.subschemeι u)) r)
    (bound : topologicalKrullDim J.subscheme ≤ dimBound r) :
    properPush f r (closedCycle r I.subschemeι) =
      (h.residueDegree (genericPoint V) : ℤ) • closedCycle r J.subschemeι := by
  classical
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  ext y
  by_cases hy : y.val ∈ Set.range J.subschemeι
  · obtain ⟨v,hv⟩ := hy
    have d : HasDimension (pointDim (J.subschemeι v)) r := by rw [hv]; exact y.property
    have gen := genericOfTop J v d bound
    obtain ⟨sum,fiber⟩ := weightedStalkLengths_equalDimension p sq hd v (over v gen) gen
    rw [← show (⟨J.subschemeι v,d⟩ : CyclePoint Y r) = y from Subtype.ext hv,
      pushClosedAt I _ f g comm v d fiber pure, sum, Finsupp.smul_apply,
      genericCoefficient J v gen d, smul_eq_mul]
  · rw [Finsupp.smul_apply, closedOff J y hy, smul_zero]
    apply pushVanish
    intro x hx
    apply closedOff
    rintro ⟨z,hz⟩
    apply hy
    refine ⟨g z, ?_⟩
    rw [← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply, hz, hx]

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
theorem genericExtension {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    {q : Y ⟶ Spec (.of K)} {f : Y ⟶ X} [Flat f] (sq : IsPullback f q p (specMap k K))
    (x : CyclePoint X r) (z : (inverseImageClosure f x.val).subscheme)
    (hz : z ∈ genericPoints (inverseImageClosure f x.val).subscheme) :
    HasDimension (pointDim ((inverseImageClosure f x.val).subschemeι z)) r := by
  let I := reducedClosureIdeal x.val
  let J := I.comap f
  have : IsIntegral I.subscheme := ChowCycleGroups.reducedClosureIntegral x.val
  let a := J.subschemeMap I f (I.le_map_comap f)
  have t := (idealComap_isPullback I f).flip.paste_vert sq
  have e : I.subschemeι (a z) = x.val := by
    rw [← Scheme.Hom.comp_apply, show a ≫ I.subschemeι = _ from (idealComap_isPullback I f).w.symm,
      Scheme.Hom.comp_apply]
    exact FlatPullbackOnChow.inverseImageDominates f x.val z hz
  refine ⟨x.property.1, ?_⟩
  calc
    pointDim (J.subschemeι z) = pointDim z := pointDim_closedImmersion J.subschemeι z
    _ = pointDim (a z) := genericDimensionOverFieldExtension_integral k K
      (I.subschemeι ≫ p) _ _ t z hz
    _ = pointDim (I.subschemeι (a z)) := (pointDim_closedImmersion I.subschemeι (a z)).symm
    _ = _ := (congrArg (fun u : X => pointDim u) e).trans x.property.2


section
variable (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
  [LocallyOfFiniteType p] [QuasiCompact p] [LocallyOfFiniteType q] [QuasiCompact q]
  (f : X ⟶ Y) (g : stage p K ⟶ stage q K)
  (sq : IsPullback (proj p K) g f (proj q K)) [IsProper f] [IsProper g]

include sq
omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
set_option maxHeartbeats 800000 in
theorem properSame (x : CyclePoint X r) (d : HasDimension (pointDim (f x.val)) r) :
    properPush g r (closedCycle r (inverseImageClosure (proj p K) x.val).subschemeι) =
      (f.residueDegree x.val : ℤ) •
        closedCycle r (inverseImageClosure (proj q K) (f x.val)).subschemeι := by
  let I := reducedClosureIdeal x.val
  let J := reducedClosureIdeal (f x.val)
  let h := I.subschemeMap J f (map_reducedClosureIdeal f x.val).symm.le
  have e : h ≫ J.subschemeι = I.subschemeι ≫ f :=
    I.subschemeMap_subschemeι J f (map_reducedClosureIdeal f x.val).symm.le
  have : IsIntegral I.subscheme := ChowCycleGroups.reducedClosureIntegral x.val
  have : IsIntegral J.subscheme := ChowCycleGroups.reducedClosureIntegral (f x.val)
  have : IsProper (h ≫ J.subschemeι) := by rw [e]; infer_instance
  have : IsProper h := IsProper.of_comp h J.subschemeι
  have hx : I.subschemeι (genericPoint I.subscheme) = x.val := reducedClosure_genericPoint x.val
  have hy : J.subschemeι (h (genericPoint I.subscheme)) = f x.val := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hx]
  have : IsDominant h := by
    constructor
    rw [DenseRange, dense_iff_closure_eq]
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← genericPoint_closure (α := J.subscheme)]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨_, J.subschemeι.isEmbedding.injective
      (hy.trans (reducedClosure_genericPoint (f x.val)).symm)⟩)
  have hd : topologicalKrullDim I.subscheme = topologicalKrullDim J.subscheme :=
    (ChowCycleGroups.reducedClosureDimension x.val).trans
      (x.property.2.trans (d.2.symm.trans (ChowCycleGroups.reducedClosureDimension (f x.val)).symm))
  have deg := degreeThroughImmersions _ _ _ _ e (genericPoint I.subscheme)
  rw [hx] at deg
  rw [deg]
  obtain ⟨g',t,comm⟩ := ProperFlatChowBaseChange.reducedClosure_baseChange sq x.val
  have := flatProj p K
  have := flatProj q K
  refine pushClosedDegree (J.subschemeι ≫ q) h hd _ _ g t comm ?_
    (genericExtension (IsPullback.of_hasPullback p (specMap k K)) x)
    (extensionDimension K (p := q) ⟨f x.val,d⟩)
  intro v hv
  apply J.subschemeι.isEmbedding.injective
  rw [hy, ← Scheme.Hom.comp_apply, Scheme.IdealSheafData.subschemeMap_subschemeι,
    Scheme.Hom.comp_apply]
  exact FlatPullbackOnChow.inverseImageDominates (proj q K) (f x.val) v hv

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
theorem properCycles (c : Cycles X r) :
    extendCycles (proj q K) r (properPush f r c) =
      properPush g r (extendCycles (proj p K) r c) := by
  classical
  have := flatProj p K
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x n =>
    rw [← Finsupp.smul_single_one x n, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      Cycles.pushSingle, extendSingle, pushGenerator]
    congr 1
    split
    next d =>
      rw [← Finsupp.smul_single_one, map_zsmul, extendSingle, properSame p q f g sq x d]
    next hn =>
      rw [map_zero]
      symm
      ext y
      refine pushVanish g _ y fun z hz => flatPull_term_zero (proj p K) x z ?_
      intro he
      have hxy : proj q K y.val = f x.val := by
        rw [← hz, ← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply, he]
      have hle := pointDim_proj_le (IsPullback.of_hasPullback q (specMap k K)) y.val
      rw [hxy] at hle
      exact hn ⟨x.property.1, le_antisymm ((pointDim_map_le q f x.val).trans_eq x.property.2)
        (y.property.2.symm.trans_le hle)⟩
end

theorem operations : _root_.Specs.GeoVolumeTwo.MotChowDescent.operationsType.{u} := by
  apply operationsOfProper
  intro k K _ _ _ _ X Y p q _ _ _ _ f g sq _ _ _ _ r c
  exact properCycles p q f g sq c


theorem fieldResidueDegree (k K : Type u) [Field k] [Field K] [Algebra k K]
    (x : Spec (.of K)) : (specMap k K).residueDegree x = Module.finrank k K := by
  let f := specMap k K
  let R := Spec (.of K)
  let := Algebra.compHom (R.residueField x)
    ((R.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
  refine (Scheme.Hom.residueDegree_eq_finrank f x).trans ?_
  symm
  apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl k)
    (Scheme.Spec.residueFieldIsoOfField x).symm.commRingCatIsoToRingEquiv
  have e := Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom (algebraMap k K))
    (R.Γevaluation x)
  rw [← Scheme.Spec.residueFieldIsoOfField_inv] at e
  exact congrArg CommRingCat.Hom.hom e.symm

private theorem fieldDimension (k : Type u) [Field k] :
    topologicalKrullDim (Spec (.of k)) = 0 := by
  have : Nonempty (IrreducibleCloseds (Spec (.of k))) :=
    ⟨⟨closure {genericPoint (Spec (.of k))}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) Order.krullDim_nonneg

set_option maxHeartbeats 600000 in
theorem pushPullCycles [FiniteDimensional k K]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    {q : Y ⟶ Spec (.of K)} {f : Y ⟶ X} [Flat f] [IsProper f]
    (sq : IsPullback f q p (specMap k K)) (c : Cycles X r) :
    properPush f r (extendCycles f r c) = (Module.finrank k K : ℤ) • c := by
  have : IsFinite (specMap k K) :=
    IsFinite.SpecMap_iff _ |>.mpr (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite k K))
  have : IsDominant (specMap k K) := by infer_instance
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]
  | single x n =>
    rw [← Finsupp.smul_single_one x n, map_zsmul, map_zsmul, smul_comm (Module.finrank k K : ℤ)]
    congr 1
    rw [extendSingle]
    conv => rhs; rw [← reducedCycle x, ← fieldResidueDegree k K (genericPoint (Spec (.of K)))]
    let I := reducedClosureIdeal x.val
    have b := (idealComap_isPullback I f).flip.paste_vert sq
    refine pushClosedDegree (𝟙 (Spec (.of k))) (specMap k K)
      ((fieldDimension K).trans (fieldDimension k).symm) _ _ f b.flip
      (idealComap_isPullback I f).w.symm (fun _ _ => Subsingleton.elim _ _)
      (genericExtension sq x) ?_
    change topologicalKrullDim (reducedClosure x.val) ≤ _
    rw [ChowCycleGroups.reducedClosureDimension, x.property.2, dimBound, ite_eq_left x.property.1]


open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open scoped TensorProduct

theorem pushPullChow [FiniteDimensional k K]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    {q : Y ⟶ Spec (.of K)} {f : Y ⟶ X} [Flat f] [IsProper f]
    (sq : IsPullback f q p (specMap k K)) (P : Pull f r)
    {F : Chow Y r →+ Chow X r} (hF : LiftsProperPush f r F) (x : ChowQ X r) :
    rationalMap F (P.map x) = (Module.finrank k K : ℚ) • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | tmul a b =>
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) b
    have t := DFunLike.congr_fun hF (extendCycles f r c)
    change F (QuotientAddGroup.mk' (RationalEquivalence Y r) (extendCycles f r c)) =
      QuotientAddGroup.mk' (RationalEquivalence X r) (properPush f r (extendCycles f r c)) at t
    rw [pushPullCycles sq, map_zsmul] at t
    change a ⊗ₜ[ℤ] F (P.integral (QuotientAddGroup.mk' (RationalEquivalence X r) c)) = _
    erw [Pull.apply_mk, t, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]

theorem finitePullInjective [FiniteDimensional k K]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    {q : Y ⟶ Spec (.of K)} {f : Y ⟶ X} [Flat f] [IsProper f]
    (sq : IsPullback f q p (specMap k K)) (P : Pull f r) :
    Function.Injective P.map := by
  obtain ⟨F,hF,_⟩ := Cycles.chowPushExists p f r
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h := pushPullChow sq P hF x
  rw [hx, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast Module.finrank_pos.ne')

variable {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
omit [AlgebraicGeometry.IsNoetherian X] in
theorem transitionInjective (E F : Index k K) (h : E.val ≤ F.val)
    (P : Pull (change p (IntermediateField.inclusion h)) r) : Function.Injective P.map := by
  let i := IntermediateField.inclusion h
  have hi : i.toRingHom.Finite := by
    apply RingHom.Finite.of_comp_finite (f := algebraMap k E.val)
    rw [show i.toRingHom.comp (algebraMap k E.val) = algebraMap k F.val from
      RingHom.ext i.commutes]
    exact RingHom.finite_algebraMap.mpr inferInstance
  let : Algebra E.val F.val := i.toRingHom.toAlgebra
  have : FiniteDimensional E.val F.val := hi
  have : IsFinite (change p i) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (changeSquare i).flip
      (IsFinite.SpecMap_iff _ |>.mpr hi)
  have := flatChange (p := p) i
  exact finitePullInjective (k := E.val) (K := F.val) (p := pullback.snd p (specMap k E.val))
    (q := pullback.snd p (specMap k F.val)) (f := change p i) (changeSquare i) P

end GeoVolumeTwo.MotChowDescent
end
end

/-! ## The trace over normal extensions and intermediate fields -/

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace SchemeFoundations
open SchemeFoundations.ChowCycleSpecs
open scoped AlgebraicGeometry
noncomputable section
namespace GeoVolumeTwo.MotChowDescent
open private map_reducedClosureIdeal from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange
open private residueDegree_preimmersion pointDim_map_le from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_comp from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private flatPull_term_zero from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles

variable {k L M K : Type u} [Field k] [Field L] [Field M] [Field K]
  [Algebra k L] [Algebra k M] [Algebra k K]
  {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {r : ℤ}

theorem changeComp (i : L →ₐ[k] M) (j : M →ₐ[k] K) :
    change p j ≫ change p i = change p (j.comp i) := by
  apply pullback.hom_ext
  · simp [change, proj]
  · simp only [change, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Spec.map_comp]
    rfl

theorem changeId : change p (AlgHom.id k L) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [change, proj]
  · simp only [change, pullback.lift_snd, Category.id_comp]
    change _ ≫ Spec.map (𝟙 (CommRingCat.of L)) = _
    simp

theorem changeIso (σ : L ≃ₐ[k] L) : IsIso (change p σ.toAlgHom) := by
  refine ⟨change p σ.symm.toAlgHom, ?_, ?_⟩
  · rw [changeComp, show σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id k L by ext; simp, changeId]
  · rw [changeComp, show σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id k L by ext; simp, changeId]

theorem normalFieldMaps [Normal k L] {R : Type u} [Field R]
    (a b : CommRingCat.of L ⟶ CommRingCat.of R)
    (e : CommRingCat.ofHom (algebraMap k L) ≫ a =
      CommRingCat.ofHom (algebraMap k L) ≫ b) :
    ∃ σ : L ≃ₐ[k] L, CommRingCat.ofHom σ.toAlgHom.toRingHom ≫ a = b := by
  let : Algebra L R := a.hom.toAlgebra
  let : Algebra k R := ((a.hom).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : L →ₐ[k] R := { b.hom with commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.symm) x }
  refine ⟨i.restrictNormal' L, ?_⟩
  ext x
  exact i.restrictNormal_commutes L x


theorem normalPoints [Normal k L] {R : Type u} [Field R]
    (u v : Spec (.of R) ⟶ stage p L) (e : u ≫ proj p L = v ≫ proj p L) :
    ∃ σ : L ≃ₐ[k] L, u ≫ change p σ.toAlgHom = v := by
  let t := pullback.snd p (specMap k L)
  obtain ⟨a,ha⟩ := Spec.map_surjective (u ≫ t)
  obtain ⟨b,hb⟩ := Spec.map_surjective (v ≫ t)
  have he : CommRingCat.ofHom (algebraMap k L) ≫ a =
      CommRingCat.ofHom (algebraMap k L) ≫ b := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, ha, hb]
    change (u ≫ t) ≫ specMap k L = (v ≫ t) ≫ specMap k L
    have w : t ≫ specMap k L = proj p L ≫ p := pullback.condition.symm
    rw [Category.assoc, Category.assoc, w, ← Category.assoc, e, Category.assoc]
  obtain ⟨σ,hσ⟩ := normalFieldMaps a b he
  refine ⟨σ,pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, change, pullback.lift_fst]
    exact e
  · rw [Category.assoc, change, pullback.lift_snd, ← Category.assoc]
    change (u ≫ t) ≫ _ = v ≫ t
    rw [← ha, ← hb, ← Spec.map_comp, hσ]

theorem normalOrbit [Normal k L] (x y : stage p L) (e : proj p L x = proj p L y) :
    ∃ σ : L ≃ₐ[k] L, change p σ.toAlgHom x = y := by
  obtain ⟨z,hx,hy⟩ := Scheme.Pullback.exists_preimage_pullback x y e
  let Z := pullback (proj p L) (proj p L)
  let u := Z.fromSpecResidueField z
  let a := pullback.fst (proj p L) (proj p L)
  let b := pullback.snd (proj p L) (proj p L)
  have h : (u ≫ a) ≫ proj p L = (u ≫ b) ≫ proj p L := by
    rw [Category.assoc, Category.assoc, show a ≫ proj p L = b ≫ proj p L from pullback.condition]
  obtain ⟨σ,hs⟩ := normalPoints (R := Z.residueField z) _ _ h
  refine ⟨σ, ?_⟩
  let s := genericPoint (Spec (Z.residueField z))
  have he := congrArg (fun m : Spec (Z.residueField z) ⟶ stage p L => m s) hs
  simpa only [Scheme.Hom.comp_apply, u, Scheme.fromSpecResidueField_apply, a, b, hx, hy] using he

theorem isoInverseClosure {Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (x : X) :
    inverseImageClosure f (f x) = reducedClosureIdeal x := by
  unfold inverseImageClosure
  refine le_antisymm ?_ ?_
  · rw [← map_reducedClosureIdeal]
    exact Scheme.IdealSheafData.comap_map_le _ _
  · have h := Scheme.IdealSheafData.comap_map_le (reducedClosureIdeal (f x)) (inv f)
    rw [map_reducedClosureIdeal, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at h
    have e := Scheme.IdealSheafData.comap_mono f h
    dsimp only at e
    rwa [← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id, Scheme.IdealSheafData.comap_id] at e

variable [LocallyOfFiniteType p] [QuasiCompact p]

theorem pullAutomorphism (σ : L ≃ₐ[k] L) (x y : CyclePoint (stage p L) r)
    (h : change p σ.toAlgHom x.val = y.val) :
    extendCycles (change p σ.toAlgHom) r (Finsupp.single y 1) = Finsupp.single x 1 := by
  have := changeIso (p := p) σ
  rw [extendSingle, ← reducedCycle x]
  apply congrArg (fun I : (stage p L).IdealSheafData => closedCycle r I.subschemeι)
  rw [← h, isoInverseClosure]


theorem changeCyclesComp (i : L →ₐ[k] M) (j : M →ₐ[k] K) (c : Cycles (stage p L) r) :
    extendCycles (change p j) r (extendCycles (change p i) r c) =
      extendCycles (change p (j.comp i)) r c :=
  cycleComp (changeComp i j) (dimChange i) (preservesChange j) c

theorem changeProj (i : L →ₐ[k] K) (c : Cycles X r) :
    extendCycles (change p i) r (extendCycles (proj p L) r c) = extendCycles (proj p K) r c :=
  cycleComp (pullback.lift_fst _ _ _) (pointDim_proj_le (IsPullback.of_hasPullback p (specMap k L)))
    (preservesChange i) c

def conjugateSum (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [FiniteDimensional k L]
    (r : ℤ) : Cycles (stage p L) r →+ Cycles (stage p K) r := by
  classical
  let := Fintype.ofFinite (L →ₐ[k] K)
  exact ∑ i : L →ₐ[k] K, extendCycles (change p i) r

theorem conjugateSum_apply [FiniteDimensional k L] [Fintype (L →ₐ[k] K)]
    (c : Cycles (stage p L) r) :
    conjugateSum p L K r c = ∑ i : L →ₐ[k] K, extendCycles (change p i) r c := by
  simp only [conjugateSum, AddMonoidHom.finsetSum_apply]
  rw [Subsingleton.elim (Fintype.ofFinite (L →ₐ[k] K)) (inferInstance : Fintype (L →ₐ[k] K))]

theorem conjugateSum_change [FiniteDimensional k L] (σ : L ≃ₐ[k] L)
    (c : Cycles (stage p L) r) :
    conjugateSum p L K r (extendCycles (change p σ.toAlgHom) r c) = conjugateSum p L K r c := by
  classical
  let := Fintype.ofFinite (L →ₐ[k] K)
  rw [conjugateSum_apply, conjugateSum_apply]
  let e : (L →ₐ[k] K) ≃ (L →ₐ[k] K) :=
    { toFun := fun i => i.comp σ.toAlgHom
      invFun := fun i => i.comp σ.symm.toAlgHom
      left_inv := fun i => by ext; simp
      right_inv := fun i => by ext; simp }
  exact Fintype.sum_equiv e _ _ fun i => changeCyclesComp _ _ _

theorem conjugateSum_constant [FiniteDimensional k L] [Normal k L]
    (x y : CyclePoint (stage p L) r) (e : proj p L x.val = proj p L y.val) :
    conjugateSum p L K r (Finsupp.single x 1) =
      conjugateSum p L K r (Finsupp.single y 1) := by
  obtain ⟨σ,h⟩ := normalOrbit _ _ e
  rw [← pullAutomorphism σ x y h, conjugateSum_change]

omit [LocallyOfFiniteType p] [QuasiCompact p] in
theorem push_constant [IsProper (proj p L)] [Normal k L]
    (x y : CyclePoint (stage p L) r) (e : proj p L x.val = proj p L y.val) :
    properPush (proj p L) r (Finsupp.single x 1) =
      properPush (proj p L) r (Finsupp.single y 1) := by
  classical
  obtain ⟨σ,h⟩ := normalOrbit _ _ e
  let a := change p σ.toAlgHom
  have : IsIso a := changeIso σ
  have w : a ≫ proj p L = proj p L := pullback.lift_fst _ _ _
  have d := degreeThroughImmersions a (𝟙 X) (proj p L) (proj p L)
    (by rw [w, Category.comp_id]) x.val
  change (proj p L).residueDegree (change p σ.toAlgHom x.val) = _ at d
  rw [h] at d
  rw [Cycles.pushSingle, Cycles.pushSingle, pushGenerator, pushGenerator, e, d]

theorem sumOnSupport {α β : Type u} (F : (α →₀ ℤ) →+ (β →₀ ℤ))
    (c : α →₀ ℤ) (x : α)
    (h : ∀ y ∈ c.support, F (Finsupp.single y 1) = F (Finsupp.single x 1)) :
    F c = (∑ y ∈ c.support, c y) • F (Finsupp.single x 1) := by
  calc
    F c = F (∑ y ∈ c.support, Finsupp.single y (c y)) := by
      rw [← Finsupp.sum, Finsupp.sum_single]
    _ = _ := by
      rw [map_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro y hy
      rw [← Finsupp.smul_single_one y (c y), map_zsmul, h y hy]


theorem weightedOnBase [IsAlgClosed K] [FiniteDimensional k L] (c : Cycles X r) :
    (Field.finInsepDegree k L : ℤ) •
      conjugateSum p L K r (extendCycles (proj p L) r c) =
      (Module.finrank k L : ℤ) • extendCycles (proj p K) r c := by
  classical
  let := Fintype.ofFinite (L →ₐ[k] K)
  rw [conjugateSum_apply, ← Field.finSepDegree_mul_finInsepDegree,
    Field.finSepDegree_eq_of_isAlgClosed k L K, Nat.card_eq_fintype_card]
  simp only [changeProj, Finset.sum_const, Finset.card_univ, Nat.cast_mul, mul_smul,
    natCast_zsmul]
  rw [smul_comm]

theorem normalTrace [IsAlgClosed K] [FiniteDimensional k L] [Normal k L]
    [IsProper (proj p L)] (c : Cycles (stage p L) r) :
    extendCycles (proj p K) r (properPush (proj p L) r c) =
      (Field.finInsepDegree k L : ℤ) • conjugateSum p L K r c := by
  have := flatProj p L
  have := _root_.Specs.SchemeFoundations.CartierRestrictionOfCycles.noetherianSource p
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, smul_add]
  | single x n =>
    rw [← Finsupp.smul_single_one x n, map_zsmul, map_zsmul, map_zsmul,
      smul_comm (Field.finInsepDegree k L : ℤ)]
    congr 1
    let sq := IsPullback.of_hasPullback p (specMap k L)
    let y : CyclePoint X r := ⟨proj p L x.val, x.property.1,
      le_antisymm ((pointDim_map_le p (proj p L) x.val).trans_eq x.property.2)
        (x.property.2.symm.trans_le (pointDim_proj_le sq x.val))⟩
    let a := extendCycles (proj p L) r (Finsupp.single y 1)
    have fiber (z) (hz : z ∈ a.support) : proj p L z.val = proj p L x.val := by
      by_contra hn
      apply Finsupp.mem_support_iff.mp hz
      unfold a
      rw [extendSingle]
      exact flatPull_term_zero _ y z hn
    let m := ∑ z ∈ a.support, a z
    have push : m • properPush (proj p L) r (Finsupp.single x 1) =
        (Module.finrank k L : ℤ) • Finsupp.single y 1 :=
      (sumOnSupport (properPush (proj p L) r) a x
        (fun z hz => push_constant _ _ (fiber z hz))).symm.trans (pushPullCycles sq _)
    have nz : m ≠ 0 := by
      intro hm
      have t := DFunLike.congr_fun push y
      rw [hm,zero_smul,Finsupp.zero_apply,Finsupp.smul_apply,Finsupp.single_eq_same,
        smul_eq_mul,mul_one] at t
      exact (Int.ofNat_ne_zero.mpr Module.finrank_pos.ne') t.symm
    apply (smul_right_inj nz).mp
    rw [← map_zsmul, push, map_zsmul, smul_comm m,
      ← sumOnSupport (conjugateSum p L K r) a x
        (fun z hz => conjugateSum_constant _ _ (fiber z hz))]
    exact (weightedOnBase _).symm


section Sum
variable [IsAlgClosure k K] (E F : Index k K) (h : E.val ≤ F.val)
include h

theorem sumRestrictions [Normal k F.val] {B : Type u} [AddCommGroup B]
    [Fintype (E.val →ₐ[k] K)] [Fintype (F.val →ₐ[k] K)] (t : (E.val →ₐ[k] K) → B) :
    (Fintype.card (E.val →ₐ[k] K) : ℤ) •
        (∑ j : F.val →ₐ[k] K, t (j.comp (IntermediateField.inclusion h))) =
      (Fintype.card (F.val →ₐ[k] K) : ℤ) • ∑ i : E.val →ₐ[k] K, t i := by
  classical
  choose a ha using extendEmbedding E
  choose b hb using extendEmbedding F
  let inc := IntermediateField.inclusion h
  let m (i : E.val →ₐ[k] K) := (a i).restrictNormal F.val
  have key (i : E.val →ₐ[k] K) (j : F.val →ₐ[k] K) :
      (j.comp (m i).toAlgHom).comp inc = (b j).toAlgHom.comp i := by
    ext x
    change j (m i (inc x)) = b j (i x)
    rw [← hb, ← ha]
    apply congrArg (b j)
    exact (a i).restrictNormal_commutes F.val (inc x)
  have left (i : E.val →ₐ[k] K) :
      ∑ j : F.val →ₐ[k] K, t (j.comp inc) =
        ∑ j : F.val →ₐ[k] K, t ((b j).toAlgHom.comp i) := by
    let e : (F.val →ₐ[k] K) ≃ (F.val →ₐ[k] K) :=
      { toFun := fun j => j.comp (m i).toAlgHom
        invFun := fun j => j.comp (m i).symm.toAlgHom
        left_inv := fun j => by ext; simp
        right_inv := fun j => by ext; simp }
    exact (Fintype.sum_equiv e _ _ fun j => congrArg t (key i j).symm).symm
  have right (j : F.val →ₐ[k] K) :
      ∑ i : E.val →ₐ[k] K, t ((b j).toAlgHom.comp i) = ∑ i, t i := by
    let e : (E.val →ₐ[k] K) ≃ (E.val →ₐ[k] K) :=
      { toFun := fun i => (b j).toAlgHom.comp i
        invFun := fun i => (b j).symm.toAlgHom.comp i
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [natCast_zsmul, natCast_zsmul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.card_univ, ← Finset.sum_const]
  refine (Finset.sum_congr rfl (fun i _ => left i)).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => right j)

theorem weightedRestrictions [Normal k F.val] {B : Type u} [AddCommGroup B]
    [Fintype (E.val →ₐ[k] K)] [Fintype (F.val →ₐ[k] K)]
    (t : (E.val →ₐ[k] K) → B) :
    (Module.finrank k E.val : ℤ) • (Field.finInsepDegree k F.val : ℤ) •
        (∑ j : F.val →ₐ[k] K, t (j.comp (IntermediateField.inclusion h))) =
      (Module.finrank k F.val : ℤ) • (Field.finInsepDegree k E.val : ℤ) • ∑ i, t i := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  rw [← Field.finSepDegree_mul_finInsepDegree, ← Field.finSepDegree_mul_finInsepDegree,
      Field.finSepDegree_eq_of_isAlgClosed k E.val K, Field.finSepDegree_eq_of_isAlgClosed k F.val K,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_mul,
      mul_comm (Fintype.card (E.val →ₐ[k] K) : ℤ), mul_comm (Fintype.card (F.val →ₐ[k] K) : ℤ),
      mul_smul, mul_smul, smul_comm (Fintype.card (E.val →ₐ[k] K) : ℤ), sumRestrictions E F h t,
      smul_comm (Fintype.card (F.val →ₐ[k] K) : ℤ), smul_comm (Field.finInsepDegree k E.val : ℤ)]
end Sum

theorem pushTower {Y Z : Scheme.{u}} (a : Z ⟶ Y) (b : Y ⟶ X) (f : Z ⟶ X)
    [IsProper a] [IsProper b] [IsProper f] (e : a ≫ b = f) (c : Cycles Z r)
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] :
    properPush f r c = properPush b r (properPush a r c) := by
  subst f
  exact DFunLike.congr_fun (ProperPushforwardOnChow.properPushComp p a b r) c

set_option maxHeartbeats 700000 in
theorem traceFromNormal [IsAlgClosure k K] (E F : Index k K) [Normal k F.val]
    (h : E.val ≤ F.val) [IsProper (proj p E.val)] (c : Cycles (stage p E.val) r) :
    extendCycles (proj p K) r (properPush (proj p E.val) r c) =
      (Field.finInsepDegree k E.val : ℤ) • conjugateSum p E.val K r c := by
  classical
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let i := IntermediateField.inclusion h
  have hi : i.toRingHom.Finite := by
    apply RingHom.Finite.of_comp_finite (f := algebraMap k E.val)
    rw [show i.toRingHom.comp (algebraMap k E.val) = algebraMap k F.val from
      RingHom.ext i.commutes]
    exact RingHom.finite_algebraMap.mpr inferInstance
  let : Algebra E.val F.val := i.toRingHom.toAlgebra
  have : IsScalarTower k E.val F.val := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : FiniteDimensional E.val F.val := hi
  have : IsFinite (change p i) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (changeSquare i).flip
      (IsFinite.SpecMap_iff _ |>.mpr hi)
  have := flatChange (p := p) i
  have := finiteProj p F.val
  have a := pushPullCycles (k := E.val) (K := F.val) (p := pullback.snd p (specMap k E.val))
    (q := pullback.snd p (specMap k F.val)) (f := change p i) (changeSquare i) c
  let := Fintype.ofFinite (F.val →ₐ[k] K)
  let := Fintype.ofFinite (E.val →ₐ[k] K)
  have b := normalTrace (K := K) (extendCycles (change p i) r c)
  rw [pushTower (change p i) (proj p E.val) _ (pullback.lift_fst _ _ _) _ p,
    a, map_zsmul, map_zsmul, conjugateSum_apply] at b
  simp only [changeCyclesComp] at b
  have hn : (Module.finrank k F.val : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr Module.finrank_pos.ne'
  apply (smul_right_inj hn).mp
  rw [conjugateSum_apply, ← weightedRestrictions E F h (fun j => extendCycles (change p j) r c),
    ← Module.finrank_mul_finrank k E.val F.val, Nat.cast_mul, mul_smul, b]

theorem cycleTrace [IsAlgClosure k K] (E : Index k K)
    [IsProper (proj p E.val)] (c : Cycles (stage p E.val) r) :
    extendCycles (proj p K) r (properPush (proj p E.val) r c) =
      (Field.finInsepDegree k E.val : ℤ) • conjugateSum p E.val K r c := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k K := IsAlgClosure.isAlgebraic
  let F : Index k K := ⟨IntermediateField.normalClosure k E.val K, inferInstance⟩
  exact traceFromNormal E F E.val.le_normalClosure c

end GeoVolumeTwo.MotChowDescent
end
end

/-! ## Rational transfers -/

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace SchemeFoundations
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open scoped AlgebraicGeometry TensorProduct
noncomputable section
namespace GeoVolumeTwo.MotChowDescent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [IsNoetherian X] {p : X ⟶ Spec (.of k)}
  [LocallyOfFiniteType p] [QuasiCompact p] {r : ℤ}

def cycleClassQ (X : Scheme.{u}) [IsNoetherian X] (r : ℤ) (a : ℚ) :
    Cycles X r →+ ChowQ X r :=
  (TensorProduct.mk ℤ ℚ (Chow X r) a).toAddMonoidHom.comp
    (QuotientAddGroup.mk' (RationalEquivalence X r))

theorem pullCycleClass [IsNoetherian Y] {f : Y ⟶ X} (P : Pull f r)
    (a : ℚ) (c : Cycles X r) :
    P.map (cycleClassQ X r a c) = cycleClassQ Y r a (extendCycles f r c) :=
  congrArg (fun u : Chow Y r => a ⊗ₜ[ℤ] u) (P.apply_mk c)

theorem pushCycleClass [IsNoetherian Y] {f : Y ⟶ X} [IsProper f]
    {F : Chow Y r →+ Chow X r} (hF : LiftsProperPush f r F) (a : ℚ) (c : Cycles Y r) :
    rationalMap F (cycleClassQ Y r a c) = cycleClassQ X r a (properPush f r c) :=
  congrArg (fun u : Chow X r => a ⊗ₜ[ℤ] u) (DFunLike.congr_fun hF c)

theorem transferExists [IsAlgClosure k K] (D : Diagram p K r) (E : Index k K) :
    Nonempty (Transfer D E) := by
  classical
  have := finiteProj p E.val
  have := flatProj p E.val
  obtain ⟨F,hF,_⟩ := Cycles.chowPushExists p (proj p E.val) r
  choose σ hσ using extendEmbedding E
  refine ⟨⟨inferInstance, F, hF, pushPullChow
    (IsPullback.of_hasPullback p (specMap k E.val)) (D.finite E) hF, σ, hσ, ?_⟩⟩
  let := Fintype.ofFinite (E.val →ₐ[k] K)
  intro y
  rw [finsum_eq_sum_of_fintype]
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
    simp only [map_add, hy, hz, Finset.sum_add_distrib, smul_add]
  | tmul a x =>
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence (stage p E.val) r) x
    change D.base.map (rationalMap F (cycleClassQ _ r a c)) =
      (Field.finInsepDegree k E.val : ℚ) •
        ∑ i, (D.action (σ i)).map ((D.toClosure E).map (cycleClassQ _ r a c))
    erw [pushCycleClass hF, pullCycleClass, cycleTrace E c, conjugateSum_apply,
      map_zsmul, map_sum, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pullCycleClass, pullCycleClass, changeCyclesComp,
      show (σ i).toAlgHom.comp E.val.val = i from AlgHom.ext (hσ i)]

theorem finishDescent [IsAlgClosure k K] (D : Diagram p K r)
    (ideals : ∀ x : CyclePoint (stage p K) r,
      ∃ (E : Index k K) (I : (stage p E.val).IdealSheafData),
        topologicalKrullDim I.subscheme ≤ dimBound r ∧
        I.comap (change p E.val.val) = reducedClosureIdeal x.val)
    (principal : ∀ {Z : Scheme.{u}} (i : Z ⟶ stage p K) [IsClosedImmersion i] [IsIntegral Z],
      HasDimension (topologicalKrullDim Z) (r + 1) →
      letI := LocallyOfFiniteType.isLocallyNoetherian i
      ∀ d ∈ DivisorSpecs.PrincipalWeil Z, ∃ (E : Index k K) (a : Cycles (stage p E.val) r),
        a ∈ RationalEquivalence (stage p E.val) r ∧
        extendCycles (change p E.val.val) r a = principalImage r i d) :
    Continuity D ∧ (∀ E, Nonempty (Transfer D E)) ∧ Descent D := by
  have C := continuityOfGeometry D (cyclesOfIdeals ideals)
    (detectRelations (fun _ => relationsOfPrincipal principal))
    (fun E F h => transitionInjective E F h (D.transition E F h))
  exact ⟨C,transferExists D,descentFromGeometry D C (transferExists D)⟩

end GeoVolumeTwo.MotChowDescent
end
end

/-! ## Extension of principal cycles -/

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace SchemeFoundations
open SchemeFoundations.ChowCycleSpecs SchemeFoundations.DivisorSpecs
open scoped AlgebraicGeometry nonZeroDivisors
noncomputable section
namespace GeoVolumeTwo.MotChowDescent
open private pointDim_closedImmersion pointDim_residue_trdeg flat_generalizing from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private genericDimensionOverFieldExtension_integral pointDim_lt_of_specializes from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange
open private range_inverseImageClosure flatPull_term_zero inverseImageClosureStalkLength from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private principalImage_apply principalImage_zero_off_range componentPrincipalCycle
  componentPrincipalCycle_zero_over_generic componentPrincipalCycle_zero_off_range
  componentStalkMap_pullback componentStalkMap_pullback_ne_zero flat_stalkMap_mem_nonZeroDivisors
  order_pullback_zero_over_generic coheight_one_of_dimension order_pullback_fraction reducedComponentDominant
  weightedComponentPrincipalCycle_mem fiberLength_of_cartesian_closedImmersion
  flatDifferenceOfQuotientLengths from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
open FlatPullbackLocalLengthSpecs
open _root_.Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)

variable {X Y Z W : Scheme.{u}} {r : ℤ}

theorem extendOff [IsNoetherian Y] (f : Y ⟶ X) [Flat f] (c : Cycles X r)
    (x : CyclePoint Y r) (h : ∀ y : CyclePoint X r, f x.val = y.val → c y = 0) :
    extendCycles f r c x = 0 := by
  classical
  simp only [extendCycles, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    zmultiplesHom_apply, Finsupp.smul_apply]
  exact Finset.sum_eq_zero fun y hy => by
    rw [flatPull_term_zero f y x (mt (h y) (Finsupp.mem_support_iff.mp hy)), smul_zero]

theorem extendAt [IsNoetherian Y] (f : Y ⟶ X) [Flat f] (c : Cycles X r)
    (d : ∀ z : Y, pointDim z ≤ pointDim (f z))
    (x : CyclePoint Y r) (y : CyclePoint X r) (h : f x.val = y.val) :
    extendCycles f r c x = c y *
      ((Module.length (Y.presheaf.stalk x.val) ((Y.presheaf.stalk x.val) ⧸
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (f x.val))).map (f.stalkMap x.val).hom)).toNat : ℤ) := by
  classical
  have b : topologicalKrullDim (inverseImageClosure f y.val).subscheme ≤ dimBound r := by
    refine (preimageDim f d (reducedClosureIdeal y.val)).trans ?_
    change topologicalKrullDim (reducedClosure y.val) ≤ _
    rw [ChowCycleGroups.reducedClosureDimension, y.property.2, dimBound, ite_eq_left y.property.1]
  have hm : x.val ∈ Set.range (inverseImageClosure f y.val).subschemeι := by
    rw [range_inverseImageClosure]
    exact subset_closure h
  simp only [extendCycles, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    zmultiplesHom_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]
  rw [Finset.sum_eq_single y]
  · rw [closedAtDimension _ x b hm, ← h, inverseImageClosureStalkLength]
  · intro z _ hz
    rw [flatPull_term_zero f z x (fun he => hz (Subtype.ext (he.symm.trans h))), mul_zero]
  · intro hy
    rw [Finsupp.notMem_support_iff.mp hy, zero_mul]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
  {s : Y ⟶ Spec (.of K)} {f : Y ⟶ X} [Flat f]

theorem extensionComponentDim [IsIntegral X] (sq : IsPullback f s p (specMap k K))
    (w : Y) (hw : w ∈ genericPoints Y) :
    pointDim w = topologicalKrullDim X := by
  have e := FlatCycleFunctoriality.genericMapsToGeneric f (flat_generalizing f) w hw
  rw [genericPoints_eq_singleton] at e
  rw [genericDimensionOverFieldExtension_integral k K p f s sq w hw,
    show f w = genericPoint X from e, pointDim, genericPoint_closure]
  exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _

omit [Flat f] in
theorem extensionImage [IsIntegral X] (sq : IsPullback f s p (specMap k K))
    (hd : HasDimension (topologicalKrullDim X) (r + 1)) (w : Y)
    (hw : HasDimension (pointDim w) r) (hne : f w ≠ genericPoint X) :
    HasDimension (pointDim (f w)) r := by
  have lt := pointDim_lt_of_specializes p
    ((genericPoint_spec X).specializes (Set.mem_univ (f w))) hne
  have top : pointDim (genericPoint X) = topologicalKrullDim X := by
    rw [pointDim,genericPoint_closure]
    exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _
  obtain ⟨n,hn,_⟩ := pointDim_residue_trdeg p (f w)
  change pointDim (f w) = (n : WithBot ℕ∞) at hn
  have le := pointDim_proj_le sq w
  rw [top, hd.2, hn] at lt
  rw [hw.2, hn] at le
  norm_cast at le lt
  have hr := hw.1
  have en : n = r.toNat := by omega
  exact ⟨hr, en ▸ hn⟩


section Principal

variable [IsNoetherian Y] [IsIntegral Z]

def divisorCycle [IsLocallyNoetherian Z] [CompactSpace X] (i : Z ⟶ X) [IsClosedImmersion i] (r : ℤ)
    (u : Z.functionFieldˣ) :=
  principalImage r i (CartierAndWeilDivisors.principalWeil Z (Additive.ofMul u))

def diffLength (q : W ⟶ Z) (w : W) (a b : (Z.presheaf.stalk (q w))⁰) : ℤ :=
  let R := W.presheaf.stalk w
  ((Module.length R (R ⧸ Ideal.span {q.stalkMap w a.val})).toNat : ℤ) -
    ((Module.length R (R ⧸ Ideal.span {q.stalkMap w b.val})).toNat : ℤ)

omit [AlgebraicGeometry.IsNoetherian Y] in
theorem fractionAt (z : Z) (u : Z.functionFieldˣ) :
    ∃ a b : (Z.presheaf.stalk z)⁰, u.val = IsLocalization.mk' Z.functionField a.val b := by
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.mk'_surjective (Z.presheaf.stalk z)⁰ u.val
  refine ⟨⟨a,mem_nonZeroDivisors_of_ne_zero ?_⟩,b,e.symm⟩
  intro ha
  apply u.ne_zero
  exact e.symm.trans (by simp [IsFractionRing.mk'_eq_div, ha])

attribute [local instance] specializationOrder in
theorem extensionPrincipalAt [IsNoetherian X] [IsLocallyNoetherian Z]
    (base : IsPullback f s p (specMap k K))
    {i : Z ⟶ X} [IsClosedImmersion i] {j : W ⟶ Y} {q : W ⟶ Z} [Flat q]
    (cart : IsPullback j q f i) (hd : HasDimension (topologicalKrullDim Z) (r+1))
    (w : W) (hw : HasDimension (pointDim (j w)) r) (hz : HasDimension (pointDim (q w)) r)
    (u : Z.functionFieldˣ) (a b : (Z.presheaf.stalk (q w))⁰)
    (e : u.val = IsLocalization.mk' Z.functionField a.val b) :
    extendCycles f r (divisorCycle i r u) ⟨j w,hw⟩ = diffLength q w a b := by
  let := (q.stalkMap w).hom.toAlgebra
  have : Module.Flat (Z.presheaf.stalk (q w)) (W.presheaf.stalk w) := Flat.stalkMap q w
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (q w)) (W.presheaf.stalk w)) :=
    q.toLRSHom.prop w
  have hi : HasDimension (pointDim (i (q w))) r :=
    ⟨hz.1, (pointDim_closedImmersion i (q w)).trans hz.2⟩
  have hxy : f (j w) = i (q w) := congrArg (fun m : W ⟶ X => m w) cart.w
  have ho := ChowCycleGroups.principalOrderLength (q w)
    (coheight_one_of_dimension (i ≫ p) r hd _ hz) a b
  rw [extendAt f _ (pointDim_proj_le base) _ ⟨_,hi⟩ hxy, divisorCycle, principalImage_apply,
    CartierAndWeilDivisors.principalWeil_apply, e, ho, fiberLength_of_cartesian_closedImmersion cart w]
  exact (flatDifferenceOfQuotientLengths (B := W.presheaf.stalk w) a.val b.val).symm

set_option maxHeartbeats 600000 in
attribute [local instance] specializationOrder in
theorem componentDifference (j : W ⟶ Y) [IsClosedImmersion j] (q : W ⟶ Z) [Flat q]
    (t : W ⟶ Spec (.of K)) [LocallyOfFiniteType t] [QuasiCompact t]
    (u : Z.functionFieldˣ) (η : genericPoints W)
    (d : HasDimension (pointDim η.val) (r + 1)) (w : W) (hw : HasDimension (pointDim (j w)) r)
    (a b : (Z.presheaf.stalk (q w))⁰)
    (e : u.val = IsLocalization.mk' Z.functionField a.val b) :
    componentPrincipalCycle j q r u η ⟨j w,hw⟩ =
      ((componentQuotientLength η.val w (q.stalkMap w a.val)).toNat : ℤ) -
      ((componentQuotientLength η.val w (q.stalkMap w b.val)).toNat : ℤ) := by
  classical
  let l := reducedClosureι η.val
  have : IsIntegral (reducedClosure η.val) := ChowCycleGroups.reducedClosureIntegral η.val
  have : IsDominant (l ≫ q) := reducedComponentDominant q η.val η.property
  have : IsLocallyNoetherian (reducedClosure η.val) :=
    LocallyOfFiniteType.isLocallyNoetherian (l ≫ j)
  let v := Units.map (functionFieldPullback (l ≫ q)).toMonoidHom u
  change divisorCycle (l ≫ j) r v ⟨j w,hw⟩ = _
  by_cases h : w ∈ Set.range l
  · obtain ⟨z,rfl⟩ := h
    have dz : HasDimension (pointDim z) r :=
      ⟨hw.1, (pointDim_closedImmersion (l ≫ j) z).symm.trans hw.2⟩
    have dim : HasDimension (topologicalKrullDim (reducedClosure η.val)) (r + 1) := by
      rw [ChowCycleGroups.reducedClosureDimension]
      exact d
    have hc := coheight_one_of_dimension (l ≫ t) r dim z dz
    refine (principalImage_apply (l ≫ j) r (CartierAndWeilDivisors.principalWeil _ (Additive.ofMul v)) z hw).trans ?_
    rw [CartierAndWeilDivisors.principalWeil_apply,
      FlatPullbackLocalLengths.componentQuotientLength_at _ _ _ z rfl,
      FlatPullbackLocalLengths.componentQuotientLength_at _ _ _ z rfl,
      componentStalkMap_pullback q η.val z a.val, componentStalkMap_pullback q η.val z b.val]
    exact order_pullback_fraction (l ≫ q) z hc a b u e
  · have ho : j w ∉ Set.range (l ≫ j) :=
      fun ⟨z,hz⟩ => h ⟨z,j.isEmbedding.injective hz⟩
    have hzero (x : W.presheaf.stalk w) : componentQuotientLength η.val w x = 0 :=
      dite_eq_right h
    rw [divisorCycle, principalImage_zero_off_range _ _ _ _ ho, hzero, hzero, sub_self]

end Principal


section Comparison
variable [IsNoetherian X] [IsNoetherian Y] [IsIntegral Z] [IsLocallyNoetherian Z]
    {i : Z ⟶ X} [IsClosedImmersion i] {j : W ⟶ Y} [IsClosedImmersion j] {q : W ⟶ Z} [Flat q]

theorem comparePrincipal
    (base : IsPullback f s p (specMap k K)) (cart : IsPullback j q f i)
    (hd : HasDimension (topologicalKrullDim Z) (r+1))
    (u : Z.functionFieldˣ) (c : Cycles Y r)
    (off : ∀ x : CyclePoint Y r, x.val ∉ Set.range j → c x = 0)
    (vertical : ∀ (w : W) (hw : HasDimension (pointDim (j w)) r),
      q w = genericPoint Z → c ⟨j w,hw⟩ = 0)
    (localEq : ∀ (w : W) (hw : HasDimension (pointDim (j w)) r)
      (a b : (Z.presheaf.stalk (q w))⁰), u.val = IsLocalization.mk' Z.functionField a.val b →
      c ⟨j w,hw⟩ = diffLength q w a b) :
    extendCycles f r (divisorCycle i r u) = c := by
  ext x
  by_cases h : x.val ∈ Set.range j
  · obtain ⟨w,e⟩ := h
    have hw : HasDimension (pointDim (j w)) r := by rw [e]; exact x.property
    have dw : HasDimension (pointDim w) r :=
      ⟨hw.1,(pointDim_closedImmersion j w).symm.trans hw.2⟩
    rw [← show (⟨j w,hw⟩ : CyclePoint Y r) = x from Subtype.ext e]
    by_cases hv : q w = genericPoint Z
    · rw [vertical w hw hv]
      apply extendOff
      intro y hy
      have eq : y.val = i (genericPoint Z) :=
        hy.symm.trans ((congrArg (fun m : W ⟶ X => m w) cart.w).trans (congrArg i hv))
      have d := y.property.2
      rw [eq, show pointDim (i (genericPoint Z)) = pointDim (genericPoint Z) from
        pointDim_closedImmersion i _, pointDim, genericPoint_closure,
        (Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq _,hd.2] at d
      norm_cast at d
      have := hw.1
      omega
    have hz := extensionImage (cart.flip.paste_vert base) hd w dw hv
    obtain ⟨a,b,hb⟩ := fractionAt (q w) u
    exact (extensionPrincipalAt base cart hd w hw hz u a b hb).trans (localEq w hw a b hb).symm
  · rw [off x h]
    apply extendOff
    intro y hy
    apply principalImage_zero_off_range
    rintro ⟨z,ez⟩
    obtain ⟨v,hv,_⟩ := Scheme.Pullback.exists_preimage_pullback x.val z (hy.trans ez.symm)
    exact h ⟨cart.isoPullback.inv v, by rw [← Scheme.Hom.comp_apply, cart.isoPullback_inv_fst, hv]⟩
end Comparison


section Relations
variable [IsNoetherian X] [IsNoetherian Y] [IsIntegral Z] [IsLocallyNoetherian Z]
    {i : Z ⟶ X} [IsClosedImmersion i] {j : W ⟶ Y} [IsClosedImmersion j] {q : W ⟶ Z} [Flat q]

open scoped Classical in
set_option maxHeartbeats 700000 in
theorem extendedPrincipalMem (base : IsPullback f s p (specMap k K))
    (cart : IsPullback j q f i) (hd : HasDimension (topologicalKrullDim Z) (r+1))
    (u : Z.functionFieldˣ) :
    extendCycles f r (divisorCycle i r u) ∈ RationalEquivalence Y r := by
  have : IsNoetherian W := noetherianSource j
  have t := cart.flip.paste_vert base
  have : LocallyOfFiniteType (j ≫ s) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) t inferInstance
  have : QuasiCompact (j ≫ s) := inferInstance
  let := (genericPoints.finite (α := W) NoetherianSpace.finite_irreducibleComponents).fintype
  have dim (η : genericPoints W) : HasDimension (pointDim η.val) (r+1) :=
    ⟨hd.1,(extensionComponentDim t _ η.property).trans hd.2⟩
  have hm := weightedComponentPrincipalCycle_mem j q r u Finset.univ (fun η _ => dim η)
  refine Eq.mpr (congrArg (fun c => c ∈ RationalEquivalence Y r)
    (comparePrincipal base cart hd u _ ?_ ?_ ?_)) hm
  · intro x hx
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply,
      componentPrincipalCycle_zero_off_range j q r u _ x hx, smul_zero, Finset.sum_const_zero]
  · intro w hw e
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply,
      componentPrincipalCycle_zero_over_generic j q r u _ w e hw, smul_zero, Finset.sum_const_zero]
  · intro w hw a b e
    have hdim (η : W) (h : η ∈ genericPoints W) :
        pointDim η = ((r.toNat + 1 : ℕ) : WithBot ℕ∞) := by
      have := hw.1
      rw [(dim ⟨η,h⟩).2, show (r+1).toNat = r.toNat + 1 by omega]
    have dw : pointDim w = (r.toNat : WithBot ℕ∞) :=
      (pointDim_closedImmersion j w).symm.trans hw.2
    have decomp (c : (Z.presheaf.stalk (q w))⁰) :=
      (FlatPullbackLocalLengths.weightedQuotientLength _ w dw hdim
        (q.stalkMap w c.val) (flat_stalkMap_mem_nonZeroDivisors q w c)
        (fun η z hz => componentStalkMap_pullback_ne_zero q η z w hz c)
        Finset.univ (fun _ => Finset.mem_univ _)).2.2
    simp only [diffLength, decomp a, decomp b, ← Finset.sum_sub_distrib,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]
    apply Finset.sum_congr rfl
    intro η _
    rw [componentDifference j q (j ≫ s) u η (dim η) w hw a b e, mul_sub]

attribute [local instance] specializationOrder in
theorem integralPrincipal [IsIntegral W] [IsLocallyNoetherian W] [IsDominant q]
    (base : IsPullback f s p (specMap k K))
    (cart : IsPullback j q f i) (hd : HasDimension (topologicalKrullDim Z) (r+1))
    (hw' : HasDimension (topologicalKrullDim W) (r+1)) (u : Z.functionFieldˣ) :
    extendCycles f r (divisorCycle i r u) =
      divisorCycle j r (Units.map (functionFieldPullback q).toMonoidHom u) := by
  have : LocallyOfFiniteType (j ≫ s) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (cart.flip.paste_vert base) inferInstance
  refine comparePrincipal base cart hd u _ (fun x hx => principalImage_zero_off_range _ _ _ x hx)
    ?_ ?_
  · intro w hw e
    rw [divisorCycle, principalImage_apply, CartierAndWeilDivisors.principalWeil_apply]
    exact order_pullback_zero_over_generic q w e u
  · intro w hw a b e
    have dw : HasDimension (pointDim w) r :=
      ⟨hw.1,(pointDim_closedImmersion j w).symm.trans hw.2⟩
    rw [divisorCycle, principalImage_apply, CartierAndWeilDivisors.principalWeil_apply]
    exact order_pullback_fraction q w (coheight_one_of_dimension (j ≫ s) r hw' w dw) a b u e

end Relations

theorem extendRelations [IsNoetherian X] [IsNoetherian Y]
    (base : IsPullback f s p (specMap k K)) :
    RationalEquivalence X r ≤ (RationalEquivalence Y r).comap (extendCycles f r) := by
  change AddSubgroup.closure _ ≤ _
  apply (AddSubgroup.closure_le _).mpr
  rintro c ⟨Z,i,hi,hZ,d,D,⟨u,hu⟩,rfl⟩
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have e : D = CartierAndWeilDivisors.principalWeil Z (Additive.ofMul u) :=
    Subtype.ext (by ext x; exact hu x)
  rw [e]
  exact extendedPrincipalMem base (IsPullback.of_hasPullback f i) d u

def canonicalDiagram [IsNoetherian X] : Diagram p K r := by
  have := flatProj p K
  refine diagramOfRelations (extendRelations (IsPullback.of_hasPullback p (specMap k K))) ?_
  intro E
  have := flatChange (p := p) E.val.val
  exact extendRelations (k := E.val) (K := K) (p := pullback.snd p (specMap k E.val))
    (s := pullback.snd p (specMap k K)) (f := change p E.val.val) (changeSquare E.val.val)

end GeoVolumeTwo.MotChowDescent
end
end

/-! ## The inverse limit of finite field stages -/

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace SchemeFoundations
open SchemeFoundations.ChowCycleSpecs
open scoped AlgebraicGeometry
noncomputable section
namespace GeoVolumeTwo.MotChowDescent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

instance : Nonempty (Index k K) := ⟨⟨⊥, inferInstance⟩⟩
instance : IsDirectedOrder (Index k K) where
  directed E F := ⟨⟨E.val ⊔ F.val, inferInstance⟩, show E.val ≤ E.val ⊔ F.val from le_sup_left,
    show F.val ≤ E.val ⊔ F.val from le_sup_right⟩

def fields (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Index k K ⥤ CommRingCat.{u} where
  obj E := .of E.val
  map h := CommRingCat.ofHom (IntermediateField.inclusion (show _ ≤ _ from leOfHom h)).toRingHom
  map_id E := by ext; rfl
  map_comp f g := by ext; rfl

def fieldUnion (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Cocone (fields k K) where
  pt := .of K
  ι.app E := CommRingCat.ofHom E.val.val.toRingHom
  ι.naturality i j h := by ext; rfl

set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

def tower (K : Type u) [Field K] [Algebra k K] : (Index k K)ᵒᵖ ⥤ Scheme.{u} where
  obj E := stage p E.unop.val
  map {E F} h := change p (IntermediateField.inclusion (show F.unop.val ≤ E.unop.val from leOfHom h.unop))
  map_id E := changeId
  map_comp {E F G} f g := (changeComp (p := p) (IntermediateField.inclusion (show G.unop.val ≤ F.unop.val from leOfHom g.unop)) (IntermediateField.inclusion (show F.unop.val ≤ E.unop.val from leOfHom f.unop))).symm

def towerCone (K : Type u) [Field K] [Algebra k K] : Cone (tower p K) where
  pt := stage p K
  π.app E := change p E.unop.val.val
  π.naturality E F h := by refine (Category.id_comp (change p F.unop.val.val)).trans ?_; exact (changeComp (p := p) (IntermediateField.inclusion (show F.unop.val ≤ E.unop.val from leOfHom h.unop)) E.unop.val.val).symm

def towerLimit [IsAlgClosure k K] : IsLimit (towerCone p K) := by
  have : ReflectsFilteredColimits (forget CommRingCat) :=
    ⟨fun _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms⟩
  have H : Nonempty (IsColimit (fieldUnion k K)) := by
    refine ReflectsColimit.reflects (F := forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
    · intro x
      change K at x
      let E : Index k K := ⟨_, IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral (R := k) (x : K))⟩
      exact ⟨E, show E.val from ⟨x, IntermediateField.mem_adjoin_simple_self k (x : K)⟩, rfl⟩
    · intro i x y e
      exact ⟨i, 𝟙 _, congrArg _ (show x = y from Subtype.ext e)⟩
  let t : tower p K ⟶ (fields k K).op ⋙ Scheme.Spec :=
    { app := fun i => pullback.snd p (specMap k i.unop.val)
      naturality := by intro i j h; exact (changeSquare (p := p) (IntermediateField.inclusion (show j.unop.val ≤ i.unop.val from leOfHom h.unop))).w }
  have : CategoryTheory.IsConnected (Index k K)ᵒᵖ := IsCofiltered.isConnected _
  exact isLimitOfIsPullbackOfIsConnected t (towerCone p K) (Scheme.Spec.mapCone (fieldUnion k K).op)
    ⟨pullback.snd p (specMap k K), fun i => (changeSquare i.unop.val.val).w.symm⟩
    (fun i => changeSquare i.unop.val.val) (isLimitOfPreserves Scheme.Spec H.some.op)

end GeoVolumeTwo.MotChowDescent
end
end

/-! ## Finite models of germs and closed immersions -/

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace SchemeFoundations
open SchemeFoundations.ChowCycleSpecs
open scoped AlgebraicGeometry
noncomputable section
namespace GeoVolumeTwo.MotChowDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A B C : Scheme.{u}}
def InStalk (f : A ⟶ B) (x : A) (a : A.presheaf.stalk x) : Prop :=
  ∃ b, f.stalkMap x b = a

lemma stalkEarlier (f : A ⟶ B) (g : B ⟶ C) (x : A) (a : A.presheaf.stalk x)
    (h : InStalk (f ≫ g) x a) : InStalk f x a := by
  obtain ⟨b,rfl⟩ := h
  rw [Scheme.Hom.stalkMap_comp]
  exact ⟨_,rfl⟩

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] (c : Cone D) (hc : IsLimit c)

open Scheme.Opens in
include hc in
lemma stalkModel (x : c.pt) (a : c.pt.presheaf.stalk x) :
    ∃ i, InStalk (c.π.app i) x a := by
  obtain ⟨U,hx,b,rfl⟩ := c.pt.presheaf.exists_germ_eq a
  obtain ⟨_,⟨i,V,hV,rfl⟩,hxV,e⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_preimage_isAffineOpen D c hc) hx
  let r := c.pt.presheaf.map (homOfLE e).op b
  have (j : _) : IsAffine ((opensDiagram D i V).op.obj j).unop := hV.preimage _
  have (j : _) : IsAffine ((opensDiagram D i V).obj j) := hV.preimage _
  obtain ⟨⟨j⟩, s, hs⟩ := (Types.jointly_surjective_of_isColimit (isColimitOfPreserves
    (Scheme.Γ ⋙ forget _) (isLimitOpensCone D c hc i V).op) ((c.π.app i ⁻¹ᵁ V).topIso.inv r))
  obtain ⟨s, rfl⟩ := (D.map j.hom ⁻¹ᵁ V).topIso.symm.commRingCatIsoToRingEquiv.surjective s
  have h : c.π.app j.left ⁻¹ᵁ D.map j.hom ⁻¹ᵁ V = c.π.app i ⁻¹ᵁ V := congr($(c.w j.hom) ⁻¹ᵁ V)
  have : r = (c.π.app j.left).appLE (D.map j.hom ⁻¹ᵁ V) (c.π.app i ⁻¹ᵁ V) h.ge s := by
    convert!
      show r = ((topIso _).inv ≫ ((opensCone D c i V).π.app j).appTop ≫ (topIso _).hom) s from
        (c.π.app i ⁻¹ᵁ V).topIso.commRingCatIsoToRingEquiv.symm_apply_eq.mp hs.symm using 3
    simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE]
  refine ⟨j.left, (D.obj j.left).presheaf.germ _ _ (show c.π.app j.left x ∈ D.map j.hom ⁻¹ᵁ V from h.ge hxV) s, ?_⟩
  rw [← c.pt.presheaf.germ_res_apply (homOfLE e) x hxV b]
  change _ = c.pt.presheaf.germ _ x hxV r
  simp only [this, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply, Functor.const_obj_obj, TopCat.Presheaf.germ_res_apply]


variable [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
include hc in
lemma closedModel [IsNoetherian c.pt] (j : A ⟶ c.pt) [IsClosedImmersion j] :
    ∃ (i : I) (Y : Over (D.obj i)), IsClosedImmersion Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ Over.mk j) := by
  obtain ⟨i,Y,hy,⟨e⟩⟩ := Limits.objects D c hc (Over.mk j)
    (show Approximation.FP j from ⟨inferInstance,inferInstance,inferInstance⟩)
  let E := Over.forget i ⋙ D
  let d := c.whisker (Over.forget i)
  have hd : IsLimit d := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  have (l : Over i) : CompactSpace (E.obj l) := inferInstanceAs (CompactSpace (D.obj l.left))
  have (l : Over i) : QuasiSeparatedSpace (E.obj l) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj l.left))
  have {l m : Over i} (f : l ⟶ m) : IsAffineHom (E.map f) :=
    inferInstanceAs (IsAffineHom (D.map f.left))
  let t : E ⟶ (Functor.const _).obj (D.obj i) :=
    { app := fun l ↦ D.map l.hom
      naturality := by intro l m f; simp [E, ← D.map_comp] }
  have h : IsClosedImmersion ((baseChange (c.π.app i)).obj Y).hom := by
    rw [← Over.w e.hom]
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    exact inferInstanceAs (IsClosedImmersion (e.hom.left ≫ j))
  obtain ⟨l,hl⟩ := Limits.propertyOverDiagram @IsClosedImmersion E d hd Y hy t
    (c.π.app i) (fun l => c.w l.hom) Limits.closedSpread h
  exact ⟨l.left,_,hl,⟨Limits.refineModel D c l.hom Y ≪≫ e⟩⟩

include hc in
lemma simultaneous [IsNoetherian c.pt] (j : A ⟶ c.pt) [IsClosedImmersion j]
    (x : c.pt) (a : c.pt.presheaf.stalk x) :
    ∃ (i : I) (Z : Scheme.{u}) (g : Z ⟶ D.obj i) (_ : IsClosedImmersion g) (q : A ⟶ Z),
      IsPullback j q (c.π.app i) g ∧ InStalk (c.π.app i) x a := by
  obtain ⟨i,Y,hY,⟨e⟩⟩ := closedModel D c hc j
  obtain ⟨l,hl⟩ := stalkModel D c hc x a
  let m := IsCofiltered.min i l
  let f : m ⟶ i := IsCofiltered.minToLeft i l
  let b : m ⟶ l := IsCofiltered.minToRight i l
  let v := ((Over.forget _).mapIso (Limits.refineModel D c f Y ≪≫ e).symm)
  refine ⟨m,_,pullback.snd Y.hom (D.map f),inferInstance,v.hom ≫ pullback.fst _ _,?_,
    stalkEarlier _ (D.map b) x a (by rw [c.w]; exact hl)⟩
  apply (IsPullback.of_hasPullback (pullback.snd Y.hom (D.map f)) (c.π.app m)).flip.of_iso'
    v (.refl _) (.refl _) (.refl _)
  · rw [Iso.refl_hom, Category.comp_id]
    exact Over.w (Limits.refineModel D c f Y ≪≫ e).inv
  all_goals simp

end GeoVolumeTwo.MotChowDescent
end
end

/-! ## Descent of supports and principal generators -/

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace SchemeFoundations
open SchemeFoundations.ChowCycleSpecs
open scoped AlgebraicGeometry
noncomputable section
namespace GeoVolumeTwo.MotChowDescent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
open SchemeFoundations.DivisorSpecs
open private functionFieldPullback_stalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
set_option backward.isDefEq.respectTransparency false
variable {X Y Z W : Scheme.{u}} {p : X ⟶ Spec (.of k)}

theorem integralDown (q : W ⟶ Z) [Flat q] [Surjective q] [IsIntegral W] :
    IsIntegral Z := by
  have : IrreducibleSpace Z := q.surjective.irreducibleSpace q.continuous
  have (z : Z) : _root_.IsReduced (Z.presheaf.stalk z) := by
    obtain ⟨w,rfl⟩ := q.surjective z
    apply isReduced_of_injective (q.stalkMap w).hom
    letI := (q.stalkMap w).hom.toAlgebra
    have h : RingHom.FaithfullyFlat (q.stalkMap w).hom :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap q w) (q.toLRSHom.prop w)
    exact h.injective
  have := isReduced_of_isReduced_stalk Z
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

theorem unitDown (q : W ⟶ Z) [IsIntegral W] [IsIntegral Z] [IsDominant q]
    (u : W.functionFieldˣ) (h : InStalk q (genericPoint W) u.val) :
    ∃ v : Z.functionFieldˣ, Units.map (functionFieldPullback q).toMonoidHom v = u := by
  obtain ⟨a,ha⟩ := h
  let b := algebraMap (Z.presheaf.stalk (q (genericPoint W))) Z.functionField a
  have e : functionFieldPullback q b = u.val := by
    rw [show b = _ from rfl, functionFieldPullback_stalk, ha]
    exact ConcreteCategory.congr_hom (W.presheaf.stalkSpecializes_refl _) u.val
  have hb : b ≠ 0 := fun h => u.ne_zero (by rw [← e,h,map_zero])
  exact ⟨Units.mk0 b hb,Units.ext e⟩

theorem modelDim [LocallyOfFiniteType p] [QuasiCompact p]
    {s : Y ⟶ Spec (.of K)} {f : Y ⟶ X} [Flat f] [Surjective f]
    {i : Z ⟶ X} [IsClosedImmersion i] {j : W ⟶ Y} [IsClosedImmersion j]
    {q : W ⟶ Z} [IsIntegral W] (base : IsPullback f s p (specMap k K))
    (cart : IsPullback j q f i) :
    IsIntegral Z ∧ topologicalKrullDim W = topologicalKrullDim Z := by
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) cart inferInstance
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) cart inferInstance
  have := integralDown q
  refine ⟨this,?_⟩
  have h := extensionComponentDim (cart.flip.paste_vert base) (genericPoint W) (by simp [genericPoints_eq_singleton])
  rw [pointDim, genericPoint_closure, (Homeomorph.Set.univ W).isHomeomorph.topologicalKrullDim_eq _] at h
  exact h

variable [LocallyOfFiniteType p] [QuasiCompact p] [IsAlgClosure k K]
theorem finiteModel (j : W ⟶ stage p K) [IsClosedImmersion j] (x : stage p K)
    (a : (stage p K).presheaf.stalk x) :
    ∃ (E : Index k K) (Z : Scheme.{u}) (i : Z ⟶ stage p E.val) (_ : IsClosedImmersion i)
      (q : W ⟶ Z), IsPullback j q (change p E.val.val) i ∧ InStalk (change p E.val.val) x a := by
  have (l : (Index k K)ᵒᵖ) : CompactSpace ((tower p K).obj l) :=
    inferInstanceAs (CompactSpace (stage p l.unop.val))
  have (l : (Index k K)ᵒᵖ) : QuasiSeparatedSpace ((tower p K).obj l) :=
    inferInstanceAs (QuasiSeparatedSpace (stage p l.unop.val))
  have {l m : (Index k K)ᵒᵖ} (b : l ⟶ m) : IsAffineHom ((tower p K).map b) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (changeSquare (p := p) (IntermediateField.inclusion (show m.unop.val ≤ l.unop.val from leOfHom b.unop))).flip inferInstance
  have : IsNoetherian (towerCone p K).pt := stageNoeth p K
  obtain ⟨l,h⟩ := simultaneous (tower p K) (towerCone p K) (towerLimit p) j x a
  exact ⟨l.unop,h⟩

lemma stageSquare (E : Index k K) :
    IsPullback (change p E.val.val) (pullback.snd p (specMap k K))
      (pullback.snd p (specMap k E.val)) (specMap E.val K) := changeSquare E.val.val

set_option maxHeartbeats 800000 in
theorem descent : _root_.Specs.GeoVolumeTwo.MotChowDescent.descentType.{u} := by
  intro k K _ _ _ _ X p _ _ r
  have := _root_.Specs.SchemeFoundations.CartierRestrictionOfCycles.noetherianSource p
  refine ⟨canonicalDiagram, finishDescent _ ?_ ?_⟩
  · intro x
    let I := reducedClosureIdeal x.val
    have : IsIntegral I.subscheme := ChowCycleGroups.reducedClosureIntegral x.val
    obtain ⟨E,Z,i,hi,q,cart,_⟩ := finiteModel I.subschemeι x.val 0
    have base := stageSquare (p := p) E
    have := flatChange (p := p) E.val.val
    have : Surjective (change p E.val.val) :=
      MorphismProperty.of_isPullback (P := @Surjective) base.flip inferInstance
    obtain ⟨_,d⟩ := modelDim base cart
    refine ⟨E,i.ker,?_,?_⟩
    · have e : topologicalKrullDim Z = topologicalKrullDim i.ker.subscheme :=
        i.toImage.homeomorph.isHomeomorph.topologicalKrullDim_eq _
      rw [← e,← d]
      change topologicalKrullDim (reducedClosure x.val) ≤ _
      rw [ChowCycleGroups.reducedClosureDimension, x.property.2, dimBound, ite_eq_left x.property.1]
    · have h : I.subschemeι.ker = i.ker.comap (change p E.val.val) := by
        rw [← cart.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
          Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
      exact h.symm.trans I.ker_subschemeι
  · intro W j hj hW dw D hD
    have := LocallyOfFiniteType.isLocallyNoetherian j
    obtain ⟨u,hu⟩ := hD
    have e : D = CartierAndWeilDivisors.principalWeil W (Additive.ofMul u) :=
      Subtype.ext (by ext x; exact hu x)
    rw [e]
    obtain ⟨b,hb⟩ := j.stalkMap_surjective (genericPoint W) u.val
    obtain ⟨E,Z,i,hi,q,cart,ha⟩ := finiteModel j _ b
    have base := stageSquare (p := p) E
    have := flatChange (p := p) E.val.val
    have : Surjective (change p E.val.val) :=
      MorphismProperty.of_isPullback (P := @Surjective) base.flip inferInstance
    obtain ⟨hZ,d⟩ := modelDim base cart
    have : Flat q := MorphismProperty.of_isPullback (P := @Flat) cart inferInstance
    have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) cart inferInstance
    have := LocallyOfFiniteType.isLocallyNoetherian i
    obtain ⟨v,hv⟩ := unitDown q u (by
      apply stalkEarlier q i
      rw [← cart.w]
      obtain ⟨a,ha⟩ := ha
      refine ⟨a,?_⟩
      rw [Scheme.Hom.stalkMap_comp]
      exact (congrArg (j.stalkMap (genericPoint W)) ha).trans hb)
    rw [d] at dw
    refine ⟨E, divisorCycle i r v, ChowCycleGroups.principalWeil_mem_rationalEquivalence i r dw v, ?_⟩
    rw [integralPrincipal base cart dw (by rw [d]; exact dw) v, hv]
    rfl

end GeoVolumeTwo.MotChowDescent
end
end
