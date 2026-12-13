import Mathlib.RingTheory.FiniteStability
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.Integral
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGenericChart
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Basic

noncomputable section
open scoped TensorProduct
open IntermediateField
universe u
namespace GeoVolumeTwo.Chart

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

lemma separating [Algebra.EssFiniteType k K]
    [IsDomain (AlgebraicClosure k ⊗[k] K)] :
    ∃ s : Finset K, IsTranscendenceBasis k ((↑) : s → K) ∧
      Algebra.IsSeparable (adjoin k (s : Set K)) K := by
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have : ExpChar k p := .prime hp.out
  apply exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp.out
  intro s hs
  let L := AlgebraicClosure k
  let T := L ⊗[k] K
  have : CharP L p := .of_ringHom_of_ne_zero (algebraMap k L) p hp.out.ne_zero
  have : CharP T p := .of_ringHom_of_ne_zero (algebraMap L T) p hp.out.ne_zero
  have h : LinearIndependent L (fun i : (s : Set K) ↦ (1 : L) ⊗ₜ[k] (i : K)) :=
    Module.Flat.linearIndependent_one_tmul hs
  have h' : LinearIndependent L (fun i : (s : Set K) ↦ (1 : L) ⊗ₜ[k] ((i : K) ^ p)) := by
    convert h.map_of_injective_injective (frobeniusEquiv L p).symm
      (frobenius T p).toAddMonoidHom (by simp) (by
        intro m hm
        exact eq_zero_of_pow_eq_zero (show m ^ p = 0 from hm)) (by
        intro r m
        change ((frobeniusEquiv L p).symm r • m) ^ p = r • m ^ p
        rw [Algebra.smul_def, mul_pow, ← map_pow, ← map_pow, frobeniusEquiv_symm_pow, Algebra.smul_def]) using 1
    funext i
    change _ = ((1 : L) ⊗ₜ[k] (i : K)) ^ p
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
  exact LinearIndependent.of_comp (TensorProduct.mk k L K 1) (h'.restrict_scalars' k)

lemma primitive [Algebra.EssFiniteType k K]
    [IsDomain (AlgebraicClosure k ⊗[k] K)] :
    ∃ (s : Finset K) (x : K), AlgebraicIndependent k ((↑) : s → K) ∧
      IsIntegral (adjoin k (s : Set K)) x ∧
      adjoin (adjoin k (s : Set K)) ({x} : Set K) = ⊤ := by
  obtain ⟨s, hs, hsep⟩ := separating k K
  let E := adjoin k (s : Set K)
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp k E K
  have : Algebra.IsAlgebraic E K := inferInstance
  have : Module.Finite E K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨x,hx⟩ := Field.exists_primitive_element E K
  exact ⟨s,x,hs.1,Algebra.IsIntegral.isIntegral (R := E) x,hx⟩

lemma domain_fraction (B : Type u) [CommRing B] [Algebra k B] [IsDomain B]
    [IsDomain (K ⊗[k] B)] : IsDomain (K ⊗[k] FractionRing B) := by
  let M := (nonZeroDivisors B).map (Algebra.TensorProduct.includeRight (R := k) (A := K))
  let e := IsLocalization.tensorProductEquivOfMapIncludeRight k K
    (nonZeroDivisors B) (FractionRing B) (Localization M)
  have h : M ≤ nonZeroDivisors (K ⊗[k] B) := by
    rintro _ ⟨b,hb,rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro hz
    apply nonZeroDivisors.ne_zero (show b ∈ nonZeroDivisors B from hb)
    apply Module.Flat.tensorProduct_mk_injective k B K
    rw [map_zero]
    exact hz
  have := IsLocalization.isDomain_localization h
  exact Function.Injective.isDomain e e.injective

open scoped IntermediateField.algebraAdjoinAdjoin

lemma integralPrimitive [Algebra.EssFiniteType k K]
    [IsDomain (AlgebraicClosure k ⊗[k] K)] :
    ∃ (s : Finset K) (x : K), AlgebraicIndependent k ((↑) : s → K) ∧
      IsIntegral (Algebra.adjoin k (s : Set K)) x ∧
      adjoin k (insert x (s : Set K)) = ⊤ := by
  obtain ⟨s,x,hs,hx,he⟩ := primitive k K
  let D := Algebra.adjoin k (s : Set K)
  let E := adjoin k (s : Set K)
  have ha : IsAlgebraic D x := hx.isAlgebraic.restrictScalars D
  obtain ⟨d,hd,hi⟩ := ha.exists_integral_multiple
  refine ⟨s,d • x,hs,hi,?_⟩
  have h : adjoin E ({d • x} : Set K) = ⊤ := by
    apply top_unique
    rw [← he, adjoin_simple_le_iff]
    have hn : (d : K) ≠ 0 := fun h ↦ hd (Subtype.ext h)
    have hmem := subset_adjoin E ({d • x} : Set K) (Set.mem_singleton _)
    have hm := (adjoin E ({d • x} : Set K)).algebraMap_mem (algebraMap D E d)
    have hh := div_mem hmem hm
    change (d : K) * x / d ∈ _ at hh
    rwa [mul_div_cancel_left₀ _ hn] at hh
  have h' := congrArg (restrictScalars k) h
  rw [restrictScalars_adjoin_eq_sup, restrictScalars_top] at h'
  rw [Set.insert_eq, adjoin_union, sup_comm]
  exact h'


lemma equation [Algebra.EssFiniteType k K]
    [IsDomain (AlgebraicClosure k ⊗[k] K)] :
    ∃ (n : ℕ) (P : MvPolynomial (Fin n) k) (f : MvPolynomial (Fin n) k →ₐ[k] K),
      P ≠ 0 ∧ (∀ q, f q = 0 ↔ P ∣ q) ∧ ∀ z : K, ∃ a b, z = f a / f b := by
  classical
  obtain ⟨s,x,hs,hx,he⟩ := integralPrimitive k K
  let D := Algebra.adjoin k (s : Set K)
  let n := Fintype.card s
  have hr : Set.range ((↑) : s → K) = (s : Set K) := Set.ext fun i ↦
    ⟨fun ⟨j,h⟩ ↦ h ▸ j.property, fun h ↦ ⟨⟨i,h⟩,rfl⟩⟩
  let e : MvPolynomial (Fin n) k ≃ₐ[k] D :=
    (MvPolynomial.renameEquiv k (Fintype.equivFin s).symm).trans
      (hs.aevalEquiv.trans (Subalgebra.equivOfEq _ _ (congrArg (Algebra.adjoin k) hr)))
  have : IsIntegrallyClosed D := IsIntegrallyClosed.of_equiv e.toRingEquiv
  let u := (MvPolynomial.finSuccEquiv k n).trans (Polynomial.mapAlgEquiv e)
  let f := ((Polynomial.aeval (R := D) x).restrictScalars k).comp u.toAlgHom
  refine ⟨n+1,u.symm (minpoly D x),f,?_,?_,?_⟩
  · exact (map_ne_zero_iff _ u.symm.injective).mpr (minpoly.ne_zero hx)
  · intro q
    change Polynomial.aeval x (u q) = 0 ↔ _
    rw [minpoly.isIntegrallyClosed_dvd_iff hx, ← map_dvd_iff u, u.apply_symm_apply]
  · have hle : Algebra.adjoin k (insert x (s : Set K)) ≤ f.range := by
      apply Algebra.adjoin_le
      rintro y (rfl|hy)
      · exact ⟨u.symm Polynomial.X, by simp [f]⟩
      · let d : D := ⟨y,Algebra.subset_adjoin hy⟩
        refine ⟨u.symm (Polynomial.C d),?_⟩
        change Polynomial.aeval x (u _) = y
        rw [u.apply_symm_apply, Polynomial.aeval_C]
        rfl
    intro z
    obtain ⟨a,ha,b,hb,hz⟩ := mem_adjoin_iff_div.mp
      (show z ∈ adjoin k (insert x (s : Set K)) by rw [he]; trivial)
    obtain ⟨a',rfl⟩ := hle ha
    obtain ⟨b',rfl⟩ := hle hb
    exact ⟨a',b',hz⟩

variable {R : Type u} [CommRing R] {n : ℕ}

def tensorModel (L : Type u) [Field L] [Algebra R L] (P : MvPolynomial (Fin n) R) :
    L ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span {P}) ≃ₐ[L]
      (MvPolynomial (Fin n) L ⧸ Ideal.span {MvPolynomial.map (algebraMap R L) P}) :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R) L (MvPolynomial (Fin n) R) L
    (Ideal.span {P})).trans (Ideal.quotientEquivAlg _ _
      (MvPolynomial.algebraTensorAlgEquiv R L) (by simp [Ideal.map_span]))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
lemma clearEquation [IsDomain R] (Q : MvPolynomial (Fin n) (FractionRing R)) :
    ∃ P : MvPolynomial (Fin n) R, Associated Q (MvPolynomial.map (algebraMap R (FractionRing R)) P) := by
  let M := (nonZeroDivisors R).map (MvPolynomial.C (σ := Fin n))
  obtain ⟨⟨P,d⟩,h⟩ := IsLocalization.surj M Q
  exact ⟨P, (IsLocalization.map_units (MvPolynomial (Fin n) (FractionRing R)) d).unit, h⟩

variable [IsDomain R]
local notation "F" => FractionRing R

lemma model [Algebra F K] [Algebra.EssFiniteType F K]
    [IsDomain (AlgebraicClosure F ⊗[F] K)] :
    ∃ (n : ℕ) (P : MvPolynomial (Fin n) R)
      (f : (F ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span {P})) →ₐ[F] K),
      P ≠ 0 ∧ Function.Injective f ∧ ∀ z : K, ∃ a b, z = f a / f b := by
  obtain ⟨n,Q,g,hQ,hg,hfrac⟩ := equation F K
  obtain ⟨P,hP⟩ := clearEquation Q
  have hn : P ≠ 0 := by
    intro h
    rw [h,map_zero] at hP
    exact hQ (hP.eq_zero_iff.mpr rfl)
  have he : Ideal.span {MvPolynomial.map (algebraMap R F) P} = RingHom.ker g := by
    rw [← Ideal.span_singleton_eq_span_singleton.mpr hP]
    ext q
    exact (Ideal.mem_span_singleton.trans (hg q).symm)
  let e := ((tensorModel F P).trans (Ideal.quotientEquivAlgOfEq F he)).trans
    (Ideal.quotientKerEquivRange g)
  refine ⟨n,P,g.range.val.comp e.toAlgHom,hn,Subtype.val_injective.comp e.injective,fun z ↦ ?_⟩
  obtain ⟨a,b,h⟩ := hfrac z
  refine ⟨e.symm (g.rangeRestrict a),e.symm (g.rangeRestrict b),?_⟩
  simpa using h

lemma geomModel {B : Type u} [CommRing B] [Algebra R B] [Algebra F K]
    (f : (F ⊗[R] B) →ₐ[F] K) (hf : Function.Injective f)
    (L : Type u) [Field L] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    [IsDomain (L ⊗[F] K)] : IsDomain (L ⊗[R] B) := by
  let e := Algebra.TensorProduct.cancelBaseChange R F F L B
  let j := Algebra.TensorProduct.lTensor (S := F) L f
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  exact Function.Injective.isDomain (j.comp e.symm.toAlgHom) (hj.comp e.symm.injective)

lemma absolute [Algebra F K]
    (hK : ∀ (L : Type u) [Field L] [Algebra F L], IsDomain (L ⊗[F] K))
    (P : MvPolynomial (Fin n) R) (hP : P ≠ 0)
    (f : (F ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span {P})) →ₐ[F] K)
    (hf : Function.Injective f)
    (L : Type u) [Field L] (i : R →+* L) (hi : Function.Injective i) :
    Irreducible (MvPolynomial.map i P) := by
  let := i.toAlgebra
  let := (IsFractionRing.lift (K := F) hi).toAlgebra
  have : IsScalarTower R F L := .of_algebraMap_eq fun x ↦
    (IsFractionRing.lift_algebraMap hi x).symm
  have := hK L
  have := geomModel K f hf L
  let e := (tensorModel L P).symm
  have hp : MvPolynomial.map i P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective i hi)).mpr hP
  exact ((Ideal.span_singleton_prime hp).mp ((Ideal.Quotient.isDomain_iff_prime _).mp
    (Function.Injective.isDomain e e.injective))).irreducible

section Opens
variable {k K} {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (f : A →ₐ[k] K) (g : B →ₐ[k] K)

def chart (a : A) : Subalgebra k K :=
  f.range ⊔ Algebra.adjoin k {(f a)⁻¹}

lemma chart_le {a : A} {U : Subalgebra k K} :
    chart f a ≤ U ↔ f.range ≤ U ∧ (f a)⁻¹ ∈ U := by
  rw [chart, sup_le_iff, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  rfl

lemma chart_equiv {a : A} (ha : f a ≠ 0) (hf : Function.Injective f) :
    ∃ e : Localization.Away a ≃ₐ[k] chart f a,
      ∀ x, (e (algebraMap A _ x) : K) = f x := by
  let j : Localization.Away a →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom a (f := f) (isUnit_iff_ne_zero.mpr ha)
  have hj (x : A) : j (algebraMap A _ x) = f x :=
    IsLocalization.Away.lift_eq a (g := f.toRingHom) (isUnit_iff_ne_zero.mpr ha) x
  have hi : Function.Injective j := by
    change Function.Injective j.toRingHom
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers a)]
    intro x y
    change _ ↔ j _ = j _
    rw [hj,hj,hf.eq_iff]
    exact ⟨fun h ↦ hf (by rw [← hj,← hj,h]), congrArg _⟩
  have he : j.range = chart f a := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      obtain ⟨n,b,h⟩ := IsLocalization.Away.surj a z
      have hh := congrArg j h
      rw [map_mul,map_pow,hj,hj] at hh
      rw [← eq_div_iff (pow_ne_zero n ha),div_eq_mul_inv,← inv_pow] at hh
      change j z ∈ chart f a
      rw [hh]
      obtain ⟨hl,hi⟩ := (chart_le f).mp (le_refl (chart f a))
      exact mul_mem (hl (show f b ∈ f.range from ⟨b,rfl⟩)) (pow_mem hi _)
    · rw [chart_le]
      constructor
      · rintro _ ⟨x,rfl⟩
        exact ⟨_,hj x⟩
      · refine ⟨IsLocalization.Away.invSelf a,?_⟩
        change j _ = (f a)⁻¹
        apply mul_right_cancel₀ ha
        rw [inv_mul_cancel₀ ha, mul_comm, ← hj, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  exact ⟨(AlgEquiv.ofInjective j hi).trans (Subalgebra.equivOfEq _ _ he), fun x ↦ hj x⟩


lemma chart_mono {a c : A} (_ha : f a ≠ 0) (hc : f c ≠ 0) :
    chart f a ≤ chart f (a*c) := by
  obtain ⟨hl,hi⟩ := (chart_le f).mp (le_refl (chart f (a*c)))
  refine (chart_le f).mpr ⟨hl,?_⟩
  rw [map_mul,mul_inv] at hi
  have h := mul_mem hi (hl (show f c ∈ f.range from ⟨c,rfl⟩))
  rwa [mul_assoc, inv_mul_cancel₀ hc, mul_one] at h

lemma cover [Algebra.FiniteType k B] (frac : ∀ z : K, ∃ a b, z = f a / f b) :
    ∃ a, f a ≠ 0 ∧ g.range ≤ chart f a := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
  have he : g.range = Algebra.adjoin k (g '' (s : Set B)) := by
    rw [← AlgHom.map_adjoin,hs]
    ext y
    simp [AlgHom.mem_range]
  rw [he]
  clear hs he
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha,hl⟩ := ih
    obtain ⟨c,d,hd,heq⟩ : ∃ c d, f d ≠ 0 ∧ g x = f c / f d := by
      obtain ⟨c,d,h⟩ := frac (g x)
      by_cases hd : f d = 0
      · exact ⟨0,1,by simp,by simp [h,hd]⟩
      exact ⟨c,d,hd,h⟩
    refine ⟨a*d, by rw [map_mul]; exact mul_ne_zero ha hd,?_⟩
    rw [Finset.coe_insert, Set.image_insert_eq, Algebra.adjoin_le_iff, Set.insert_subset_iff]
    refine ⟨?_, Algebra.adjoin_le_iff.mp (hl.trans (chart_mono f ha hd))⟩
    rw [mul_comm]
    apply chart_mono f hd ha
    rw [heq,div_eq_mul_inv]
    obtain ⟨h1,h2⟩ := (chart_le f).mp (le_refl (chart f d))
    exact mul_mem (h1 (show f c ∈ f.range from ⟨c,rfl⟩)) h2

lemma refine_chart {a : A} {b : B} (hf : Function.Injective f) (ha : f a ≠ 0)
    (hb : g b ≠ 0) (hl : g.range ≤ chart f a) :
    ∃ t, f t ≠ 0 ∧ chart f t = chart f a ⊔ chart g b := by
  obtain ⟨e,he⟩ := chart_equiv f ha hf
  let y : chart f a := ⟨g b, hl (show g b ∈ g.range from ⟨b,rfl⟩)⟩
  obtain ⟨m,c,h⟩ := IsLocalization.Away.surj a (e.symm y)
  have hh := congrArg (fun z ↦ (e z : K)) h
  simp only [map_mul,map_pow,e.apply_symm_apply,Subalgebra.coe_mul,Subalgebra.coe_pow,he] at hh
  change g b * f a ^ m = f c at hh
  have hc : f c ≠ 0 := hh ▸ mul_ne_zero hb (pow_ne_zero m ha)
  refine ⟨a*c,by rw [map_mul]; exact mul_ne_zero ha hc,le_antisymm ?_ ?_⟩
  · obtain ⟨hr,hi⟩ := (chart_le f).mp (le_refl (chart f a))
    have hi' := ((chart_le g).mp (le_refl (chart g b))).2
    refine (chart_le f).mpr ⟨hr.trans le_sup_left,?_⟩
    rw [map_mul,← hh,mul_inv,mul_inv,← inv_pow]
    exact mul_mem (le_sup_left (a := chart f a) hi)
      (mul_mem (le_sup_right (b := chart g b) hi') (pow_mem (le_sup_left (a := chart f a) hi) _))
  · have h1 := chart_mono f ha hc
    refine sup_le h1 ((chart_le g).mpr ⟨hl.trans h1,?_⟩)
    have h2 : chart f c ≤ chart f (a*c) := mul_comm c a ▸ chart_mono f hc ha
    obtain ⟨hr,hi⟩ := (chart_le f).mp h2
    have hm := mul_mem hi (pow_mem (hr (show f a ∈ f.range from ⟨a,rfl⟩)) m)
    rwa [← hh,mul_inv,mul_assoc,inv_mul_cancel₀ (pow_ne_zero m ha),mul_one] at hm

lemma common [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfa : ∀ z : K, ∃ a b, z = f a / f b)
    (hgb : ∀ z : K, ∃ a b, z = g a / g b) :
    ∃ (t : A) (u : B), t ≠ 0 ∧
      Nonempty (Localization.Away t ≃ₐ[k] Localization.Away u) := by
  obtain ⟨a,ha,hl⟩ := cover f g hfa
  obtain ⟨b,hb,hr⟩ := cover g f hgb
  obtain ⟨t,ht,het⟩ := refine_chart f g hf ha hb hl
  obtain ⟨u,hu,heu⟩ := refine_chart g f hg hb ha hr
  obtain ⟨e,_⟩ := chart_equiv f ht hf
  obtain ⟨e',_⟩ := chart_equiv g hu hg
  have he : chart f t = chart g u := by rw [het,heu,sup_comm]
  exact ⟨t,u,fun h ↦ ht (by rw [h,map_zero]),
    ⟨(e.trans (Subalgebra.equivOfEq _ _ he)).trans e'.symm⟩⟩
end Opens

section Descent
variable {A : Type u} [CommRing A] [Algebra R A]

lemma descend (x : F ⊗[R] A) :
    ∃ a : A, Associated x ((1 : F) ⊗ₜ[R] a) ∧
      Nonempty ((F ⊗[R] Localization.Away a) ≃ₐ[F] Localization.Away x) := by
  obtain ⟨⟨a,r⟩,hr⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
    (TensorProduct.mk R F A 1) x
  have h : Associated x ((1 : F) ⊗ₜ[R] a) := by
    let d := algebraMap R F r.val
    have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
      (nonZeroDivisors.ne_zero r.property)
    refine ⟨((isUnit_iff_ne_zero.mpr hd).map (algebraMap F (F ⊗[R] A))).unit,?_⟩
    change x * algebraMap F _ (algebraMap R F r.val) = _
    rw [mul_comm,← IsScalarTower.algebraMap_apply,← Algebra.smul_def]
    exact hr
  have : IsLocalization.Away ((1 : F) ⊗ₜ[R] a) (Localization.Away x) :=
    IsLocalization.Away.of_associated h
  exact ⟨a,h,⟨(IsLocalization.Away.tensorProductEquivTMulRight R F a (Localization.Away a)).trans
    ((IsLocalization.algEquiv (Submonoid.powers ((1 : F) ⊗ₜ[R] a)) _ _).restrictScalars F)⟩⟩

lemma genericDomain (h : ∀ (L : Type u) [Field L] [Algebra R L],
    Function.Injective (algebraMap R L) → IsDomain (L ⊗[R] A))
    (L : Type u) [Field L] [Algebra F L] : IsDomain (L ⊗[F] (F ⊗[R] A)) := by
  let : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F L := .of_algebraMap_eq' rfl
  have := h L ((algebraMap F L).injective.comp (IsFractionRing.injective R F))
  let e := Algebra.TensorProduct.cancelBaseChange R F F L A
  exact Function.Injective.isDomain e e.injective

end Descent

lemma commonFraction {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] [IsDomain A]
    (g : B →ₐ[k] FractionRing A) (hg : Function.Injective g)
    (hgb : ∀ z : FractionRing A, ∃ a b, z = g a / g b) :
    ∃ (t : A) (u : B), t ≠ 0 ∧
      Nonempty (Localization.Away t ≃ₐ[k] Localization.Away u) := by
  apply common (IsScalarTower.toAlgHom k A (FractionRing A)) g
    (IsFractionRing.injective A _) hg _ hgb
  intro z
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective A z
  exact ⟨a,b,h.symm⟩

end GeoVolumeTwo.Chart

namespace GeoVolumeTwo
open Chart
set_option maxHeartbeats 800000 in
theorem etaGenericChart :
  ∀ (R A : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A],
    (∀ (L : Type u) [Field L] [Algebra R L],
      Function.Injective (algebraMap R L) → IsDomain (L ⊗[R] A)) →
    ∃ (n : ℕ) (P : MvPolynomial (Fin n) R) (t : A)
      (g : MvPolynomial (Fin n) R ⧸ Ideal.span {P}),
      (1 : FractionRing R) ⊗ₜ[R] t ≠ 0 ∧
      (∀ (L : Type u) [Field L] (f : R →+* L), Function.Injective f →
        Irreducible (MvPolynomial.map f P)) ∧
      Nonempty ((FractionRing R ⊗[R] Localization.Away t) ≃ₐ[FractionRing R]
        (FractionRing R ⊗[R] Localization.Away g))
    := by
  intro R A _ _ _ _ _ _ h
  let k := FractionRing R
  let B := k ⊗[R] A
  have : IsDomain B := h k (IsFractionRing.injective R k)
  let K := FractionRing B
  have hK (L : Type u) [Field L] [Algebra k L] : IsDomain (L ⊗[k] K) := by
    have : IsDomain (L ⊗[k] B) := genericDomain h L
    exact domain_fraction k L B
  have := hK (AlgebraicClosure k)
  obtain ⟨n,P,f,hP,hf,hfrac⟩ := model (R := R) K
  obtain ⟨x,y,hx,⟨e⟩⟩ := commonFraction k (A := B) (B := k ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span {P})) f hf hfrac
  obtain ⟨t,ht,⟨et⟩⟩ := descend (R := R) (A := A) x
  obtain ⟨g,_,⟨eg⟩⟩ := descend (R := R) (A := MvPolynomial (Fin n) R ⧸ Ideal.span {P}) y
  exact ⟨n,P,t,g,ht.ne_zero_iff.mp hx,absolute K hK P hP f hf,⟨(et.trans e).trans eg.symm⟩⟩

end GeoVolumeTwo
