import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ConstantDisjoint
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

open scoped TensorProduct nonZeroDivisors
open TensorProduct IntermediateField Polynomial
namespace JointFoundations.FND03

private theorem specialize (k A : Type*) [Field k] [IsAlgClosed k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (a : A) (ha : a ≠ 0) :
    ∃ φ : A →ₐ[k] k, φ a ≠ 0 := by
  have h : a ∉ (⊥ : Ideal A).jacobson := by
    rw [isJacobsonRing_iff_prime_eq.mp (isJacobsonRing_of_finiteType (A := k)) _ inferInstance]
    exact ha
  rw [Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨I, ⟨_, hI⟩, hn⟩ := h
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  let g : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  exact ⟨g.comp (Ideal.Quotient.mkₐ k I), fun e =>
    hn (Ideal.Quotient.eq_zero_iff_mem.mp (g.injective (e.trans (map_zero g).symm)))⟩

private theorem fgDomain (k A B : Type*) [Field k] [IsAlgClosed k] [CommRing A]
    [IsDomain A] [Field B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] :
    NoZeroDivisors (A ⊗[k] B) := by
  classical
  let b := Module.Free.chooseBasis k B
  have coeff (x : A ⊗[k] B) (hx : x ≠ 0) : ∃ i, (b.baseChange A).repr x i ≠ 0 := by
    by_contra! h
    apply hx
    apply (b.baseChange A).repr.injective
    ext i
    simp [h]
  constructor
  intro x y h
  by_contra! hn
  obtain ⟨i, hi⟩ := coeff x hn.1
  obtain ⟨j, hj⟩ := coeff y hn.2
  obtain ⟨φ, hφ⟩ := specialize k A _ (mul_ne_zero hi hj)
  let ψ := Algebra.TensorProduct.map φ (AlgHom.id k B)
  have natural (z : A ⊗[k] B) (l) :
      φ ((b.baseChange A).repr z l) = (b.baseChange k).repr (ψ z) l := by
    induction z using TensorProduct.inductionOn with
    | tmul a c => simp [ψ, Module.Basis.baseChange_repr_tmul]
    | add u v hu hv => simp [hu, hv]
  have : IsDomain (k ⊗[k] B) :=
    (Algebra.TensorProduct.lid k B).toMulEquiv.isDomain
  apply hφ
  rw [map_mul, natural, natural]
  have he : ψ x * ψ y = 0 := by rw [← map_mul, h, map_zero]
  rcases mul_eq_zero.mp he with e | e <;> simp [e]

theorem tensorDomain (k A B : Type*) [Field k] [Field A] [Field B] [IsAlgClosed k]
    [Algebra k A] [Algebra k B] : IsDomain (A ⊗[k] B) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x y h
  obtain ⟨U, hU, u, hu⟩ := TensorProduct.Algebra.exists_of_fg x
  obtain ⟨V, hV, v, hv⟩ := TensorProduct.Algebra.exists_of_fg y
  let W := U ⊔ V
  have : Algebra.FiniteType k W := W.fg_iff_finiteType.mp (hU.sup hV)
  have := fgDomain k W B
  let ψ := Algebra.TensorProduct.map W.val (AlgHom.id k B)
  have inj : Function.Injective ψ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) W.val.toLinearMap
      (fun _ _ e => Subtype.ext e)
  have liftElem (D : Subalgebra k A) (hd : D ≤ W) (z : D ⊗[k] B) :
      ∃ w, ψ w = D.val.toLinearMap.rTensor B z := by
    refine ⟨Algebra.TensorProduct.map (Subalgebra.inclusion hd) (AlgHom.id k B) z, ?_⟩
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => simp [ha, hb]
  obtain ⟨a, ha⟩ := liftElem U le_sup_left u
  obtain ⟨b, hb⟩ := liftElem V le_sup_right v
  have e : a * b = 0 := inj (by rw [map_mul, ha, hb, hu, hv, h, map_zero])
  rw [← hu, ← hv, ← ha, ← hb]
  rcases mul_eq_zero.mp e with e | e <;> simp [e]

-- Clear denominators from F in the tensor, leaving polynomials with coefficients in K.
private theorem fractions (k K F L : Type*) [Field k] [Field K] [Field F] [Field L]
    [Algebra k K] [Algebra k F] [Algebra k L] [Algebra K L] [Algebra F L]
    [IsDomain (F ⊗[k] K)] [Algebra (F ⊗[k] K) L]
    (hf : ∀ x, algebraMap (F ⊗[k] K) L (x ⊗ₜ[k] 1) = algebraMap F L x)
    (hg : ∀ y, algebraMap (F ⊗[k] K) L (1 ⊗ₜ[k] y) = algebraMap K L y)
    (t : F) (ht : adjoin k {t} = ⊤) (hl : adjoin K {algebraMap F L t} = ⊤)
    (htr : Transcendental K (algebraMap F L t)) : IsFractionRing (F ⊗[k] K) L := by
  let i : F →ₐ[k] F ⊗[k] K := Algebra.TensorProduct.includeLeft
  let j : K →ₐ[k] F ⊗[k] K := Algebra.TensorProduct.includeRight
  let e := eval₂RingHom j.toRingHom (i t)
  let f := algebraMap (F ⊗[k] K) L
  have he (p : k[X]) : e (p.map (algebraMap k K)) = i (aeval t p) := by
    change eval₂ j.toRingHom (i t) _ = i.toRingHom _
    rw [eval₂_map, aeval_def, hom_eval₂]
    have eq : j.toRingHom.comp (algebraMap k K) = i.toRingHom.comp (algebraMap k F) :=
      RingHom.ext fun x => (j.commutes x).trans (i.commutes x).symm
    rw [eq]
    rfl
  have hfe (p : K[X]) : f (e p) = aeval (algebraMap F L t) p := by
    change f (eval₂ j.toRingHom (i t) p) = _
    rw [hom_eval₂, show f.comp j.toRingHom = algebraMap K L from RingHom.ext hg,
      show f (i t) = algebraMap F L t from hf t, aeval_def]
  have clearDen (z : F ⊗[k] K) :
      ∃ p q : K[X], e q ≠ 0 ∧ z * e q = e p := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨r,s,hs⟩ := (mem_adjoin_simple_iff k a (α := t)).mp (by rw [ht]; trivial)
      by_cases h : aeval t s = 0
      · refine ⟨0,1, by simp, ?_⟩
        simp [hs,h]
      refine ⟨r.map (algebraMap k K) * C b, s.map (algebraMap k K), ?_, ?_⟩
      · rw [he]
        exact fun hz => h (i.injective (hz.trans (map_zero i).symm))
      rw [map_mul, he, he, show e (C b) = j b from eval₂_C _ _]
      change (a ⊗ₜ[k] b) * (aeval t s ⊗ₜ[k] (1 : K)) =
        (aeval t r ⊗ₜ[k] (1 : K)) * (1 ⊗ₜ[k] b)
      simp [Algebra.TensorProduct.tmul_mul_tmul, (eq_div_iff h).mp hs]
    | add a b ha hb =>
      obtain ⟨p,q,hq,hp⟩ := ha
      obtain ⟨r,s,hs,hr⟩ := hb
      refine ⟨p*s+r*q,q*s, by rw [map_mul]; exact mul_ne_zero hq hs, ?_⟩
      rw [map_mul, map_add, map_mul, map_mul, ← hp, ← hr, add_mul, ← mul_assoc,
        mul_comm (e q) (e s), ← mul_assoc]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨p,q,hq,hp⟩ := clearDen z
    have h : aeval (algebraMap F L t) p = 0 := by rw [← hfe, ← hp, map_mul, hz, zero_mul]
    have h0 : p = 0 := by by_contra hn; exact htr ⟨p, hn, h⟩
    rw [h0, map_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_right hq
  have : FaithfulSMul (F ⊗[k] K) L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff K z (α := algebraMap F L t)).mp (by rw [hl]; trivial)
  exact ⟨e p, e q, by change z = f _ / f _; rw [hfe, hfe, h]⟩

private theorem localDomain (A S L : Type*) [CommRing A] [CommRing S] [IsDomain S]
    [Field L] [Algebra A S] [Algebra A L] [IsFractionRing A L]
    [Nontrivial (S ⊗[A] L)] : IsDomain (S ⊗[A] L) := by
  let M := Algebra.algebraMapSubmonoid S A⁰
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := M)
  intro x hx
  apply mem_nonZeroDivisors_of_ne_zero
  intro e
  have h := (IsLocalization.map_units (M := M) (S ⊗[A] L) ⟨x,hx⟩).ne_zero
  exact h (by change algebraMap S _ x = 0; rw [e, map_zero])

private theorem domainAfterChange (F A L R : Type*) [Field F] [CommRing A] [Field L] [Field R]
    [Algebra F A] [Algebra F L] [Algebra A L] [IsScalarTower F A L]
    [IsFractionRing A L] [Algebra F R] [IsDomain (A ⊗[F] R)] : IsDomain (R ⊗[F] L) := by
  let e := (Algebra.TensorProduct.comm A (A ⊗[F] R) L).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange F A A L R).toRingEquiv.trans
      (Algebra.TensorProduct.comm F L R).toRingEquiv)
  have : Nontrivial ((A ⊗[F] R) ⊗[A] L) := e.symm.injective.nontrivial
  have := localDomain A (A ⊗[F] R) L
  exact e.symm.toMulEquiv.isDomain

theorem constantDisjoint (k K F L R : Type*) [Field k] [Field K] [Field F] [Field L] [Field R]
    [IsAlgClosed k] [Algebra k K] [Algebra k F] [Algebra k L]
    [Algebra K L] [Algebra F L] [IsScalarTower k K L] [IsScalarTower k F L]
    [Algebra F R] [FiniteDimensional F R] (t : F)
    (ht : adjoin k {t} = ⊤) (hl : adjoin K {algebraMap F L t} = ⊤)
    (htr : Transcendental K (algebraMap F L t))
    (E : Type*) [Field E] [Algebra F E] (f : R →ₐ[F] E) (g : L →ₐ[F] E) :
    f.fieldRange.LinearDisjoint g.fieldRange := by
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F L)
    (IsScalarTower.toAlgHom k K L)
  let : Algebra (F ⊗[k] K) L := φ.toRingHom.toAlgebra
  have hf (x : F) : algebraMap (F ⊗[k] K) L (x ⊗ₜ[k] 1) = algebraMap F L x := by
    change φ _ = _
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have hg (y : K) : algebraMap (F ⊗[k] K) L (1 ⊗ₜ[k] y) = algebraMap K L y := by
    change φ _ = _
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have : IsScalarTower F (F ⊗[k] K) L := .of_algebraMap_eq fun x => (hf x).symm
  have := tensorDomain k F K
  have := fractions k K F L hf hg t ht hl htr
  let : Algebra k R := Algebra.compHom R (algebraMap k F)
  have : IsScalarTower k F R := .of_algebraMap_eq' rfl
  have := tensorDomain k R K
  have : IsDomain ((F ⊗[k] K) ⊗[F] R) := by
    have : IsDomain (R ⊗[F] (F ⊗[k] K)) :=
      (Algebra.TensorProduct.cancelBaseChange k F F R K).toMulEquiv.isDomain
    exact (Algebra.TensorProduct.comm F (F ⊗[k] K) R).toMulEquiv.isDomain
  have := domainAfterChange F (F ⊗[k] K) L R
  exact IntermediateField.LinearDisjoint.of_isField'
    (Algebra.TensorProduct.isField_of_isAlgebraic F R L (.inl inferInstance)) f g

end JointFoundations.FND03
