import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NodeBlowupChartAlgebra
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient

open Algebra.TensorProduct KaehlerDifferential
open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra)
open Specs.SchemeFoundations.NodeBlowupChartAlgebra
open scoped nonZeroDivisors TensorProduct

universe u

namespace SchemeFoundations.NodeBlowupChartAlgebra

noncomputable section

private lemma chartFraction_spec {R : Type u} [CommRing R] (J : Ideal R) (a : R) (b : J) :
    algebraMap R (chartAlgebra J a) a * chartFraction J a b =
      algebraMap R (chartAlgebra J a) b.val := by
  apply Subtype.ext
  change algebraMap R (Localization.Away a) a * IsLocalization.mk' (Localization.Away a) b.val
    ⟨a, Submonoid.mem_powers a⟩ = algebraMap R (Localization.Away a) b.val
  rw [mul_comm]
  exact IsLocalization.mk'_spec _ _ _

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Flat base change of affine Rees charts, preserving the generating fractions. -/
theorem flatChartBaseChange {P R : Type u} [CommRing P] [CommRing R]
    [Algebra P R] [Module.Flat P R] (J : Ideal P) (x : P) :
    let K := J.map (algebraMap P R)
    let y := algebraMap P R x
    ∃ e : R ⊗[P] chartAlgebra J x ≃ₐ[R] chartAlgebra K y,
      ∀ z : J, e (1 ⊗ₜ[P] chartFraction J x z) =
        chartFraction K y ⟨algebraMap P R z, Ideal.mem_map_of_mem _ z.2⟩ := by
  let K := J.map (algebraMap P R)
  let y := algebraMap P R x
  let L := Localization.Away y
  let L₀ := Localization.Away x
  let B₀ := chartAlgebra J x
  let B := chartAlgebra K y
  have hpow : Algebra.algebraMapSubmonoid R (Submonoid.powers x) = Submonoid.powers y :=
    Submonoid.map_powers (algebraMap P R) x
  let : IsLocalization (Submonoid.powers y) (R ⊗[P] L₀) :=
    hpow ▸ (IsLocalization.tensor L₀ (Submonoid.powers x))
  let m := IsLocalization.algEquiv (Submonoid.powers y) (R ⊗[P] L₀) L
  let q : (R ⊗[P] B₀) →ₐ[R] (R ⊗[P] L₀) := Algebra.TensorProduct.lTensor R B₀.val
  let f : (R ⊗[P] B₀) →ₐ[R] L := m.toAlgHom.comp q
  have hinj : Function.Injective f :=
    m.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap
      B₀.val.toLinearMap Subtype.val_injective)
  have hf (z : J) : f (1 ⊗ₜ[P] chartFraction J x z) =
      IsLocalization.mk' L (algebraMap P R z.val) ⟨y, Submonoid.mem_powers y⟩ := by
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    change m (1 ⊗ₜ[P] (chartFraction J x z).val) * algebraMap R L y = _
    rw [← m.commutes y, ← map_mul, ← m.commutes (algebraMap P R z.val)]
    apply congrArg m
    change (1 ⊗ₜ[P] (chartFraction J x z).val) * (y ⊗ₜ[P] 1) =
      algebraMap P R z.val ⊗ₜ[P] 1
    rw [show y ⊗ₜ[P] (1 : L₀) = 1 ⊗ₜ[P] algebraMap P L₀ x from
      Algebra.TensorProduct.tmul_one_eq_one_tmul x,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hz : (chartFraction J x z).val * algebraMap P L₀ x = algebraMap P L₀ z.val :=
      IsLocalization.mk'_spec L₀ z.val ⟨x, Submonoid.mem_powers x⟩
    rw [hz]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul z.val).symm
  let : Algebra P L := inferInstanceAs (Algebra P (Localization.Away y))
  let : IsScalarTower P R L := inferInstanceAs (IsScalarTower P R (Localization.Away y))
  let g : L₀ →ₐ[P] L := (m.toAlgHom.restrictScalars P).comp Algebra.TensorProduct.includeRight
  have hg : B₀ ≤ (B.restrictScalars P).comap g := by
    apply Algebra.adjoin_le
    rintro _ ⟨z, rfl⟩
    change f (1 ⊗ₜ[P] chartFraction J x z) ∈ B
    rw [hf]
    exact (chartFraction K y ⟨algebraMap P R z, Ideal.mem_map_of_mem _ z.2⟩).2
  have frange : f.range = B := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change f v ∈ B
      induction v using TensorProduct.inductionOn with
      | add b c hb hc => rw [map_add]; exact B.add_mem hb hc
      | tmul r b =>
        rw [show r ⊗ₜ[P] b = (r ⊗ₜ[P] 1) * (1 ⊗ₜ[P] b) by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul]
        apply B.mul_mem
        · exact f.commutes r ▸ B.algebraMap_mem r
        · exact hg b.2
    · apply Algebra.adjoin_le
      rintro _ ⟨⟨z, hz⟩, rfl⟩
      let D : Submonoid.powers y := ⟨y, Submonoid.mem_powers y⟩
      change IsLocalization.mk' L z D ∈ f.range
      change z ∈ Ideal.span ((algebraMap P R) '' (J : Set P)) at hz
      induction hz using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨b, hb, rfl⟩ := hr
        exact ⟨1 ⊗ₜ[P] chartFraction J x ⟨b, hb⟩, hf _⟩
      | zero => rw [IsLocalization.mk'_zero]; exact f.range.zero_mem
      | add b c hb hc h₁ h₂ =>
        rw [IsLocalization.mk'_eq_mul_mk'_one (S := L) b D] at h₁
        rw [IsLocalization.mk'_eq_mul_mk'_one (S := L) c D] at h₂
        rw [IsLocalization.mk'_eq_mul_mk'_one (S := L) (b+c) D, map_add, add_mul]
        exact f.range.add_mem h₁ h₂
      | smul r b hb h =>
        rw [IsLocalization.mk'_eq_mul_mk'_one (S := L) b D] at h
        rw [smul_eq_mul, IsLocalization.mk'_eq_mul_mk'_one (S := L) (r*b) D, map_mul, mul_assoc]
        exact f.range.mul_mem (f.range.algebraMap_mem r) h
  let F : (R ⊗[P] B₀) →ₐ[R] B := f.codRestrict B
    (fun w => frange ▸ (show f w ∈ f.range from ⟨w, rfl⟩))
  have hF : Function.Bijective F := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), ?_⟩
    intro b
    obtain ⟨w, hw⟩ : b.val ∈ f.range := frange.symm ▸ b.2
    exact ⟨w, Subtype.ext hw⟩
  exact ⟨AlgEquiv.ofBijective F hF, fun z => Subtype.ext (hf z)⟩

private theorem residueTensorEquiv {k P R A : Type u} [CommRing k] [CommRing P]
    [CommRing R] [CommRing A] [Algebra P R] [Algebra P A]
    [Algebra k R] [Algebra k A]
    (q : R →ₐ[k] k) (r₀ : R →ₐ[P] A) (hr₀ : ∀ r, r₀ r = algebraMap k A (q r))
    (hC : ∀ c : k, algebraMap k R c ⊗ₜ[P] (1 : A) =
      (1 : R) ⊗ₜ[P] algebraMap k A c)
    (hker : ∀ r : R, q r = 0 → r ⊗ₜ[P] (1 : A) = 0) :
    ∃ e : R ⊗[P] A ≃+* A,
      ∀ r a, e (r ⊗ₜ[P] a) = algebraMap k A (q r) * a := by
  let f : (R ⊗[P] A) →ₐ[P] A := lift r₀ (AlgHom.id P A) fun _ _ => Commute.all _ _
  let g : A →ₐ[P] (R ⊗[P] A) := includeRight
  have hfg (a : A) : f (g a) = a := by
    simp [f, g, hr₀]
  have hgf (z : R ⊗[P] A) : g (f z) = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r a =>
      have hz : q (r - algebraMap k R (q r)) = 0 := by rw [map_sub, q.commutes, Algebra.algebraMap_self_apply, sub_self]
      have hr : r ⊗ₜ[P] (1 : A) = (1 : R) ⊗ₜ[P] algebraMap k A (q r) := by
        have H := hker _ hz
        rwa [TensorProduct.sub_tmul, sub_eq_zero, hC] at H
      calc
        g (f (r ⊗ₜ[P] a)) = 1 ⊗ₜ[P] (algebraMap k A (q r) * a) := by
          simp [f, g, hr₀]
        _ = ((1 : R) ⊗ₜ[P] algebraMap k A (q r)) * (1 ⊗ₜ[P] a) := by simp [tmul_mul_tmul]
        _ = r ⊗ₜ[P] a := by rw [← hr, tmul_mul_tmul, mul_one, one_mul]
  exact ⟨RingEquiv.ofBijective f.toRingHom ⟨Function.LeftInverse.injective hgf,
    Function.RightInverse.surjective hfg⟩, fun r a => by simp [f, hr₀]⟩

private lemma other_ne (i : Fin 2) : 1 - i ≠ i := by
  fin_cases i <;> decide

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialCoordinateQuotient {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (ψ : MvPolynomial (Fin 2) k ≃ₐ[k] A) (i : Fin 2) :
    let J : Ideal A := Ideal.span {ψ (MvPolynomial.X i)}
    ∃ e : (A ⧸ J) ≃ₐ[k] Polynomial k,
      e (Ideal.Quotient.mk J (ψ (MvPolynomial.X (1-i)))) = Polynomial.X := by
  classical
  let J : Ideal A := Ideal.span {ψ (MvPolynomial.X i)}
  let q := Ideal.Quotient.mkₐ k J
  let v : Fin 2 → Polynomial k := fun j => if j = i then 0 else Polynomial.X
  let f : A →ₐ[k] Polynomial k := (MvPolynomial.aeval v).comp ψ.symm.toAlgHom
  have hf (j : Fin 2) : f (ψ (MvPolynomial.X j)) = v j := by simp [f]
  have hvan : J ≤ RingHom.ker f.toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change f (ψ (MvPolynomial.X i)) = 0
    simp [hf, v]
  let F := Ideal.Quotient.liftₐ J f (fun a ha => hvan ha)
  let G : Polynomial k →ₐ[k] (A ⧸ J) := Polynomial.aeval (q (ψ (MvPolynomial.X (1-i))))
  have hF (a : A) : F (q a) = f a := rfl
  have FG : F.comp G = AlgHom.id k _ := by
    apply Polynomial.algHom_ext
    change F (G Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X, hF, hf]
    simp [v, other_ne i]
  have GF : (G.comp F).comp (q.comp ψ.toAlgHom) = q.comp ψ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    change G (F (q (ψ (MvPolynomial.X j)))) = q (ψ (MvPolynomial.X j))
    rw [hF, hf]
    by_cases h : j = i
    · subst j
      rw [show v i = 0 by simp [v], map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
    · have hj : j = 1 - i := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
      rw [show v j = Polynomial.X by simp [v, h], Polynomial.aeval_X, hj]
  have hl : Function.LeftInverse G F := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b, rfl⟩ := ψ.surjective a
    exact DFunLike.congr_fun GF b
  have hr : Function.RightInverse G F := fun z => DFunLike.congr_fun FG z
  refine ⟨AlgEquiv.ofBijective F ⟨hl.injective, hr.surjective⟩, ?_⟩
  change F (q (ψ (MvPolynomial.X (1-i)))) = Polynomial.X
  exact (hF _).trans ((hf _).trans (by
    simp [v, other_ne i]))

private theorem tensorAtPoint {k P R A : Type u} [CommRing k] [CommRing P]
    [CommRing R] [CommRing A] [Algebra k P] [Algebra P R] [Algebra P A]
    [Algebra k R] [Algebra k A] [IsScalarTower k P R] [IsScalarTower k P A]
    (q : R →ₐ[k] k) (r₀ : R →ₐ[P] A) (hr₀ : ∀ r, r₀ r = algebraMap k A (q r))
    (J : Ideal P) (hJ : RingHom.ker q.toRingHom = J.map (algebraMap P R))
    (hA : J ≤ RingHom.ker (algebraMap P A)) :
    ∃ e : R ⊗[P] A ≃+* A,
      ∀ r a, e (r ⊗ₜ[P] a) = algebraMap k A (q r) * a := by
  apply residueTensorEquiv q r₀ hr₀
  · intro c
    rw [IsScalarTower.algebraMap_apply k P R c, IsScalarTower.algebraMap_apply k P A c]
    exact tmul_one_eq_one_tmul _
  · intro r hr
    have eq : (algebraMap P (R ⊗[P] A)) =
        (includeRight (R := P) (A := R) (B := A)).toRingHom.comp (algebraMap P A) := by
      exact RingHom.ext fun a => (tmul_one_eq_one_tmul a)
    have hrJ : r ∈ J.map (algebraMap P R) := hJ ▸ (show r ∈ RingHom.ker q.toRingHom from hr)
    have hle : J.map (algebraMap P R) ≤ RingHom.ker (algebraMap R (R ⊗[P] A)) := by
      rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← IsScalarTower.algebraMap_eq, eq,
        ← RingHom.comap_ker]
      intro a ha
      change includeRight (R := P) (A := R) (B := A) (algebraMap P A a) = 0
      rw [show algebraMap P A a = 0 from hA ha, map_zero]
    exact hle hrJ


set_option backward.isDefEq.respectTransparency false in
/-- Quotienting a base-changed chart by the image of a principal generator
commutes with tensoring the corresponding model quotient. -/
theorem quotientTensorChart {P R A B : Type u}
    [CommRing P] [CommRing R] [CommRing A] [CommRing B] [Algebra P R] [Algebra P A]
    [Algebra R B] (a₀ : A) (a : B) (e : R ⊗[P] A ≃ₐ[R] B) (ha : e (1 ⊗ₜ[P] a₀) = a) :
    let N : Ideal A := Ideal.span {a₀}
    let J : Ideal B := Ideal.span {a}
    ∃ F : (B ⧸ J) ≃+* (R ⊗[P] (A ⧸ N)),
      ∀ r b, F (Ideal.Quotient.mk J (e (r ⊗ₜ[P] b))) = r ⊗ₜ[P] Ideal.Quotient.mk N b := by
  let N : Ideal A := Ideal.span {a₀}
  let J : Ideal B := Ideal.span {a}
  let Z : Ideal (R ⊗[P] A) := N.map (includeRight (R := P) (A := R) (B := A)).toRingHom
  have hZ : Z.map e.toRingEquiv.toRingHom = J := by
    change ((Ideal.span {a₀}).map _).map _ = _
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun b : B => Ideal.span {b}) ha
  let e₁ := Ideal.quotientEquiv Z J e.toRingEquiv hZ.symm
  let e₂ := tensorQuotientEquiv (R := P) R A R N
  refine ⟨e₁.symm.trans e₂.symm.toRingEquiv, ?_⟩
  intro r b
  have h₁ : e₁ (Ideal.Quotient.mk Z (r ⊗ₜ[P] b)) = Ideal.Quotient.mk J (e (r ⊗ₜ[P] b)) := rfl
  change e₂.symm (e₁.symm (Ideal.Quotient.mk J (e (r ⊗ₜ[P] b)))) = _
  rw [← h₁, RingEquiv.symm_apply_apply]
  exact tensorQuotientEquiv_symm_apply_tmul R A R N r b

set_option backward.isDefEq.respectTransparency false in
private theorem reduceBaseChangedChart {k P R A B : Type u}
    [Field k] [CommRing P] [CommRing R] [CommRing A] [CommRing B]
    [Algebra P R] [Algebra P A] [Algebra R B] [Algebra k R] [Algebra k A]
    (a₀ t₀ : A) (a t : B)
    (e₂ : R ⊗[P] A ≃ₐ[R] B) (ha : e₂ (1 ⊗ₜ[P] a₀) = a) (ht : e₂ (1 ⊗ₜ[P] t₀) = t)
    (q : R →ₐ[k] k)
    (e₁ : R ⊗[P] (A ⧸ Ideal.span {a₀}) ≃+* (A ⧸ Ideal.span {a₀}))
    (he₁ : ∀ r b, e₁ (r ⊗ₜ[P] b) = algebraMap k (A ⧸ Ideal.span {a₀}) (q r) * b)
    (e₀ : (A ⧸ Ideal.span {a₀}) ≃ₐ[k] Polynomial k)
    (he₀ : e₀ (Ideal.Quotient.mk (Ideal.span {a₀}) t₀) = Polynomial.X) :
    let J : Ideal B := Ideal.span {a}
    ∃ e : B ⧸ J ≃+* Polynomial k,
      e (Ideal.Quotient.mk J t) = Polynomial.X ∧
      ∀ c : k, e (Ideal.Quotient.mk J (algebraMap R B (algebraMap k R c))) =
        Polynomial.C c := by
  let J : Ideal B := Ideal.span {a}
  obtain ⟨e₃, he₃⟩ := quotientTensorChart a₀ a e₂ ha
  let e := e₃.trans (e₁.trans e₀.toRingEquiv)
  refine ⟨e, ?_, ?_⟩
  · change e₀ (e₁ (e₃ (Ideal.Quotient.mk J t))) = _
    rw [← ht, he₃, he₁, map_one, map_one, one_mul]
    exact he₀
  · intro c
    have h : e₂ (algebraMap k R c ⊗ₜ[P] (1 : A)) = algebraMap R B (algebraMap k R c) :=
      e₂.commutes _
    change e₀ (e₁ (e₃ (Ideal.Quotient.mk J (algebraMap R B (algebraMap k R c))))) = _
    rw [← h, he₃, map_one, he₁, mul_one, q.commutes, Algebra.algebraMap_self_apply]
    exact e₀.commutes c

private theorem flatChartBaseChangeAlong {P R : Type u} [CommRing P] [CommRing R]
    [Algebra P R] [Module.Flat P R] (L : Ideal P) (a : P) (K : Ideal R) (x : R)
    (hK : L.map (algebraMap P R) = K) (hx : algebraMap P R a = x) :
    ∃ e : R ⊗[P] chartAlgebra L a ≃ₐ[R] chartAlgebra K x,
      ∀ z : L, e (1 ⊗ₜ[P] chartFraction L a z) =
        chartFraction K x ⟨algebraMap P R z, hK ▸ Ideal.mem_map_of_mem _ z.2⟩ := by
  subst K
  subst x
  exact flatChartBaseChange L a

set_option backward.isDefEq.respectTransparency false in
private theorem extendDerivation {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] (d : Derivation k A A) :
    ∃ D : Derivation k B B, ∀ x, D (algebraMap A B x) = algebraMap A B (d x) := by
  let l := (Algebra.linearMap A B).comp d.liftKaehlerDifferential
  let e := tensorKaehlerEquivOfFormallyEtale k A B
  let m := (l.liftBaseChange B).comp e.symm.toLinearMap
  refine ⟨m.compDer (KaehlerDifferential.D k B), fun x => ?_⟩
  change l.liftBaseChange B (e.symm ((KaehlerDifferential.D k B) (algebraMap A B x))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul]
  change algebraMap A B (d.liftKaehlerDifferential (KaehlerDifferential.D k A x)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

private theorem etaleOfTensorChart {P R A B : Type u} [CommRing P] [CommRing R] [CommRing A]
    [CommRing B] [Algebra P R] [Algebra P A] [Algebra R B] [Algebra.Etale P R]
    (e : R ⊗[P] A ≃ₐ[R] B) :
    (e.toRingEquiv.toRingHom.comp (includeRight (R := P) (A := R) (B := A)).toRingHom).Etale := by
  let f := e.toRingEquiv.toRingHom.comp (includeRight (R := P) (A := R) (B := A)).toRingHom
  let : Algebra A B := f.toAlgebra
  let E : A ⊗[P] R ≃ₐ[A] B :=
    { __ := (Algebra.TensorProduct.comm P A R).toRingEquiv.trans e.toRingEquiv
      commutes' := fun a => rfl }
  exact Algebra.Etale.of_equiv E

open Specs.SchemeFoundations.SmoothCenterBlowupCharts (coordinateIdeal chartSubstitution)

private abbrev modelIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 2) k) :=
  coordinateIdeal k Finset.univ

private theorem variable_mem_modelIdeal (k : Type u) [Field k] (j : Fin 2) :
    MvPolynomial.X j ∈ modelIdeal k :=
  Ideal.subset_span ⟨j, Finset.mem_univ _, rfl⟩

private abbrev ModelChart (k : Type u) [Field k] (i : Fin 2) :=
  chartAlgebra (modelIdeal k) (MvPolynomial.X i)

private abbrev modelAxis (k : Type u) [Field k] (i : Fin 2) : ModelChart k i :=
  algebraMap (MvPolynomial (Fin 2) k) (ModelChart k i) (MvPolynomial.X i)

private abbrev modelRatio (k : Type u) [Field k] (i : Fin 2) : ModelChart k i :=
  chartFraction (modelIdeal k) (MvPolynomial.X i)
    ⟨MvPolynomial.X (1 - i), variable_mem_modelIdeal k (1 - i)⟩

private theorem modelChartCoordinates (k : Type u) [Field k] (i : Fin 2) :
    ∃ ψ : MvPolynomial (Fin 2) k ≃ₐ[k] ModelChart k i,
      ψ (MvPolynomial.X i) = modelAxis k i ∧
      ψ (MvPolynomial.X (1 - i)) = modelRatio k i := by
  classical
  let j := 1 - i
  let P := MvPolynomial (Fin 2) k
  let A := ModelChart k i
  obtain ⟨ψ, hψ⟩ : ∃ ψ : P ≃ₐ[k] A, ∀ r : P,
      ψ (chartSubstitution k Finset.univ i r) = algebraMap P A r :=
    SchemeFoundations.SmoothCenterBlowupCharts.polynomialChart k (Finset.univ : Finset (Fin 2)) i
  have hi : ψ (MvPolynomial.X i) = modelAxis k i := by
    simpa [chartSubstitution] using hψ (MvPolynomial.X i)
  have hreg : modelAxis k i ∈ A⁰ :=
    (SchemeFoundations.BlowupOfIdeal.chart_imageIdeal (modelIdeal k)
      ⟨MvPolynomial.X i, variable_mem_modelIdeal k i⟩).2
  have hmul : modelAxis k i * modelRatio k i = algebraMap P A (MvPolynomial.X j) :=
    chartFraction_spec _ _ _
  have hsub : chartSubstitution k Finset.univ i (MvPolynomial.X j) =
      MvPolynomial.X i * MvPolynomial.X j := by
    simp [chartSubstitution, j, other_ne i]
  refine ⟨ψ, hi, (mul_cancel_left_mem_nonZeroDivisors hreg).mp ?_⟩
  rw [hmul, ← hi, ← map_mul, ← hsub]
  exact hψ _

private theorem modelIdeal_map {k R : Type u} [Field k] [CommRing R]
    [Algebra (MvPolynomial (Fin 2) k) R] (x : Fin 2 → R)
    (hx : ∀ j, algebraMap (MvPolynomial (Fin 2) k) R (MvPolynomial.X j) = x j) :
    (modelIdeal k).map (algebraMap (MvPolynomial (Fin 2) k) R) =
      Ideal.span (Set.range x) := by
  rw [show modelIdeal k = Ideal.span (Set.range (MvPolynomial.X (R := k))) by
    simp [coordinateIdeal, Set.image_univ], Ideal.map_span, ← Set.range_comp]
  exact congrArg Ideal.span (congrArg Set.range (funext hx))

private theorem coordinateChartBaseChange {k R : Type u} [Field k] [CommRing R]
    [Algebra (MvPolynomial (Fin 2) k) R] [Module.Flat (MvPolynomial (Fin 2) k) R]
    (x : Fin 2 → R) (hx : ∀ j, algebraMap (MvPolynomial (Fin 2) k) R (MvPolynomial.X j) = x j)
    (J : Ideal R) (hJ : J = Ideal.span (Set.range x)) (i : Fin 2) :
    let P := MvPolynomial (Fin 2) k
    let B := chartAlgebra J (x i)
    let t := chartFraction J (x i) ⟨x (1 - i), hJ.symm ▸ Ideal.subset_span ⟨1 - i, rfl⟩⟩
    ∃ e : R ⊗[P] ModelChart k i ≃ₐ[R] B,
      e (1 ⊗ₜ[P] modelAxis k i) = algebraMap R B (x i) ∧
      e (1 ⊗ₜ[P] modelRatio k i) = t := by
  let P := MvPolynomial (Fin 2) k
  let φ := algebraMap P R
  let A := ModelChart k i
  let B := chartAlgebra J (x i)
  have hL : (modelIdeal k).map φ = J := (modelIdeal_map x hx).trans hJ.symm
  obtain ⟨e, he⟩ := flatChartBaseChangeAlong (modelIdeal k) (MvPolynomial.X i) J (x i) hL (hx i)
  refine ⟨e, ?_, ?_⟩
  · change e (1 ⊗ₜ[P] algebraMap P A (MvPolynomial.X i)) = algebraMap R B (x i)
    rw [← tmul_one_eq_one_tmul, hx i]
    exact e.commutes _
  · change e (1 ⊗ₜ[P] modelRatio k i) = _
    rw [he]
    apply congrArg (chartFraction J (x i))
    exact Subtype.ext (hx (1 - i))

private theorem modelVariable_mem_axis (k : Type u) [Field k] (i j : Fin 2) :
    algebraMap (MvPolynomial (Fin 2) k) (ModelChart k i) (MvPolynomial.X j) ∈
      Ideal.span {modelAxis k i} := by
  have haxis :
      (modelIdeal k).map (algebraMap (MvPolynomial (Fin 2) k) (ModelChart k i)) =
        Ideal.span {modelAxis k i} :=
    (SchemeFoundations.BlowupOfIdeal.chart_imageIdeal (modelIdeal k)
      ⟨MvPolynomial.X i, variable_mem_modelIdeal k i⟩).1
  rw [← haxis]
  exact Ideal.mem_map_of_mem _ (variable_mem_modelIdeal k j)

private theorem modelExceptionalRing (k : Type u) [Field k] (i : Fin 2) :
    ∃ e : (ModelChart k i ⧸ Ideal.span {modelAxis k i}) ≃ₐ[k] Polynomial k,
      e (Ideal.Quotient.mk _ (modelRatio k i)) = Polynomial.X := by
  obtain ⟨ψ, hψa, hψt⟩ := modelChartCoordinates k i
  have h := polynomialCoordinateQuotient ψ i
  dsimp only at h
  rwa [hψa, hψt] at h

private theorem exceptionalQuotientOfTensor {k R A B : Type u}
    [Field k] [CommRing R] [CommRing A] [CommRing B]
    [Algebra k R] [Algebra k A] [Algebra R B]
    [Algebra (MvPolynomial (Fin 2) k) R] [Algebra (MvPolynomial (Fin 2) k) A]
    [IsScalarTower k (MvPolynomial (Fin 2) k) R] [IsScalarTower k (MvPolynomial (Fin 2) k) A]
    (q : R →ₐ[k] k) (hq : RingHom.ker q.toRingHom =
      (modelIdeal k).map (algebraMap (MvPolynomial (Fin 2) k) R))
    (a₀ t₀ : A) (a t : B)
    (hmodel : ∀ j, algebraMap (MvPolynomial (Fin 2) k) A (MvPolynomial.X j) ∈
      Ideal.span {a₀})
    (e : R ⊗[MvPolynomial (Fin 2) k] A ≃ₐ[R] B)
    (ha : e (1 ⊗ₜ[MvPolynomial (Fin 2) k] a₀) = a)
    (ht : e (1 ⊗ₜ[MvPolynomial (Fin 2) k] t₀) = t)
    (e₀ : (A ⧸ Ideal.span {a₀}) ≃ₐ[k] Polynomial k)
    (he₀ : e₀ (Ideal.Quotient.mk _ t₀) = Polynomial.X) :
    let N : Ideal B := Ideal.span {a}
    ∃ F : B ⧸ N ≃+* Polynomial k,
      F (Ideal.Quotient.mk N t) = Polynomial.X ∧
      ∀ c : k, F (Ideal.Quotient.mk N (algebraMap R B (algebraMap k R c))) = Polynomial.C c := by
  let P := MvPolynomial (Fin 2) k
  let I : Ideal A := Ideal.span {a₀}
  let Q := A ⧸ I
  let : Algebra P Q := Ideal.Quotient.algebra P
  let : Algebra k Q := Ideal.Quotient.algebra k
  let : IsScalarTower k P Q := Ideal.Quotient.isScalarTower k P I
  have hQ (j : Fin 2) : algebraMap P Q (MvPolynomial.X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hmodel j)
  have hRq (j : Fin 2) : q (algebraMap P R (MvPolynomial.X j)) = 0 := by
    change _ ∈ RingHom.ker q.toRingHom
    rw [hq]
    exact Ideal.mem_map_of_mem _ (variable_mem_modelIdeal k j)
  have hscalars : (Algebra.ofId k Q).comp (q.comp (IsScalarTower.toAlgHom k P R)) =
      IsScalarTower.toAlgHom k P Q := by
    apply MvPolynomial.algHom_ext
    intro j
    change algebraMap k Q (q (algebraMap P R (MvPolynomial.X j))) = algebraMap P Q (MvPolynomial.X j)
    rw [hRq, hQ, map_zero]
  let qQ : R →ₐ[P] Q := ⟨(algebraMap k Q).comp q.toRingHom, fun p => DFunLike.congr_fun hscalars p⟩
  have hI : modelIdeal k ≤ RingHom.ker (algebraMap P Q) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, _, rfl⟩
    exact hQ j
  obtain ⟨e₁, he₁⟩ := tensorAtPoint (A := Q) q qQ (fun _ => rfl) (modelIdeal k) hq hI
  exact reduceBaseChangedChart a₀ t₀ a t e ha ht q e₁ he₁ e₀ he₀

/-- The exceptional quotient of the actual Rees chart, with its ratio and scalars. -/
theorem exceptionalChartQuotient : exceptionalChartQuotientType.{u} := by
  intro k R _ _ _ x J hJ q hq he i
  let P := MvPolynomial (Fin 2) k
  let f : P →ₐ[k] R := MvPolynomial.aeval x
  let : Algebra P R := f.toRingHom.toAlgebra
  let : IsScalarTower k P R := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : Algebra.Etale P R := he.toAlgebra
  let A := ModelChart k i
  let B := chartAlgebra J (x i)
  let a := algebraMap R B (x i)
  let t := chartFraction J (x i) ⟨x (1 - i), hJ.symm ▸ Ideal.subset_span ⟨1 - i, rfl⟩⟩
  have hx (j : Fin 2) : algebraMap P R (MvPolynomial.X j) = x j := MvPolynomial.aeval_X x j
  have hker : RingHom.ker q.toRingHom = (modelIdeal k).map (algebraMap P R) :=
    hq.trans (hJ.trans (modelIdeal_map x hx).symm)
  obtain ⟨e, ha, ht⟩ := coordinateChartBaseChange x hx J hJ i
  obtain ⟨e₀, he₀⟩ := modelExceptionalRing k i
  exact exceptionalQuotientOfTensor (A := A) q hker (modelAxis k i) (modelRatio k i)
    a t (modelVariable_mem_axis k i) e ha ht e₀ he₀

private theorem derivationOfPolynomialEquiv {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (ψ : MvPolynomial (Fin 2) k ≃ₐ[k] A) (i : Fin 2) :
    ∃ d : Derivation k A A, d (ψ (MvPolynomial.X i)) = 0 ∧
      d (ψ (MvPolynomial.X (1 - i))) = 1 := by
  let P := MvPolynomial (Fin 2) k
  let v : Fin 2 → P := fun j => if j = i then 0 else 1
  let d₀ : Derivation k P P := MvPolynomial.mkDerivation k v
  let d : Derivation k A A :=
    { toLinearMap := ψ.toLinearMap.comp (d₀.toLinearMap.comp ψ.symm.toLinearMap)
      map_one_eq_zero' := by
        change ψ (d₀ (ψ.symm 1)) = 0
        rw [map_one, Derivation.map_one_eq_zero, map_zero]
      leibniz' y z := by
        change ψ (d₀ (ψ.symm (y * z))) =
          y * ψ (d₀ (ψ.symm z)) + z * ψ (d₀ (ψ.symm y))
        rw [map_mul, d₀.leibniz, map_add]
        simp only [smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply] }
  have hd (j : Fin 2) : d (ψ (MvPolynomial.X j)) = ψ (v j) := by
    change ψ (d₀ (ψ.symm (ψ (MvPolynomial.X j)))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.mkDerivation_X]
  refine ⟨d, ?_, ?_⟩
  · rw [hd, show v i = 0 by simp [v], map_zero]
  · rw [hd, show v (1 - i) = 1 by simp [v, other_ne i], map_one]

private theorem directionOfTensorChart {k P R A B : Type u}
    [Field k] [CommRing P] [CommRing R] [CommRing A] [CommRing B]
    [Algebra k P] [Algebra k R] [Algebra k A] [Algebra k B]
    [Algebra P R] [Algebra P A] [Algebra R B]
    [IsScalarTower k P R] [IsScalarTower k P A] [IsScalarTower k R B]
    [Algebra.Etale P R] [Algebra.Smooth k A]
    (e : R ⊗[P] A ≃ₐ[R] B) (d : Derivation k A A) (a₀ t₀ : A)
    (ha : d a₀ = 0) (ht : d t₀ = 1) :
    Algebra.Smooth k B ∧
      ∃ D : Derivation k B B, D (e (1 ⊗ₜ[P] a₀)) = 0 ∧ D (e (1 ⊗ₜ[P] t₀)) = 1 := by
  let f := e.toRingEquiv.toRingHom.comp (includeRight (R := P) (A := R) (B := A)).toRingHom
  let : Algebra A B := f.toAlgebra
  let : Algebra.Etale A B := (etaleOfTensorChart e).toAlgebra
  have hcomm (c : k) : f (algebraMap k A c) = algebraMap k B c := by
    change e (1 ⊗ₜ[P] algebraMap k A c) = _
    rw [IsScalarTower.algebraMap_apply k P A, ← tmul_one_eq_one_tmul,
      ← IsScalarTower.algebraMap_apply k P R]
    exact (e.commutes _).trans (IsScalarTower.algebraMap_apply k R B c).symm
  let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun c => (hcomm c).symm)
  obtain ⟨D, hD⟩ := extendDerivation (B := B) d
  refine ⟨Algebra.Smooth.comp k A B, D, ?_, ?_⟩
  · change D (algebraMap A B a₀) = 0
    rw [hD, ha, map_zero]
  · change D (algebraMap A B t₀) = 1
    rw [hD, ht, map_one]

/-- The actual chart is smooth and carries a derivation in the ratio direction. -/
theorem chartDirection : chartDirectionType.{u} := by
  intro k R _ _ _ x J hJ he i
  let P := MvPolynomial (Fin 2) k
  let f : P →ₐ[k] R := MvPolynomial.aeval x
  let : Algebra P R := f.toRingHom.toAlgebra
  let : IsScalarTower k P R := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : Algebra.Etale P R := he.toAlgebra
  have hx (j : Fin 2) : algebraMap P R (MvPolynomial.X j) = x j := MvPolynomial.aeval_X x j
  obtain ⟨e, ha, ht⟩ := coordinateChartBaseChange x hx J hJ i
  obtain ⟨ψ, hψa, hψt⟩ := modelChartCoordinates k i
  obtain ⟨d, hdₐ, hdₜ⟩ := derivationOfPolynomialEquiv ψ i
  let : Algebra.Smooth k (ModelChart k i) := Algebra.Smooth.of_equiv ψ
  have h := directionOfTensorChart e d (modelAxis k i) (modelRatio k i)
    (hψa ▸ hdₐ) (hψt ▸ hdₜ)
  rwa [ha, ht] at h

end

end SchemeFoundations.NodeBlowupChartAlgebra
