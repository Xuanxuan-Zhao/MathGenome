import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GenericFibreDimensionBound
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped nonZeroDivisors TensorProduct

namespace SchemeFoundations.GenericFibreDimensionBound

open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.GenericFibreDimensionBound

noncomputable section

universe u

private lemma dimension_le_of_open_cover {X : Type*} [TopologicalSpace X]
    {I : Type*} {V : I → Type*} [∀ i, TopologicalSpace (V i)]
    (j : ∀ i, V i → X) (hj : ∀ i, IsOpenEmbedding (j i))
    (hc : ∀ x, ∃ i, x ∈ Set.range (j i)) {d : WithBot ℕ∞}
    (hd : ∀ i, topologicalKrullDim (V i) ≤ d) :
    topologicalKrullDim X ≤ d := by
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun C ↦ ?_
  obtain ⟨x, hx⟩ := C.head.isIrreducible.nonempty
  obtain ⟨i, v, rfl⟩ := hc x
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (j i) (hj i)
  let C' := LTSeries.mk C.length
    (fun a ↦ e.symm ⟨C a, ⟨v, C.head_le a hx⟩⟩)
    (fun a b hab ↦ e.symm.strictMono (C.strictMono hab))
  exact (Order.LTSeries.length_le_krullDim C').trans (hd i)

private lemma dimBound_nat_le {n m b : ℕ} (h : n + b ≤ m) :
    (n : WithBot ℕ∞) ≤ dimBound ((m : ℤ) - b) := by
  have hb : (0 : ℤ) ≤ (m : ℤ) - b := by omega
  have hn : n ≤ ((m : ℤ) - b).toNat := by omega
  simp only [dimBound, ite_eq_left hb]
  exact Nat.mono_cast hn

private lemma polynomial_dimension (F : Type u) [Field F] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) F) = (n : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]

private lemma dimension_le_of_integral {P A : Type*} [CommRing P] [CommRing A]
    (g : P →+* A) (hg : g.IsIntegral) : ringKrullDim A ≤ ringKrullDim P := by
  let : Algebra P A := g.toAlgebra
  have : Algebra.IsIntegral P A := algebraMap_isIntegral_iff.mp hg
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g) ?_
  intro a b hab
  exact Ideal.IsIntegral.under_lt_under (R := P) ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hab)

private lemma fibre_dimension_eq_order {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (p : PrimeSpectrum R) :
    topologicalKrullDim (PrimeSpectrum.comap (algebraMap R A) ⁻¹' {p} :
      Set (PrimeSpectrum A)) =
      Order.krullDim (PrimeSpectrum.comap (algebraMap R A) ⁻¹' {p} :
        Set (PrimeSpectrum A)) := by
  let e := PrimeSpectrum.preimageHomeomorphFiber R A p
  rw [e.isHomeomorph.topologicalKrullDim_eq _, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R A p)).symm

private lemma scheme_affine_fibre_dimension {Y B : Scheme.{u}} [IsAffine Y] [IsAffine B]
    (f : Y ⟶ B) (y : B) :
    letI : Algebra Γ(B, ⊤) Γ(Y, ⊤) := f.appTop.hom.toAlgebra
    topologicalKrullDim (f.fiber y) =
      topologicalKrullDim (PrimeSpectrum.comap (algebraMap Γ(B, ⊤) Γ(Y, ⊤)) ⁻¹'
        {B.isoSpec.hom y} : Set (PrimeSpectrum Γ(Y, ⊤))) := by
  let : Algebra Γ(B, ⊤) Γ(Y, ⊤) := f.appTop.hom.toAlgebra
  let e := (f.fiberHomeo y).trans <| Y.isoSpec.hom.homeomorph.subtype
    (q := fun z ↦ z ∈ PrimeSpectrum.comap (algebraMap Γ(B, ⊤) Γ(Y, ⊤)) ⁻¹'
      {B.isoSpec.hom y}) (fun x ↦ by
    change f x = y ↔ Spec.map f.appTop (Y.isoSpec.hom x) = B.isoSpec.hom y
    rw [← Scheme.Hom.comp_apply, Scheme.isoSpec_hom_naturality, Scheme.Hom.comp_apply]
    exact B.isoSpec.hom.homeomorph.injective.eq_iff.symm)
  exact e.isHomeomorph.topologicalKrullDim_eq _

private lemma scheme_fibre_dimension_le_of_cover {Y B : Scheme.{u}} (f : Y ⟶ B)
    (C : Y.OpenCover) (y : B) {d : WithBot ℕ∞}
    (hd : ∀ i, topologicalKrullDim ((C.f i ≫ f).fiber y) ≤ d) :
    topologicalKrullDim (f.fiber y) ≤ d := by
  rw [(f.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq _]
  let S : Set Y := f ⁻¹' {y}
  let j (i : C.I₀) := S.restrictPreimage (C.f i)
  refine dimension_le_of_open_cover j
    (fun i ↦ (C.f i).isOpenEmbedding.restrictPreimage S) ?_ ?_
  · intro x
    have hcov := C.iUnion_range
    have hx : x.val ∈ ⋃ i, Set.range (C.f i) := by rw [hcov]; trivial
    obtain ⟨i, v, hv⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, ⟨v, by change (C.f i) v ∈ S; rw [hv]; exact x.property⟩, Subtype.ext hv⟩
  · intro i
    exact (((C.f i ≫ f).fiberHomeo y).isHomeomorph.topologicalKrullDim_eq _).symm ▸ hd i

section Domain

variable {k R A : Type u} [Field k] [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
  [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [Algebra.FiniteType k R] [Algebra.FiniteType k A] [Algebra.FiniteType R A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra MvPolynomial.algebraMvPolynomial

include k in
/-- The generic localization is a domain and its polynomial normalization has at
most the prescribed dimension difference. The variables may be taken in `A`
by multiplying each by a nonzero scalar from `R`. -/
private lemma generic_normalization (hinj : Function.Injective (algebraMap R A))
    (m b : ℕ) (hb : ringKrullDim R = (b : WithBot ℕ∞))
    (hm : ringKrullDim A ≤ (m : WithBot ℕ∞)) :
    ∃ (n : ℕ) (v : Fin n → A), n + b ≤ m ∧
      (MvPolynomial.aeval (R := FractionRing R)
        (fun i ↦ algebraMap A (FractionRing R ⊗[R] A) (v i))).toRingHom.IsIntegral := by
  let K := FractionRing R
  let T := K ⊗[R] A
  let M := Algebra.algebraMapSubmonoid A R⁰
  have hM : M ≤ A⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun h ↦ mem_nonZeroDivisors_iff_ne_zero.mp ha (hinj (h.trans (map_zero _).symm)))
  let : IsLocalization M T := IsLocalization.tensorRight _ _
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hM
  obtain ⟨n, g, hg, hgfin⟩ := exists_finite_inj_algHom_of_fg K T
  have hi : g.toRingHom.IsIntegral := hgfin.to_isIntegral
  have hn : Algebra.trdeg K T = (n : Cardinal) := by
    let : Algebra (MvPolynomial (Fin n) K) T := g.toRingHom.toAlgebra
    have : IsScalarTower K (MvPolynomial (Fin n) K) T :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun a ↦ (g.commutes a).symm))
    have : FaithfulSMul (MvPolynomial (Fin n) K) T :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hg
    have : Algebra.IsIntegral (MvPolynomial (Fin n) K) T := algebraMap_isIntegral_iff.mp hi
    simpa [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero (R := MvPolynomial (Fin n) K) (A := T)]
      using (trdeg_add_eq K (MvPolynomial (Fin n) K) (A := T)).symm
  obtain ⟨e, _, _, he, hte, _, _, _⟩ :=
    AffineDimensionHeight.affine_height k R (⊥ : Ideal R)
  obtain ⟨d, _, _, hd, htd, _, _, _⟩ :=
    AffineDimensionHeight.affine_height k A (⊥ : Ideal A)
  have heq : e = b := by exact_mod_cast he.symm.trans hb
  have hdm : d ≤ m := by rw [hd] at hm; exact_mod_cast hm
  let : IsScalarTower k A T := IsScalarTower.to₁₃₄ k R A T
  let j : T →+* FractionRing A := IsLocalization.lift (M := M)
    (g := algebraMap A (FractionRing A)) (fun y ↦ IsLocalization.map_units (FractionRing A) ⟨(y : A), hM y.2⟩)
  have hj : Function.Injective j :=
    (IsLocalization.lift_injective_iff _).mpr fun x y ↦
      (IsLocalization.injective T hM).eq_iff.trans (IsFractionRing.injective A (FractionRing A)).eq_iff.symm
  let jₖ : T →ₐ[k] FractionRing A :=
    { toRingHom := j
      commutes' := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply k A T,
          IsScalarTower.algebraMap_apply k A (FractionRing A)]
        exact IsLocalization.lift_eq _ _ }
  have htr : Algebra.trdeg k T ≤ Algebra.trdeg k (FractionRing A) :=
    trdeg_le_of_injective jₖ hj
  have : FaithfulSMul K T := (faithfulSMul_iff_algebraMap_injective _ _).2
    (algebraMap K T).injective
  have hsum := trdeg_add_eq k K (A := T)
  change Algebra.trdeg k K = _ at hte
  rw [← hsum, hn, hte, htd] at htr
  have hned : e + n ≤ d := by exact_mod_cast htr
  have hnb : n + b ≤ m := by omega
  have hnum (i : Fin n) :
      ∃ (r : R) (a : A), r ≠ 0 ∧
        algebraMap K T (algebraMap R K r) * g (MvPolynomial.X i) = algebraMap A T a := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M (g (MvPolynomial.X i))
    obtain ⟨r, hr, hrs⟩ := s.2
    refine ⟨r, a, mem_nonZeroDivisors_iff_ne_zero.mp hr, ?_⟩
    rw [mul_comm, ← IsScalarTower.algebraMap_apply R K T,
      IsScalarTower.algebraMap_apply R A T, hrs]
    exact hs
  choose r v hr hv using hnum
  let G := MvPolynomial.aeval (R := K) (fun i ↦ algebraMap A T (v i))
  let σ := MvPolynomial.aeval (R := K) (fun i : Fin n ↦
    MvPolynomial.C ((algebraMap R K (r i))⁻¹) * MvPolynomial.X i)
  have hfac : G.comp σ = g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, σ, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, G]
    rw [← hv i, ← mul_assoc, ← map_mul, inv_mul_cancel₀, map_one, one_mul]
    exact fun h ↦ hr i ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  refine ⟨n, v, hnb, fun x ↦ RingHom.IsIntegralElem.of_comp (f := σ.toRingHom) ?_⟩
  change (G.comp σ).toRingHom.IsIntegralElem x
  rw [hfac]
  exact hi x

omit [Algebra.FiniteType R A] in
/-- Integrality over the generic polynomial algebra spreads to a monic
equation over the original polynomial algebra after scaling the element. -/
private lemma clear_integral_denominator
    (hinj : Function.Injective (algebraMap R A))
    {n : ℕ} (v : Fin n → A)
    (h : (MvPolynomial.aeval (R := FractionRing R)
      (fun i ↦ algebraMap A (FractionRing R ⊗[R] A) (v i))).toRingHom.IsIntegral)
    (a : A) :
    ∃ r : R⁰, (MvPolynomial.aeval (R := R) v).toRingHom.IsIntegralElem
      (algebraMap R A (r : R) * a) := by
  let K := FractionRing R
  let T := K ⊗[R] A
  let P := MvPolynomial (Fin n) R
  let P' := MvPolynomial (Fin n) K
  let M := (R⁰).map (MvPolynomial.C : R →+* P)
  let g := MvPolynomial.aeval (R := R) v
  let G := MvPolynomial.aeval (R := K) (fun i ↦ algebraMap A T (v i))
  have hfac : (algebraMap A T).comp g.toRingHom = G.toRingHom.comp (algebraMap P P') := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change algebraMap A T (g (MvPolynomial.C r)) =
        G (MvPolynomial.map (algebraMap R K) (MvPolynomial.C r))
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply R A T, IsScalarTower.algebraMap_apply R K T]
    · intro i
      change algebraMap A T (g (MvPolynomial.X i)) =
        G (MvPolynomial.map (algebraMap R K) (MvPolynomial.X i))
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  let : Algebra P' T := G.toRingHom.toAlgebra
  let : Algebra P T := ((algebraMap A T).comp g.toRingHom).toAlgebra
  let : IsScalarTower P P' T := IsScalarTower.of_algebraMap_eq' hfac
  let : IsLocalization M P' := MvPolynomial.isLocalization _ _
  have ha : _root_.IsIntegral P' (algebraMap A T a) := h _
  obtain ⟨⟨_, r, hr, rfl⟩, he⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization M _ ha
  refine ⟨⟨r, hr⟩, RingHom.IsIntegralElem.of_map (g := algebraMap A T) ?_ ?_⟩
  · have hi : Algebra.algebraMapSubmonoid A R⁰ ≤ A⁰ := by
      rintro _ ⟨s, hs, rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr
        (fun z ↦ mem_nonZeroDivisors_iff_ne_zero.mp hs (hinj (z.trans (map_zero _).symm)))
    exact IsLocalization.injective T hi
  · rw [map_mul]
    change ((algebraMap A T).comp g.toRingHom).IsIntegralElem
      (algebraMap A T (g (MvPolynomial.C r)) * algebraMap A T a) at he
    rwa [MvPolynomial.aeval_C] at he

omit [IsDomain R] [IsDomain A] [Algebra.FiniteType R A] in
/-- An integral equation for a scalar multiple of a generator specializes
to an integral generator at every prime where that scalar is nonzero. -/
private lemma fibre_integral_of_scaled_generators {n : ℕ} (v : Fin n → A)
    (p : PrimeSpectrum R) (s : Finset A) (hs : Algebra.adjoin R (s : Set A) = ⊤)
    (r : A → R) (hr : ∀ a ∈ s, r a ∉ p.asIdeal)
    (h : ∀ a ∈ s, (MvPolynomial.aeval (R := R) v).toRingHom.IsIntegralElem
      (algebraMap R A (r a) * a)) :
    ringKrullDim (p.asIdeal.Fiber A) ≤ (n : WithBot ℕ∞) := by
  let F := p.asIdeal.ResidueField
  let D := p.asIdeal.Fiber A
  let g := MvPolynomial.aeval (R := R) v
  let G := MvPolynomial.aeval (R := F) (fun i ↦ algebraMap A D (v i))
  have hfac : (algebraMap A D).comp g.toRingHom =
      G.toRingHom.comp (MvPolynomial.map (algebraMap R F)) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change algebraMap A D (g (MvPolynomial.C t)) =
        G (MvPolynomial.map (algebraMap R F) (MvPolynomial.C t))
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply R A D, IsScalarTower.algebraMap_apply R F D]
    · intro i
      simp [g, G]
  let : Algebra (MvPolynomial (Fin n) F) D := G.toRingHom.toAlgebra
  let : IsScalarTower F (MvPolynomial (Fin n) F) D :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun t ↦ (G.commutes t).symm))
  have hg (a : A) (ha : a ∈ s) :
      _root_.IsIntegral (MvPolynomial (Fin n) F) (algebraMap A D a) := by
    have hscaled := (h a ha).map (algebraMap A D)
    change ((algebraMap A D).comp g.toRingHom).IsIntegralElem _ at hscaled
    rw [hfac] at hscaled
    have he : _root_.IsIntegral (MvPolynomial (Fin n) F)
          (algebraMap A D a * algebraMap F D (algebraMap R F (r a))) := by
      have hsp := RingHom.IsIntegralElem.of_comp hscaled
      rwa [map_mul, ← IsScalarTower.algebraMap_apply R A D,
        IsScalarTower.algebraMap_apply R F D, mul_comm] at hsp
    apply IsIntegral.of_mul_unit (r := MvPolynomial.C ((algebraMap R F (r a))⁻¹)) _ he
    change G (MvPolynomial.C _) * _ = _
    rw [MvPolynomial.aeval_C, ← map_mul, inv_mul_cancel₀, map_one]
    exact fun h0 ↦ hr a ha (Ideal.algebraMap_residueField_eq_zero.mp h0)
  have hgen : Algebra.adjoin F ((algebraMap A D) '' (s : Set A)) = ⊤ :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs
  let P := MvPolynomial (Fin n) F
  have hle : Algebra.adjoin F ((algebraMap A D) '' (s : Set A)) ≤
      (integralClosure P D).restrictScalars F := by
    apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩
    exact hg a ha
  have hint : G.toRingHom.IsIntegral := fun x ↦ hle (show x ∈ Algebra.adjoin F _ by rw [hgen]; trivial)
  exact (dimension_le_of_integral _ hint).trans_eq (polynomial_dimension F n)

include k in
/-- A single principal open works for the affine domain. In the
nondominant case a nonzero element of the kernel excludes the entire image. -/
private lemma domain_fibre_bound (m b : ℕ) (hb : ringKrullDim R = (b : WithBot ℕ∞))
    (hm : ringKrullDim A ≤ (m : WithBot ℕ∞)) :
    ∃ s : R, s ≠ 0 ∧ ∀ p : PrimeSpectrum R, s ∉ p.asIdeal →
      Order.krullDim (PrimeSpectrum.comap (algebraMap R A) ⁻¹' {p} :
        Set (PrimeSpectrum A)) ≤ dimBound ((m : ℤ) - b) := by
  classical
  by_cases h : Function.Injective (algebraMap R A)
  · obtain ⟨n, v, hnb, hv⟩ := generic_normalization (k := k) h m b hb hm
    obtain ⟨generators, hgen⟩ := Algebra.FiniteType.out (R := R) (A := A)
    choose r hr using clear_integral_denominator h v hv
    let s := ∏ a ∈ generators, (r a : R)
    refine ⟨s, Finset.prod_ne_zero_iff.mpr (fun a _ ↦ mem_nonZeroDivisors_iff_ne_zero.mp (r a).2),
      fun p hp ↦ ?_⟩
    rw [Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R A p)]
    refine (fibre_integral_of_scaled_generators v p generators hgen (fun a ↦ r a) ?_ (fun a _ ↦ hr a)).trans
      (dimBound_nat_le hnb)
    intro a ha hmem
    exact hp ((Ideal.IsPrime.prod_mem_iff (p := p.asIdeal)).mpr ⟨a, ha, hmem⟩)
  · rw [injective_iff_map_eq_zero] at h
    push Not at h
    obtain ⟨s, hs, hs0⟩ := h
    refine ⟨s, hs0, fun p hp ↦ ?_⟩
    have : IsEmpty (PrimeSpectrum.comap (algebraMap R A) ⁻¹' {p} :
        Set (PrimeSpectrum A)) := ⟨fun ⟨q, hq⟩ ↦ hp (by
          change q.comap (algebraMap R A) = p at hq
          rw [← hq]
          change algebraMap R A s ∈ q.asIdeal
          rw [hs]
          exact q.asIdeal.zero_mem)⟩
    rw [Order.krullDim_eq_bot]
    exact bot_le

end Domain

section Affine

variable {k R A : Type u} [Field k] [CommRing R] [IsDomain R] [CommRing A]
  [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [Algebra.FiniteType k R] [Algebra.FiniteType k A] [Algebra.FiniteType R A]

include k in
/-- Every chain in a fibre is supported on one reduced irreducible component.
Take a minimal prime below the first prime of the chain. -/
private lemma affine_fibre_bound (m b : ℕ) (hb : ringKrullDim R = (b : WithBot ℕ∞))
    (hm : ringKrullDim A ≤ (m : WithBot ℕ∞)) :
    ∃ s : R, s ≠ 0 ∧ ∀ p : PrimeSpectrum R, s ∉ p.asIdeal →
      topologicalKrullDim (PrimeSpectrum.comap (algebraMap R A) ⁻¹' {p} :
        Set (PrimeSpectrum A)) ≤ dimBound ((m : ℤ) - b) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : Fintype (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  have H (q : minimalPrimes A) :
      ∃ s : R, s ≠ 0 ∧ ∀ p : PrimeSpectrum R, s ∉ p.asIdeal →
        Order.krullDim (PrimeSpectrum.comap (algebraMap R (A ⧸ q.val)) ⁻¹' {p} :
          Set (PrimeSpectrum (A ⧸ q.val))) ≤ dimBound ((m : ℤ) - b) := by
    have : q.val.IsPrime := IsMinimalPrime.isPrime q.property
    exact domain_fibre_bound (k := k) m b hb ((ringKrullDim_quotient_le q.val).trans hm)
  choose s hs Hs using H
  refine ⟨∏ q, s q, Finset.prod_ne_zero_iff.mpr (fun q _ ↦ hs q), fun p hp ↦ ?_⟩
  rw [fibre_dimension_eq_order]
  unfold Order.krullDim
  refine iSup_le fun C ↦ ?_
  obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (J := C.head.val.asIdeal) bot_le
  let q₀ : minimalPrimes A := ⟨q, hq⟩
  have hqp : s q₀ ∉ p.asIdeal := fun h ↦ hp
    ((Ideal.IsPrime.prod_mem_iff (p := p.asIdeal)).mpr ⟨q₀, Finset.mem_univ _, h⟩)
  let e := q.primeSpectrumQuotientOrderIsoZeroLocus
  let chainPoint (i : Fin (C.length + 1)) : PrimeSpectrum.zeroLocus (R := A) q :=
    ⟨(C i).val, hle.trans (C.head_le i)⟩
  have hcomp (i : Fin (C.length + 1)) :
      PrimeSpectrum.comap (algebraMap R (A ⧸ q)) (e.symm (chainPoint i)) = p := by
    change PrimeSpectrum.comap
      ((Ideal.Quotient.mk q).comp (algebraMap R A)) (e.symm (chainPoint i)) = p
    rw [PrimeSpectrum.comap_comp_apply]
    have he : PrimeSpectrum.comap (Ideal.Quotient.mk q) (e.symm (chainPoint i)) = (C i).val :=
      congrArg Subtype.val (e.apply_symm_apply (chainPoint i))
    rw [he]
    exact (C i).property
  let C' := LTSeries.mk C.length
    (fun i ↦ (⟨e.symm (chainPoint i), hcomp i⟩ :
      (PrimeSpectrum.comap (algebraMap R (A ⧸ q)) ⁻¹' {p} :
        Set (PrimeSpectrum (A ⧸ q)))))
    (fun _ _ hij ↦ e.symm.strictMono (C.strictMono hij))
  exact (Order.LTSeries.length_le_krullDim C').trans (Hs q₀ p hqp)

end Affine

private lemma affine_scheme_fibre_bound {k : Type u} [Field k] {Y B : Scheme.{u}}
    [IsAffine Y] [IsAffine B] [IsIntegral B] (π : B ⟶ Spec (.of k)) (f : Y ⟶ B)
    [LocallyOfFiniteType π] [LocallyOfFiniteType (f ≫ π)]
    (m b : ℕ) (hb : topologicalKrullDim B = (b : WithBot ℕ∞))
    (hm : topologicalKrullDim Y ≤ (m : WithBot ℕ∞)) :
    ∃ s : Γ(B, ⊤), s ≠ 0 ∧ ∀ y : B, s ∉ (B.isoSpec.hom y).asIdeal →
      topologicalKrullDim (f.fiber y) ≤ dimBound ((m : ℤ) - b) := by
  let R := Γ(B, ⊤)
  let A := Γ(Y, ⊤)
  let kR := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  let fR := f.appTop.hom
  let : Algebra k R := kR.toAlgebra
  let : Algebra R A := fR.toAlgebra
  let : Algebra k A := (fR.comp kR).toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
  have hfin {Z : Scheme.{u}} [IsAffine Z] (g : Z ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.FiniteType := by
    have hg := g.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top
    have hg' : g.appTop.hom.FiniteType := by
      change (g.appTop ≫ Z.presheaf.map (homOfLE (le_refl (⊤ : Z.Opens))).op).hom.FiniteType at hg
      have he : homOfLE (le_refl (⊤ : Z.Opens)) = 𝟙 (⊤ : Z.Opens) := Subsingleton.elim _ _
      rwa [he, op_id, CategoryTheory.Functor.map_id, Category.comp_id] at hg
    rw [CommRingCat.hom_comp]
    exact hg'.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  have hA : (fR.comp kR).FiniteType := by
    simpa only [kR, fR, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.hom_comp] using hfin (f ≫ π)
  have : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp (hfin π)
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp hA
  have : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp hA.of_comp_finiteType
  have hdim (Z : Scheme.{u}) [IsAffine Z] :
      topologicalKrullDim Z = ringKrullDim Γ(Z, ⊤) :=
    (Z.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  obtain ⟨s, hs, H⟩ := affine_fibre_bound (k := k) (R := R) (A := A) m b
    ((hdim B).symm.trans hb) ((hdim Y).symm.le.trans hm)
  refine ⟨s, hs, fun y hy ↦ ?_⟩
  rw [scheme_affine_fibre_dimension f y]
  exact H (B.isoSpec.hom y) hy

/-- A finite affine cover lets the principal opens from the charts be
intersected without losing the generic point of the base. -/
theorem genericFibreDimensionBound : genericFibreDimensionBoundType.{u} := by
  classical
  intro k _ Y B _ _ π _ f _ _ m b hb hm
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (f ≫ π)
  let C := Y.affineCover.finiteSubcover
  have HC (i : C.I₀) :
      ∃ s : Γ(B, ⊤), s ≠ 0 ∧ ∀ y : B, s ∉ (B.isoSpec.hom y).asIdeal →
        topologicalKrullDim ((C.f i ≫ f).fiber y) ≤ dimBound ((m : ℤ) - b) := by
    have : LocallyOfFiniteType ((C.f i ≫ f) ≫ π) := by rw [Category.assoc]; infer_instance
    exact affine_scheme_fibre_bound π (C.f i ≫ f) m b hb
      (((C.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hm)
  choose s hs HC using HC
  let t := ∏ i, s i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hs i)
  let V := PrimeSpectrum.basicOpen t
  let U := B.isoSpec.hom ⁻¹ᵁ V
  let y₀ : PrimeSpectrum Γ(B, ⊤) := ⟨⊥, Ideal.isPrime_bot⟩
  let e : B ≃ₜ PrimeSpectrum Γ(B, ⊤) := B.isoSpec.hom.homeomorph
  refine ⟨U, ⟨⟨e.symm y₀, ?_⟩⟩, fun y hy ↦ ?_⟩
  · change e (e.symm y₀) ∈ V
    rw [e.apply_symm_apply]
    exact ht
  · change t ∉ (e y).asIdeal at hy
    apply scheme_fibre_dimension_le_of_cover f C y
    intro i
    apply HC i y
    change s i ∉ (e y).asIdeal
    intro hi
    exact hy ((Ideal.IsPrime.prod_mem_iff (p := (e y).asIdeal)).mpr
      ⟨i, Finset.mem_univ _, hi⟩)


end

end SchemeFoundations.GenericFibreDimensionBound
