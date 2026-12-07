import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceLocalFactoriality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ExceptionalProjectiveLineGluing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ExceptionalPointConormal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraCore.P103.Ch07.RegularSequence
import MathGenome.Internal.AlgebraCore.P103.Ch07.RegularAssociatedGraded
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalLocalization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing Polynomial
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.BlowingUpRegularSurfacePoints

open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
open Specs.SchemeFoundations.BlowupOfIdeal
open AdvCommAlg.Normality (regularLocal_isDomain)

noncomputable section

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {a : Bool → A}

omit [CommRing A] [IsLocalRing A] in
private theorem range_parameters (a : Bool → A) (b : Bool) :
    Set.range a = {a b, a (!b)} := by
  ext r
  cases b <;> simp [or_comm]

private theorem span_parameters (ha : IsParameterPair A a) (b : Bool) :
    Ideal.span {a b, a (!b)} = maximalIdeal A :=
  (congrArg Ideal.span (range_parameters a b).symm).trans ha

private theorem parameter_mem (ha : IsParameterPair A a) (b : Bool) :
    a b ∈ maximalIdeal A := ha ▸ Ideal.subset_span (Set.mem_range_self b)

private theorem other_not_dvd {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {a : Bool → A} (hd : ringKrullDim A = 2)
    (ha : IsParameterPair A a) (b : Bool) : ¬ a b ∣ a (!b) := by
  intro h
  have hspan := (span_parameters ha b).symm.trans (Ideal.span_pair_eq_span_left_iff_dvd.mpr h)
  have hle : (maximalIdeal A).spanFinrank ≤ 1 := by
    rw [hspan]
    simpa using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton (a b))
  have hdim : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = 2 :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hd
  have : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) ≤ 1 := by exact_mod_cast hle
  rw [hdim] at this
  norm_num at this

private theorem parameter_ne_zero {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {a : Bool → A} (hd : ringKrullDim A = 2)
    (ha : IsParameterPair A a) (b : Bool) : a b ≠ 0 := by
  intro h
  apply other_not_dvd hd ha (!b)
  simp [h]

private theorem parameter_prime {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {a : Bool → A} (hd : ringKrullDim A = 2)
    (ha : IsParameterPair A a) (b : Bool) : Prime (a b) := by
  have hgen : Ideal.ofList [a b, a (!b)] = maximalIdeal A := by
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← Ideal.span_union]
    exact span_parameters ha b
  have hreg := (P103.Ch07.RegularSequence.prefix_regular 2 [a b, a (!b)]
    hd rfl hgen 1 (by decide)).1
  have : IsRegularLocalRing (A ⧸ Ideal.span {a b}) := by
    change IsRegularLocalRing (A ⧸ Ideal.ofList [a b]) at hreg
    rw [← Ideal.ofList_singleton (a b)]
    exact hreg
  have : IsDomain (A ⧸ Ideal.span {a b}) := regularLocal_isDomain _
  exact (Ideal.span_singleton_prime (parameter_ne_zero hd ha b)).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)

omit [IsLocalRing A] in
private theorem ratio_mul (a : Bool → A) (b : Bool) :
    algebraMap A (Localization.Away (a b)) (a b) * parameterRatio A a b =
      algebraMap A (Localization.Away (a b)) (a (!b)) :=
  IsLocalization.mk'_spec' _ (a (!b))
    (⟨a b, Submonoid.mem_powers _⟩ : Submonoid.powers (a b))

private theorem chart_eq_adjoin (ha : IsParameterPair A a) (b : Bool) :
    B A a b = Algebra.adjoin A {parameterRatio A a b} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨r, rfl⟩
    have hr : (r : A) ∈ Ideal.span {a b, a (!b)} := (span_parameters ha b).symm ▸ r.property
    obtain ⟨c, d, hr⟩ := Ideal.mem_span_pair.mp hr
    let L := Localization.Away (a b)
    have hfrac : IsLocalization.mk' L (r : A) ⟨a b, Submonoid.mem_powers _⟩ =
        algebraMap A L c + algebraMap A L d * parameterRatio A a b := by
      apply (IsLocalization.Away.algebraMap_isUnit (S := L) (a b)).mul_left_cancel
      rw [mul_add, ← mul_assoc, mul_comm (algebraMap A L (a b)) (algebraMap A L d),
        mul_assoc, ratio_mul,
        IsLocalization.mk'_spec' L (r : A)
          (⟨a b, Submonoid.mem_powers _⟩ : Submonoid.powers (a b)),
        ← map_mul, ← map_mul, mul_comm (a b) c, ← map_add, hr]
    change IsLocalization.mk' L (r : A) ⟨a b, Submonoid.mem_powers _⟩ ∈ _
    rw [hfrac]
    apply Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ c)
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ d) (Algebra.subset_adjoin (by simp))
  · intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Algebra.subset_adjoin
      ⟨⟨a (!b), parameter_mem ha (!b)⟩, rfl⟩

/-- The ratio generating the chart subalgebra, viewed inside that subalgebra. -/
def chartVariable (ha : IsParameterPair A a) (b : Bool) : B A a b :=
  ⟨parameterRatio A a b, chart_eq_adjoin ha b ▸ Algebra.subset_adjoin (Set.mem_singleton _)⟩

@[simp] theorem chartVariable_val (ha : IsParameterPair A a) (b : Bool) :
    (chartVariable ha b : Localization.Away (a b)) = parameterRatio A a b := rfl

theorem chart_equation_mul_variable (ha : IsParameterPair A a) (b : Bool) :
    equation A a b * chartVariable ha b = algebraMap A (B A a b) (a (!b)) :=
  Subtype.ext (ratio_mul a b)

private theorem chart_aeval_surjective (ha : IsParameterPair A a) (b : Bool) :
    Function.Surjective (aeval (R := A) (chartVariable ha b)) := by
  rintro ⟨z, hz⟩
  rw [chart_eq_adjoin ha b, Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, hp⟩ := hz
  refine ⟨p, Subtype.ext ?_⟩
  exact (Polynomial.aeval_algHom_apply (B A a b).val (chartVariable ha b) p).symm.trans hp

omit [IsLocalRing A] in
private theorem linearRelation_primitive [IsDomain A] {x y : A}
    (hx : Prime x) (hy : ¬ x ∣ y) :
    (C x * X - C y).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro c hc
  have h := (C_dvd_iff_dvd_coeff _ _).mp hc
  have hcx : c ∣ x := by simpa [coeff_C_mul] using h 1
  have hcy : c ∣ y := by simpa [coeff_C_mul] using h 0
  apply (hx.irreducible.isUnit_iff_not_associated_of_dvd hcx).mpr
  intro hassoc
  exact hy (hassoc.dvd.trans hcy)

private theorem linearRelation_dvd_of_evaluation [IsDomain A] [GCDMonoid A] {x y : A}
    (hx : Prime x) (hy : ¬ x ∣ y) {p : A[X]}
    (hp : aeval (IsLocalization.mk' (Localization.Away x) y
      (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)) p = 0) :
    C x * X - C y ∣ p := by
  let K := FractionRing A
  let r : Localization.Away x := IsLocalization.mk' _ y ⟨x, Submonoid.mem_powers x⟩
  let l : Localization.Away x →ₐ[A] K :=
    IsLocalization.Away.liftAlgHom x (f := Algebra.ofId A K)
      (isUnit_iff_ne_zero.mpr
        (fun h => hx.ne_zero ((IsFractionRing.injective A K) (h.trans (map_zero _).symm))))
  have hroot : (p.map (algebraMap A K)).IsRoot (l r) := by
    rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply]
    exact (congrArg l hp).trans (map_zero l)
  have hlinear : (C x * X - C y).map (algebraMap A K) =
      C (algebraMap A K x) * (X - C (l r)) := by
    have hxy : algebraMap A K x * l r = algebraMap A K y := by
      simpa only [map_mul, AlgHom.commutes] using
        congrArg l (IsLocalization.mk'_spec' (Localization.Away x) y
          (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x))
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_C, mul_sub,
      ← C_mul, hxy]
  apply (linearRelation_primitive hx hy).dvd_of_fraction_map_dvd_fraction_map (K := K)
  rw [hlinear]
  have hu : IsUnit (C (algebraMap A K x)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (fun h => hx.ne_zero ((IsFractionRing.injective A K) (h.trans (map_zero _).symm))))
  exact (hu.mul_left_dvd).mpr (dvd_iff_isRoot.mpr hroot)

private theorem chart_aeval_kernel {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hd : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a) (b : Bool) :
    Ideal.span {relation A a b} =
      RingHom.ker (aeval (R := A) (chartVariable ha b)).toRingHom := by
  obtain ⟨dom, ufd⟩ := _root_.SchemeFoundations.regularLocal_factorial_of_dim_le_two A hd.le
  let := dom
  let := ufd
  let := UniqueFactorizationMonoid.toGCDMonoid A
  let t := chartVariable ha b
  let f : Polynomial A →ₐ[A] B A a b := aeval t
  have hzero : f (relation A a b) = 0 := by
    simpa [f, relation, t, equation, sub_eq_zero] using chart_equation_mul_variable ha b
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hzero
  · intro p hp
    apply Ideal.mem_span_singleton.mpr
    apply linearRelation_dvd_of_evaluation (parameter_prime hd ha b) (other_not_dvd hd ha b)
    have hp' : f p = 0 := hp
    change aeval (parameterRatio A a b) p = 0
    have hc := Polynomial.aeval_algHom_apply (B A a b).val t p
    change aeval (parameterRatio A a b) p = (f p : Localization.Away (a b)) at hc
    rw [hc, hp']
    rfl

theorem chartPresentation : ChartPresentationStatement.{u} := by
  intro A _ _ hd a ha b
  have hker := chart_aeval_kernel hd ha b
  let g := Ideal.quotientKerAlgEquivOfSurjective (chart_aeval_surjective ha b)
  refine ⟨(Ideal.quotientEquivAlgOfEq A hker).trans g, ?_⟩
  change ((g (Ideal.Quotient.mk _ Polynomial.X)) : Localization.Away (a b)) = _
  rw [Ideal.quotientKerAlgEquivOfSurjective_mk, aeval_X, chartVariable_val]

/-- Reduction of the affine chart modulo its exceptional equation. -/
theorem chartReduction {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hd : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a) (b : Bool) :
    ∃ e : quotientChart A a b ≃+* Polynomial (k A),
      (∀ r : A, e (Ideal.Quotient.mk _ (algebraMap A (B A a b) r)) =
        Polynomial.C (residue A r)) ∧
      e (Ideal.Quotient.mk _ (chartVariable ha b)) = Polynomial.X := by
  let f : Polynomial A →+* B A a b := (aeval (chartVariable ha b)).toRingHom
  let q : Polynomial A →+* Polynomial (k A) := Polynomial.mapRingHom (residue A)
  have hf : Function.Surjective f := chart_aeval_surjective ha b
  have hq : Function.Surjective q := Polynomial.map_surjective (residue A) (Ideal.Quotient.mk_surjective)
  have hqker : RingHom.ker q = Ideal.span {Polynomial.C (a b), Polynomial.C (a (!b))} := by
    rw [show RingHom.ker q = (maximalIdeal A).map Polynomial.C by
      rw [Polynomial.ker_mapRingHom]
      exact congrArg (Ideal.map Polynomial.C) (Ideal.mk_ker),
      ← span_parameters ha b, Ideal.map_span]
    simp
  have hle : RingHom.ker f ≤ RingHom.ker q := by
    rw [← chart_aeval_kernel hd ha b, Ideal.span_singleton_le_iff_mem]
    change q (relation A a b) = 0
    have h₁ : residue A (a b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (parameter_mem ha b)
    have h₂ : residue A (a (!b)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (parameter_mem ha (!b))
    simp [q, relation, h₁, h₂]
  let g := (f.liftOfSurjective hf) ⟨q, hle⟩
  have hg (p : Polynomial A) : g (f p) = q p := f.liftOfSurjective_comp_apply hf _ p
  have hgs : Function.Surjective g := by
    intro z
    obtain ⟨p, rfl⟩ := hq z
    exact ⟨f p, hg p⟩
  have hgker : Ideal.span {equation A a b} = RingHom.ker g := by
    have hcomap : (RingHom.ker g).comap f = RingHom.ker q := by
      ext p
      change (g (f p) = 0) ↔ q p = 0
      rw [hg]
    rw [← Ideal.map_comap_of_surjective f hf (RingHom.ker g), hcomap, hqker, Ideal.map_span]
    have hpair : f '' {Polynomial.C (a b), Polynomial.C (a (!b))} =
        {equation A a b, algebraMap A (B A a b) (a (!b))} := by
      simp [f, equation]
    rw [hpair, eq_comm, Ideal.span_pair_eq_span_left_iff_dvd]
    exact ⟨chartVariable ha b, (chart_equation_mul_variable ha b).symm⟩
  let e := (Ideal.quotEquivOfEq hgker).trans (RingHom.quotientKerEquivOfSurjective hgs)
  have he (p : Polynomial A) : e (Ideal.Quotient.mk _ (f p)) = q p := by
    change (RingHom.quotientKerEquivOfSurjective hgs) (Ideal.Quotient.mk _ (f p)) = _
    rw [RingHom.quotientKerEquivOfSurjective_apply_mk, hg]
  refine ⟨e, fun r => ?_, ?_⟩
  · simpa [f, q] using he (Polynomial.C r)
  · simpa [f, q] using he Polynomial.X

section InitialForms

open P103.Specs.Ch07.EmbeddingDimension
open P103.Ch07.EmbeddingDimension (generators_iff_ideal_span)
open P103.RegularAssociatedGraded P103.Rees

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

private theorem parameters_exist (hR : ringKrullDim R = 2) :
    ∃ a : Bool → R, IsParameterPair R a := by
  have hreg : regularLocalValue R := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  have hdim : embeddingDimensionValue R = 2 :=
    (P103.Ch07.EmbeddingDimension.regular_iff R 2 hR).mp hreg
  have hx : ∃ x : Fin 2 → maximalIdeal R, GeneratesMaximalIdeal x := by
    rw [← hdim]
    exact (P103.Ch07.EmbeddingDimension.least_generator_count R).1
  obtain ⟨x, hx⟩ := hx
  let eqv : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  refine ⟨fun b => (x (eqv b)).val, ?_⟩
  have hg := (generators_iff_ideal_span R _ x).mp hx
  change Ideal.span (Set.range ((fun i => (x i).val) ∘ eqv)) = _
  rw [Function.Surjective.range_comp eqv.surjective]
  exact hg

private def parameterFamily {a : Bool → R} (ha : IsParameterPair R a) :
    Bool → maximalIdeal R :=
  fun b => ⟨a b, parameter_mem ha b⟩

private theorem minimal_parameterFamily (hR : ringKrullDim R = 2) {a : Bool → R}
    (ha : IsParameterPair R a) :
    MinimalGeneratingFamily (parameterFamily ha) := by
  refine ⟨(generators_iff_ideal_span R _ _).mpr ha, ?_⟩
  intro b hb
  have he : (Set.univ \ {b} : Set Bool) = {!b} := by
    ext j
    cases b <;> cases j <;> decide
  rw [he, Set.image_singleton] at hb
  have hmem : parameterFamily ha b ∈ Submodule.span R {parameterFamily ha (!b)} := by
    rw [hb]
    trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc' : c * a (!b) = a b := congrArg Subtype.val hc
  apply other_not_dvd hR ha (!b)
  exact ⟨c, by simpa [mul_comm] using hc'.symm⟩

/-- The canonical graded initial-form map of the selected two parameters. -/
theorem parameter_initial_forms (hR : ringKrullDim R = 2) {a : Bool → R}
    (ha : IsParameterPair R a) :
    ∃ e : MvPolynomial Bool (k R) ≃ₐ[k R] AssociatedRing (maximalIdeal R),
      (e : MvPolynomial Bool (k R) → AssociatedRing (maximalIdeal R)) =
        canonicalMap (parameterFamily ha) ∧
      (∀ b : Bool, e (MvPolynomial.X b) = initialForm (parameterFamily ha b)) ∧
      ∀ d : ℕ,
        e '' (MvPolynomial.homogeneousSubmodule Bool (k R) d :
          Set (MvPolynomial Bool (k R))) = ringPiece (maximalIdeal R) d := by
  have hreg : regularLocalValue R := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  exact (graded_isomorphism R Bool (parameterFamily ha) hreg (minimal_parameterFamily hR ha)).2

/-- An ideal with maximal radical has a positive finite order in dimension two. -/
theorem exists_order (hR : ringKrullDim R = 2) (I : Ideal R)
    (hI : I.radical = maximalIdeal R) : ∃ d, 0 < d ∧ HasOrder R I d := by
  classical
  obtain ⟨a, ha⟩ := parameters_exist hR
  have hne : I ≠ ⊥ := by
    intro hbot
    have hdom := regularLocal_isDomain R
    have hz : (maximalIdeal R : Ideal R) = ⊥ := by
      rw [← hI, hbot, Ideal.radical_bot_of_isReduced]
    have hmem : a false ∈ (⊥ : Ideal R) := hz ▸ parameter_mem ha false
    exact parameter_ne_zero hR ha false (Ideal.mem_bot.mp hmem)
  have hsome : ∃ n : ℕ, ¬ I ≤ maximalIdeal R ^ n := by
    by_contra! hn
    have hle : I ≤ ⨅ n : ℕ, maximalIdeal R ^ n := le_iInf hn
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hle
    exact hne (le_bot_iff.mp hle)
  have hfirst := Nat.find_spec hsome
  have hle : I ≤ maximalIdeal R ^ 1 := by
    simpa using I.le_radical.trans_eq hI
  have htwo : 2 ≤ Nat.find hsome := by
    by_contra! h
    interval_cases n : Nat.find hsome
    · simp_all
    · exact hfirst hle
  let d := Nat.find hsome - 1
  have hd : d + 1 = Nat.find hsome := by dsimp [d]; omega
  refine ⟨d, by omega, ?_, hd.symm ▸ hfirst⟩
  by_contra hn
  have hlt : d < Nat.find hsome := by omega
  exact Nat.find_min hsome hlt hn

end InitialForms

section ChartTransport

variable {R S : Type u} [CommRing R] [CommRing S]

private def awayCongr (e : R ≃+* S) (x : R) :
    Localization.Away x ≃+* Localization.Away (e x) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x)
    (T := Submonoid.powers (e x)) _ _ e (Submonoid.map_powers e.toMonoidHom x)

private theorem awayCongr_scalar (e : R ≃+* S) (x r : R) :
    awayCongr e x (algebraMap R (Localization.Away x) r) =
      algebraMap S (Localization.Away (e x)) (e r) :=
  IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.Away x)
    (Q := Localization.Away (e x)) (M := Submonoid.powers x)
    (T := Submonoid.powers (e x)) (Submonoid.map_powers e.toMonoidHom x) r

private theorem awayCongr_fraction (e : R ≃+* S) (x r : R) :
    awayCongr e x (IsLocalization.mk' (Localization.Away x) r
      (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)) =
    IsLocalization.mk' (Localization.Away (e x)) (e r)
      (⟨e x, Submonoid.mem_powers (e x)⟩ : Submonoid.powers (e x)) :=
  IsLocalization.ringEquivOfRingEquiv_mk' (S := Localization.Away x)
    (Q := Localization.Away (e x)) (M := Submonoid.powers x)
    (T := Submonoid.powers (e x)) (Submonoid.map_powers e.toMonoidHom x) r
    (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)

private theorem chartAlgebra_map_eq (e : R ≃+* S) (I : Ideal R) (x : R) :
    (chartAlgebra I x).toSubring.map (awayCongr e x).toRingHom =
      (chartAlgebra (I.map e) (e x)).toSubring := by
  let l := awayCongr e x
  rw [chartAlgebra, chartAlgebra, Algebra.adjoin_eq_ring_closure, Algebra.adjoin_eq_ring_closure,
    RingHom.map_closure, Set.image_union]
  congr 2
  · ext z
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨e r, awayCongr_scalar e x r |>.symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨r, rfl⟩ := e.surjective s
      exact ⟨_, ⟨r, rfl⟩, awayCongr_scalar e x r⟩
  · ext z
    have hs (s : S) : s ∈ I.map e ↔ e.symm s ∈ I := by
      simp
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨⟨e r, Ideal.mem_map_of_mem e r.property⟩, (awayCongr_fraction e x r).symm⟩
    · rintro ⟨s, rfl⟩
      let r : I := ⟨e.symm s, (hs s).mp s.property⟩
      refine ⟨_, ⟨r, rfl⟩, ?_⟩
      simpa [r] using awayCongr_fraction e x r

private def chartAlgebraCongr (e : R ≃+* S) (I : Ideal R) (x : R) :
    chartAlgebra I x ≃+* chartAlgebra (I.map e) (e x) :=
  ((chartAlgebra I x).toSubring.equivMapOfInjective (awayCongr e x).toRingHom
    (awayCongr e x).injective).trans (RingEquiv.subringCongr (chartAlgebra_map_eq e I x))

private theorem chartAlgebraCongr_scalar (e : R ≃+* S) (I : Ideal R) (x r : R) :
    chartAlgebraCongr e I x (algebraMap R (chartAlgebra I x) r) =
      algebraMap S (chartAlgebra (I.map e) (e x)) (e r) :=
  Subtype.ext (awayCongr_scalar e x r)

private theorem chartAlgebraCongr_val (e : R ≃+* S) (I : Ideal R) (x : R)
    (z : chartAlgebra I x) :
    (chartAlgebraCongr e I x z : Localization.Away (e x)) =
      awayCongr e x (z : Localization.Away x) := rfl

end ChartTransport

section SchemeCharts

open Opposite TopologicalSpace HomogeneousLocalization
open _root_.SchemeFoundations.BlowupOfIdeal (imageIdealSections chart_imageIdeal charts)
open private polynomial_affineTerm irrelevant_le_generatorSpan range_chartImmersion chartImmersion_open
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal

private theorem affine_image_ideal {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) (f : R →+* S) :
    (imageIdeal (Specs.SchemeFoundations.ClosedSubschemes.affineIdeal (CommRingCat.of R) I)
      (Spec.map (CommRingCat.ofHom f))).ideal ⟨⊤, isAffineOpen_top _⟩ =
      (I.map f).map (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom := by
  let X := Spec (CommRingCat.of R)
  let Y := Spec (CommRingCat.of S)
  let F := Spec.map (CommRingCat.ofHom f)
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : Y.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have h : V.1 ≤ F ⁻¹ᵁ U.1 := by simp [U, V]
  rw [imageIdealSections _ F U V h]
  simp only [Specs.SchemeFoundations.ClosedSubschemes.affineIdeal,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  change ((I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).map
    ((X.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op).hom)).map
      (F.appLE ⊤ ⊤ h).hom = _
  rw [show homOfLE (le_top (a := (⊤ : X.Opens))) = 𝟙 _ from rfl,
    op_id]
  simp only [Ideal.map_map]
  change I.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ F.appTop).hom =
    I.map ((CommRingCat.ofHom f) ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv).hom
  rw [Scheme.ΓSpecIso_inv_naturality]

private theorem chart_cover_span {X : Scheme.{u}} {I : X.IdealSheafData}
    (M : ReesModel I) (U : X.affineOpens) (r : Bool → I.ideal U)
    (hr : Ideal.span (Set.range fun b => (r b : Γ(X, U))) = I.ideal U) :
    (HomogeneousIdeal.irrelevant (M.algebra.grading U.1)).toIdeal ≤
      Ideal.span (Set.range fun b => (M.generator U (r b) : M.algebra.ring U.1)) := by
  refine (irrelevant_le_generatorSpan M U).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨z, rfl⟩
  have hz : z.val ∈ Ideal.span {(r false : Γ(X, U)), (r true : Γ(X, U))} := by
    have hpair := range_parameters (fun b => (r b : Γ(X, U))) false
    change Set.range (fun b => (r b : Γ(X, U))) = {(r false : Γ(X, U)), (r true : Γ(X, U))} at hpair
    rw [← hpair, hr]
    exact z.property
  obtain ⟨c, d, h⟩ := Ideal.mem_span_pair.mp hz
  let f : M.algebra.ring U.1 := M.generator U (r false)
  let g : M.algebra.ring U.1 := M.generator U (r true)
  have he : (M.generator U z : M.algebra.ring U.1) =
      algebraMap Γ(X, U) _ c * f + algebraMap Γ(X, U) _ d * g := by
    apply M.injective U.1
    rw [map_add, map_mul, map_mul]
    simp only [f, g, AlgHom.commutes, polynomial_affineTerm, Polynomial.algebraMap_apply,
      Polynomial.C_mul_monomial, Algebra.algebraMap_self, RingHom.id_apply, ← map_add, h]
  change (M.generator U z : M.algebra.ring U.1) ∈ _
  rw [he]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨false, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨true, rfl⟩))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The two charts arise by choosing the parameter generators in the Rees charts
over the top affine open of the base. -/
private theorem normalizedPointCharts (ha : IsParameterPair A a) :
    ∃ C : PointCharts A a, ∀ b, C.immersion b ⁻¹ᵁ C.opens (!b) =
      PrimeSpectrum.basicOpen (C.ratio b) := by
  let U : (base A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let σ : A ≃+* Γ(base A, U.1) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv
  have hcenter : (center A).ideal U = (maximalIdeal A).map σ := by
    simp [center, Specs.SchemeFoundations.ClosedSubschemes.affineIdeal, U]
    rfl
  let r (b : Bool) : (center A).ideal U :=
    ⟨σ (a b), hcenter.symm ▸ Ideal.mem_map_of_mem σ (parameter_mem ha b)⟩
  have hr : Ideal.span (Set.range fun b => (r b : Γ(base A, U.1))) = (center A).ideal U := by
    change Ideal.span (Set.range (σ ∘ a)) = (center A).ideal U
    rw [hcenter, ← ha, Ideal.map_span, Set.range_comp]
  obtain ⟨M, G, e, he, hj, _⟩ := charts (base A) (center A)
  have hcast (b : Bool) : (chartAlgebra ((maximalIdeal A).map σ) (σ (a b))).toSubring =
      (chartAlgebra ((center A).ideal U) (σ (a b))).toSubring :=
    congrArg (fun J => (chartAlgebra J (σ (a b))).toSubring) hcenter.symm
  let s (b : Bool) : B A a b ≃+* chartAlgebra ((center A).ideal U) (r b).val :=
    (chartAlgebraCongr σ (maximalIdeal A) (a b)).trans (RingEquiv.subringCongr (hcast b))
  have hs (b : Bool) (c : A) : s b (algebraMap A (B A a b) c) =
      algebraMap Γ(base A, U.1) (chartAlgebra ((center A).ideal U) (r b).val) (σ c) :=
    Subtype.ext (awayCongr_scalar σ (a b) c)
  let m (b : Bool) := CommRingCat.ofHom (s b).symm.toRingHom
  have hm (b : Bool) : IsIso (m b) :=
    (ConcreteCategory.isIso_iff_bijective (m b)).mpr (s b).symm.bijective
  let j (b : Bool) : Spec (CommRingCat.of (B A a b)) ⟶ Z A :=
    Spec.map (m b) ≫ chartImmersion M U (r b) (e U (r b)) ≫ G.ι.app U
  have hi (b : Bool) : IsOpenImmersion (j b) := by
    have := (hj U (r b)).1
    have : IsIso (Spec.map (m b)) := inferInstance
    exact IsOpenImmersion.comp _ _
  have hover (b : Bool) : j b ≫ π A =
      Spec.map (CommRingCat.ofHom (algebraMap A (B A a b))) := by
    rw [show j b ≫ π A = Spec.map (m b) ≫
      (chartImmersion M U (r b) (e U (r b)) ≫ G.ι.app U) ≫ π A by
        simp only [j, Category.assoc], (hj U (r b)).2]
    change Spec.map (m b) ≫ Spec.map _ ≫
      (isAffineOpen_top (base A)).fromSpec = _
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change (s b).symm (algebraMap Γ(base A, U.1) _ (σ c)) = _
    rw [← hs, RingEquiv.symm_apply_apply]
    rfl
  have hcover : ∀ z : Z A, ∃ b, z ∈ Set.range (j b) := by
    intro z
    have hU : IsIso U.1.ι := inferInstanceAs (IsIso (base A).topIso.hom)
    have hG : IsIso (G.ι.app U) := (G.isPullback U).isIso_snd_of_isIso
    obtain ⟨v, hv⟩ := (G.ι.app U).homeomorph.surjective z
    have hcov := Proj.iSup_basicOpen_eq_top (M.algebra.grading U.1)
      (fun b : Bool => (M.generator U (r b) : M.algebra.ring U.1)) (chart_cover_span M U r hr)
    have hv' : v ∈ (⨆ b : Bool, Proj.basicOpen (M.algebra.grading U.1)
        (M.generator U (r b) : M.algebra.ring U.1)) := by rw [hcov]; trivial
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hv'
    have hmem : v ∈ Set.range (chartImmersion M U (r b) (e U (r b))) := by
      rw [range_chartImmersion]
      exact hb
    obtain ⟨w, hw⟩ := hmem
    have : IsIso (Spec.map (m b)) := inferInstance
    obtain ⟨q, hq⟩ := (Spec.map (m b)).homeomorph.surjective w
    change (G.ι.app U) v = z at hv
    change (Spec.map (m b)) q = w at hq
    have hz : G.ι.app U ((chartImmersion M U (r b) (e U (r b))) ((Spec.map (m b)) q)) = z := by
      rw [hq, hw]
      exact hv
    exact ⟨b, q, hz⟩
  have hex (b : Bool) : (imageIdeal (exceptionalIdeal A) (j b)).ideal
      ⟨⊤, isAffineOpen_top _⟩ = (Ideal.span {equation A a b}).map
        (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv.hom := by
    change (((center A).comap (π A)).comap (j b)).ideal _ = _
    rw [← Scheme.IdealSheafData.comap_comp, hover]
    change (imageIdeal (center A) _).ideal _ = _
    rw [center, affine_image_ideal]
    apply congrArg (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv.hom)
    exact (chart_imageIdeal (maximalIdeal A) ⟨a b, parameter_mem ha b⟩).1

  let C : PointCharts A a := ⟨j, hi, hcover, hover, chartVariable ha, chartVariable_val ha, hex⟩
  refine ⟨C, ?_⟩
  intro b
  have hG : IsOpenImmersion (G.ι.app U) :=
    MorphismProperty.of_isPullback (G.isPullback U) inferInstance
  have hci (c : Bool) : IsOpenImmersion (chartImmersion M U (r c) (e U (r c))) :=
    chartImmersion_open M U (r c) (e U (r c))
  let grade := M.algebra.grading U.1
  let := M.algebra.graded U.1
  let f (c : Bool) : M.algebra.ring U.1 := M.generator U (r c)
  have hf (c : Bool) : f c ∈ grade 1 := (M.generator U (r c)).property
  have hR (c : Bool) : (j c).opensRange = G.ι.app U ''ᵁ Proj.basicOpen grade (f c) := by
    have : IsIso (Spec.map (m c)) := inferInstance
    dsimp only [j]
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp]
    congr 1
    exact TopologicalSpace.Opens.ext (range_chartImmersion M U (r c) (e U (r c)))
  change j b ⁻¹ᵁ (j (!b)).opensRange = PrimeSpectrum.basicOpen (chartVariable ha b)
  rw [hR, show j b = Spec.map (m b) ≫ chartImmersion M U (r b) (e U (r b)) ≫ G.ι.app U from rfl,
    Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]
  let n := CommRingCat.ofHom (e U (r b)).toRingEquiv.toRingHom
  change Spec.map (m b) ⁻¹ᵁ Spec.map n ⁻¹ᵁ
    Proj.awayι grade (f b) (hf b) Nat.one_pos ⁻¹ᵁ Proj.basicOpen grade (f (!b)) = _
  rw [Proj.awayι_preimage_basicOpen (𝒜 := grade) (hf b) Nat.one_pos (hf (!b)) Nat.one_pos,
    show (Spec.map n) ⁻¹ᵁ PrimeSpectrum.basicOpen (Away.isLocalizationElem (hf b) (hf (!b))) =
      PrimeSpectrum.basicOpen (n (Away.isLocalizationElem (hf b) (hf (!b)))) from rfl]
  suffices h : (s b).symm (n (Away.isLocalizationElem (hf b) (hf (!b)))) = chartVariable ha b by
    exact congrArg PrimeSpectrum.basicOpen h
  apply (s b).injective
  rw [RingEquiv.apply_symm_apply]
  apply Subtype.ext
  have heval := he U (r b) 1 ⟨(r (!b)).val, by simpa only [pow_one] using (r (!b)).property⟩
  have hfrac : Away.isLocalizationElem (hf b) (hf (!b)) =
      Away.mk grade (hf b) 1 (M.affineTerm U 1
        ⟨(r (!b)).val, by simpa only [pow_one] using (r (!b)).property⟩) (by simp) := by
    simp [Away.isLocalizationElem, f]
  change (e U (r b) (Away.isLocalizationElem (hf b) (hf (!b))) :
    Localization.Away (r b).val) = _
  rw [hfrac, heval]
  change IsLocalization.mk' (Localization.Away (σ (a b))) (σ (a (!b)))
    (Submonoid.pow (σ (a b)) 1) = awayCongr σ (a b) (parameterRatio A a b)
  have hpow : Submonoid.pow (σ (a b)) 1 = ⟨σ (a b), Submonoid.mem_powers _⟩ :=
    Subtype.ext (pow_one _)
  rw [hpow]
  exact (awayCongr_fraction σ (a b) (a (!b))).symm

/-- The two normalized affine charts cover the fixed Rees blowup. -/
theorem actualPointCharts (ha : IsParameterPair A a) : Nonempty (PointCharts A a) :=
  ⟨(normalizedPointCharts ha).choose⟩

end SchemeCharts

section ChartRegularity

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

theorem chart_noetherian {a : Bool → R} (ha : IsParameterPair R a) (b : Bool) :
    IsNoetherianRing (B R a b) :=
  isNoetherianRing_of_surjective (Polynomial R) _ (aeval (chartVariable ha b)).toRingHom
    (chart_aeval_surjective ha b)

theorem chart_domain (hR : ringKrullDim R = 2) {a : Bool → R}
    (ha : IsParameterPair R a) (b : Bool) : IsDomain (B R a b) := by
  have := regularLocal_isDomain R
  have := Localization.Away.isDomain (parameter_ne_zero hR ha b)
  exact inferInstance

private theorem chart_equation_ne_zero (hR : ringKrullDim R = 2) {a : Bool → R}
    (ha : IsParameterPair R a) (b : Bool) : equation R a b ≠ 0 := by
  have := regularLocal_isDomain R
  have hinj : Function.Injective (algebraMap R (Localization.Away (a b))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
      (parameter_ne_zero hR ha b))
  intro hz
  have he : algebraMap R (Localization.Away (a b)) (a b) = 0 := congrArg Subtype.val hz
  exact parameter_ne_zero hR ha b (hinj (he.trans (map_zero _).symm))

private theorem spanFinrank_pair_le {S : Type u} [CommRing S] (x y : S) :
    (Ideal.span {x, y}).spanFinrank ≤ 2 := by
  apply (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton y).insert x)).trans
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- Primes of an affine point chart on the exceptional divisor have regular
local rings. The generic prime has height one, and all the others height two. -/
theorem exceptional_chart_prime (hR : ringKrullDim R = 2) {a : Bool → R}
    (ha : IsParameterPair R a) (b : Bool) (p : Ideal (B R a b)) [p.IsPrime]
    (hp : equation R a b ∈ p) :
    IsRegularLocalRing (Localization.AtPrime p) ∧
      p.height = if p = Ideal.span {equation R a b} then 1 else 2 := by
  classical
  let S := B R a b
  let x := equation R a b
  let Q : Ideal S := Ideal.span {x}
  have hS : IsNoetherianRing S := chart_noetherian ha b
  have hD : IsDomain S := chart_domain hR ha b
  obtain ⟨e, _, _⟩ := chartReduction hR ha b
  let q : S →+* Polynomial (k R) := e.toRingHom.comp (Ideal.Quotient.mk Q)
  have hsur : Function.Surjective q := e.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q = Q := by
    rw [show RingHom.ker q = RingHom.ker (Ideal.Quotient.mk Q) from
      RingHom.ker_comp_of_injective _ e.injective, Ideal.mk_ker]
  have hQ : Q.IsPrime := hker ▸ RingHom.ker_isPrime q
  have hle : Q ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr hp
  have hx : x ∈ nonZeroDivisors S :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (chart_equation_ne_zero hR ha b)
  have hheight : Q.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hx
    (fun hu => hQ.ne_top ((Ideal.span_singleton_eq_top.mpr hu)))
  have hloc : (maximalIdeal (Localization.AtPrime p)) = p.map (algebraMap S _) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)).symm
  have hdim : ringKrullDim (Localization.AtPrime p) = (p.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
  by_cases hpeq : p = Q
  · have hgen : (maximalIdeal (Localization.AtPrime p)).spanFinrank ≤ 1 := by
      rw [hloc, congrArg (fun J : Ideal S =>
        (J.map (algebraMap S (Localization.AtPrime p))).spanFinrank) hpeq]
      have hm := Ideal.spanFinrank_map_le_of_fg (algebraMap S (Localization.AtPrime p))
        (I := Q) (IsNoetherian.noetherian Q)
      apply hm.trans
      simpa [Q] using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)
    have hd : p.height = 1 := hpeq ▸ hheight
    refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, ?_⟩
    · rw [hdim, hd]
      exact_mod_cast hgen
    · change p.height = if p = Q then 1 else 2
      rw [ite_eq_left hpeq, hd]
  · have hlt : Q < p := lt_of_le_of_ne hle (Ne.symm hpeq)
    have hlo : 2 ≤ p.height := by
      have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rwa [hheight, show (1 : ℕ∞) + 1 = 2 by rfl] at hh
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (p.map q)
    obtain ⟨z, hz⟩ := hsur g
    let J : Ideal S := Ideal.span {x, z}
    have hJle : Q ≤ J := Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))
    have hQx : q x = 0 := by
      change x ∈ RingHom.ker q
      rw [hker]
      exact Ideal.subset_span (Set.mem_singleton x)
    have hJmap : J.map q = p.map q := by
      rw [hg, show J = Ideal.span {x, z} from rfl, Ideal.map_span]
      simp [hQx, hz]
    have hpre (K : Ideal S) (hK : Q ≤ K) : (K.map q).comap q = K := by
      rw [Ideal.comap_map_of_surjective q hsur, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr hK]
    have hpgen : p = J := (hpre p hle).symm.trans ((congrArg (Ideal.comap q) hJmap).symm.trans
      (hpre J hJle))
    have hgen : p.spanFinrank ≤ 2 := hpgen.symm ▸ spanFinrank_pair_le x z
    have hhi : p.height ≤ 2 := (Ideal.height_le_spanFinrank p Ideal.IsPrime.ne_top').trans
      (by exact_mod_cast hgen)
    have hd : p.height = 2 := le_antisymm hhi hlo
    have hgen' : (maximalIdeal (Localization.AtPrime p)).spanFinrank ≤ 2 := by
      rw [hloc]
      exact (Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian p)).trans hgen
    refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, ?_⟩
    · rw [hdim, hd]
      exact_mod_cast hgen'
    · change p.height = if p = Q then 1 else 2
      rw [ite_eq_right hpeq, hd]

end ChartRegularity
section IdealDivision

open Opposite TopologicalSpace
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)

private theorem map_colon_singleton {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I : Ideal R) (x : R) :
    (I.colon {x}).map (algebraMap R S) = (I.map (algebraMap R S)).colon {algebraMap R S x} := by
  ext z
  obtain ⟨y, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
    IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_map_algebraMap_iff M,
    IsLocalization.mk'_mem_map_algebraMap_iff M]
  simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  simp [mul_left_comm, mul_comm]

private theorem colon_insert {R : Type u} [CommRing R] (I : Ideal R) (x : R) (s : Set R) :
    I.colon (insert x s) = I.colon {x} ⊓ I.colon s := by
  ext r
  simp [Submodule.mem_colon]

private theorem map_colon_of_fg {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I J : Ideal R) (hJ : J.FG) :
    (I.colon (J : Set R)).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon (J.map (algebraMap R S) : Set S) := by
  classical
  obtain ⟨s, rfl⟩ := hJ
  rw [Ideal.colon_span, Ideal.map_span, Ideal.colon_span]
  induction s using Finset.induction_on with
  | empty =>
    simp [Submodule.colon_empty, Ideal.map_top]
  | insert a s h ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, colon_insert, colon_insert,
      IsLocalization.map_inf M, map_colon_singleton M, ih]

/-- The ideal quotient by an ideal sheaf on a locally Noetherian scheme,
formed by the ordinary ideal quotients on affine opens. -/
def idealQuotient {X : Scheme.{u}} [IsLocallyNoetherian X] (I J : X.IdealSheafData) :
    X.IdealSheafData where
  ideal U := (I.ideal U).colon (J.ideal U : Set Γ(X, U))
  map_ideal_basicOpen U f := by
    have hno := IsLocallyNoetherian.component_noetherian U
    let := U.2.isLocalization_basicOpen f
    rw [← I.map_ideal_basicOpen, ← J.map_ideal_basicOpen]
    exact map_colon_of_fg (Submonoid.powers f) _ _ (IsNoetherian.noetherian _)

theorem le_idealQuotient_iff {X : Scheme.{u}} [IsLocallyNoetherian X] {I J K : X.IdealSheafData} :
    K ≤ idealQuotient I J ↔ J * K ≤ I := by
  constructor
  · intro h U
    apply Ideal.mul_le.mpr
    intro x hx y hy
    exact mul_comm y x ▸ (Submodule.mem_colon.mp (h U hy) x hx)
  · intro h U y hy
    apply Submodule.mem_colon.mpr
    intro x hx
    change y * x ∈ I.ideal U
    rw [mul_comm]
    exact h U (Ideal.mul_mem_mul hx hy)

theorem weakTransform_eq_idealQuotient {A : Type u} [CommRing A] [IsLocalRing A]
    [IsLocallyNoetherian (Z A)] (I : Ideal A) (d : ℕ) :
    weakTransform A I d = idealQuotient (extendedIdeal A I) (exceptionalIdeal A ^ d) := by
  apply le_antisymm
  · exact iSup_le fun K => le_idealQuotient_iff.mpr K.property
  · exact le_iSup (fun K : {K : (Z A).IdealSheafData //
       exceptionalIdeal A ^ d * K ≤ extendedIdeal A I} => K.val)
      ⟨_, le_idealQuotient_iff.mp le_rfl⟩

private theorem ideal_le_on_cover {X : Scheme.{u}} {ι : Type*}
    (U : ι → X.affineOpens) (hU : (⨆ i, (U i : X.Opens)) = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i, I.ideal (U i) ≤ J.ideal (U i)) : I ≤ J := by
  intro V
  apply of_affine_open_cover (P := fun W => I.ideal W ≤ J.ideal W) U hU V
  · intro W f hW
    rw [← I.map_ideal_basicOpen, ← J.map_ideal_basicOpen]
    exact Ideal.map_mono hW
  · intro W s hspan hs x hx
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hspan
    intro f
    let := W.2.isLocalization_basicOpen f.val
    have hf : algebraMap Γ(X, W) Γ(X, X.basicOpen f.val) x ∈
        (J.ideal W).map (algebraMap Γ(X, W) Γ(X, X.basicOpen f.val)) := by
      rw [show algebraMap Γ(X, W) Γ(X, X.basicOpen f.val) =
          (X.presheaf.map (homOfLE (X.basicOpen_le f.val)).op).hom from rfl,
        J.map_ideal_basicOpen]
      apply hs f
      rw [← I.map_ideal_basicOpen]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨m, ⟨n, rfl⟩, hm⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers f.val) _ _ _).mp hf
    exact ⟨n, hm⟩
  · exact h

/-- Division of a contained ideal by a locally principal Cartier factor
recovers the contained ideal upon multiplication. -/
theorem idealQuotient_mul_eq {X : Scheme.{u}} [IsLocallyNoetherian X]
    {I J : X.IdealSheafData} (hIJ : I ≤ J) (hJ : IsEffectiveCartier J) :
    J * idealQuotient I J = I := by
  refine (le_idealQuotient_iff.mp le_rfl).antisymm ?_
  choose U hx f _hf hn using hJ
  have hU : (⨆ x : X, (U x : X.Opens)) = ⊤ :=
    eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  apply ideal_le_on_cover U hU
  intro x r hr
  have hmem : r ∈ Ideal.span {f x} := hn x ▸ hIJ (U x) hr
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  change f x * s ∈ (J.ideal (U x)) * ((I.ideal (U x)).colon (J.ideal (U x) : Set _))
  rw [hn x]
  refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
  apply Ideal.mem_colon_span_singleton.mpr
  rw [mul_comm s (f x)]
  exact hr

end IdealDivision
section ExceptionalFiber

open Specs.SchemeFoundations.ClosedSubschemes (affineIdeal quotientImmersion)
open _root_.SchemeFoundations.ClosedSubschemes (affine_quotient)

private def closedSchemeIso {X T : Scheme.{u}} (f : T ⟶ X) [IsClosedImmersion f]
    {I : X.IdealSheafData} (h : f.ker = I) : T ≅ I.subscheme :=
  asIso f.toImage ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme h)

private theorem closedSchemeIso_hom_ι {X T : Scheme.{u}} (f : T ⟶ X) [IsClosedImmersion f]
    {I : X.IdealSheafData} (h : f.ker = I) :
    (closedSchemeIso f h).hom ≫ I.subschemeι = f := by
  subst I
  simp [closedSchemeIso]

/-- The exceptional subscheme is the scheme-theoretic fiber over the residue field. -/
theorem exceptionalFiber (A : Type u) [CommRing A] [IsLocalRing A] :
    ∃ e : E A ⟶ residueBase A, IsPullback (eι A) e (π A) (residueι A) := by
  have h := affine_quotient (CommRingCat.of A) (maximalIdeal A)
  have hclosed : IsClosedImmersion (residueι A) := h.1
  have hc : (residueι A).ker = center A := h.2.2.1
  let d := closedSchemeIso (residueι A) hc
  let e : E A ≅ pullback (π A) (center A).subschemeι := (center A).comapIso (π A)
  have hd : d.hom ≫ (center A).subschemeι = residueι A := closedSchemeIso_hom_ι _ hc
  have hdi : d.inv ≫ residueι A = (center A).subschemeι := by rw [← hd, Iso.inv_hom_id_assoc]
  let p : E A ⟶ residueBase A := e.hom ≫ pullback.snd _ _ ≫ d.inv
  refine ⟨p, (IsPullback.of_hasPullback (π A) (center A).subschemeι).of_iso
    e.symm (Iso.refl _) d.symm (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · change pullback.fst (π A) (center A).subschemeι = e.inv ≫ eι A
    exact ((center A).comapIso_inv_subschemeι (π A)).symm
  · change pullback.snd (π A) (center A).subschemeι ≫ d.inv = e.inv ≫ p
    dsimp only [p]
    rw [Iso.inv_hom_id_assoc]
  · simp
  · simpa using hdi.symm

/-- Restrict the exceptional fiber to one of the actual blowup charts. -/
theorem quotientPointChart (C : PointCharts A a) (b : Bool) :
    ∃ j : Spec (CommRingCat.of (quotientChart A a b)) ⟶ E A,
      IsPullback (quotientImmersion (CommRingCat.of (B A a b))
        (Ideal.span {equation A a b})) j (C.immersion b) (eι A) ∧
      ∃ _ : IsOpenImmersion j, j.opensRange = eι A ⁻¹ᵁ C.opens b := by
  let R := CommRingCat.of (B A a b)
  let J : Ideal R := Ideal.span {equation A a b}
  let i := quotientImmersion R J
  let f := C.immersion b
  let I := exceptionalIdeal A
  have h := affine_quotient R J
  have hi : IsClosedImmersion i := h.1
  have hf : IsOpenImmersion f := C.isOpen b
  have hI : i.ker = I.comap f := by
    rw [show i.ker = affineIdeal R J from h.2.2.1]
    apply Scheme.IdealSheafData.ext_of_isAffine
    simpa [affineIdeal, R, J, f, I, imageIdeal] using (C.exceptional b).symm
  let d := closedSchemeIso i hI
  let e := I.comapIso f
  let j : Spec (CommRingCat.of (quotientChart A a b)) ⟶ E A :=
    d.hom ≫ e.hom ≫ pullback.snd _ _
  have hfst : (d ≪≫ e).hom ≫ pullback.fst f I.subschemeι = i := by
    change (d.hom ≫ e.hom) ≫ pullback.fst f I.subschemeι = i
    rw [Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst,
      closedSchemeIso_hom_ι]
  have hj : IsPullback i j f (eι A) := by
    apply (IsPullback.of_hasPullback f I.subschemeι).of_iso' (d ≪≫ e)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa using hfst
    · simp [j]
    · simp
    · rfl
  have hij : IsOpenImmersion j := by dsimp [j]; infer_instance
  refine ⟨j, hj, hij, ?_⟩
  dsimp only [j]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Hom.opensRange_pullbackSnd]

end ExceptionalFiber

section LocalSurface

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TopologicalSpace
open Specs.SchemeFoundations.ClosedSubschemes (affineIdeal quotientImmersion)
open _root_.SchemeFoundations.BlowupUniversalProperty (offCenter)
open _root_.SchemeFoundations.ClosedSubschemes (affine_quotient)

private def pointCover (C : PointCharts A a) : (Z A).OpenCover where
  I₀ := Bool
  X b := Spec (CommRingCat.of (B A a b))
  f := C.immersion
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨C.cover, C.isOpen⟩

theorem pointBlowup_noetherian {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {a : Bool → A} (ha : IsParameterPair A a) (C : PointCharts A a) : IsNoetherian (Z A) := by
  have : Finite (pointCover C).I₀ := inferInstanceAs (Finite Bool)
  have (b : (pointCover C).I₀) : IsAffine ((pointCover C).X b) := by
    change IsAffine (Spec (CommRingCat.of (B A a b)))
    infer_instance
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := pointCover C)).mpr
  intro b
  change IsNoetherianRing Γ(Spec (CommRingCat.of (B A a b)), ⊤)
  let := chart_noetherian ha b
  exact isNoetherianRing_of_ringEquiv (B A a b)
    (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).symm.commRingCatIsoToRingEquiv

private theorem affineIdeal_support {R : Type u} [CommRing R] (J : Ideal R) :
    ((affineIdeal (CommRingCat.of R) J).support : Set (Spec (CommRingCat.of R))) =
      PrimeSpectrum.zeroLocus (J : Set R) := by
  obtain ⟨h, hr, hk, _⟩ := affine_quotient (CommRingCat.of R) J
  rw [← hk, Scheme.Hom.support_ker, hr]
  exact (PrimeSpectrum.isClosed_zeroLocus _).closure_eq

theorem mem_exceptional_chart_iff (C : PointCharts A a) (b : Bool)
    (x : Spec (CommRingCat.of (B A a b))) :
    C.immersion b x ∈ (exceptionalIdeal A).support ↔ equation A a b ∈ x.asIdeal := by
  let S := CommRingCat.of (B A a b)
  let J : Ideal S := Ideal.span {equation A a b}
  have hi : (exceptionalIdeal A).comap (C.immersion b) = affineIdeal S J := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    simpa [affineIdeal, S, J, imageIdeal] using C.exceptional b
  have hs := congrArg (fun I : (Spec S).IdealSheafData => (I.support : Set (Spec S))) hi
  rw [Scheme.IdealSheafData.support_comap, affineIdeal_support] at hs
  change x ∈ (C.immersion b) ⁻¹' ((exceptionalIdeal A).support : Set (Z A)) ↔ _
  change (C.immersion b) ⁻¹' ((exceptionalIdeal A).support : Set (Z A)) =
    PrimeSpectrum.zeroLocus (J : Set S) at hs
  rw [hs]
  exact (PrimeSpectrum.mem_zeroLocus x _).trans (Ideal.span_singleton_le_iff_mem _)

private def spec_chart_stalk {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (j : Spec (CommRingCat.of S) ⟶ Y) [IsOpenImmersion j]
    (z : PrimeSpectrum S) :
    Localization.AtPrime z.asIdeal ≃+* Y.presheaf.stalk (j z) := by
  letI := StructureSheaf.stalkAlgebra S z
  exact (StructureSheaf.stalkIso S z).toRingEquiv.trans
    (asIso (j.stalkMap z)).symm.commRingCatIsoToRingEquiv

private def offCenter_stalkIso (z : Z A) (hz : z ∉ (exceptionalIdeal A).support) :
    ((base A).presheaf.stalk (π A z)) ≃+* ((Z A).presheaf.stalk z) := by
  let U := (center A).support.compl
  have hU : IsIso ((π A) ∣_ U) := offCenter (base A) (center A)
  have hzU : z ∈ (π A) ⁻¹ᵁ U := by
    rw [exceptionalIdeal, imageIdeal, Scheme.IdealSheafData.support_comap] at hz
    exact hz
  let e := morphismRestrictStalkMap (π A) U ⟨z, hzU⟩
  have hπ : IsIso ((π A).stalkMap z) := by
    have hcomp : IsIso (e.hom.left ≫ (π A).stalkMap z) := by
      have hc := e.hom.w
      change e.hom.left ≫ (π A).stalkMap z = _ at hc
      rw [hc]
      change IsIso (((π A) ∣_ U).stalkMap ⟨z, hzU⟩ ≫ e.hom.right)
      infer_instance
    exact IsIso.of_isIso_comp_left e.hom.left _
  exact (asIso ((π A).stalkMap z)).commRingCatIsoToRingEquiv

private theorem pointBlowup_integral {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hd : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a) (C : PointCharts A a) :
    IsIntegral (Z A) := by
  have hA : IsDomain A := regularLocal_isDomain A
  have hB (b : Bool) : IsDomain (B A a b) := chart_domain hd ha b
  let O := (center A).support.compl
  have hO : IsIso ((π A) ∣_ O) := offCenter (base A) (center A)
  let g (b : Bool) : Z A := C.immersion b (⊥ : PrimeSpectrum (B A a b))
  have hinj (b : Bool) : Function.Injective (algebraMap A (B A a b)) := by
    intro r s h
    exact IsLocalization.injective (Localization.Away (a b))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (parameter_ne_zero hd ha b))
      (congrArg Subtype.val h)
  have hg (b : Bool) : π A (g b) = (⊥ : PrimeSpectrum A) := by
    change (C.immersion b ≫ π A) (⊥ : PrimeSpectrum (B A a b)) = _
    rw [C.over b]
    change PrimeSpectrum.comap (algebraMap A (B A a b)) ⊥ = ⊥
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ (hinj b)
  have hne : a false ≠ 0 := parameter_ne_zero hd ha false
  have hout : (⊥ : PrimeSpectrum A) ∈ O := by
    change (⊥ : PrimeSpectrum A) ∉ ((center A).support : Set (base A))
    rw [center, affineIdeal_support]
    intro h
    have h := (PrimeSpectrum.mem_zeroLocus (⊥ : PrimeSpectrum A) _).mp h
    exact hne (Ideal.mem_bot.mp (h (parameter_mem ha false)))
  let z (b : Bool) : ((π A) ⁻¹ᵁ O).toScheme :=
    ⟨g b, show π A (g b) ∈ O by rw [hg]; exact hout⟩
  have heq (b : Bool) : g b = g false := by
    change (z b).val = (z false).val
    apply congrArg Subtype.val
    apply ((π A) ∣_ O).homeomorph.injective
    apply Subtype.ext
    change ((π A ∣_ O) (z b)).val = ((π A ∣_ O) (z false)).val
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
    exact (hg b).trans (hg false).symm
  have onlyGeneric : IsGenericPoint (g false) (Set.univ : Set (Z A)) := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨b, w, rfl⟩ := C.cover z
    rw [← heq b]
    change C.immersion b w ∈ closure {C.immersion b (⊥ : PrimeSpectrum (B A a b))}
    have hspec : (⊥ : PrimeSpectrum (B A a b)) ⤳ (w : PrimeSpectrum (B A a b)) :=
      (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
    exact specializes_iff_mem_closure.mp (hspec.map (C.immersion b).continuous)
  have : IrreducibleSpace (Z A) :=
    { isPreirreducible_univ := onlyGeneric.isIrreducible.2
      toNonempty := ⟨g false⟩ }
  have : ∀ b, IsReduced ((pointCover C).X b) := fun b => by
    change IsReduced (Spec (CommRingCat.of (B A a b)))
    infer_instance
  have := IsReduced.of_openCover (Z A) (pointCover C)
  exact isIntegral_of_irreducibleSpace_of_isReduced (Z A)

private theorem dim_eq_iSup_stalk (Y : Scheme.{u}) :
    topologicalKrullDim Y = ⨆ z : Y, ringKrullDim (Y.presheaf.stalk z) := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints
    (α := Y)), Order.krullDim_eq_iSup_coheight]
  simp only [ringKrullDim_stalk_eq_coheight]

theorem localSurface : LocalSurfaceStatement.{u} := by
  intro A _ _ hd
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C⟩ := actualPointCharts ha
  have : IsDomain A := regularLocal_isDomain A
  have hloc (z : Z A) : IsRegularLocalRing ((Z A).presheaf.stalk z) ∧
      ringKrullDim ((Z A).presheaf.stalk z) ≤ 2 := by
    by_cases hz : z ∈ (exceptionalIdeal A).support
    · obtain ⟨b, w, rfl⟩ := C.cover z
      have hw := (mem_exceptional_chart_iff C b w).mp hz
      let w' : PrimeSpectrum (B A a b) := w
      obtain ⟨hr, hh⟩ := exceptional_chart_prime hd ha b w'.asIdeal hw
      let e := spec_chart_stalk (C.immersion b) w'
      refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
      rw [← ringKrullDim_eq_of_ringEquiv e,
        IsLocalization.AtPrime.ringKrullDim_eq_height w'.asIdeal (Localization.AtPrime w'.asIdeal),
        hh]
      split <;> norm_num
    · let e := offCenter_stalkIso z hz
      let w : PrimeSpectrum A := π A z
      let := StructureSheaf.stalkAlgebra A w
      let L := StructureSheaf.stalkIso A w
      have hr : IsRegularLocalRing (Localization.AtPrime w.asIdeal) :=
        AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime A w.asIdeal
      refine ⟨IsRegularLocalRing.of_ringEquiv (L.toRingEquiv.trans e), ?_⟩
      rw [← ringKrullDim_eq_of_ringEquiv (L.toRingEquiv.trans e),
        IsLocalization.AtPrime.ringKrullDim_eq_height w.asIdeal (Localization.AtPrime w.asIdeal),
        ← hd]
      exact Ideal.height_le_ringKrullDim_of_isPrime
  refine ⟨pointBlowup_integral hd ha C, pointBlowup_noetherian ha C, fun z => (hloc z).1, ?_⟩
  rw [dim_eq_iSup_stalk]
  refine le_antisymm (iSup_le fun z => (hloc z).2) ?_
  obtain ⟨e, _, he⟩ := chartReduction hd ha false
  let q := e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {equation A a false}))
  let p := (Ideal.span {Polynomial.X}).comap q
  have hp : p.IsPrime :=
    ((Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X).comap q
  have hmem : equation A a false ∈ p := by
    change q (equation A a false) ∈ Ideal.span {Polynomial.X}
    have hz : q (equation A a false) = 0 := by
      dsimp [q]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
    rw [hz]
    exact zero_mem _
  have hneq : p ≠ Ideal.span {equation A a false} := by
    intro h
    have ht : chartVariable ha false ∈ p := by
      change q (chartVariable ha false) ∈ Ideal.span {Polynomial.X}
      rw [show q (chartVariable ha false) = Polynomial.X from he]
      exact Ideal.mem_span_singleton_self _
    have ht' := Ideal.Quotient.eq_zero_iff_mem.mpr (h ▸ ht)
    have hz : q (chartVariable ha false) = 0 := by dsimp [q]; rw [ht', map_zero]
    exact Polynomial.X_ne_zero (he.symm.trans hz)
  let w : Spec (CommRingCat.of (B A a false)) := ⟨p, hp⟩
  have hdim := (exceptional_chart_prime hd ha false p hmem).2
  rw [ite_eq_right hneq] at hdim
  have hstalk : ringKrullDim ((Z A).presheaf.stalk (C.immersion false w)) = 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv (spec_chart_stalk (C.immersion false) w),
      IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
    rw [hdim]
    rfl
  exact hstalk.symm.le.trans (le_iSup (fun z : Z A => ringKrullDim ((Z A).presheaf.stalk z)) (C.immersion false w))

end LocalSurface

section CoordinateOverlap

open Opposite TopologicalSpace
open Specs.SchemeFoundations.ProjTwistingLine (restrictRing)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem restrictRing_restrictRing {Y : Scheme.{u}} {U V W : Y.Opens}
    (h : U ≤ V) (k : V ≤ W) (r : Γ(Y, W)) :
    restrictRing h (restrictRing k r) = restrictRing (h.trans k) r := by
  unfold restrictRing
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem pull_centerSections_chart (C : PointCharts A a) (b : Bool) (r : A) :
    (C.immersion b).appTop (centerSections A _ (π A) r) =
      (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv (algebraMap A (B A a b) r) := by
  let f := CommRingCat.ofHom (algebraMap A (B A a b))
  change (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (π A).appTop) ≫
    (C.immersion b).appTop) r = _
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, C.over b, ← Scheme.ΓSpecIso_inv_naturality f]
  rfl

private theorem coordinate_mul_section (ha : IsParameterPair A a) (C : PointCharts A a)
    (b : Bool) :
    C.coordinate b * restrictRing (show C.opens b ≤ ⊤ from le_top)
      (centerSections A _ (π A) (a b)) =
    restrictRing (show C.opens b ≤ ⊤ from le_top) (centerSections A _ (π A) (a (!b))) := by
  let j := C.immersion b
  let W := j ''ᵁ ⊤
  let h : C.opens b ≤ W := le_of_eq j.image_top_eq_opensRange.symm
  have hp (r : A) :
      restrictRing (show W ≤ ⊤ from le_top) (centerSections A _ (π A) r) =
        (j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv
          (algebraMap A (B A a b) r)) := by
    rw [← pull_centerSections_chart C b]
    have hh := j.appLE_appIso_inv (U := ⊤) (V := ⊤) (by simp)
    exact (congrArg (fun g : Γ(Z A, ⊤) ⟶ Γ(Z A, W) =>
      g (centerSections A _ (π A) r)) hh).symm
  have ht : C.ratio b = chartVariable ha b := Subtype.ext (C.ratio_val b)
  have heq := chart_equation_mul_variable ha b
  have hW := congrArg (fun r : B A a b =>
    (j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv r)) heq
  simp only [map_mul] at hW
  change (j.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (equation A a b)) *
    (j.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (chartVariable ha b)) =
    (j.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (algebraMap A (B A a b) (a (!b)))) at hW
  rw [← ht, show equation A a b = algebraMap A (B A a b) (a b) from rfl,
    ← hp, ← hp, mul_comm] at hW
  have hz := congrArg (restrictRing h) hW
  change _ = _ at hz
  rw [show restrictRing h ((j.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (C.ratio b)) *
      restrictRing (show W ≤ ⊤ from le_top) (centerSections A _ (π A) (a b))) =
      C.coordinate b * restrictRing h (restrictRing (show W ≤ ⊤ from le_top)
        (centerSections A _ (π A) (a b))) from map_mul _ _ _,
    restrictRing_restrictRing, restrictRing_restrictRing] at hz
  exact hz

private theorem chart_basicOpen_coordinate (C : PointCharts A a) (b : Bool) :
    (Z A).basicOpen (C.coordinate b) = C.immersion b ''ᵁ PrimeSpectrum.basicOpen (C.ratio b) := by
  unfold PointCharts.coordinate restrictRing
  rw [show (Z A).presheaf.map (homOfLE (le_of_eq
      (C.immersion b).image_top_eq_opensRange.symm)).op =
      (Z A).presheaf.map (eqToHom (C.immersion b).image_top_eq_opensRange.symm).op from rfl]
  simp only [Scheme.basicOpen_res_eq]
  rw [← Scheme.image_basicOpen, basicOpen_eq_of_affine]

theorem pointCharts : PointChartsStatement.{u} := by
  intro A _ _ hd a ha
  obtain ⟨C, hC⟩ := normalizedPointCharts ha
  refine ⟨C, fun b => ?_, fun b => ?_⟩
  · rw [chart_basicOpen_coordinate, ← hC b, Scheme.Hom.image_preimage_eq_opensRange_inf]
  · have hi : IsIntegral (Z A) := pointBlowup_integral hd ha C
    have hdom (c : Bool) : IsDomain (B A a c) := chart_domain hd ha c
    let W := C.opens b ⊓ C.opens (!b)
    have hn (c : Bool) : (C.opens c : Set (Z A)).Nonempty :=
      ⟨C.immersion c (⊥ : PrimeSpectrum (B A a c)), ⟨_, rfl⟩⟩
    have hW : Nonempty W := by
      obtain ⟨w, hw⟩ := nonempty_preirreducible_inter (C.opens b).2 (C.opens (!b)).2 (hn b) (hn (!b))
      exact ⟨⟨w, hw⟩⟩
    let x := restrictRing (show W ≤ ⊤ from le_top) (centerSections A _ (π A) (a b))
    let y := restrictRing (show W ≤ ⊤ from le_top) (centerSections A _ (π A) (a (!b)))
    let t := restrictRing (show W ≤ C.opens b from inf_le_left) (C.coordinate b)
    let s := restrictRing (show W ≤ C.opens (!b) from inf_le_right) (C.coordinate (!b))
    have hxg : centerSections A _ (π A) (a b) ≠ 0 := by
      intro hzx
      have hp := pull_centerSections_chart C b (a b)
      rw [hzx, map_zero] at hp
      exact chart_equation_ne_zero hd ha b
        (((ConcreteCategory.isIso_iff_bijective _).mp (inferInstance :
          IsIso (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv)).1
            (hp.symm.trans (map_zero _).symm))
    have hx : x ≠ 0 := by
      intro hzx
      apply hxg
      exact (map_injective_of_isIntegral (Z A) (homOfLE (show W ≤ ⊤ from le_top)))
        (hzx.trans (map_zero _).symm)
    have ht : t * x = y := by
      have h := congrArg (restrictRing (show W ≤ C.opens b from inf_le_left))
        (coordinate_mul_section ha C b)
      rw [show restrictRing (show W ≤ C.opens b from inf_le_left) _ = t *
        restrictRing (show W ≤ C.opens b from inf_le_left)
          (restrictRing (show C.opens b ≤ ⊤ from le_top)
            (centerSections A _ (π A) (a b))) from map_mul _ _ _,
        restrictRing_restrictRing, restrictRing_restrictRing] at h
      exact h
    have hs : s * y = x := by
      have h := congrArg (restrictRing (show W ≤ C.opens (!b) from inf_le_right))
        (coordinate_mul_section ha C (!b))
      rw [show restrictRing (show W ≤ C.opens (!b) from inf_le_right) _ = s *
        restrictRing (show W ≤ C.opens (!b) from inf_le_right)
          (restrictRing (show C.opens (!b) ≤ ⊤ from le_top)
            (centerSections A _ (π A) (a (!b)))) from map_mul _ _ _,
        restrictRing_restrictRing, restrictRing_restrictRing, Bool.not_not] at h
      exact h
    change t * s = 1
    apply mul_right_cancel₀ hx
    rw [mul_comm t s, mul_assoc, ht, hs, one_mul]

end CoordinateOverlap

section ChartInitialForm

open P103.RegularAssociatedGraded P103.Rees

variable {R : Type u} [CommRing R] [IsLocalRing R]

private theorem initialForm_pow (a : maximalIdeal R) (n : ℕ) :
    initialForm a ^ n =
      ringClass (maximalIdeal R) n ⟨a.val ^ n, (maximalIdeal R).pow_mem_pow a.prop n⟩ := by
  induction n with
  | zero =>
    simpa only [pow_zero, map_one] using (baseClass (maximalIdeal R) (1 : R))
  | succ n ih =>
    rw [pow_succ, ih, initialForm, ringClass_mul]
    congr 1
    exact Subtype.ext (pow_succ a.val n).symm

omit [IsLocalRing R] in
private theorem ringClass_mul_of_add (I : Ideal R) (i j n : ℕ) (h : i + j = n)
    (x : (I ^ i : Ideal R)) (y : (I ^ j : Ideal R)) (hxy : x.val * y.val ∈ I ^ n) :
    ringClass I i x * ringClass I j y = ringClass I n ⟨x.val * y.val, hxy⟩ := by
  subst n
  exact ringClass_mul I i j x y

private theorem chart_homogeneous_initial_form
    (a : Bool → maximalIdeal R)
    (g : MvPolynomial Bool (ResidueField R) ≃ₐ[ResidueField R]
      AssociatedRing (maximalIdeal R))
    (hg : ∀ b : Bool, g (MvPolynomial.X b) = initialForm (a b))
    (b : Bool) (d : ℕ) (c : Fin (d + 1) → R) (r : R)
    (hr : r ∈ maximalIdeal R ^ d)
    (hc : ∑ i : Fin (d + 1), c i * ((a b).val ^ (d - i.val) * (a (!b)).val ^ i.val) = r) :
    g (∑ i : Fin (d + 1),
      MvPolynomial.C (residue R (c i)) *
        (MvPolynomial.X b ^ (d - i.val) * MvPolynomial.X (!b) ^ i.val)) =
      ringClass (maximalIdeal R) d ⟨r, hr⟩ := by
  let m := maximalIdeal R
  let p (i : Fin (d + 1)) : (m ^ d : Ideal R) :=
    ⟨(a b).val ^ (d - i.val) * (a (!b)).val ^ i.val, by
      rw [show m ^ d = m ^ (d - i.val) * m ^ i.val by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]]
      exact Ideal.mul_mem_mul (m.pow_mem_pow (a b).prop _) (m.pow_mem_pow (a (!b)).prop _)⟩
  let w (i : Fin (d + 1)) : (m ^ d : Ideal R) :=
    ⟨c i * (p i).val, (m ^ d : Ideal R).mul_mem_left _ (p i).prop⟩
  have hw : ∑ i : Fin (d + 1), w i = ⟨r, hr⟩ := by
    apply Subtype.ext
    change (m ^ d : Ideal R).subtype (∑ i : Fin (d + 1), w i) = r
    rw [map_sum]
    exact hc
  rw [← hw, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_pow, hg, initialForm_pow]
  rw [ringClass_mul_of_add m _ _ d (Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)) _ _ (p i).prop]
  rw [← MvPolynomial.algebraMap_eq, g.commutes]
  change algebraMap (R ⧸ m) (AssociatedRing m) (Ideal.Quotient.mk m (c i)) * _ = _
  rw [baseClass]
  exact ringClass_mul_of_add m 0 d d (Nat.zero_add d) _ (p i) (w i).prop

end ChartInitialForm

section WeakChart

open P103.Rees

open scoped Pointwise

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

private def parameterMonomial (x y : R) (d : ℕ) (i : Fin (d + 1)) : R :=
  x ^ (d - i.val) * y ^ i.val

omit [IsRegularLocalRing R] in
private theorem span_pow_parameters (x y : R) (d : ℕ) :
    (Ideal.span {x, y}) ^ d ≤ Ideal.span (Set.range (parameterMonomial x y d)) := by
  induction d with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    apply top_le_iff.mpr
    apply (Ideal.eq_top_iff_one _).mpr
    exact Ideal.subset_span (Set.mem_range.mpr ⟨0, by simp [parameterMonomial]⟩)
  | succ d ih =>
    rw [pow_succ']
    refine (Ideal.mul_mono le_rfl ih).trans ?_
    rw [Ideal.span_mul_span]
    apply Ideal.span_mono
    rintro z ⟨v, hv, w, ⟨i, rfl⟩, rfl⟩
    have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · refine ⟨i.castSucc, ?_⟩
      have h : d + 1 - i.val = (d - i.val) + 1 := by omega
      simp [parameterMonomial, h, pow_succ', mul_assoc]
    · obtain rfl := Set.mem_singleton_iff.mp hv
      refine ⟨i.succ, ?_⟩
      simp [parameterMonomial, pow_succ', mul_left_comm]

/-- Dividing an element of exact order by the appropriate exceptional power
gives a nonzero polynomial on the reduced chart. -/
theorem chart_divided_initial_form {a : Bool → R}
    (hR : ringKrullDim R = 2) (ha : IsParameterPair R a) (b : Bool) (d : ℕ) {r : R}
    (hr : r ∈ maximalIdeal R ^ d) (hr' : r ∉ maximalIdeal R ^ (d + 1))
    (e : quotientChart R a b ≃+* Polynomial (k R))
    (hscalar : ∀ c : R, e (Ideal.Quotient.mk _ (algebraMap R (B R a b) c)) =
      Polynomial.C (residue R c))
    (ht : e (Ideal.Quotient.mk _ (chartVariable ha b)) = Polynomial.X) :
    ∃ z : B R a b, equation R a b ^ d * z = algebraMap R (B R a b) r ∧
      e (Ideal.Quotient.mk _ z) ≠ 0 := by
  classical
  have hspan := span_pow_parameters (a b) (a (!b)) d
  rw [span_parameters ha b] at hspan
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hspan hr)
  let S := B R a b
  let x := equation R a b
  let t := chartVariable ha b
  let z : S := ∑ i : Fin (d + 1), algebraMap R S (c i) * t ^ i.val
  have hpow (i : Fin (d + 1)) :
      x ^ d * t ^ i.val = algebraMap R S (parameterMonomial (a b) (a (!b)) d i) := by
    have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
    have he : (x * t) = algebraMap R S (a (!b)) := chart_equation_mul_variable ha b
    calc
      x ^ d * t ^ i.val = x ^ (d - i.val) * (x * t) ^ i.val := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
      _ = _ := by rw [he]; simp [parameterMonomial, x, equation]; rfl
  refine ⟨z, ?_, ?_⟩
  · change x ^ d * z = _
    dsimp only [z]
    rw [Finset.mul_sum, ← hc, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, hpow]
    rw [smul_eq_mul, map_mul]
  · intro hz
    have hred : (∑ i : Fin (d + 1), Polynomial.C (residue R (c i)) * Polynomial.X ^ i.val) = 0 := by
      let q : S →+* Polynomial (k R) := e.toRingHom.comp (Ideal.Quotient.mk _)
      change q z = 0 at hz
      have hq (c : R) : q (algebraMap R S c) = Polynomial.C (residue R c) := hscalar c
      have hqt : q t = Polynomial.X := ht
      simpa only [z, map_sum, map_mul, map_pow, hq, hqt] using hz
    have hcm (i : Fin (d + 1)) : residue R (c i) = 0 := by
      have hh := congrArg (fun p : Polynomial (k R) => p.coeff i.val) hred
      rw [finsetSum_coeff, Finset.sum_eq_single i] at hh
      · simpa only [C_mul_X_pow_eq_monomial, coeff_monomial, ite_true, eq_self, coeff_zero] using hh
      · intro j _ hji
        have hij : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [C_mul_X_pow_eq_monomial, coeff_monomial, hij]
      · simp
    obtain ⟨g, _, hg, _⟩ := parameter_initial_forms hR ha
    have hinitial := chart_homogeneous_initial_form (parameterFamily ha) g hg b d c r hr
      (by simpa only [parameterFamily, parameterMonomial, smul_eq_mul] using hc)
    have hzero : (∑ i : Fin (d + 1), MvPolynomial.C (residue R (c i)) *
        (MvPolynomial.X b ^ (d - i.val) * MvPolynomial.X (!b) ^ i.val)) = 0 := by
      simp [hcm]
    rw [hzero, map_zero] at hinitial
    exact hr' ((P103.Rees.ringClass_eq_zero_iff (maximalIdeal R) d ⟨r, hr⟩).mp hinitial.symm)

end WeakChart

section WeakIdeal

open TopologicalSpace
open Specs.SchemeFoundations.ClosedSubschemes (affineIdeal)
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open _root_.SchemeFoundations.BlowupUniversalProperty (exceptionalCartier)
open private imageIdeal_pow from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty

private theorem affineIdeal_mono {R : Type u} [CommRing R] :
    Monotone (affineIdeal (CommRingCat.of R)) := by
  intro I J hij
  apply Scheme.IdealSheafData.le_of_isAffine
  simpa [affineIdeal] using Ideal.map_mono
    (f := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) hij

private theorem affineIdeal_pow {R : Type u} [CommRing R] (I : Ideal R) (d : ℕ) :
    affineIdeal (CommRingCat.of R) (I ^ d) = (affineIdeal (CommRingCat.of R) I) ^ d := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [affineIdeal, Ideal.map_pow]

private theorem effectiveCartier_pow {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : IsEffectiveCartier J) (d : ℕ) : IsEffectiveCartier (J ^ d) := by
  intro z
  obtain ⟨U, hz, x, hx, he⟩ := h z
  refine ⟨U, hz, x ^ d, pow_mem hx _, ?_⟩
  change J.ideal U ^ d = _
  rw [he, Ideal.span_singleton_pow]

theorem weakTransform_multiplication {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsLocallyNoetherian (Z R)] (I : Ideal R) {d : ℕ} (hI : I ≤ maximalIdeal R ^ d) :
    exceptionalIdeal R ^ d * weakTransform R I d = extendedIdeal R I := by
  rw [weakTransform_eq_idealQuotient]
  apply idealQuotient_mul_eq
  · have h := affineIdeal_mono hI
    rw [affineIdeal_pow] at h
    have h' := Scheme.IdealSheafData.comap_mono (π R) h
    exact h'.trans (imageIdeal_pow (center R) (π R) d).le
  · exact effectiveCartier_pow (exceptionalCartier (base R) (center R)) d

theorem weakTransform_support_subset {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsLocallyNoetherian (Z R)] (I : Ideal R) {d : ℕ} (hR : I.radical = maximalIdeal R)
    (hI : I ≤ maximalIdeal R ^ d) :
    (weakTransform R I d).support ≤ (exceptionalIdeal R).support := by
  have hmul := weakTransform_multiplication I hI
  have hsup := congrArg Scheme.IdealSheafData.support hmul
  rw [Scheme.IdealSheafData.support_mul] at hsup
  refine le_sup_right.trans (le_of_eq hsup) |>.trans ?_
  change ((affineIdeal (CommRingCat.of R) I).comap (π R)).support ≤
    ((center R).comap (π R)).support
  have hs : (affineIdeal (CommRingCat.of R) I).support = (center R).support := by
    apply SetLike.coe_injective
    rw [affineIdeal_support, center, affineIdeal_support, ← hR, PrimeSpectrum.zeroLocus_radical]
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap, hs]

end WeakIdeal

section FiniteWeakSupport

open TopologicalSpace
open Specs.SchemeFoundations.ClosedSubschemes (affineIdeal)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def onChart {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (j : Spec (CommRingCat.of S) ⟶ Y) (I : Y.IdealSheafData) : Ideal S :=
  ((I.comap j).ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom

private theorem onChart_eq {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (j : Spec (CommRingCat.of S) ⟶ Y) [IsOpenImmersion j] (I : Y.IdealSheafData) :
    onChart j I = (I.ideal ⟨j ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion j⟩).map
      (((j.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom).hom) := by
  rw [onChart, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  let e := (j.appIso ⊤).commRingCatIsoToRingEquiv
  let U : Y.affineOpens := ⟨j ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion j⟩
  change ((I.ideal U).comap e.symm).map (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom = _
  rw [Ideal.comap_symm]
  change ((I.ideal U).map e.toRingHom).map (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom =
    (I.ideal U).map ((Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom.comp e.toRingHom)
  exact Ideal.map_map _ _

private theorem onChart_mul {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (j : Spec (CommRingCat.of S) ⟶ Y) [IsOpenImmersion j] (I J : Y.IdealSheafData) :
    onChart j (I * J) = onChart j I * onChart j J := by
  simp only [onChart_eq, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem onChart_pow {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (j : Spec (CommRingCat.of S) ⟶ Y) [IsOpenImmersion j] (I : Y.IdealSheafData) (d : ℕ) :
    onChart j (I ^ d) = onChart j I ^ d := by
  simp only [onChart_eq, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Ideal.map_pow]

private theorem onChart_affineIdeal {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (j : Spec (CommRingCat.of S) ⟶ Y) (I : Y.IdealSheafData) :
    I.comap j = affineIdeal (CommRingCat.of S) (onChart j I) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [affineIdeal, onChart, Ideal.map_map]
  change _ = Ideal.map (((Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫
    (Scheme.ΓSpecIso (CommRingCat.of S)).inv).hom) _
  rw [Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

private theorem onChart_exceptional (C : PointCharts A a) (b : Bool) :
    onChart (C.immersion b) (exceptionalIdeal A) = Ideal.span {equation A a b} := by
  unfold onChart
  rw [← show imageIdeal (exceptionalIdeal A) (C.immersion b) =
      (exceptionalIdeal A).comap (C.immersion b) from rfl, C.exceptional]
  rw [Ideal.map_map]
  change Ideal.map (((Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv ≫
    (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).hom).hom) _ = _
  rw [Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]

private theorem onChart_extended (C : PointCharts A a) (b : Bool) (I : Ideal A) :
    onChart (C.immersion b) (extendedIdeal A I) = I.map (algebraMap A (B A a b)) := by
  unfold onChart extendedIdeal
  change Ideal.map _ ((((affineIdeal (CommRingCat.of A) I).comap (π A)).comap (C.immersion b)).ideal _) = _
  rw [← Scheme.IdealSheafData.comap_comp, C.over b]
  change ((imageIdeal (affineIdeal (CommRingCat.of A) I)
    (Spec.map (CommRingCat.ofHom (algebraMap A (B A a b))))).ideal
    ⟨⊤, isAffineOpen_top _⟩).map _ = _
  rw [affine_image_ideal]
  rw [Ideal.map_map]
  change Ideal.map (((Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv ≫
    (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).hom).hom) _ = _
  rw [Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]

private theorem finite_zeroLocus_of_ne_bot {S : Type u} [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [Ring.KrullDimLE 1 S] {I : Ideal S} (hI : I ≠ ⊥) :
    (PrimeSpectrum.zeroLocus (I : Set S)).Finite := by
  apply Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal)
  · refine (I.finite_minimalPrimes_of_isNoetherianRing S).subset ?_
    rintro p ⟨z, hz, rfl⟩
    have hle := (PrimeSpectrum.mem_zeroLocus z _).mp hz
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le hle
    have hq' : q.IsPrime := hq.isPrime
    have hqne : q ≠ ⊥ := fun hh => hI (le_bot_iff.mp (hh ▸ hq.le))
    have hqmax : q.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot hq' hqne
    exact (hqmax.eq_of_le z.isPrime.ne_top hqle) ▸ hq
  · intro z _ w _ h
    exact PrimeSpectrum.ext h

/-- On each affine chart, the weak transform has finite closed support. -/
private theorem finite_weak_chart {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsLocallyNoetherian (Z R)] (hd : ringKrullDim R = 2) {a : Bool → R}
    (ha : IsParameterPair R a) (C : PointCharts R a) (b : Bool)
    (I : Ideal R) {d : ℕ} (ho : HasOrder R I d) (hI : I.radical = maximalIdeal R) :
    let L := onChart (C.immersion b) (weakTransform R I d)
    (PrimeSpectrum.zeroLocus (L : Set (B R a b))).Finite ∧
      ∀ w ∈ PrimeSpectrum.zeroLocus (L : Set (B R a b)),
        IsClosed ({w} : Set (PrimeSpectrum (B R a b))) := by
  let K := weakTransform R I d
  let L := onChart (C.immersion b) K
  change (PrimeSpectrum.zeroLocus (L : Set (B R a b))).Finite ∧ _
  have hout := weakTransform_support_subset I hI ho.1
  have hmul := congrArg (onChart (C.immersion b)) (weakTransform_multiplication I ho.1)
  rw [onChart_mul, onChart_pow, onChart_exceptional, Ideal.span_singleton_pow,
    onChart_extended] at hmul
  change Ideal.span {equation R a b ^ d} * L = I.map (algebraMap R (B R a b)) at hmul
  obtain ⟨r, hr, hrd⟩ := Set.not_subset.mp ho.2
  obtain ⟨e, he, et⟩ := chartReduction hd ha b
  obtain ⟨z, hz, hzn⟩ := chart_divided_initial_form hd ha b d (ho.1 hr) hrd e he et
  let S := B R a b
  let x := equation R a b
  let q : S →+* Polynomial (k R) := e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {x}))
  have hq : Function.Surjective q := e.surjective.comp Ideal.Quotient.mk_surjective
  have hqker : RingHom.ker q = Ideal.span {x} := by
    rw [show RingHom.ker q = RingHom.ker (Ideal.Quotient.mk (Ideal.span {x})) from
      RingHom.ker_comp_of_injective _ e.injective, Ideal.mk_ker]
  have hzL : z ∈ L := by
    have hm : x ^ d * z ∈ Ideal.span {x ^ d} * L := by
      rw [hmul, hz]
      exact Ideal.mem_map_of_mem _ hr
    obtain ⟨z', hz', heq⟩ := Ideal.mem_span_singleton_mul.mp hm
    have := chart_domain hd ha b
    exact (mul_left_cancel₀ (pow_ne_zero _ (chart_equation_ne_zero hd ha b)) heq) ▸ hz'
  have hQnz : L.map q ≠ ⊥ := by
    intro hh
    exact hzn (Ideal.mem_bot.mp (hh ▸ Ideal.mem_map_of_mem q hzL))
  have hqimage : ∀ w ∈ PrimeSpectrum.zeroLocus (L : Set S),
      ∃ w' : PrimeSpectrum (Polynomial (k R)),
        w' ∈ PrimeSpectrum.zeroLocus (L.map q : Set _) ∧ PrimeSpectrum.comap q w' = w := by
    intro w hw
    have hs : (C.immersion b) w ∈ K.support := by
      have h := hw
      rw [← affineIdeal_support, ← onChart_affineIdeal (C.immersion b) K,
        Scheme.IdealSheafData.support_comap] at h
      exact h
    have hx : x ∈ w.asIdeal := (mem_exceptional_chart_iff C b w).mp (hout hs)
    have hwQ : w ∈ Set.range (PrimeSpectrum.comap q) := by
      rw [range_comap_of_surjective _ _ hq, hqker]
      exact (PrimeSpectrum.mem_zeroLocus w _).mpr
        ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    obtain ⟨w', rfl⟩ := hwQ
    exact ⟨w', (PrimeSpectrum.mem_zeroLocus _ _).mpr
      (Ideal.map_le_iff_le_comap.mpr ((PrimeSpectrum.mem_zeroLocus _ _).mp hw)), rfl⟩
  refine ⟨((finite_zeroLocus_of_ne_bot hQnz).image (PrimeSpectrum.comap q)).subset hqimage, ?_⟩
  intro w hw
  obtain ⟨w', hw', rfl⟩ := hqimage w hw
  apply PrimeSpectrum.comap_singleton_isClosed_of_surjective _ q hq
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  exact Ideal.IsPrime.isMaximal_of_ne_bot w'.isPrime fun h =>
    hQnz (le_bot_iff.mp (h ▸ (PrimeSpectrum.mem_zeroLocus w' _).mp hw'))

theorem weakTransform : WeakTransformStatement.{u} := by
  intro R _ _ hd I _ hI
  refine ⟨exists_order hd I hI, ?_⟩
  intro d _ ho
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C⟩ := actualPointCharts ha
  have hN := pointBlowup_noetherian ha C
  let K := Specs.SchemeFoundations.BlowingUpRegularSurfacePoints.weakTransform R I d
  have hcharts (b : Bool) := finite_weak_chart hd ha C b I ho hI
  have hmem (b : Bool) (w : Spec (CommRingCat.of (B R a b))) :
      C.immersion b w ∈ K.support ↔
        w ∈ PrimeSpectrum.zeroLocus (onChart (C.immersion b) K : Set (B R a b)) := by
    rw [← affineIdeal_support, ← onChart_affineIdeal,
      Scheme.IdealSheafData.support_comap]
    rfl
  refine ⟨weakTransform_multiplication I ho.1, ?_, ?_⟩
  · refine (Set.finite_iUnion (fun b : Bool => ((hcharts b).1).image (C.immersion b))).subset ?_
    intro z hz
    obtain ⟨b, w, rfl⟩ := C.cover z
    exact Set.mem_iUnion.mpr ⟨b, w, (hmem b w).mp hz, rfl⟩
  · intro z hz
    refine ⟨weakTransform_support_subset I hI ho.1 hz, ?_⟩
    refine (closure_eq_iff_isClosed).mp (Set.Subset.antisymm ?_ subset_closure)
    intro v hZv
    have hsv : z ⤳ v := specializes_iff_mem_closure.mpr hZv
    obtain ⟨b, w, rfl⟩ := C.cover v
    have hv : C.immersion b w ∈ C.opens b := ⟨w, rfl⟩
    obtain ⟨u, rfl⟩ : z ∈ C.opens b := hsv.mem_open (C.opens b).isOpen hv
    have huw : u ⤳ w := (C.immersion b).isOpenEmbedding.isInducing.specializes_iff.mp hsv
    have hcl := (hcharts b).2 u ((hmem b u).mp hz)
    have hm : w ∈ ({u} : Set (Spec (CommRingCat.of (B R a b)))) :=
      huw.mem_closed hcl (Set.mem_singleton _)
    exact congrArg (C.immersion b) (Set.mem_singleton_iff.mp hm)

end FiniteWeakSupport

section ReducedCharts

open Specs.SchemeFoundations.ClosedSubschemes (quotientImmersion)
open TopologicalSpace

/-- The base changed Rees chart, expressed as the standard affine line over
the residue field, with its coordinate given by the parameter ratio. -/
theorem reducedPointChart {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {a : Bool → R} (ha : IsParameterPair R a)
    (C : PointCharts R a) (b : Bool) :
    ∃ (e : quotientChart R a b ≃+* Polynomial (k R))
      (j : Spec (CommRingCat.of (Polynomial (k R))) ⟶ E R),
      (∀ r : R, e (Ideal.Quotient.mk _ (algebraMap R (B R a b) r)) =
        Polynomial.C (residue R r)) ∧
      e (Ideal.Quotient.mk _ (C.ratio b)) = Polynomial.X ∧
      j ≫ eι R = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        quotientImmersion (CommRingCat.of (B R a b)) (Ideal.span {equation R a b}) ≫ C.immersion b ∧
      ∃ _ : IsOpenImmersion j, j.opensRange = eι R ⁻¹ᵁ C.opens b := by
  obtain ⟨e, hr, ht⟩ := chartReduction hd ha b
  obtain ⟨j, hp, hj, hrange⟩ := quotientPointChart C b
  let f : CommRingCat.of (quotientChart R a b) ⟶ CommRingCat.of (Polynomial (k R)) :=
    CommRingCat.ofHom e.toRingHom
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso (Spec.map f) := inferInstance
  have hratio : C.ratio b = chartVariable ha b := Subtype.ext (C.ratio_val b)
  refine ⟨e, Spec.map f ≫ j, hr, hratio.symm ▸ ht, ?_, inferInstance, ?_⟩
  · rw [Category.assoc, ← hp.w]
  · exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans hrange

end ReducedCharts

section IdentifyReducedCharts

open TopologicalSpace Opposite
open Specs.SchemeFoundations.ClosedSubschemes (quotientImmersion)
open Specs.SchemeFoundations.ProjTwistingLine (restrictRing)
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open _root_.SchemeFoundations.BlowupUniversalProperty (universalProperty)
open _root_.SchemeFoundations.ClosedSubschemes (affine_quotient)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pointCharts_unique {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {a : Bool → R} (ha : IsParameterPair R a)
    (C D : PointCharts R a) : C = D := by
  have hmap (b : Bool) : C.immersion b = D.immersion b := by
    let f := Spec.map (CommRingCat.ofHom (algebraMap R (B R a b)))
    let T := CommRingCat.of (B R a b)
    let r := (Scheme.ΓSpecIso T).inv (equation R a b)
    have h : IsEffectiveCartier (imageIdeal (center R) f) := by
      intro z
      have hs : (imageIdeal (center R) f).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r} := by
        have hf : C.immersion b ≫ π R = f := C.over b
        rw [← hf, imageIdeal, Scheme.IdealSheafData.comap_comp]
        change (imageIdeal (exceptionalIdeal R) (C.immersion b)).ideal
          ⟨⊤, isAffineOpen_top _⟩ = _
        rw [C.exceptional b, Ideal.map_span, Set.image_singleton]
      have hdom := chart_domain hd ha b
      have hΓ : IsDomain Γ(Spec T, ⊤) :=
        (Scheme.ΓSpecIso T).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
      refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, r, mem_nonZeroDivisors_iff_ne_zero.mpr ?_, hs⟩
      intro hz
      exact chart_equation_ne_zero hd ha b
        ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso T).inv).1
          (hz.trans (map_zero _).symm))
    obtain ⟨g, _, hg⟩ := universalProperty (center R) f h
    exact (hg _ (C.over b)).trans (hg _ (D.over b)).symm
  have hratio (b : Bool) : C.ratio b = D.ratio b :=
    Subtype.ext ((C.ratio_val b).trans (D.ratio_val b).symm)
  have hm := funext hmap
  have hr := funext hratio
  cases C; cases D
  cases hm; cases hr
  rfl

private theorem pointCharts_overlap {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {a : Bool → R} (ha : IsParameterPair R a) (C : PointCharts R a) :
    (∀ b, (Z R).basicOpen (C.coordinate b) = C.opens b ⊓ C.opens (!b)) ∧
      (∀ b, restrictRing (W := C.opens b) (V := C.opens b ⊓ C.opens (!b)) inf_le_left
        (C.coordinate b) *
        restrictRing (W := C.opens (!b)) (V := C.opens b ⊓ C.opens (!b)) inf_le_right
          (C.coordinate (!b)) = 1) := by
  obtain ⟨D, hD⟩ := pointCharts R hd a ha
  exact (pointCharts_unique hd ha D C) ▸ hD

private theorem pull_ΓSpec (S T : CommRingCat.{u}) (f : S ⟶ T) (x : S) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso S).inv x) =
      (Scheme.ΓSpecIso T).inv (f x) :=
  congrArg (fun g : S ⟶ Γ(Spec T, ⊤) => g x) (Scheme.ΓSpecIso_inv_naturality f).symm

private theorem chartCoordinate_appLE (C : PointCharts A a) (b : Bool) :
    ∀ h : ⊤ ≤ C.immersion b ⁻¹ᵁ C.opens b,
    (C.immersion b).appLE (C.opens b) ⊤ h (C.coordinate b) =
      (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv (C.ratio b) := by
  intro h
  let f := C.immersion b
  let U := f ''ᵁ (⊤ : (Spec (CommRingCat.of (B A a b))).Opens)
  let e := f.image_top_eq_opensRange
  let c := (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv (C.ratio b)
  have ht : ⊤ ≤ f ⁻¹ᵁ U := by rw [f.preimage_image_eq]
  have hmap :
      (Z A).presheaf.map (homOfLE e.symm.le).op ≫ f.appLE (C.opens b) ⊤ h =
        f.appLE U ⊤ ht := f.map_appLE h _
  have hx :
      (f.appIso ⊤).inv ≫ f.appLE U ⊤ ht =
        𝟙 (Γ(Spec (CommRingCat.of (B A a b)), ⊤)) := by
    rw [f.appIso_inv_appLE ht]
    exact (Spec (CommRingCat.of (B A a b))).presheaf.map_id _
  apply Eq.trans ?_ (congrArg (fun m : Γ(Spec (CommRingCat.of (B A a b)), ⊤) ⟶ _ =>
    m c) hx)
  change ((f.appIso ⊤).inv ≫ (Z A).presheaf.map (homOfLE e.symm.le).op ≫
    f.appLE (C.opens b) ⊤ h) c = _
  rw [hmap]

private theorem appLE_congr_morphism {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  cases h
  rfl

private theorem reducedChart_coordinate
    (C : PointCharts A a) (b : Bool) (e : quotientChart A a b ≃+* Polynomial (k A))
    (j : Spec (CommRingCat.of (Polynomial (k A))) ⟶ E A)
    (h : j ≫ eι A = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      quotientImmersion (CommRingCat.of (B A a b)) (Ideal.span {equation A a b}) ≫ C.immersion b)
    (he : e (Ideal.Quotient.mk _ (C.ratio b)) = Polynomial.X)
    (hU : ⊤ ≤ j ⁻¹ᵁ eι A ⁻¹ᵁ C.opens b) :
    j.appLE _ ⊤ hU ((eι A).app (C.opens b) (C.coordinate b)) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (k A)))).inv Polynomial.X := by
  let q := CommRingCat.ofHom (e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {equation A a b})))
  have ht : ⊤ ≤ C.immersion b ⁻¹ᵁ C.opens b := fun z _ => ⟨z, rfl⟩
  have H := h
  rw [← Spec.map_comp_assoc] at H
  change j ≫ eι A = Spec.map q ≫ C.immersion b at H
  have hr : ((Spec.map q) ≫ C.immersion b).appLE (C.opens b) ⊤ (by
      rw [Scheme.Hom.comp_preimage, eq_top_iff.mpr ht, Scheme.Hom.preimage_top])
      (C.coordinate b) =
    (Spec.map q).appTop ((C.immersion b).appLE (C.opens b) ⊤ ht (C.coordinate b)) := by
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map q) (C.immersion b) (C.opens b) ⊤ ⊤ ht (by simp)]
    rfl
  calc
    _ = (j ≫ eι A).appLE (C.opens b) ⊤ (by simpa only [Scheme.Hom.comp_preimage] using hU)
        (C.coordinate b) := by
      rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
    _ = _ := by
      rw [appLE_congr_morphism H _ _ _ (by simp),
        hr, chartCoordinate_appLE, pull_ΓSpec]
      exact congrArg (fun w : Polynomial (k A) =>
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (k A)))).inv w) he

private theorem reducedChart_over
    (C : PointCharts A a) (b : Bool) (e : quotientChart A a b ≃+* Polynomial (k A))
    (j : Spec (CommRingCat.of (Polynomial (k A))) ⟶ E A)
    (h : j ≫ eι A = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      quotientImmersion (CommRingCat.of (B A a b)) (Ideal.span {equation A a b}) ≫ C.immersion b)
    (he : ∀ r : A, e (Ideal.Quotient.mk _ (algebraMap A (B A a b) r)) =
      Polynomial.C (residue A r))
    (p : E A ⟶ residueBase A) (hp : IsPullback (eι A) p (π A) (residueι A)) :
    j ≫ p = Spec.map (CommRingCat.ofHom (Polynomial.C : k A →+* Polynomial (k A))) := by
  have hmono : Mono (residueι A) := by
    have := (affine_quotient (CommRingCat.of A) (maximalIdeal A)).1
    infer_instance
  apply (cancel_mono (residueι A)).mp
  rw [Category.assoc, ← hp.w, ← Category.assoc, h, Category.assoc, Category.assoc, C.over b,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext he

private theorem restrict_appLE_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Opens} {W : X.Opens} (h : W ≤ f ⁻¹ᵁ V) (i : V ≤ U) (r : Γ(Y, U)) :
    f.appLE V W h (restrictRing i r) =
      restrictRing (h.trans (f.preimage_mono i)) (f.app U r) := by
  unfold restrictRing
  change (Y.presheaf.map (homOfLE i).op ≫ f.appLE V W h) r = _
  rw [f.map_appLE]
  rfl

set_option maxHeartbeats 1000000 in
private theorem exceptionalWithCharts :
    ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A], ringKrullDim A = 2 →
    ∀ (a : Bool → A), IsParameterPair A a → ∀ (C : PointCharts A a)
    (P : Specs.SchemeFoundations.RelativeProjectiveSpace.StandardCharts (residueBase A) 1),
    ∃ D : ExceptionalComparison A C, D.projectiveCharts = P := by
  intro A _ _ hd a ha C P
  obtain ⟨p, hp⟩ := exceptionalFiber A
  choose e j heConst heRatio hjz hRest using fun b => reducedPointChart hd ha C b
  have hjOpen (b : Bool) : IsOpenImmersion (j b) := (hRest b).choose
  let U (b : Bool) := (j b).opensRange
  have hJ (b : Bool) : U b = eι A ⁻¹ᵁ C.opens b := (hRest b).choose_spec
  have hOver (b : Bool) : j b ≫ p =
      Spec.map (CommRingCat.ofHom (Polynomial.C : k A →+* Polynomial (k A))) :=
    reducedChart_over C b (e b) (j b) (hjz b) (heConst b) p hp
  have hCover (x : E A) : x ∈ Set.range (j false) ∨ x ∈ Set.range (j true) := by
    obtain ⟨b, hb⟩ := C.cover (eι A x)
    have hx : x ∈ U b := by rw [hJ]; exact hb
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  let t (b : Bool) : Γ(E A, U b) :=
    restrictRing (hJ b).le ((eι A).app (C.opens b) (C.coordinate b))
  have hCoord (b : Bool) (h : ⊤ ≤ j b ⁻¹ᵁ U b) :
      (j b).appLE (U b) ⊤ h (t b) =
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (k A)))).inv Polynomial.X := by
    have h' := h.trans ((j b).preimage_mono (hJ b).le)
    unfold t restrictRing
    change ((E A).presheaf.map (homOfLE (hJ b).le).op ≫ (j b).appLE (U b) ⊤ h)
      ((eι A).app (C.opens b) (C.coordinate b)) = _
    rw [Scheme.Hom.map_appLE]
    exact reducedChart_coordinate C b (e b) (j b) (hjz b) (heRatio b) h'
  have hBasic (b : Bool) : (E A).basicOpen (t b) = U false ⊓ U true := by
    unfold t restrictRing
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen, (pointCharts_overlap hd ha C).1,
      Scheme.Hom.preimage_inf, ← hJ, ← hJ, ← inf_assoc, inf_idem]
    cases b <;> simp only [Bool.not_false, Bool.not_true, inf_comm]
  have hOverlap (b : Bool) : j b ⁻¹ᵁ (U false ⊓ U true) =
      Specs.SchemeFoundations.GluedAffineLines.puncturedOpen (k A) := by
    have h : ⊤ ≤ j b ⁻¹ᵁ U b := by simp [U]
    calc
      _ = (Spec (CommRingCat.of (Polynomial (k A)))).basicOpen ((j b).appLE _ ⊤ h (t b)) := by
        rw [Scheme.basicOpen_appLE, top_inf_eq, hBasic]
      _ = _ := by rw [hCoord, basicOpen_eq_of_affine]
  have hReciprocal :
      restrictRing (show U false ⊓ U true ≤ U true from inf_le_right) (t true) *
      restrictRing (show U false ⊓ U true ≤ U false from inf_le_left) (t false) = 1 := by
    have hW : U false ⊓ U true ≤ eι A ⁻¹ᵁ (C.opens false ⊓ C.opens true) := by
      rw [Scheme.Hom.preimage_inf, ← hJ, ← hJ]
    have hr := (pointCharts_overlap hd ha C).2 false
    change restrictRing (show C.opens false ⊓ C.opens true ≤ C.opens false from inf_le_left)
        (C.coordinate false) *
      restrictRing (show C.opens false ⊓ C.opens true ≤ C.opens true from inf_le_right)
        (C.coordinate true) = 1 at hr
    have hh := congrArg (fun r => (eι A).appLE _ _ hW r) hr
    rw [map_mul, map_one, restrict_appLE_eq, restrict_appLE_eq] at hh
    unfold t
    rw [restrictRing_restrictRing, restrictRing_restrictRing, mul_comm]
    exact hh
  obtain ⟨eProjective, hIso, hProjective⟩ :=
    _root_.SchemeFoundations.ExceptionalProjectiveLineGluing.twoChartProjectiveLine
      (k A) (E A) p j hOver hCover hOverlap t (fun b => hCoord b _) hReciprocal P
  exact ⟨{
    projectiveCharts := P
    baseMap := p
    fiber := hp
    iso := eProjective
    «over» := hIso
    reduction := e
    reduction_const := heConst
    reduction_ratio := heRatio
    immersion := j
    immersion_z := hjz
    isOpen := hjOpen
    exceptionalOpen := hJ
    projectiveOpen := fun b => (hProjective b).1
    projectiveCoordinate := fun b => (hProjective b).2 _ }, rfl⟩

theorem exceptional : ExceptionalStatement.{u} := by
  intro A _ _ hd a ha C
  obtain ⟨P⟩ := _root_.SchemeFoundations.ExceptionalPointConormal.compatibleProjectiveLineCharts (k A)
  obtain ⟨D, _⟩ := exceptionalWithCharts A hd a ha C P.charts
  exact ⟨_root_.SchemeFoundations.BlowupUniversalProperty.exceptionalCartier (base A) (center A), ⟨D⟩⟩

end IdentifyReducedCharts

section ConormalAssembly

open TopologicalSpace Opposite
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)
open Specs.SchemeFoundations.ProjTwistingLine (restrictRing restrictModule)
open Specs.SchemeFoundations.ExceptionalPointConormal
  (CompatibleCharts IdealSheafCondition idealModule)
open _root_.SchemeFoundations.BlowupOfIdeal (imageIdealSections)
open _root_.SchemeFoundations.BlowupUniversalProperty (exceptionalCartier)
open _root_.SchemeFoundations.ExceptionalPointConormal
  (compatibleProjectiveLineCharts conormalFrameComparison idealPresheaf_isSheaf)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem chartRange_top_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {U : Y.Opens} (eq : f.opensRange = U) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    IsIso (f.appLE U ⊤ h) := by
  have e : f ''ᵁ (⊤ : X.Opens) = U := f.image_top_eq_opensRange.trans eq
  have hi : f.appLE U ⊤ h = Y.presheaf.map (eqToHom e).op ≫ (f.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom']
    exact (Scheme.Hom.map_appLE _ _ _).symm
  rw [hi]
  infer_instance

private theorem parameterSections_mem (ha : IsParameterPair A a) (b : Bool) :
    centerSections A _ (π A) (a b) ∈ idealSections (exceptionalIdeal A) ⊤ := by
  let T : (base A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hm : (Scheme.ΓSpecIso (CommRingCat.of A)).inv (a b) ∈ (center A).ideal T := by
    have heq : (center A).ideal T =
        (maximalIdeal A).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by
      simp [center, Specs.SchemeFoundations.ClosedSubschemes.affineIdeal, T]
    rw [heq]
    exact Ideal.mem_map_of_mem _ (parameter_mem ha b)
  simp only [idealSections, Ideal.mem_iInf, Ideal.mem_comap]
  intro V hV
  rw [show exceptionalIdeal A = imageIdeal (center A) (π A) from rfl,
    imageIdealSections (center A) (π A) T V (by simp [T])]
  exact Ideal.mem_map_of_mem _ hm

private theorem restrict_centerSections_generator (C : PointCharts A a) (b : Bool) :
    (exceptionalIdeal A).ideal ⟨C.opens b, isAffineOpen_opensRange (C.immersion b)⟩ =
      Ideal.span (Set.singleton (restrictRing (show C.opens b ≤ ⊤ from le_top)
        (centerSections A _ (π A) (a b)))) := by
  let j := C.immersion b
  let W : (Z A).affineOpens := ⟨C.opens b, isAffineOpen_opensRange j⟩
  let T : (Spec (CommRingCat.of (B A a b))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let q := restrictRing (show C.opens b ≤ ⊤ from le_top) (centerSections A _ (π A) (a b))
  let hj : ⊤ ≤ j ⁻¹ᵁ W.1 := fun z _ => ⟨z, rfl⟩
  let m := j.appLE W.1 ⊤ hj
  let : IsIso m := chartRange_top_isIso j rfl hj
  let e := (asIso m).commRingCatIsoToRingEquiv
  apply e.idealComapOrderIso.symm.injective
  change ((exceptionalIdeal A).ideal W).map m.hom = (Ideal.span {q}).map m.hom
  rw [← imageIdealSections (exceptionalIdeal A) j W T hj, C.exceptional,
    Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  apply congrArg (fun z => Ideal.span {z})
  have hh := pull_centerSections_chart C b (a b)
  change (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv
      (algebraMap A (B A a b) (a b)) = j.appLE W.1 ⊤ hj q
  rw [← hh]
  have hrestrict := j.map_appLE hj (homOfLE (show W.1 ≤ ⊤ from le_top)).op
  have happ : j.appLE (⊤ : (Z A).Opens) ⊤ (by simp) = j.appTop := j.appLE_eq_app
  exact (congrArg (fun f : Γ(Z A, ⊤) ⟶ Γ(Spec (CommRingCat.of (B A a b)), ⊤) =>
    f (centerSections A _ (π A) (a b))) (hrestrict.trans happ)).symm

private theorem comparison_chart_preimage (C : PointCharts A a) (D : ExceptionalComparison A C)
    (b : Bool) :
    D.iso.hom ⁻¹ᵁ D.projectiveCharts.opens (lineIndex b) = (eι A) ⁻¹ᵁ C.opens b := by
  rw [← D.projectiveOpen b, Scheme.Hom.opensRange_comp, D.iso.hom.preimage_image_eq,
    D.exceptionalOpen b]

private theorem comparison_chart_coordinate (C : PointCharts A a) (D : ExceptionalComparison A C)
    (b : Bool) :
    (eι A).app (C.opens b) (C.coordinate b) =
      D.iso.hom.appLE (D.projectiveCharts.opens (lineIndex b)) _
        (comparison_chart_preimage C D b).ge
        (D.projectiveCharts.coord (lineIndex b) (lineIndex (!b))) := by
  let j := D.immersion b
  let U := (eι A) ⁻¹ᵁ C.opens b
  let V := D.projectiveCharts.opens (lineIndex b)
  let h : U ≤ D.iso.hom ⁻¹ᵁ V := (comparison_chart_preimage C D b).ge
  let hj : ⊤ ≤ j ⁻¹ᵁ U := fun z _ => (D.exceptionalOpen b).le ⟨z, rfl⟩
  let m := j.appLE U ⊤ hj
  let : IsIso m := chartRange_top_isIso j (D.exceptionalOpen b) hj
  apply (ConcreteCategory.bijective_of_isIso m).injective
  have hh := reducedChart_coordinate C b (D.reduction b) j
    (D.immersion_z b) (D.reduction_ratio b) hj
  change j.appLE U ⊤ hj _ = j.appLE U ⊤ hj (D.iso.hom.appLE V U h _)
  rw [hh, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact (D.projectiveCoordinate b).symm

private theorem restrict_pulled_section {Y T : Scheme.{u}} (f : T ⟶ Y)
    {M : Y.Modules} {N : T.Modules} (m : (Scheme.Modules.pullback f).obj M ⟶ N)
    {W U : Y.Opens} {V : T.Opens} (h : U ≤ W) (j : V ≤ f ⁻¹ᵁ U)
    (s : Γ(M, W)) :
    restrictModule j (Specs.SchemeFoundations.ExceptionalPointConormal.pullSection m
      (restrictModule h s)) =
      restrictModule (j.trans (f.preimage_mono h))
        (Specs.SchemeFoundations.ExceptionalPointConormal.pullSection m s) := by
  let g := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N m)
  have hg := g.mapPresheaf.naturality_apply (homOfLE h).op s
  change (Specs.SchemeFoundations.ExceptionalPointConormal.pullSection m (restrictModule h s)) =
    restrictModule (f.preimage_mono h)
      (Specs.SchemeFoundations.ExceptionalPointConormal.pullSection m s) at hg
  rw [hg]
  unfold restrictModule
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

set_option maxHeartbeats 2500000

theorem conormalComparison : ConormalStatement.{u} := by
  intro A _ _ hd a ha C
  obtain ⟨K⟩ := compatibleProjectiveLineCharts (k A)
  obtain ⟨D, hD⟩ := exceptionalWithCharts A hd a ha C K.charts
  rcases K with ⟨Q, ep, G, hG, hOpen, hCoordinate⟩
  dsimp only at hD
  subst Q
  let K : CompatibleCharts (k A) := ⟨D.projectiveCharts, ep, G, hG, hOpen, hCoordinate⟩
  let J := exceptionalIdeal A
  let h : IdealSheafCondition J := idealPresheaf_isSheaf J
  let sTop (b : Bool) : Γ(idealModule J h, (⊤ : (Z A).Opens)) :=
    ⟨centerSections A _ (π A) (a b), parameterSections_mem ha b⟩
  let U (b : Bool) : (Z A).affineOpens := ⟨C.opens b, isAffineOpen_opensRange (C.immersion b)⟩
  let s (b : Bool) := restrictModule (show (U b).1 ≤ ⊤ from le_top) (sTop b)
  have hs (b : Bool) : J.ideal (U b) = Ideal.span ({(s b).1} : Set Γ(Z A, (U b).1)) :=
    restrict_centerSections_generator C b
  let i := D.iso.hom ≫ eqToHom K.eqProj
  have hU (b : Bool) : i ⁻¹ᵁ K.openFor b = (eι A) ⁻¹ᵁ (U b).1 := by
    change D.iso.hom ⁻¹ᵁ (eqToHom K.eqProj ⁻¹ᵁ K.openFor b) = _
    rw [← K.sameOpen]
    exact comparison_chart_preimage C D b
  let t := restrictRing (show (U false).1 ⊓ (U true).1 ≤ (U false).1 from inf_le_left)
    (C.coordinate false)
  have ht : restrictModule (V := (U false).1 ⊓ (U true).1) inf_le_right (s true) =
      t • restrictModule (V := (U false).1 ⊓ (U true).1) inf_le_left (s false) := by
    apply Subtype.ext
    change restrictRing inf_le_right (restrictRing le_top (centerSections A _ (π A) (a true))) =
      t * restrictRing inf_le_left (restrictRing le_top (centerSections A _ (π A) (a false)))
    let g := (Z A).presheaf.map
      (homOfLE (show (U false).1 ⊓ (U true).1 ≤ (U false).1 from inf_le_left)).op
    have he : g (C.coordinate false *
        restrictRing (show (U false).1 ≤ ⊤ from le_top) (centerSections A _ (π A) (a false))) =
        g (restrictRing (show (U false).1 ≤ ⊤ from le_top)
          (centerSections A _ (π A) (a true))) :=
      congrArg (fun r : Γ(Z A, (U false).1) => g r) (coordinate_mul_section ha C false)
    rw [map_mul] at he
    change t * restrictRing inf_le_left (restrictRing le_top (centerSections A _ (π A) (a false))) =
      restrictRing inf_le_left (restrictRing le_top (centerSections A _ (π A) (a true))) at he
    rw [restrictRing_restrictRing, restrictRing_restrictRing] at he
    rw [restrictRing_restrictRing, restrictRing_restrictRing]
    exact he.symm
  have ht' : (eι A).app ((U false).1 ⊓ (U true).1) t =
      i.appLE (K.openFor false) _ (by
        rw [Scheme.Hom.preimage_inf, ← hU false]
        exact inf_le_left) K.ratio := by
    let W := (eι A) ⁻¹ᵁ (U false).1
    let W' := (eι A) ⁻¹ᵁ ((U false).1 ⊓ (U true).1)
    let V := K.charts.opens (lineIndex false)
    let V' := K.openFor false
    let h₁ : W ≤ D.iso.hom ⁻¹ᵁ V := (comparison_chart_preimage C D false).ge
    have hv : V ≤ (eqToHom K.eqProj) ⁻¹ᵁ V' := (K.sameOpen (lineIndex false)).le
    have hc : (eι A).app (C.opens false) (C.coordinate false) =
        D.iso.hom.appLE V W h₁ (K.charts.coord (lineIndex false) (lineIndex true)) := comparison_chart_coordinate C D false
    have heq : (eι A).app (C.opens false) (C.coordinate false) =
        i.appLE V' W (hU false).ge K.ratio := by
      rw [hc, ← K.sameCoordinate (lineIndex false) (lineIndex true)]
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    let hw : W' ≤ W := (eι A).preimage_mono inf_le_left
    have hh : (eι A).app ((U false).1 ⊓ (U true).1) t =
        restrictRing hw ((eι A).app (C.opens false) (C.coordinate false)) := by
      unfold t restrictRing
      rw [← CommRingCat.comp_apply, (eι A).naturality, CommRingCat.comp_apply]
      rfl
    rw [hh, heq]
    unfold restrictRing
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  obtain ⟨F, φ, hφ⟩ := conormalFrameComparison (k A) K (Z A) J
    (exceptionalCartier (base A) (center A)) D.iso U h s hs hU t ht ht'
  refine ⟨D, h, parameterSections_mem ha, K.eqProj, K.gluing, K.chosen, F, φ, fun b => ?_⟩
  let V := K.openFor b
  have hv : i ⁻¹ᵁ V = (D.immersion b).opensRange := (hU b).trans (D.exceptionalOpen b).symm
  let hw : i ⁻¹ᵁ V ≤ (eι A) ⁻¹ᵁ (⊤ : (Z A).Opens) :=
    (hU b).le.trans ((eι A).preimage_mono le_top)
  refine ⟨hv, hw, ?_⟩
  let N := Specs.SchemeFoundations.ExceptionalPointConormal.conormal J h
  have H : restrictModule (hU b).le
        (Specs.SchemeFoundations.ExceptionalPointConormal.pullSection (𝟙 N) (s b)) =
      restrictModule hw
        (Specs.SchemeFoundations.ExceptionalPointConormal.pullSection (𝟙 N) (sTop b)) := by
    exact restrict_pulled_section (eι A) (𝟙 N) le_top (hU b).le (sTop b)
  have hb := hφ b
  rw [H] at hb
  exact hb

end ConormalAssembly


theorem globalSurface : GlobalSurfaceStatement.{u} := by
  intro Y _ _ hreg hdim p hp
  exact ⟨_root_.SchemeFoundations.RegularSurfacePointBlowupGlobalization.pointBlowupGlobalOfLocal
    localSurface Y hreg hdim p hp,
    _root_.SchemeFoundations.RegularSurfacePointBlowupGlobalization.heightOnePoint hreg p hp⟩

end

end SchemeFoundations.BlowingUpRegularSurfacePoints
