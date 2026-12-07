import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineDimensionHeight
import MathGenome.Internal.AlgebraCore.P103.Ch06.AffineDimension
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.LocalRing.ResidueField.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace SchemeFoundations.AffineDimensionHeight

open SchemeFoundations.Specs.AffineDimensionHeight
open scoped nonZeroDivisors

universe u v w

theorem domain_dimension : domainDimensionType.{u,v} :=
  P103.Ch06.AffineDimension.domain_dimension

/-- Incomparability makes contraction strictly monotone, and going down lifts
each strict step below a given prime. -/
private theorem height_eq_height_under {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [Algebra.HasGoingDown R S]
    (q : Ideal S) [q.IsPrime] :
    q.height = (q.under R).height := by
  let f := PrimeSpectrum.comap (algebraMap R S)
  let x : PrimeSpectrum S := ⟨q, inferInstance⟩
  change x.asIdeal.height = (f x).asIdeal.height
  simp only [PrimeSpectrum.height_eq_orderHeight]
  apply Order.height_eq_of_strictMono f
  · intro a b hab
    exact Ideal.IsIntegral.under_lt_under (R := R) ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hab)
  · intro a b hab
    let : a.asIdeal.LiesOver (f a).asIdeal := ⟨rfl⟩
    obtain ⟨p, hp, hpprime, hover⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt a.asIdeal ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hab)
    exact ⟨⟨p, hpprime⟩, hp, PrimeSpectrum.ext hover.over.symm⟩

private theorem trdeg_residueField_eq_of_integral {k : Type u} {R : Type v} {S : Type w}
    [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [Algebra.IsIntegral R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    Cardinal.lift.{w} (Algebra.trdeg k p.ResidueField) =
      Cardinal.lift.{v} (Algebra.trdeg k q.ResidueField) := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  let : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q) :=
    inferInstance
  simpa only [trdeg_eq_zero (R := p.ResidueField) (A := q.ResidueField),
    Cardinal.lift_zero, add_zero] using lift_trdeg_add_eq k p.ResidueField q.ResidueField

section Polynomial

open Polynomial Ideal

variable {R : Type v} [CommRing R]

/-- The height increment is the height of the prime in the polynomial ring
over the contracted residue field. -/
private theorem polynomial_height_step [IsNoetherianRing R] (P : Ideal R[X]) [P.IsPrime]
    (p : Ideal R) [p.IsPrime] [P.LiesOver p] :
    P.height = p.height + if P = p.map C then 0 else 1 := by
  -- First pass to the quotient by the contracted ideal, then localize its coefficients.
  let f : R[X] →+* (R ⧸ p)[X] := mapRingHom (Ideal.Quotient.mk p)
  have hf : Function.Surjective f := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = p.map C := by
    change RingHom.ker (mapRingHom (Ideal.Quotient.mk p)) = _
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hpP : p.map C ≤ P := Ideal.map_le_iff_le_comap.mpr (P.over_def p).le
  let Q := P.map f
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective hf (hker ▸ hpP)
  have hcomap : Q.comap f = P := by
    change (P.map f).comap f = P
    rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, hker,
      sup_eq_left.mpr hpP]
  let := Polynomial.algebra (R ⧸ p) p.ResidueField
  let M := (nonZeroDivisors (R ⧸ p)).map (C : (R ⧸ p) →+* (R ⧸ p)[X])
  let : IsLocalization M p.ResidueField[X] := Polynomial.isLocalization _ _
  have hd : Disjoint (M : Set (R ⧸ p)[X]) (Q : Set (R ⧸ p)[X]) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hxQ
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hr : C r ∈ Q.comap f := by
      change f (C r) ∈ Q
      simpa [f] using hxQ
    rw [hcomap] at hr
    have hrp : r ∈ p := by rw [P.over_def p]; exact hr
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hx) (Ideal.Quotient.eq_zero_iff_mem.mpr hrp)
  let Q' := Q.map (algebraMap (R ⧸ p)[X] p.ResidueField[X])
  have hQ' : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M _ Q hQ hd
  have hQ'h : Q'.height = Q.height := IsLocalization.height_map_of_disjoint M Q hd
  have hb₁ : Q' = ⊥ ↔ Q = ⊥ := by
    constructor
    · intro h
      have hunder : Q'.under (R ⧸ p)[X] = Q :=
        IsLocalization.under_map_of_isPrime_disjoint M _ hQ hd
      rw [← hunder, h]
      exact Ideal.comap_bot_of_injective _
        (Polynomial.map_injective _ (p.injective_algebraMap_quotient_residueField))
    · intro h
      simp [Q', h]
  have hb₂ : Q = ⊥ ↔ P = p.map C := by
    change P.map f = ⊥ ↔ _
    rw [Ideal.map_eq_bot_iff_le_ker, hker, le_antisymm_iff, and_iff_left hpP]
  let e := (polynomialQuotientEquivQuotientPolynomial p).symm
  have he : (P.map (Ideal.Quotient.mk (p.map C))).map e = Q := by
    change Ideal.map e.toRingHom _ = Q
    rw [Ideal.map_map]
    congr 1
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
  change p.height + (P.map (Ideal.Quotient.mk (p.map C))).height = _
  rw [← e.height_map, he, ← hQ'h]
  by_cases h : P = p.map C
  · rw [ite_eq_left h, (hb₁.trans hb₂).mpr h, Ideal.height_bot]
  · have : Q'.IsMaximal := hQ'.isMaximal (fun h' ↦ h ((hb₁.trans hb₂).mp h'))
    rw [ite_eq_right h, IsPrincipalIdealRing.height_eq_one_of_isMaximal Q'
      (Polynomial.not_isField _)]

private theorem polynomial_residue_trdeg (P : Ideal R[X]) [P.IsPrime]
    (p : Ideal R) [p.IsPrime] [P.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime P)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime P)] :
    Algebra.trdeg p.ResidueField P.ResidueField = if P = p.map C then 1 else 0 := by
  by_cases h : P = p.map C
  · have : Algebra.IsAlgebraic p.ResidueField[X] (RatFunc p.ResidueField) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors p.ResidueField[X])
    have ht := trdeg_add_eq p.ResidueField p.ResidueField[X] (A := RatFunc p.ResidueField)
    rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at ht
    rw [ite_eq_left h, (residueFieldMapCAlgEquiv p P h).trdeg_eq, ← ht]
  · have hpP : p.map C ≤ P := Ideal.map_le_iff_le_comap.mpr (P.over_def p).le
    obtain ⟨f, hfP, hfp⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hpP (Ne.symm h))
    -- A polynomial outside the extended ideal gives a nonzero equation for the image of X.
    let x : P.ResidueField := algebraMap R[X] _ X
    have hEval (g : R[X]) :
        aeval x (g.map (algebraMap R p.ResidueField)) = algebraMap R[X] _ g := by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply, aeval_X_left_apply]
    have hx : IsAlgebraic p.ResidueField x := by
      refine ⟨f.map _, ?_, by rw [hEval]; exact Ideal.algebraMap_residueField_eq_zero.mpr hfP⟩
      intro hzero
      apply hfp
      rw [Ideal.mem_map_C_iff]
      intro i
      exact Ideal.algebraMap_residueField_eq_zero.mp (by simpa using congrArg (coeff · i) hzero)
    let L := algebraicClosure p.ResidueField P.ResidueField
    have hL : Algebra.adjoin p.ResidueField {x} ≤ L.toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_algebraicClosure_iff.mpr hx))
    have him (g : R[X]) : algebraMap R[X] P.ResidueField g ∈ L := by
      rw [← hEval]
      exact hL (aeval_mem_adjoin_singleton _ _)
    have : Algebra.IsAlgebraic p.ResidueField P.ResidueField := by
      constructor
      intro z
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (R[X] ⧸ P) z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact mem_algebraicClosure_iff.mp (L.div_mem (him a) (him b))
    rw [ite_eq_right h, trdeg_eq_zero]

end Polynomial

private theorem mvPolynomial_finite_height (k : Type u) [Field k] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] :
    ∃ h r : ℕ, P.height = (h : ℕ∞) ∧ Algebra.trdeg k P.ResidueField = (r : Cardinal) ∧
      h + r = n := by
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
    let Q := P.comap e.symm.toRingHom
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    have hQ : P = Q.comap e.toRingHom := (Ideal.comap_of_equiv e.toRingEquiv).symm
    have hh : P.height = Q.height := hQ ▸ e.toRingEquiv.height_comap Q
    have hr := (P.residueFieldAlgEquiv Q e hQ).trdeg_eq
    refine ⟨0, 0, ?_, ?_, rfl⟩
    · rw [hh, Q.eq_bot_of_prime, Ideal.height_bot, Nat.cast_zero]
    · rw [hr, ← Q.algEquivResidueFieldOfField.trdeg_eq, trdeg_eq_zero, Nat.cast_zero]
  | succ n ih =>
    let R := MvPolynomial (Fin n) k
    let e := MvPolynomial.finSuccEquiv k n
    let Q := P.comap e.symm.toRingHom
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    have hQ : P = Q.comap e.toRingHom := (Ideal.comap_of_equiv e.toRingEquiv).symm
    have hh : P.height = Q.height := hQ ▸ e.toRingEquiv.height_comap Q
    have hr := (P.residueFieldAlgEquiv Q e hQ).trdeg_eq
    let p := Q.under R
    have : p.IsPrime := inferInstance
    have : Q.LiesOver p := ⟨rfl⟩
    let := Localization.AtPrime.algebraOfLiesOver p Q
    have : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime Q) := inferInstance
    obtain ⟨h, r, hheight, htrdeg, hsum⟩ := ih p
    have hs := polynomial_height_step Q p
    have ht := polynomial_residue_trdeg Q p
    have : FaithfulSMul p.ResidueField Q.ResidueField :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
    have htower := trdeg_add_eq k p.ResidueField (A := Q.ResidueField)
    rw [← htower, htrdeg, ht] at hr
    rw [hs, hheight] at hh
    by_cases hcases : Q = p.map Polynomial.C
    · refine ⟨h, r + 1, ?_, ?_, ?_⟩
      · simpa [hcases] using hh
      · simpa [hcases, Nat.cast_add] using hr
      · rw [← Nat.add_assoc, hsum]
    · refine ⟨h + 1, r, ?_, ?_, ?_⟩
      · simpa [hcases, Nat.cast_add] using hh
      · simpa [hcases] using hr
      · rw [Nat.add_right_comm, hsum]

theorem affine_height : affineHeightType.{u,v} := by
  intro k A _ _ _ _ _ q _
  obtain ⟨n, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin n) k
  let : Algebra B A := f.toRingHom.toAlgebra
  have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hf
  have : Module.Finite B A := RingHom.finite_algebraMap.mp hfin
  let p := q.under B
  have : p.IsPrime := inferInstance
  have : q.LiesOver p := ⟨rfl⟩
  obtain ⟨h, r, hh, hr, hsum⟩ := mvPolynomial_finite_height k n p
  have hheight : q.height = (h : ℕ∞) := (height_eq_height_under q (R := B)).trans hh
  have hres : Algebra.trdeg k q.ResidueField = (r : Cardinal) := by
    have e := trdeg_residueField_eq_of_integral (k := k) p q
    rw [hr, Cardinal.lift_natCast] at e
    exact Cardinal.lift_eq_nat_iff.mp e.symm
  have ht : Algebra.trdeg k A = (n : Cardinal) := by
    have e := lift_trdeg_add_eq k B A
    rw [trdeg_eq_zero (R := B) (A := A), Cardinal.lift_zero, add_zero] at e
    simpa [B, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin] using e.symm
  have : Algebra.IsAlgebraic A (FractionRing A) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  have hfrac : Algebra.trdeg k (FractionRing A) = (n : Cardinal) := by
    simpa [ht, trdeg_eq_zero (R := A) (A := FractionRing A)] using
      (trdeg_add_eq k A (A := FractionRing A)).symm
  exact ⟨n, h, r, by rw [domain_dimension k A, hfrac, Cardinal.toENat_nat, WithBot.coe_natCast],
    hfrac, hheight, hres, hsum⟩

end SchemeFoundations.AffineDimensionHeight
