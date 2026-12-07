import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionGoodCentre
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionEtaleFromMinor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionTangentMinor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.ProjectiveSpaces
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionEtaleFromMinor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Algebra TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.MovingProjectionGoodCentre

open Specs.SchemeFoundations.MovingProjectionGoodCentre

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Substitute independent degree-one polynomials for the target coordinates. -/
def projectionOfForms {k : Type u} [Field k] {N n : ℕ}
    (f : Fin (n + 1) → Coordinates k N)
    (hf : ∀ j, (f j).IsHomogeneous 1) (hi : LinearIndependent k f) :
    Projection (k := k) N n where
  forms :=
    ⟨(MvPolynomial.aeval (f ∘ ULift.down)).toRingHom, fun {m x} hx => by
      change (MvPolynomial.aeval (f ∘ ULift.down) x).IsHomogeneous m
      simpa only [one_mul] using
        (show x.IsHomogeneous m from hx).aeval (f ∘ ULift.down) (fun j => hf j.down)⟩
  map_C a := MvPolynomial.aeval_C _ _
  linearIndependent := by
    change LinearIndependent k (fun j => MvPolynomial.aeval (f ∘ ULift.down)
      (MvPolynomial.X (ULift.up j)))
    simpa only [Function.comp_apply, MvPolynomial.aeval_X] using hi

@[simp] theorem projectionOfForms_coordinate {k : Type u} [Field k] {N n : ℕ}
    (f : Fin (n + 1) → Coordinates k N)
    (hf : ∀ j, (f j).IsHomogeneous 1) (hi : LinearIndependent k f)
    (j : Fin (n + 1)) : (projectionOfForms f hf hi).forms (coordinate k j) = f j :=
  MvPolynomial.aeval_X _ _

/-- Preserve a dimension bound after specialization by retaining one nonzero
coefficient of a dependence relation for every oversized subset of the
generating family. -/
theorem exists_specialization_trdeg_le {A B : Type u} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] {m r : ℕ} (b : Fin m → B)
    (hr : trdeg A B ≤ (r : Cardinal.{u})) :
    ∃ a : A, a ≠ 0 ∧
      ∀ {K C : Type u} [Field K] [CommRing C] [IsDomain C] [Algebra K C]
        (f : A →+* K) (g : B →+* C),
        (algebraMap K C).comp f = g.comp (algebraMap A B) →
        f a ≠ 0 →
        Algebra.adjoin K (Set.range (g ∘ b)) = ⊤ →
        trdeg K C ≤ (r : Cardinal.{u}) := by
  classical
  have hdep (e : Fin (r + 1) ↪ Fin m) :
      ∃ p : MvPolynomial (Fin (r + 1)) A, MvPolynomial.aeval (b ∘ e) p = 0 ∧ p ≠ 0 := by
    by_contra! h
    have hi : AlgebraicIndependent A (b ∘ e) := algebraicIndependent_iff.mpr h
    have hle := hi.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr hr)
    simp at hle
  choose p hp hpne using hdep
  choose d hd using fun e => MvPolynomial.exists_coeff_ne_zero (hpne e)
  let a := ∏ e : Fin (r + 1) ↪ Fin m, (p e).coeff (d e)
  refine ⟨a, Finset.prod_ne_zero_iff.mpr (fun e _ => hd e), ?_⟩
  intro K C _ _ _ _ f g hfg hfa hgen
  have hspec (e : Fin (r + 1) ↪ Fin m) :
      ¬AlgebraicIndependent K ((g ∘ b) ∘ e) := by
    intro hi
    have heq : MvPolynomial.aeval ((g ∘ b) ∘ e) (MvPolynomial.map f (p e)) = 0 := by
      have heq := congrArg g (hp e)
      rwa [map_zero, MvPolynomial.map_aeval, ← hfg, ← MvPolynomial.eval₂Hom_map_hom,
        ← MvPolynomial.aeval_eq_eval₂Hom] at heq
    have hzero := algebraicIndependent_iff.mp hi _ heq
    have hn := (Finset.prod_ne_zero_iff.mp (show
        (∏ e : Fin (r + 1) ↪ Fin m, f ((p e).coeff (d e))) ≠ 0 from by
          rw [← map_prod]
          exact hfa)) e (Finset.mem_univ e)
    exact hn (by simpa [MvPolynomial.coeff_map] using
        (congrArg (fun p' : MvPolynomial (Fin (r + 1)) K => p'.coeff (d e)) hzero))
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (g ∘ b))) C := by
    rw [hgen]
    exact (Algebra.isIntegral_of_surjective fun x => ⟨⟨x, Algebra.mem_top⟩, rfl⟩).isAlgebraic
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range (g ∘ b))
  let pull : s → Fin m := fun x => (hs x.2).choose
  have hpull (x : s) : g (b (pull x)) = x := (hs x.2).choose_spec
  have hpull_inj : Function.Injective pull := by
    intro x y h
    apply Subtype.ext
    rw [← hpull x, ← hpull y, h]
  let : Finite s := Finite.of_injective pull hpull_inj
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s ≤ r := by
    by_contra! h
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (r + 1)) ≤ Fintype.card s from by simpa using h)
    let e := j.trans ⟨pull, hpull_inj⟩
    apply hspec e
    have hfun : ((g ∘ b) ∘ e) = (Subtype.val : s → C) ∘ j := funext fun x => hpull (j x)
    rw [hfun]
    exact hb.1.comp j j.injective
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  exact_mod_cast hcard

/-- A uniform bound for the sizes of the irreducible closed subsets of affine
fibres over the rational points of a principal open. The inequality rules out
all such points of the source when the source dimension bound is smaller than
the dimension of the base. -/
theorem exists_affine_specialization_bound {k A B : Type u} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (f : A →ₐ[k] B) {a b : ℕ} (ha : trdeg k A = (a : Cardinal.{u}))
    (hb : ∀ p ∈ minimalPrimes B, trdeg k (B ⧸ p) ≤ (b : Cardinal.{u})) :
    ∃ s : A, s ≠ 0 ∧
      ∀ {C : Type u} [CommRing C] [IsDomain C] [Algebra k C]
        (e : A →ₐ[k] k) (g : B →ₐ[k] C), Function.Surjective g →
        e s ≠ 0 → g.comp f = (Algebra.ofId k C).comp e →
        (a : Cardinal.{u}) + trdeg k C ≤ (b : Cardinal.{u}) := by
  classical
  obtain ⟨m, pol, hpol⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k B)
  let x : Fin m → B := pol ∘ MvPolynomial.X
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let primes := minimalPrimes B
  let : Fintype primes := (minimalPrimes.finite_of_isNoetherianRing B).fintype
  have hp (p : primes) :
      ∃ s : A, s ≠ 0 ∧ ∀ {C : Type u} [CommRing C] [IsDomain C] [Algebra k C]
        (e : A →ₐ[k] k) (g : B →ₐ[k] C), Function.Surjective g →
        p.1 ≤ RingHom.ker g.toRingHom →
        e s ≠ 0 → g.comp f = (Algebra.ofId k C).comp e →
        (a : Cardinal.{u}) + trdeg k C ≤ (b : Cardinal.{u}) := by
    let : p.1.IsPrime := p.2.1.1
    let q : B →ₐ[k] B ⧸ p.1 := Ideal.Quotient.mkₐ k p.1
    let f' := q.comp f
    by_cases hinj : Function.Injective f'
    · let : Algebra A (B ⧸ p.1) := f'.toRingHom.toAlgebra
      let : IsScalarTower k A (B ⧸ p.1) := IsScalarTower.of_algebraMap_eq fun c => (f'.commutes c).symm
      let : FaithfulSMul A (B ⧸ p.1) :=
        (faithfulSMul_iff_algebraMap_injective A (B ⧸ p.1)).mpr hinj
      have hsum : (a : Cardinal.{u}) + trdeg A (B ⧸ p.1) ≤ (b : Cardinal.{u}) := by
        rw [← ha, trdeg_add_eq]
        exact hb p.1 p.2
      have hab' : (a : Cardinal.{u}) ≤ (b : Cardinal.{u}) :=
        le_trans (by simp) hsum
      have hab : a ≤ b := by exact_mod_cast hab'
      have htr : trdeg A (B ⧸ p.1) ≤ ((b - a : ℕ) : Cardinal.{u}) := by
        apply (Cardinal.add_nat_le_add_nat_iff a).mp
        rwa [add_comm (trdeg A _), ← Nat.cast_add, Nat.sub_add_cancel hab]
      obtain ⟨s, hs, hspec⟩ := exists_specialization_trdeg_le (q ∘ x) htr
      refine ⟨s, hs, ?_⟩
      intro C _ _ _ e g hg hpker he hcomp
      let g' : (B ⧸ p.1) →ₐ[k] C := Ideal.Quotient.liftₐ p.1 g hpker
      have hg' (v : B) : g' (q v) = g v := rfl
      have hgs : g'.toRingHom.comp (algebraMap A (B ⧸ p.1)) = (algebraMap k C).comp e.toRingHom := by
        ext c
        exact (AlgHom.congr_fun hcomp c)
      have hgen : Algebra.adjoin k (Set.range (g'.toRingHom ∘ (q ∘ x))) = ⊤ := by
        rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
        have heval : MvPolynomial.aeval (g'.toRingHom ∘ (q ∘ x)) = g.comp pol := by
          ext j
          rw [MvPolynomial.aeval_X]
          exact hg' (pol (MvPolynomial.X j))
        rw [heval]
        exact hg.comp hpol
      have hc := hspec e.toRingHom g'.toRingHom hgs.symm he hgen
      calc
        (a : Cardinal.{u}) + trdeg k C ≤ (a : Cardinal.{u}) + ((b - a : ℕ) : Cardinal.{u}) :=
          add_le_add_right hc _
        _ = (b : Cardinal.{u}) := by rw [← Nat.cast_add, Nat.add_sub_of_le hab]
    · have hker : RingHom.ker f'.toRingHom ≠ ⊥ := by
        exact mt (RingHom.injective_iff_ker_eq_bot (f := f'.toRingHom)).mpr hinj
      obtain ⟨s, hs, hsne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      refine ⟨s, hsne, ?_⟩
      intro C _ _ _ e g _ hpker he hcomp
      have hs' : f s ∈ p.1 := Ideal.Quotient.eq_zero_iff_mem.mp hs
      have hz : g (f s) = 0 := hpker hs'
      have h := AlgHom.congr_fun hcomp s
      exact (he ((algebraMap k C).injective (h.symm.trans (hz.trans (map_zero _).symm)))).elim
  choose s hs hbound using hp
  let z := ∏ p : primes, s p
  refine ⟨z, Finset.prod_ne_zero_iff.mpr (fun p _ => hs p), ?_⟩
  intro C _ _ _ e g hg he H
  let : (RingHom.ker g.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker g.toRingHom) bot_le
  let p' : primes := ⟨p, hp⟩
  apply hbound p' e g hg hle _ H
  exact (Finset.prod_ne_zero_iff.mp (show (∏ p : primes, e (s p)) ≠ 0 from by
    rw [← map_prod]
    exact he)) p' (Finset.mem_univ p')

/-- Finitely many nonzero polynomial conditions on matrix entries can be
imposed at the same matrix over an algebraically closed field. -/
theorem exists_matrix_nonvanishing {k : Type u} [Field k] [IsAlgClosed k]
    {m q : ℕ} {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin m × Fin q) k) (hp : ∀ i, p i ≠ 0) :
    ∃ M : Fin m → Fin q → k, ∀ i, MvPolynomial.eval (fun ij => M ij.1 ij.2) (p i) ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let f := ∏ i, p i
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  obtain ⟨x, hx⟩ : ∃ x : Fin m × Fin q → k, MvPolynomial.eval x f ≠ 0 := by
    by_contra! h
    exact hf (MvPolynomial.funext fun x => by simp [h x])
  refine ⟨fun i j => x (i, j), fun i => ?_⟩
  have hprod : (∏ j, MvPolynomial.eval x (p j)) ≠ 0 := by
    rw [← map_prod]
    exact hx
  exact Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)

section MatrixChart

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {m q : ℕ} (v : Fin q → R) (j : Fin q)

private abbrev MatrixVariables (m : ℕ) {q : ℕ} (j : Fin q) :=
  Fin m × {l : Fin q // l ≠ j}

private abbrev MatrixChartRing (m : ℕ) (v : Fin q → R) (j : Fin q) :=
  Localization.Away (MvPolynomial.C (σ := MatrixVariables m j) (v j))

private abbrev chartVariable (i : Fin m) (l : {l : Fin q // l ≠ j}) :
    MatrixChartRing m v j :=
  algebraMap (MvPolynomial (MatrixVariables m j) R) _ (MvPolynomial.X (i, l))

private abbrev chartCoefficient (r : R) : MatrixChartRing m v j :=
  algebraMap R _ r

/-- Solve one entry in each row after inverting the vector coordinate at the pivot. -/
private def chartMatrixEntry (i : Fin m) (l : Fin q) : MatrixChartRing m v j := by
  classical
  exact if h : l = j then
    -(∑ b : {b : Fin q // b ≠ j}, chartVariable v j i b * chartCoefficient (m := m) v j (v b)) *
      IsLocalization.Away.invSelf (MvPolynomial.C (σ := MatrixVariables m j) (v j))
    else chartVariable v j i ⟨l, h⟩

private def chartMatrixMap : MvPolynomial (Fin m × Fin q) k →ₐ[k] MatrixChartRing m v j :=
  MvPolynomial.aeval fun ij => chartMatrixEntry v j ij.1 ij.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On this chart the universal matrix is recovered by specifying the free
entries, provided the chosen vector coordinate is nonzero and the matrix
annihilates the vector. -/
private theorem exists_matrixChart_evaluation {K : Type u} [Field K] [Algebra k K]
    (f : R →ₐ[k] K) (hf : f (v j) ≠ 0) (M : Fin m → Fin q → K)
    (hM : ∀ i, ∑ l, M i l * f (v l) = 0) :
    ∃ g : MatrixChartRing m v j →ₐ[k] K,
      g.comp (Algebra.ofId R _ |>.restrictScalars k) = f ∧
      g.comp (chartMatrixMap v j) = MvPolynomial.aeval (fun ij => M ij.1 ij.2) := by
  classical
  let E := MvPolynomial (MatrixVariables m j) R
  let B := MatrixChartRing m v j
  let d : E := MvPolynomial.C (v j)
  let ev : E →ₐ[k] K := {
    toRingHom := MvPolynomial.eval₂Hom f.toRingHom (fun ij => M ij.1 ij.2)
    commutes' a := by simp [E] }
  have hav : ev d = f (v j) := by
    change MvPolynomial.eval₂Hom f.toRingHom _ (MvPolynomial.C (v j)) = _
    simp
  let g₀ : B →+* K := IsLocalization.Away.lift (S := B) d
    (g := ev.toRingHom) (isUnit_iff_ne_zero.mpr (hav ▸ hf))
  have hg₀ (x : E) : g₀ (algebraMap E B x) = ev x :=
    IsLocalization.Away.lift_eq d _ x
  let g : B →ₐ[k] K := {
    toRingHom := g₀
    commutes' a := by
      change g₀ (algebraMap k B a) = _
      rw [IsScalarTower.algebraMap_apply k E B, hg₀, ev.commutes] }
  have hC (a : R) : g (chartCoefficient (m := m) v j a) = f a := by
    change g₀ (algebraMap R B a) = _
    rw [IsScalarTower.algebraMap_apply R E B, hg₀]
    change MvPolynomial.eval₂Hom f.toRingHom _ (MvPolynomial.C a) = _
    simp
  have hX (i : Fin m) (l : {l : Fin q // l ≠ j}) :
      g (chartVariable v j i l) = M i l := by
    change g₀ (algebraMap E B (MvPolynomial.X (i, l))) = _
    rw [hg₀]
    change MvPolynomial.eval₂Hom f.toRingHom _ (MvPolynomial.X (i, l)) = _
    simp
  have hinv : g (IsLocalization.Away.invSelf d : B) = (f (v j))⁻¹ := by
    rw [← one_div, eq_div_iff_mul_eq hf]
    rw [mul_comm, ← show g (algebraMap E B d) = f (v j) from (hg₀ d).trans hav,
      ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  refine ⟨g, AlgHom.ext hC, ?_⟩
  apply MvPolynomial.algHom_ext
  rintro ⟨i, l⟩
  simp only [AlgHom.comp_apply, chartMatrixMap, MvPolynomial.aeval_X, chartMatrixEntry]
  split
  · rename_i he
    subst l
    rw [map_mul, map_neg, map_sum, hinv, ← div_eq_mul_inv, div_eq_iff hf]
    simp only [map_mul]
    have hsum : (∑ l : {l : Fin q // l ≠ j},
        g (chartVariable v j i l) * g (chartCoefficient (m := m) v j (v l))) =
        ∑ l : {l : Fin q // l ≠ j}, M i l * f (v l) := by
      apply Finset.sum_congr rfl
      intro l _
      exact congrArg₂ (· * ·) (hX i l) (hC (v l))
    rw [hsum]
    have he := hM i
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at he
    apply neg_eq_of_add_eq_zero_right
    rw [add_comm]
    exact he
  · apply hX

private theorem trdeg_polynomial {k R : Type u} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (ι : Type) [Fintype ι] :
    trdeg k (MvPolynomial ι R) = trdeg k R + (Fintype.card ι : Cardinal.{u}) := by
  have : FaithfulSMul R (MvPolynomial ι R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (MvPolynomial.C_injective ι R)
  rw [← trdeg_add_eq k R, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype,
    Cardinal.lift_natCast]

private theorem trdeg_localizationAway {k R : Type u} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (x : R) (hx : x ≠ 0) :
    trdeg k (Localization.Away x) = trdeg k R := by
  let : IsDomain (Localization.Away x) := Localization.Away.isDomain hx
  have : FaithfulSMul R (Localization.Away x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hx))
  have : Algebra.IsAlgebraic R (Localization.Away x) :=
    IsLocalization.isAlgebraic _ (.powers x)
  rw [← trdeg_add_eq k R, trdeg_eq_zero (R := R) (A := Localization.Away x), add_zero]

/-- A dimension estimate for the matrix chart with one linear equation
per row. There are exactly `m * (q - 1)` free entries. -/
private theorem trdeg_matrixChart [IsDomain R] (hv : v j ≠ 0) :
    trdeg k (MatrixChartRing m v j) =
      trdeg k R + ((m * (q - 1) : ℕ) : Cardinal.{u}) := by
  classical
  have hcard : Fintype.card {l : Fin q // l ≠ j} = q - 1 := by
    rw [Fintype.card_subtype_compl (· = j), Fintype.card_subtype_eq, Fintype.card_fin]
  rw [trdeg_localizationAway (hx := by simpa using hv), trdeg_polynomial (k := k),
    Fintype.card_prod, Fintype.card_fin, hcard]

/-- An open of matrix space on which no matrix kills a vector from the
given affine family with nonzero pivot, when the family has dimension
strictly smaller than the number of rows. -/
theorem exists_avoiding_polynomial [IsDomain R] [Algebra.FiniteType k R] (d : ℕ)
    (hd : trdeg k R ≤ (d : Cardinal.{u})) (hm : d < m) :
    ∃ p : MvPolynomial (Fin m × Fin q) k, p ≠ 0 ∧
      ∀ (f : R →ₐ[k] k) (M : Fin m → Fin q → k),
        f (v j) ≠ 0 → MvPolynomial.eval (fun ij => M ij.1 ij.2) p ≠ 0 →
        ∃ i, ∑ l, M i l * f (v l) ≠ 0 := by
  by_cases hv : v j = 0
  · exact ⟨1, one_ne_zero, fun f _ hf _ => (hf (by simp [hv])).elim⟩
  let B := MatrixChartRing m v j
  let A := MvPolynomial (Fin m × Fin q) k
  have ha : trdeg k A = ((m * q : ℕ) : Cardinal.{u}) := by
    simp [A, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype]
  have hB : ∀ p ∈ minimalPrimes B,
      trdeg k (B ⧸ p) ≤ ((d + m * (q - 1) : ℕ) : Cardinal.{u}) := by
    intro p _
    apply (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective).trans
    rw [trdeg_matrixChart (k := k) v j hv, Nat.cast_add]
    exact add_le_add_left hd _
  obtain ⟨p, hp, hbound⟩ := exists_affine_specialization_bound (chartMatrixMap (k := k) v j)
    ha hB
  refine ⟨p, hp, ?_⟩
  intro f M hf hM
  by_contra! hz
  obtain ⟨g, _, hg⟩ := exists_matrixChart_evaluation v j f hf M hz
  let e : A →ₐ[k] k := MvPolynomial.aeval (fun ij => M ij.1 ij.2)
  have heg : e p ≠ 0 := hM
  have hgg : g.comp (chartMatrixMap v j) = (Algebra.ofId k k).comp e := by
    ext v
    exact AlgHom.congr_fun hg (MvPolynomial.X v)
  have hg' : Function.Surjective g := fun c => ⟨algebraMap k B c, g.commutes c⟩
  have hh := hbound e g hg' heg hgg
  rw [trdeg_eq_zero, add_zero] at hh
  have hh' : m * q ≤ d + m * (q - 1) := by exact_mod_cast hh
  have hq : 0 < q := Nat.zero_lt_of_lt j.isLt
  have hcount : m * q = m * (q - 1) + m := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  omega

end MatrixChart

section ProjectiveCharts

open LinearAlgebraicGroups.Specs.ProjectiveSpaces (chartRing chartInclusion coordinateRatio)
open private ratio_self localizationElem_eq_ratio evaluate_fraction from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.ProjectiveSpaces

private abbrev Index (N : ℕ) := ULift.{u} (Fin (N + 1))

variable {k : Type u} [Field k] {N : ℕ}

private abbrev projChart (j : Fin (N + 1)) :=
  chartInclusion k (Index.{u} N) (ULift.up j)

private abbrev projChartRing (j : Fin (N + 1)) :=
  chartRing k (Index.{u} N) (ULift.up j)

private theorem projChart_over (j : Fin (N + 1)) :
    projChart (k := k) j ≫ (projectiveSpace k N).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (projChartRing (k := k) j))) := by
  change projChart (k := k) j ≫ (Proj.toSpecZero (grading k N) ≫ Spec.map
    (CommRingCat.ofHom (LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k (Index.{u} N)))) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private instance proj_proper : IsProper (projectiveSpace k N).hom := by
  let c := LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k (Index.{u} N)
  have hcb : Function.Bijective c := by
    constructor
    · intro x y h
      exact MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
    · intro p
      have hp : (p : Coordinates k N) ∈ MvPolynomial.homogeneousSubmodule _ k 0 := p.property
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp
      obtain ⟨a, ha⟩ := hp
      exact ⟨a, Subtype.ext ha⟩
  let : IsIso (CommRingCat.ofHom c) := (ConcreteCategory.isIso_iff_bijective _).mpr hcb
  have : Algebra.FiniteType (grading k N 0) (Coordinates k N) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := c)
    exact RingHom.finiteType_algebraMap.mpr inferInstanceAs (Algebra.FiniteType k (Coordinates k N))
  exact inferInstanceAs (IsProper (Proj.toSpecZero (grading k N) ≫ Spec.map
    (CommRingCat.ofHom c)))

private instance proj_finiteType : LocallyOfFiniteType (projectiveSpace k N).hom :=
  (proj_proper (k := k) (N := N)).toLocallyOfFiniteType

variable {Y : Scheme.{u}} (i : Y ⟶ P k N) [IsClosedImmersion i]

private abbrev embeddedChart (j : Fin (N + 1)) := pullback i (projChart (k := k) j)
private abbrev embeddedChartRing (j : Fin (N + 1)) := Γ(embeddedChart i j, ⊤)

private abbrev embeddedChartInclusion (j : Fin (N + 1)) :
    Spec (embeddedChartRing i j) ⟶ Y :=
  (embeddedChart i j).isoSpec.inv ≫ pullback.fst _ _

private abbrev chartRestriction (j : Fin (N + 1)) : projChartRing (k := k) j →+* embeddedChartRing i j :=
  (Spec.preimage ((embeddedChart i j).isoSpec.inv ≫ pullback.snd _ _)).hom

private theorem embeddedChart_fac (j : Fin (N + 1)) :
    embeddedChartInclusion i j ≫ i =
      Spec.map (CommRingCat.ofHom (chartRestriction i j)) ≫ projChart (k := k) j := by
  change (_ ≫ pullback.fst _ _) ≫ i =
    Spec.map (Spec.preimage _) ≫ _
  rw [Category.assoc, pullback.condition, Spec.map_preimage, Category.assoc]

private instance embeddedChartAlgebra (j : Fin (N + 1)) : Algebra k (embeddedChartRing i j) :=
  ((chartRestriction i j).comp (algebraMap k (projChartRing (k := k) j))).toAlgebra

private theorem embeddedChart_over (j : Fin (N + 1)) :
    embeddedChartInclusion i j ≫ i ≫ (projectiveSpace k N).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (embeddedChartRing i j))) := by
  rw [← Category.assoc, embeddedChart_fac, Category.assoc, projChart_over, ← Spec.map_comp]
  rfl

private instance embeddedChart_finiteType (j : Fin (N + 1)) :
    Algebra.FiniteType k (embeddedChartRing i j) := by
  apply RingHom.finiteType_algebraMap.mp
  change (CommRingCat.ofHom (algebraMap k (embeddedChartRing i j))).hom.FiniteType
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  rw [← embeddedChart_over]
  infer_instance

private instance embeddedChart_open (j : Fin (N + 1)) :
    IsOpenImmersion (embeddedChartInclusion i j) := by
  infer_instance

private theorem exists_embeddedChart (y : Y) :
    ∃ j : Fin (N + 1), y ∈ Set.range (embeddedChartInclusion i j) := by
  have hcover := LinearAlgebraicGroups.ProjectiveSpaces.coordinateOpenCover k (Index.{u} N)
  have hy : i y ∈ (⨆ j : Index.{u} N,
      LinearAlgebraicGroups.Specs.ProjectiveSpaces.coordinateOpen k (Index.{u} N) j :
      (P k N).Opens) := by
    rw [hcover]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hy
  refine ⟨j.down, ?_⟩
  change y ∈ Set.range ((pullback.fst i (projChart (k := k) j.down)) ∘
    (embeddedChart i j.down).isoSpec.inv)
  have hsurj : Function.Surjective (embeddedChart i j.down).isoSpec.inv :=
    (embeddedChart i j.down).isoSpec.inv.homeomorph.surjective
  rw [Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ,
    IsOpenImmersion.range_pullbackFst]
  change i y ∈ Set.range (projChart (k := k) j.down)
  rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
  exact hj

private theorem embeddedChart_isDomain [IsIntegral Y] (j : Fin (N + 1))
    [Nonempty (Spec (embeddedChartRing i j))] : IsDomain (embeddedChartRing i j) := by
  let : IsIntegral (Spec (embeddedChartRing i j)) := isIntegral_of_isOpenImmersion
    (embeddedChartInclusion i j)
  exact (affine_isIntegral_iff _).mp inferInstance

private abbrev chartVector (j l : Fin (N + 1)) : embeddedChartRing i j :=
  chartRestriction i j (coordinateRatio k (Index.{u} N) (ULift.up j) (ULift.up l))

private theorem chartVector_pivot (j : Fin (N + 1)) : chartVector i j j = 1 := by
  rw [chartVector, ratio_self, map_one]

/-- Coordinates of the closed point in a chart, with respect to the fixed
identification of its residue field with the algebraically closed base. -/
private theorem exists_chartEvaluation [IsAlgClosed k] (j : Fin (N + 1)) (y : Y)
    (hy : IsClosed ({y} : Set Y)) (s : Spec (embeddedChartRing i j))
    (hs : embeddedChartInclusion i j s = y) :
    ∃ f : embeddedChartRing i j →ₐ[k] k,
      Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k) = s := by
  let h : Spec (embeddedChartRing i j) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (embeddedChartRing i j)))
  have : LocallyOfFiniteType h := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hcs : IsClosed ({s} : Set (Spec (embeddedChartRing i j))) := by
    have he : (embeddedChartInclusion i j) ⁻¹' {y} = {s} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hs]
      exact (embeddedChartInclusion i j).isOpenEmbedding.injective.eq_iff
    rw [← he]
    exact hy.preimage (embeddedChartInclusion i j).continuous
  let q := pointOfClosedPoint h s hcs
  let f₀ := Spec.preimage q
  have hmap : Spec.map f₀ = q := Spec.map_preimage q
  have hf₀ : CommRingCat.ofHom (algebraMap k (embeddedChartRing i j)) ≫ f₀ =
      𝟙 (CommRingCat.of k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hmap, Spec.map_id]
    exact pointOfClosedPoint_comp h s hcs
  refine ⟨⟨f₀.hom, fun a => ?_⟩, ?_⟩
  · exact congrArg (fun p : CommRingCat.of k ⟶ CommRingCat.of k => p a) hf₀
  · change Spec.map f₀ _ = s
    rw [hmap]
    exact pointOfClosedPoint_apply h s hcs _

private theorem ringKrullDim_eq_trdeg {k R : Type u} [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] :
    ringKrullDim R = ((trdeg k R).toENat : WithBot ℕ∞) := by
  have : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  rw [SchemeFoundations.AffineDimensionHeight.domain_dimension k R]
  rw [← trdeg_add_eq k R, trdeg_eq_zero (R := R) (A := FractionRing R), add_zero]

private theorem trdeg_embeddedChart_le [IsIntegral Y] (j : Fin (N + 1)) (d : ℕ)
    (hd : topologicalKrullDim Y = (d : WithBot ℕ∞))
    [Nonempty (Spec (embeddedChartRing i j))] :
    trdeg k (embeddedChartRing i j) ≤ (d : Cardinal.{u}) := by
  let : IsDomain (embeddedChartRing i j) := embeddedChart_isDomain i j
  have hle := (embeddedChartInclusion i j).isOpenEmbedding.isInducing.topologicalKrullDim_le
  change topologicalKrullDim (PrimeSpectrum (embeddedChartRing i j)) ≤ _ at hle
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_trdeg (k := k), hd] at hle
  exact Cardinal.toENat_le_natCast.mp (WithBot.coe_le_coe.mp hle)

private def matrixForm {m : ℕ} (M : Fin m → Fin (N + 1) → k)
    (r : Fin m) : Coordinates k N :=
  ∑ l, MvPolynomial.C (M r l) * coordinate k l

private theorem matrixForm_homogeneous {m : ℕ} (M : Fin m → Fin (N + 1) → k)
    (r : Fin m) : (matrixForm M r).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun _ _ => MvPolynomial.isHomogeneous_C_mul_X _ _)

private theorem matrixForm_eval {m : ℕ} (M : Fin m → Fin (N + 1) → k)
    (r : Fin m) (v : Fin (N + 1) → k) :
    MvPolynomial.eval (v ∘ ULift.down) (matrixForm M r) = ∑ l, M r l * v l := by
  simp [matrixForm, coordinate]

private def evaluateCoordinates (j : Fin (N + 1))
    (f : projChartRing (k := k) j →+* k) : Fin (N + 1) → k :=
  fun l => f (coordinateRatio k (Index.{u} N) (ULift.up j) (ULift.up l))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation in the standard chart sends the fraction with a homogeneous
numerator to evaluation of that numerator at the normalized vector. -/
private theorem evaluate_chartFraction (j : Fin (N + 1))
    (f : projChartRing (k := k) j →ₐ[k] k) (g : Coordinates k N) (d : ℕ)
    (hg : g ∈ grading k N (d • 1)) :
    f (HomogeneousLocalization.Away.mk (grading k N)
      (MvPolynomial.isHomogeneous_X k (ULift.up j)) d g hg) =
      MvPolynomial.eval (evaluateCoordinates j f.toRingHom ∘ ULift.down) g := by
  let v := evaluateCoordinates j f.toRingHom ∘ (ULift.down : Index.{u} N → Fin (N + 1))
  let ev : Coordinates k N →+* k := MvPolynomial.eval v
  have h1 : ev (coordinate k j) = 1 := by
    change MvPolynomial.eval v (MvPolynomial.X (ULift.up j)) = 1
    rw [MvPolynomial.eval_X]
    exact (congrArg f (ratio_self k (Index.{u} N) (ULift.up j))).trans (map_one f)
  let B := Localization.Away (coordinate k j)
  let q : B →+* k := IsLocalization.Away.lift (g := ev) (coordinate k j) (h1 ▸ isUnit_one)
  let l : projChartRing (k := k) j →+* k := q.comp (algebraMap (projChartRing (k := k) j) B)
  have he (p : Coordinates k N) (n : ℕ) (hp : p ∈ grading k N (n • 1)) :
      l (HomogeneousLocalization.Away.mk (grading k N)
        (MvPolynomial.isHomogeneous_X k (ULift.up j)) n p hp) = ev p := by
    change q (HomogeneousLocalization.Away.mk (grading k N)
      (MvPolynomial.isHomogeneous_X k (ULift.up j)) n p hp).val = ev p
    rw [HomogeneousLocalization.Away.val_mk]
    exact evaluate_fraction k (Index.{u} N) (ULift.up j) ev h1 p n
  suffices h : f.toRingHom = l by
    change f.toRingHom _ = ev g
    rw [h]
    exact he g d hg
  obtain ⟨e, hC, hX⟩ := LinearAlgebraicGroups.ProjectiveSpaces.polynomialChartCoordinates
    k (Index.{u} N) (ULift.up j)
  apply (RingHom.cancel_right (f := e.toRingHom) (g₁ := f.toRingHom) (g₂ := l) e.surjective).mp
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (e (MvPolynomial.C a)) = l (e (MvPolynomial.C a))
    rw [hC]
    have hleft : f ((HomogeneousLocalization.fromZeroRingHom (grading k N) _)
        (LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k _ a)) = a := f.commutes a
    rw [hleft]
    change a = l (HomogeneousLocalization.Away.mk (grading k N)
      (MvPolynomial.isHomogeneous_X k (ULift.up j)) 0 (MvPolynomial.C a)
      (MvPolynomial.isHomogeneous_C _ _))
    rw [he]
    exact (MvPolynomial.eval_C _).symm
  · intro l'
    change f (e (MvPolynomial.X l')) = l (e (MvPolynomial.X l'))
    rw [hX]
    rw [show l (coordinateRatio k (Index.{u} N) (ULift.up j) l'.val) =
        ev (MvPolynomial.X l'.val) from he _ 1 _]
    change _ = MvPolynomial.eval v (MvPolynomial.X l'.val)
    rw [MvPolynomial.eval_X]
    cases l'.val
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chart_basicOpen_iff (j : Fin (N + 1))
    (f : projChartRing (k := k) j →ₐ[k] k) (g : Coordinates k N)
    (hg : g ∈ grading k N 1) :
    projChart (k := k) j (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k)) ∈
      Proj.basicOpen (grading k N) g ↔
      MvPolynomial.eval (evaluateCoordinates j f.toRingHom ∘ ULift.down) g ≠ 0 := by
  have h := Proj.awayι_preimage_basicOpen (𝒜 := grading k N)
    (MvPolynomial.isHomogeneous_X k (ULift.up j)) Nat.one_pos hg Nat.one_pos
  change Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k) ∈
    (projChart (k := k) j ⁻¹ᵁ Proj.basicOpen (grading k N) g) ↔ _
  rw [h]
  have hpt : (IsLocalRing.closedPoint k).asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  change f (HomogeneousLocalization.Away.isLocalizationElem
    (MvPolynomial.isHomogeneous_X k (ULift.up j)) hg) ∉ (IsLocalRing.closedPoint k).asIdeal ↔ _
  rw [hpt, Ideal.mem_bot]
  change f (HomogeneousLocalization.Away.mk (grading k N)
    (MvPolynomial.isHomogeneous_X k (ULift.up j)) 1 (g ^ 1) _) ≠ 0 ↔ _
  rw [evaluate_chartFraction, map_pow, pow_one]

private def rankPolynomial {m : ℕ} (e : Fin m ↪ Fin (N + 1)) :
    MvPolynomial (Fin m × Fin (N + 1)) k :=
  (Matrix.of fun i j => MvPolynomial.X (i, e j)).det

private theorem eval_rankPolynomial {m : ℕ} (e : Fin m ↪ Fin (N + 1))
    (M : Fin m → Fin (N + 1) → k) :
    MvPolynomial.eval (fun ij => M ij.1 ij.2) (rankPolynomial e) =
      (Matrix.of fun i j => M i (e j)).det := by
  rw [rankPolynomial, RingHom.map_det]
  congr 1
  ext i j
  exact MvPolynomial.eval_X _

private theorem rankPolynomial_ne_zero {m : ℕ} (e : Fin m ↪ Fin (N + 1)) :
    rankPolynomial (k := k) e ≠ 0 := by
  intro h
  let M : Fin m → Fin (N + 1) → k := fun i j => if e i = j then 1 else 0
  have he : (Matrix.of fun i j => M i (e j)) = 1 := by
    ext i j
    simp [M, Matrix.one_apply, e.injective.eq_iff, eq_comm]
  have h := congrArg (MvPolynomial.eval fun ij => M ij.1 ij.2) h
  rw [eval_rankPolynomial, he, Matrix.det_one, map_zero] at h
  exact one_ne_zero h

private theorem matrixForms_independent {m : ℕ} (e : Fin m ↪ Fin (N + 1))
    (M : Fin m → Fin (N + 1) → k)
    (hM : MvPolynomial.eval (fun ij => M ij.1 ij.2) (rankPolynomial e) ≠ 0) :
    LinearIndependent k (matrixForm M) := by
  rw [eval_rankPolynomial] at hM
  have hind := Matrix.linearIndependent_rows_of_det_ne_zero hM
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro a ha
  apply hind a
  funext l
  let v : Fin (N + 1) → k := fun j => if j = e l then 1 else 0
  have h := congrArg (MvPolynomial.aeval (v ∘ ULift.down)) ha
  simp only [map_sum, map_smul, map_zero] at h
  have he (j : Fin m) : (MvPolynomial.aeval (v ∘ ULift.down)) (matrixForm M j) = M j (e l) := by
    change (MvPolynomial.eval (v ∘ ULift.down)) (matrixForm M j) = _
    rw [matrixForm_eval]
    simp [v, Finset.sum_ite_eq']
  simp only [he, smul_eq_mul] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.row, Matrix.of_apply, Pi.zero_apply,
    smul_eq_mul] using h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_chartAvoidance [IsIntegral Y] [IsAlgClosed k]
    {n : ℕ} (hY : topologicalKrullDim Y = (n : WithBot ℕ∞)) (j : Fin (N + 1)) :
    ∃ p : MvPolynomial (Fin (n + 1) × Fin (N + 1)) k, p ≠ 0 ∧
      ∀ (M : Fin (n + 1) → Fin (N + 1) → k) (y : Y),
        IsClosed ({y} : Set Y) → y ∈ Set.range (embeddedChartInclusion i j) →
        MvPolynomial.eval (fun ab => M ab.1 ab.2) p ≠ 0 →
        ∃ r, i y ∈ Proj.basicOpen (grading k N) (matrixForm M r) := by
  by_cases hj : Nonempty (Spec (embeddedChartRing i j))
  · let : IsDomain (embeddedChartRing i j) := embeddedChart_isDomain i j
    obtain ⟨p, hp, havoid⟩ := exists_avoiding_polynomial (m := n + 1)
      (chartVector i j) j n (trdeg_embeddedChart_le i j n hY) (Nat.lt_succ_self n)
    refine ⟨p, hp, ?_⟩
    rintro M y hy ⟨s, rfl⟩ hpM
    obtain ⟨f, hf⟩ := exists_chartEvaluation i j _ hy s rfl
    obtain ⟨r, hr⟩ := havoid f M (by rw [chartVector_pivot, map_one]; exact one_ne_zero) hpM
    let f' : projChartRing (k := k) j →ₐ[k] k :=
      ⟨f.toRingHom.comp (chartRestriction i j), f.commutes⟩
    have hh := congrArg (fun a : Spec (embeddedChartRing i j) ⟶ P k N =>
      a (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k))) (embeddedChart_fac i j)
    simp only [Scheme.Hom.comp_apply] at hh
    change i (embeddedChartInclusion i j
        (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k))) =
      projChart (k := k) j (Spec.map (CommRingCat.ofHom f'.toRingHom) (IsLocalRing.closedPoint k)) at hh
    rw [hf] at hh
    refine ⟨r, ?_⟩
    rw [hh, chart_basicOpen_iff j f' _ (matrixForm_homogeneous M r), matrixForm_eval]
    exact hr
  · exact ⟨1, one_ne_zero, fun _ _ _ ⟨s, _⟩ _ => (hj ⟨s⟩).elim⟩

/-- The independent projection forms can be made to avoid the embedded
variety while satisfying any additional finite family of nonvanishing
polynomial conditions on their coefficient matrix. -/
theorem exists_projection_disjoint_with_conditions [IsIntegral Y] [IsAlgClosed k]
    {n : ℕ} (hn : n ≤ N) (hY : topologicalKrullDim Y = (n : WithBot ℕ∞))
    {ι : Type u} [Finite ι]
    (f : ι → MvPolynomial (Fin (n + 1) × Fin (N + 1)) k) (hf : ∀ a, f a ≠ 0) :
    ∃ (M : Fin (n + 1) → Fin (N + 1) → k) (hli : LinearIndependent k (matrixForm M))
      (i' : Y ⟶ (projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hli).domain.toScheme),
      i' ≫ (projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hli).domain.ι = i ∧
      ∀ a, MvPolynomial.eval (fun ij => M ij.1 ij.2) (f a) ≠ 0 := by
  classical
  let e : Fin (n + 1) ↪ Fin (N + 1) := Fin.castLEEmb (Nat.succ_le_succ hn)
  choose p hp havoid using exists_chartAvoidance i hY
  let family : Option (Fin (N + 1) ⊕ ι) → MvPolynomial (Fin (n + 1) × Fin (N + 1)) k
    | none => rankPolynomial e
    | some (.inl j) => p j
    | some (.inr a) => f a
  have hfam : ∀ a, family a ≠ 0 := by
    rintro (_ | (_ | _))
    · exact rankPolynomial_ne_zero e
    · exact hp _
    · exact hf _
  obtain ⟨M, hM⟩ := exists_matrix_nonvanishing family hfam
  let hli := matrixForms_independent e M (hM none)
  let L := projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hli
  have hdomain : ∀ y : Y, i y ∈ L.domain := by
    have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (i ≫ (projectiveSpace k N).hom)
    by_contra! h
    let B : Set Y := i ⁻¹' (↑L.domain : Set (P k N))ᶜ
    have hB : IsClosed B := L.domain.2.isClosed_compl.preimage i.continuous
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := B) h hB.isLocallyClosed
    obtain ⟨j, hj⟩ := exists_embeddedChart i y
    obtain ⟨r, hr⟩ := havoid j M y hyc hj (hM (some (.inl j)))
    apply hy
    apply Opens.mem_iSup.mpr
    exact ⟨r, by simpa only [L, projectionOfForms_coordinate] using hr⟩
  have hsub : Set.range i ⊆ Set.range L.domain.ι := by
    rw [← Scheme.Hom.coe_opensRange (f := L.domain.ι), Scheme.Opens.opensRange_ι]
    rintro _ ⟨y, rfl⟩
    exact hdomain y
  exact ⟨M, hli, IsOpenImmersion.lift L.domain.ι i hsub, IsOpenImmersion.lift_fac L.domain.ι i hsub,
    fun a => hM (some (.inr a))⟩

private def evaluationOnAway (v : Fin (N + 1) → k) (g : Coordinates k N)
    (hg : MvPolynomial.eval (v ∘ ULift.down) g ≠ 0) :
    HomogeneousLocalization.Away (grading k N) g →+* k :=
  (IsLocalization.Away.lift (S := Localization.Away g) (g := MvPolynomial.eval (v ∘ ULift.down))
    g (isUnit_iff_ne_zero.mpr hg)).comp (algebraMap _ (Localization.Away g))

set_option backward.isDefEq.respectTransparency false in
private theorem evaluationOnAway_mk (v : Fin (N + 1) → k) (g : Coordinates k N)
    (hg : MvPolynomial.eval (v ∘ ULift.down) g ≠ 0)
    (hd : g ∈ grading k N 1) (m : ℕ) (a : Coordinates k N) (ha : a ∈ grading k N (m • 1)) :
    evaluationOnAway v g hg (HomogeneousLocalization.Away.mk (grading k N) hd m a ha) =
      (MvPolynomial.eval (v ∘ ULift.down) a) / (MvPolynomial.eval (v ∘ ULift.down) g) ^ m := by
  let ev : Coordinates k N →+* k := MvPolynomial.eval (v ∘ ULift.down)
  let l : Localization.Away g →+* k :=
    IsLocalization.Away.lift g (g := ev) (isUnit_iff_ne_zero.mpr hg)
  change l (HomogeneousLocalization.Away.mk (grading k N) hd m a ha).val = _
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  let s : Submonoid.powers g := ⟨g ^ m, ⟨m, rfl⟩⟩
  change l (IsLocalization.mk' (Localization.Away g) a s) = ev a / ev g ^ m
  apply (eq_div_iff (pow_ne_zero m hg)).mpr
  have h := congrArg l (IsLocalization.mk'_spec (Localization.Away g) a s)
  rw [map_mul, IsLocalization.Away.lift_eq g, IsLocalization.Away.lift_eq g] at h
  simpa only [s, map_pow] using h

private abbrev projectedPoint (v : Fin (N + 1) → k) (g : Coordinates k N)
    (hg : MvPolynomial.eval (v ∘ ULift.down) g ≠ 0) (hd : g ∈ grading k N 1) : P k N :=
  Proj.awayι _ g hd Nat.one_pos
    (Spec.map (CommRingCat.ofHom (evaluationOnAway v g hg)) (IsLocalRing.closedPoint k))

set_option backward.isDefEq.respectTransparency false in
private theorem projectedPoint_mem_basicOpen (v : Fin (N + 1) → k) (g : Coordinates k N)
    (hg : MvPolynomial.eval (v ∘ ULift.down) g ≠ 0) (hd : g ∈ grading k N 1)
    (a : Coordinates k N) (m : ℕ) (ha : a ∈ grading k N m) (hm : 0 < m) :
    projectedPoint v g hg hd ∈ Proj.basicOpen (grading k N) a ↔
      MvPolynomial.eval (v ∘ ULift.down) a ≠ 0 := by
  change Spec.map (CommRingCat.ofHom (evaluationOnAway v g hg)) (IsLocalRing.closedPoint k) ∈
    ((Proj.awayι _ g hd Nat.one_pos) ⁻¹ᵁ Proj.basicOpen (grading k N) a) ↔ _
  rw [Proj.awayι_preimage_basicOpen _ hd Nat.one_pos ha hm]
  change evaluationOnAway v g hg (HomogeneousLocalization.Away.isLocalizationElem hd ha)
    ∉ (IsLocalRing.closedPoint k).asIdeal ↔ _
  rw [show (IsLocalRing.closedPoint k).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
    Ideal.mem_bot]
  change evaluationOnAway v g hg (HomogeneousLocalization.Away.mk (grading k N)
    hd m (a ^ 1) _) ≠ 0 ↔ _
  rw [evaluationOnAway_mk, map_pow, pow_one, div_ne_zero_iff]
  exact ⟨And.left, fun h => ⟨h, pow_ne_zero m hg⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem chartPoint_mem_basicOpen (j : Fin (N + 1))
    (f : projChartRing (k := k) j →ₐ[k] k)
    (a : Coordinates k N) (m : ℕ) (ha : a ∈ grading k N m) (hm : 0 < m) :
    projChart (k := k) j (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k)) ∈
      Proj.basicOpen (grading k N) a ↔
      MvPolynomial.eval (evaluateCoordinates j f.toRingHom ∘ ULift.down) a ≠ 0 := by
  change Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k) ∈
    (projChart (k := k) j ⁻¹ᵁ Proj.basicOpen (grading k N) a) ↔ _
  rw [Proj.awayι_preimage_basicOpen (𝒜 := grading k N)
    (MvPolynomial.isHomogeneous_X k (ULift.up j)) Nat.one_pos ha hm]
  change f (HomogeneousLocalization.Away.isLocalizationElem
    (MvPolynomial.isHomogeneous_X k (ULift.up j)) ha) ∉
      (IsLocalRing.closedPoint k).asIdeal ↔ _
  rw [show (IsLocalRing.closedPoint k).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
    Ideal.mem_bot]
  change f (HomogeneousLocalization.Away.mk (grading k N)
    (MvPolynomial.isHomogeneous_X k (ULift.up j)) m (a ^ 1) _) ≠ 0 ↔ _
  rw [evaluate_chartFraction, map_pow, pow_one]

private theorem projectivePoint_ext_basicOpen {x y : P k N}
    (H : ∀ (m : ℕ) (_ : 0 < m) (a : Coordinates k N) (_ : a ∈ grading k N m),
      x ∈ Proj.basicOpen (grading k N) a ↔ y ∈ Proj.basicOpen (grading k N) a) : x = y := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro m a ha
  by_cases h : m = 0
  · subst m
    change a ∈ MvPolynomial.homogeneousSubmodule _ k 0 at ha
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at ha
    obtain ⟨c, rfl⟩ := ha
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hu : IsUnit (MvPolynomial.C c : Coordinates k N) := hc.isUnit.map MvPolynomial.C
      exact iff_of_false
        (fun h => x.isPrime.ne_top (x.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem h hu))
        (fun h => y.isPrime.ne_top (y.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem h hu))
  · have he := H m (Nat.pos_of_ne_zero h) a ha
    rw [Proj.mem_basicOpen, Proj.mem_basicOpen, not_iff_not] at he
    exact he

private theorem projectedPoint_eq_chartPoint (j : Fin (N + 1))
    (f : projChartRing (k := k) j →ₐ[k] k) (g : Coordinates k N)
    (hg : MvPolynomial.eval (evaluateCoordinates j f.toRingHom ∘ ULift.down) g ≠ 0)
    (hd : g ∈ grading k N 1) :
    projectedPoint (evaluateCoordinates j f.toRingHom) g hg hd =
      projChart (k := k) j (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k)) := by
  apply projectivePoint_ext_basicOpen
  intro m hm a ha
  rw [projectedPoint_mem_basicOpen _ _ _ _ a m ha hm, chartPoint_mem_basicOpen j f a m ha hm]

private abbrev applyForms {n : ℕ} (L : Projection (k := k) N n) (v : Fin (N + 1) → k) :
    Fin (n + 1) → k :=
  fun j => MvPolynomial.eval (v ∘ ULift.down) (L.forms (coordinate k j))

private theorem eval_comp_forms {n : ℕ} (L : Projection (k := k) N n) (v : Fin (N + 1) → k) :
    (MvPolynomial.eval (v ∘ ULift.down)).comp L.forms.toRingHom =
      MvPolynomial.eval (applyForms L v ∘ ULift.down) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.eval (v ∘ ULift.down) (L.forms (MvPolynomial.C a)) =
      MvPolynomial.eval (applyForms L v ∘ ULift.down) (MvPolynomial.C a)
    simp only [L.map_C, MvPolynomial.eval_C]
  · rintro ⟨j⟩
    rw [MvPolynomial.eval_X]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem evaluationOnAway_map {n : ℕ} (L : Projection (k := k) N n)
    (v : Fin (N + 1) → k) (r : Fin (n + 1)) (hr : applyForms L v r ≠ 0) :
    (evaluationOnAway v (L.forms (coordinate k r)) hr).comp
        (HomogeneousLocalization.Away.map L.forms (coordinate k r)) =
      evaluationOnAway (applyForms L v) (coordinate k r)
        (by rw [coordinate, MvPolynomial.eval_X]; exact hr) := by
  ext a
  let t := coordinate k r
  let ht : t ∈ grading k n 1 := MvPolynomial.isHomogeneous_X _ _
  obtain ⟨m, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (grading k n) ht a
  change evaluationOnAway v (L.forms t) hr
    (HomogeneousLocalization.Away.map L.forms _ (HomogeneousLocalization.Away.mk _ ht m b hb)) =
      evaluationOnAway (applyForms L v) t _ (HomogeneousLocalization.Away.mk _ ht m b hb)
  rw [HomogeneousLocalization.Away.map_mk, evaluationOnAway_mk, evaluationOnAway_mk]
  have h := RingHom.congr_fun (eval_comp_forms L v)
  exact congrArg₂ (· / ·) (h b) (congrArg (· ^ m) (h t))

set_option backward.isDefEq.respectTransparency false in
private theorem projection_point_formula {n : ℕ} (L : Projection (k := k) N n)
    (p : L.domain.toScheme ⟶ P k n) (hp : L.IsMap p) (x : L.domain.toScheme)
    (j : Fin (N + 1)) (f : projChartRing (k := k) j →ₐ[k] k)
    (hx : L.domain.ι x =
      projChart (k := k) j (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k)))
    (r : Fin (n + 1)) (hr : applyForms L (evaluateCoordinates j f.toRingHom) r ≠ 0) :
    p x = projectedPoint (applyForms L (evaluateCoordinates j f.toRingHom)) (coordinate k r)
      (by rw [coordinate, MvPolynomial.eval_X]; exact hr)
      (MvPolynomial.isHomogeneous_X k (ULift.up r)) := by
  let v := evaluateCoordinates j f.toRingHom
  obtain ⟨e, he, hep⟩ := hp r
  let a := Spec.map (CommRingCat.ofHom (evaluationOnAway v (L.forms (coordinate k r)) hr))
    (IsLocalRing.closedPoint k)
  have hae : e a = x := by
    apply L.domain.ι.isOpenEmbedding.injective
    change (e ≫ L.domain.ι) a = L.domain.ι x
    rw [he, hx]
    exact projectedPoint_eq_chartPoint j f _ _ _
  have hpa := congrArg (fun u => u a) hep
  change p (e a) = _ at hpa
  rw [hae] at hpa
  rw [hpa]
  let ev := evaluationOnAway v (L.forms (coordinate k r)) hr
  let m := HomogeneousLocalization.Away.map L.forms (coordinate k r)
  have hcomp : Spec.map (CommRingCat.ofHom (ev.comp m)) =
      Spec.map (CommRingCat.ofHom ev) ≫ Spec.map (CommRingCat.ofHom m) := by
    rw [← Spec.map_comp]
    rfl
  change (Proj.awayι _ _ _ _) ((Spec.map (CommRingCat.ofHom ev) ≫
    Spec.map (CommRingCat.ofHom m)) (IsLocalRing.closedPoint k)) = _
  rw [← hcomp, show (ev.comp m) = _ from evaluationOnAway_map L v r hr]

/-- If two nonzero evaluated coordinate vectors represent the same
projective point, the second is proportional to the first. -/
private theorem imageVectors_proportional (v w : Fin (N + 1) → k)
    (g h : Coordinates k N)
    (hg : MvPolynomial.eval (v ∘ ULift.down) g ≠ 0)
    (hh : MvPolynomial.eval (w ∘ ULift.down) h ≠ 0)
    (hd : g ∈ grading k N 1) (he : h ∈ grading k N 1)
    (H : projectedPoint v g hg hd = projectedPoint w h hh he)
    (r : Fin (N + 1)) (hr : v r ≠ 0) :
    ∃ c : k, ∀ j, w j = c * v j := by
  refine ⟨w r / v r, fun j => ?_⟩
  let a := MvPolynomial.C (v r) * coordinate k j - MvPolynomial.C (v j) * coordinate k r
  have ha : a ∈ grading k N 1 :=
    (MvPolynomial.isHomogeneous_C_mul_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hz : projectedPoint v g hg hd ∉ Proj.basicOpen (grading k N) a := by
    rw [projectedPoint_mem_basicOpen v g hg hd a 1 ha Nat.one_pos]
    simp [a, coordinate, mul_comm]
  rw [H, projectedPoint_mem_basicOpen w h hh he a 1 ha Nat.one_pos, not_not] at hz
  have hh' : v r * w j - v j * w r = 0 := by simpa [a, coordinate] using hz
  rw [div_mul_eq_mul_div, eq_div_iff hr, mul_comm (w j), mul_comm (w r)]
  exact sub_eq_zero.mp hh'

end ProjectiveCharts

section AffineImages

open Topology

private lemma dim_le_of_closed_cover {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {S : Set X} (hS : IsClosed S) (F : ι → Set X) (hF : ∀ a, IsClosed (F a))
    (hcover : S ⊆ ⋃ a, F a) (b : WithBot ℕ∞) (hb : ∀ a, topologicalKrullDim (F a) ≤ b) :
    topologicalKrullDim S ≤ b := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [topologicalKrullDim, Order.krullDim]
  refine sSup_le ?_
  rintro _ ⟨p, rfl⟩
  let ps : LTSeries (IrreducibleCloseds X) := p.map _ (IrreducibleCloseds.map_strictMono_of_isInducing
    (IsInducing.subtypeVal (t := S)))
  have hpS : (ps.last : Set X) ⊆ S := by
    change closure (Subtype.val '' (p.last : Set S)) ⊆ S
    exact hS.closure_subset_iff.mpr fun _ ⟨x, _, h⟩ => h ▸ x.2
  obtain ⟨G, hG, hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp ps.last.isIrreducible
    (Finset.univ.image F) (by simp [hF]) (by simpa using hpS.trans hcover)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG
  let q : LTSeries (IrreducibleCloseds (F i)) := LTSeries.mk ps.length
    (fun j => ⟨Subtype.val ⁻¹' (ps j : Set X),
      by
        let D := ps j
        have hd : (D : Set X) ⊆ ps.last := ps.monotone (Fin.le_last j)
        have hD := hd.trans hsub
        rw [isIrreducible_iff_irreducibleSpace]
        let e : (Subtype.val ⁻¹' (D : Set X) : Set (F i)) ≃ₜ (D : Set X) :=
          (Topology.IsEmbedding.subtypeVal.restrictPreimage (D : Set X)).toHomeomorphOfSurjective
            (fun x => ⟨⟨⟨x, hD x.2⟩, x.2⟩, rfl⟩)
        let : IrreducibleSpace (D : Set X) := isIrreducible_iff_irreducibleSpace.mp D.isIrreducible
        exact e.symm.surjective.irreducibleSpace e.symm.continuous,
      (ps j).isClosed.preimage continuous_subtype_val⟩)
    (fun j l h => by
      have hjl := ps.strictMono h
      have hle : (ps j : Set X) ⊆ ps l := hjl.le
      change (Subtype.val ⁻¹' (ps j : Set X) : Set (F i)) < Subtype.val ⁻¹' (ps l : Set X)
      refine lt_of_le_not_ge (Set.preimage_mono hle) fun h' => hjl.not_ge ?_
      intro x hx
      have hl : (ps l : Set X) ⊆ ps.last := ps.monotone (Fin.le_last l)
      exact h' (show (⟨x, hsub (hl hx)⟩ : F i) ∈ Subtype.val ⁻¹' (ps l : Set X) from hx))
  exact (Order.LTSeries.length_le_krullDim q).trans (hb i)

private abbrev specializationIdeal {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (e : A →ₐ[k] k) : Ideal B :=
  Ideal.span (Set.range fun a => f a - algebraMap k B (e a))

private theorem specializationIdeal_le_ker {k A B C : Type u} [Field k]
    [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    {f : A →ₐ[k] B} {e : A →ₐ[k] k} {g : B →ₐ[k] C}
    (h : g.comp f = (Algebra.ofId k C).comp e) :
    specializationIdeal f e ≤ RingHom.ker g.toRingHom := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨a, rfl⟩
  change g (f a - algebraMap k B (e a)) = 0
  rw [map_sub, g.commutes, sub_eq_zero]
  exact AlgHom.congr_fun h a

private theorem specialization_comp {k A B C : Type u} [Field k]
    [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    {f : A →ₐ[k] B} {e : A →ₐ[k] k} {g : B →ₐ[k] C}
    (h : specializationIdeal f e ≤ RingHom.ker g.toRingHom) :
    g.comp f = (Algebra.ofId k C).comp e := by
  ext a
  have hh := h (Ideal.subset_span ⟨a, rfl⟩ : f a - algebraMap k B (e a) ∈ specializationIdeal f e)
  change g (f a - algebraMap k B (e a)) = 0 at hh
  rw [map_sub, g.commutes, sub_eq_zero] at hh
  exact hh

private theorem trdeg_quotient_le_dimBound {k R : Type u} [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {a b : ℕ}
    (h : (a : Cardinal.{u}) + trdeg k R ≤ (b : Cardinal.{u})) :
    topologicalKrullDim (PrimeSpectrum R) ≤
      SchemeFoundations.ChowCycleSpecs.dimBound ((b : ℤ) - a) := by
  have hab' : (a : Cardinal.{u}) ≤ (b : Cardinal.{u}) := (le_self_add).trans h
  have hab : a ≤ b := by exact_mod_cast hab'
  have hle : trdeg k R ≤ ((b - a : ℕ) : Cardinal.{u}) := by
    apply (Cardinal.add_nat_le_add_nat_iff a).mp
    rwa [add_comm (trdeg k R), ← Nat.cast_add, Nat.sub_add_cancel hab]
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_trdeg (k := k),
    SchemeFoundations.ChowCycleSpecs.dimBound, ite_eq_left (by omega), Int.toNat_sub]
  exact WithBot.coe_le_coe.mpr (Cardinal.toENat_le_natCast.mpr hle)

private theorem dimension_zeroLocus_ker {k D R : Type u} [Field k] [CommRing D] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra k D] [Algebra.FiniteType k D]
    (g : D →ₐ[k] R) (b : WithBot ℕ∞)
    (h : ((trdeg k R).toENat : WithBot ℕ∞) ≤ b) :
    topologicalKrullDim (PrimeSpectrum.zeroLocus (RingHom.ker g.toRingHom : Set D)) ≤ b := by
  let p := RingHom.ker g.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime _
  let j := PrimeSpectrum.comap (Ideal.Quotient.mk p)
  have he := PrimeSpectrum.isClosedEmbedding_comap_of_surjective (D ⧸ p) (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective
  have hr : Set.range j = PrimeSpectrum.zeroLocus (p : Set D) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  rw [← hr, ← IsHomeomorph.topologicalKrullDim_eq _ he.isEmbedding.toHomeomorph.isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_trdeg (k := k)]
  have hb := trdeg_le_of_injective (Ideal.kerLiftAlg g) (Ideal.kerLiftAlg_injective g)
  exact (WithBot.coe_le_coe.mpr (Cardinal.toENat.monotone' hb)).trans h

/-- Over a principal open of the parameter space, bound the dimension of the
closure of the image of the specialized incidence in an affine test. -/
private theorem exists_specialization_image_bound {k A B D : Type u} [Field k]
    [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [CommRing D] [Algebra k D] [Algebra.FiniteType k D]
    (f : A →ₐ[k] B) (d : D →ₐ[k] B) {a b : ℕ} (ha : trdeg k A = (a : Cardinal.{u}))
    (hb : ∀ p ∈ minimalPrimes B, trdeg k (B ⧸ p) ≤ (b : Cardinal.{u})) :
    ∃ s : A, s ≠ 0 ∧
      ∀ (e : A →ₐ[k] k), e s ≠ 0 →
        ∃ E : Set (PrimeSpectrum D), IsClosed E ∧
          topologicalKrullDim E ≤ SchemeFoundations.ChowCycleSpecs.dimBound ((b : ℤ) - a) ∧
          ∀ (g : B →ₐ[k] k), g.comp f = (Algebra.ofId k k).comp e →
            PrimeSpectrum.comap (g.comp d).toRingHom (IsLocalRing.closedPoint k) ∈ E := by
  classical
  obtain ⟨s, hs, hs'⟩ := exists_affine_specialization_bound f ha hb
  refine ⟨s, hs, ?_⟩
  intro e he
  let I := specializationIdeal f e
  let C := B ⧸ I
  let q : B →ₐ[k] C := Ideal.Quotient.mkₐ k I
  have : Algebra.FiniteType k C := inferInstance
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  let P := minimalPrimes C
  let : Finite P := minimalPrimes.finite_of_isNoetherianRing C
  let d' (p : P) := (Ideal.Quotient.mkₐ k p.1).comp (q.comp d)
  let F (p : P) : Set (PrimeSpectrum D) := PrimeSpectrum.zeroLocus
    (RingHom.ker (d' p).toRingHom : Set D)
  have hF (p : P) : IsClosed (F p) := PrimeSpectrum.isClosed_zeroLocus _
  have hdimF (p : P) : topologicalKrullDim (F p) ≤
      SchemeFoundations.ChowCycleSpecs.dimBound ((b : ℤ) - a) := by
    let : p.1.IsPrime := p.2.1.1
    let g : B →ₐ[k] C ⧸ p.1 := (Ideal.Quotient.mkₐ k p.1).comp q
    have hg : Function.Surjective g :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hi : I ≤ RingHom.ker g.toRingHom := by
      intro x hx
      change (Ideal.Quotient.mkₐ k p.1) (q x) = 0
      rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have htr := hs' e g hg he (specialization_comp hi)
    have hh := trdeg_quotient_le_dimBound htr
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_trdeg (k := k)] at hh
    exact dimension_zeroLocus_ker (d' p) _ hh
  let E := ⋃ p, F p
  have hE : IsClosed E := isClosed_iUnion_of_finite hF
  refine ⟨E, hE, dim_le_of_closed_cover hE F hF (Set.Subset.refl _) _ hdimF, ?_⟩
  intro g hg
  let g' : C →ₐ[k] k := Ideal.Quotient.liftₐ I g (specializationIdeal_le_ker hg)
  let P' := RingHom.ker g'.toRingHom
  let : P'.IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hp'⟩ := Ideal.exists_minimalPrimes_le (J := P') bot_le
  refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
  change RingHom.ker (d' ⟨p, hp⟩).toRingHom ≤
    (PrimeSpectrum.comap (g.comp d).toRingHom (IsLocalRing.closedPoint k)).asIdeal
  intro x hx
  have hx' : q (d x) ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hzero : g' (q (d x)) = 0 := hp' hx'
  change g (d x) ∈ (IsLocalRing.closedPoint k).asIdeal
  rw [show (IsLocalRing.closedPoint k).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
    Ideal.mem_bot]
  exact hzero

/-- For a pair of vectors in an affine family, the equations for proportional
images admit a chart whenever a coordinate of their difference after scaling
is nonzero. The auxiliary scale costs one parameter and the linear equations
remove one matrix coefficient per row. -/
theorem exists_secant_specialization_bound {k R D : Type u} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] [CommRing D] [Algebra k D] [Algebra.FiniteType k D]
    {m q : ℕ} (v w : Fin q → R) (j : Fin q) (d : D →ₐ[k] R) (d₀ : ℕ)
    (hd : trdeg k R ≤ (d₀ : Cardinal.{u})) :
    ∃ p : MvPolynomial (Fin m × Fin q) k, p ≠ 0 ∧
      ∀ M : Fin m → Fin q → k, MvPolynomial.eval (fun ab => M ab.1 ab.2) p ≠ 0 →
        ∃ E : Set (PrimeSpectrum D), IsClosed E ∧
          topologicalKrullDim E ≤ SchemeFoundations.ChowCycleSpecs.dimBound ((d₀ : ℤ) + 1 - m) ∧
          ∀ (f : R →ₐ[k] k) (c : k), f (v j) - c * f (w j) ≠ 0 →
            (∀ r, ∑ l, M r l * (f (v l) - c * f (w l)) = 0) →
            PrimeSpectrum.comap (f.comp d).toRingHom (IsLocalRing.closedPoint k) ∈ E := by
  classical
  let R' := MvPolynomial Unit R
  let u (l : Fin q) : R' := MvPolynomial.C (v l) - MvPolynomial.X () * MvPolynomial.C (w l)
  have H (f : R →ₐ[k] k) (c : k) : ∃ f' : R' →ₐ[k] k,
      f'.comp ((Algebra.ofId R R').restrictScalars k) = f ∧
      ∀ l, f' (u l) = f (v l) - c * f (w l) := by
    let f' : R' →ₐ[k] k := ⟨MvPolynomial.eval₂Hom f.toRingHom (fun _ => c), fun a =>
      (MvPolynomial.eval₂Hom_C f.toRingHom (fun _ : Unit => c) (algebraMap k R a)).trans
        (f.commutes a)⟩
    refine ⟨f', AlgHom.ext fun a => MvPolynomial.eval₂Hom_C f.toRingHom _ a, ?_⟩
    intro l
    simp only [u, map_sub, map_mul]
    change MvPolynomial.eval₂Hom f.toRingHom _ (MvPolynomial.C (v l)) -
      MvPolynomial.eval₂Hom f.toRingHom _ (MvPolynomial.X ()) *
        MvPolynomial.eval₂Hom f.toRingHom _ (MvPolynomial.C (w l)) = _
    simp
  by_cases hj : u j = 0
  · refine ⟨1, one_ne_zero, fun _ _ => ⟨∅, isClosed_empty, ?_, ?_⟩⟩
    · exact dim_le_of_closed_cover isClosed_empty (fun a : Empty => a.elim)
        (fun a => a.elim) (Set.empty_subset _) _ (fun a => a.elim)
    · intro f c hf _
      obtain ⟨f', _, he⟩ := H f c
      exact (hf ((he j).symm.trans ((congrArg f' hj).trans (map_zero f')))).elim
  let B := MatrixChartRing m u j
  let A := MvPolynomial (Fin m × Fin q) k
  let di : D →ₐ[k] B := ((Algebra.ofId R B).restrictScalars k).comp d
  have ha : trdeg k A = ((m * q : ℕ) : Cardinal.{u}) := by
    simp [A, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype]
  have hb : ∀ p ∈ minimalPrimes B,
      trdeg k (B ⧸ p) ≤ ((d₀ + 1 + m * (q - 1) : ℕ) : Cardinal.{u}) := by
    intro p _
    apply (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective).trans
    rw [trdeg_matrixChart (k := k) u j hj, trdeg_polynomial (k := k) Unit]
    simpa only [Fintype.card_unit, Nat.cast_one, Nat.cast_add] using
      add_le_add_left (add_le_add_left hd (1 : Cardinal.{u})) ((m * (q - 1) : ℕ) : Cardinal.{u})
  obtain ⟨p, hp, hE⟩ := exists_specialization_image_bound (chartMatrixMap (k := k) u j) di ha hb
  refine ⟨p, hp, ?_⟩
  intro M hM
  let e : A →ₐ[k] k := MvPolynomial.aeval (fun ab => M ab.1 ab.2)
  obtain ⟨E, hclosed, hdim, hpts⟩ := hE e hM
  have hq : 0 < q := Nat.zero_lt_of_lt j.isLt
  have hcount : m * q = m * (q - 1) + m := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  have hinteger : ((d₀ + 1 + m * (q - 1) : ℕ) : ℤ) - (m * q : ℕ) =
      (d₀ : ℤ) + 1 - m := by rw [hcount]; push_cast; omega
  rw [hinteger] at hdim
  refine ⟨E, hclosed, hdim, ?_⟩
  intro f c hf hv
  obtain ⟨f', hf', huv⟩ := H f c
  obtain ⟨g, hg, hgg⟩ := exists_matrixChart_evaluation u j f' (by rw [huv]; exact hf)
    M (by simpa only [huv] using hv)
  have heq : (g.comp di) = f.comp d := by
    ext x
    have hg' := AlgHom.congr_fun hg (algebraMap R R' (d x))
    have hf'' := AlgHom.congr_fun hf' (d x)
    change g (algebraMap R' B (algebraMap R R' (d x))) = f (d x)
    exact hg'.trans hf''
  rw [← heq]
  apply hpts g
  exact hgg.trans (AlgHom.ext fun _ => rfl)

end AffineImages

section Collisions

open LinearAlgebraicGroups.Specs.ProjectiveSpaces (coordinateRatio)
open private ratio_self from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.ProjectiveSpaces
open Topology
open scoped TensorProduct

private theorem dim_le_of_open_cover {X : Type*} [TopologicalSpace X] {ι : Type*}
    {U : ι → Type*} [∀ j, TopologicalSpace (U j)] (u : ∀ j, U j → X)
    (hu : ∀ j, IsOpenEmbedding (u j)) (hc : ∀ x, ∃ j, x ∈ Set.range (u j))
    {b : WithBot ℕ∞} (hb : ∀ j, topologicalKrullDim (U j) ≤ b) :
    topologicalKrullDim X ≤ b := by
  rw [topologicalKrullDim, Order.krullDim]
  refine sSup_le ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨x, hx⟩ := p.head.isIrreducible.nonempty
  obtain ⟨j, ⟨y, rfl⟩⟩ := hc x
  let E := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (u j) (hu j)
  let p' : LTSeries (IrreducibleCloseds (U j)) :=
    LTSeries.mk p.length (fun l => E.symm ⟨p l, ⟨y, p.head_le l hx⟩⟩)
      (fun _ _ h => E.symm.strictMono (p.strictMono h))
  exact (Order.LTSeries.length_le_krullDim p').trans (hb j)

private theorem dim_le_of_open_cover_subspace {X : Type*} [TopologicalSpace X] {ι : Type*}
    {U : ι → Type*} [∀ j, TopologicalSpace (U j)] (u : ∀ j, U j → X)
    (hu : ∀ j, IsOpenEmbedding (u j)) (hc : ∀ x, ∃ j, x ∈ Set.range (u j))
    (S : Set X) {b : WithBot ℕ∞} (hb : ∀ j, topologicalKrullDim ((u j) ⁻¹' S) ≤ b) :
    topologicalKrullDim S ≤ b := by
  apply dim_le_of_open_cover (u := fun j => S.restrictPreimage (u j)) _ _ hb
  · intro j
    exact (hu j).restrictPreimage S
  · intro x
    obtain ⟨j, y, hy⟩ := hc x.1
    have hy' : y ∈ u j ⁻¹' S := by
      change u j y ∈ S
      rw [hy]
      exact x.2
    exact ⟨j, ⟨⟨y, hy'⟩, Subtype.ext hy⟩⟩

private theorem finiteType_tensor {k A B : Type u} [Field k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (hA : Algebra.FiniteType k A) (hB : Algebra.FiniteType k B) :
    Algebra.FiniteType k (A ⊗[k] B) :=
  Algebra.FiniteType.trans (S := A) hA (Algebra.FiniteType.baseChange A)

private theorem affineTensor_domain_dimension {k A B : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    {a b : ℕ} (ha : topologicalKrullDim (PrimeSpectrum A) = (a : WithBot ℕ∞))
    (hb : topologicalKrullDim (PrimeSpectrum B) = (b : WithBot ℕ∞)) :
    IsDomain (A ⊗[k] B) ∧ trdeg k (A ⊗[k] B) = ((a + b : ℕ) : Cardinal.{u}) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let g := Spec.map (CommRingCat.ofHom (algebraMap k B))
  have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType g := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨hI, hdim⟩ := SchemeFoundations.ProperIntersectionTorCycle.integralProductDimension
    (k := k) f g a b ha hb
  let e : pullback f g ≅ Spec (.of (A ⊗[k] B)) := pullbackSpecIso k A B
  have : IsIntegral (Spec (.of (A ⊗[k] B))) := IsIntegral.of_isIso e.hom
  have : IsDomain (A ⊗[k] B) := (affine_isIntegral_iff (CommRingCat.of (A ⊗[k] B))).mp inferInstance
  have : Algebra.FiniteType k (A ⊗[k] B) := finiteType_tensor (k := k) (A := A) (B := B) inferInstance inferInstance
  refine ⟨inferInstance, Cardinal.toENat_eq_natCast.mp (WithBot.coe_injective ?_)⟩
  have he := IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph
  rw [hdim] at he
  change topologicalKrullDim (PrimeSpectrum (A ⊗[k] B)) = _ at he
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_trdeg (k := k)] at he
  exact he

private theorem homogeneous_eval_scale {k : Type u} [Field k] {N : ℕ}
    (v : Index.{u} N → k) (c : k) (g : Coordinates k N) (m : ℕ)
    (hg : g.IsHomogeneous m) :
    MvPolynomial.eval (fun j => c * v j) g = c ^ m * MvPolynomial.eval v g := by
  classical
  rw [g.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hw' := hg (MvPolynomial.mem_support_iff.mp hw)
  rw [Finsupp.weight_apply] at hw'
  change w.sum (fun _ n => n • (1 : ℕ)) = m at hw'
  simp only [nsmul_eq_mul, mul_one, Finsupp.sum] at hw'
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  change g.coeff w * (∏ j ∈ w.support, (c * v j) ^ w j) =
    c ^ m * (g.coeff w * ∏ j ∈ w.support, v j ^ w j)
  change (∑ j ∈ w.support, w j) = m at hw'
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw']
  ring

private theorem projectivePoint_eq_of_scale {k : Type u} [Field k] {N : ℕ}
    {a b : Fin (N + 1)} (f : projChartRing (k := k) a →ₐ[k] k)
    (g : projChartRing (k := k) b →ₐ[k] k) (c : k)
    (he : ∀ l, evaluateCoordinates a f.toRingHom l = c * evaluateCoordinates b g.toRingHom l) :
    projChart (k := k) a (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k)) =
      projChart (k := k) b (Spec.map (CommRingCat.ofHom g.toRingHom) (IsLocalRing.closedPoint k)) := by
  have hc : c ≠ 0 := by
    intro h
    have hh := he a
    change f (coordinateRatio k (Index.{u} N) (ULift.up a) (ULift.up a)) = _ at hh
    rw [ratio_self, map_one, h, zero_mul] at hh
    exact one_ne_zero hh
  apply projectivePoint_ext_basicOpen
  intro m hm p hp
  rw [chartPoint_mem_basicOpen a f p m hp hm, chartPoint_mem_basicOpen b g p m hp hm]
  have he' : (evaluateCoordinates a f.toRingHom ∘ ULift.down) =
      fun j => c * (evaluateCoordinates b g.toRingHom ∘ ULift.down) j := funext fun j => he j.down
  rw [he', homogeneous_eval_scale _ c p m hp, mul_ne_zero_iff]
  simp [hc]

private theorem exists_nonzero_applyForms {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) {j : Fin (N + 1)} (f : projChartRing (k := k) j →ₐ[k] k)
    (hx : projChart (k := k) j (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k))
      ∈ L.domain) :
    ∃ r, applyForms L (evaluateCoordinates j f.toRingHom) r ≠ 0 := by
  obtain ⟨r, hr⟩ := Opens.mem_iSup.mp hx
  exact ⟨r, (chart_basicOpen_iff j f _ (L.forms.2 (MvPolynomial.isHomogeneous_X _ _))).mp hr⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pivot_of_collision {k : Type u} [Field k] {N n : ℕ}
    (M : Fin (n + 1) → Fin (N + 1) → k) (hM : LinearIndependent k (matrixForm M))
    {a b : Fin (N + 1)} (f : projChartRing (k := k) a →ₐ[k] k)
    (g : projChartRing (k := k) b →ₐ[k] k)
    (L : Projection (k := k) N n) (hL : L = projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hM)
    (p : L.domain.toScheme ⟶ P k n) (hp : L.IsMap p) (x y : L.domain.toScheme)
    (hx : L.domain.ι x = projChart (k := k) a
      (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k)))
    (hy : L.domain.ι y = projChart (k := k) b
      (Spec.map (CommRingCat.ofHom g.toRingHom) (IsLocalRing.closedPoint k)))
    (hne : x ≠ y) (hxy : p x = p y) :
    ∃ (c : k) (j : Fin (N + 1)),
      evaluateCoordinates a f.toRingHom j - c * evaluateCoordinates b g.toRingHom j ≠ 0 ∧
      ∀ r, ∑ l, M r l * (evaluateCoordinates a f.toRingHom l -
        c * evaluateCoordinates b g.toRingHom l) = 0 := by
  let v := evaluateCoordinates a f.toRingHom
  let w := evaluateCoordinates b g.toRingHom
  obtain ⟨r, hr⟩ := exists_nonzero_applyForms L g (hy ▸ y.2)
  obtain ⟨s, hs⟩ := exists_nonzero_applyForms L f (hx ▸ x.2)
  have hh := (projection_point_formula L p hp y b g hy r hr).symm.trans
    (hxy.symm.trans (projection_point_formula L p hp x a f hx s hs))
  obtain ⟨c, hc⟩ := imageVectors_proportional (applyForms L w) (applyForms L v)
    (coordinate k r) (coordinate k s)
    (by rw [coordinate, MvPolynomial.eval_X]; exact hr)
    (by rw [coordinate, MvPolynomial.eval_X]; exact hs)
    (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_X _ _) hh r hr
  have hd : ∃ j, v j - c * w j ≠ 0 := by
    by_contra! h
    apply hne
    apply L.domain.ι.isOpenEmbedding.injective
    rw [hx, hy]
    exact projectivePoint_eq_of_scale f g c (fun j => sub_eq_zero.mp (h j))
  obtain ⟨j, hj⟩ := hd
  refine ⟨c, j, hj, fun r => ?_⟩
  have hcr := hc r
  have he (u : Fin (N + 1) → k) :
      applyForms L u r = ∑ l, M r l * u l := by
    rw [hL]
    exact (congrArg (MvPolynomial.eval (u ∘ ULift.down))
      (projectionOfForms_coordinate (matrixForm M) (matrixForm_homogeneous M) hM r)).trans
        (matrixForm_eval M r u)
  rw [he, he, Finset.mul_sum] at hcr
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c]
  exact sub_eq_zero.mpr hcr

private theorem dim_embeddedChart {k : Type u} [Field k] {N : ℕ}
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ P k N) [IsClosedImmersion i] (j : Fin (N + 1))
    [Nonempty (Spec (embeddedChartRing i j))] :
    topologicalKrullDim (PrimeSpectrum (embeddedChartRing i j)) = topologicalKrullDim Y := by
  let V := (embeddedChartInclusion i j).opensRange
  let e : Spec (embeddedChartRing i j) ≃ₜ V :=
    (embeddedChartInclusion i j).isOpenEmbedding.isEmbedding.toHomeomorph
  have : Nonempty V := Nonempty.map e inferInstance
  have : QuasiCompact (projectiveSpace k N).hom := inferInstance
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).trans
    (SchemeFoundations.IntegralSchemeDimension.open_dimension k Y (i ≫ (projectiveSpace k N).hom) V)

private theorem embeddedChart_point_formula {k : Type u} [Field k] {N : ℕ}
    {Y : Scheme.{u}} (i : Y ⟶ P k N) [IsClosedImmersion i] (a : Fin (N + 1))
    (f : embeddedChartRing i a →ₐ[k] k) :
    i (embeddedChartInclusion i a (PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k))) =
      projChart (k := k) a (Spec.map (CommRingCat.ofHom (f.toRingHom.comp (chartRestriction i a)))
        (IsLocalRing.closedPoint k)) := by
  have h := congrArg (fun m : Spec (embeddedChartRing i a) ⟶ P k N =>
    m (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k))) (embeddedChart_fac i a)
  exact h

private theorem closed_preimage_point {Z X : Scheme.{u}} (z : Z ⟶ X) [IsClosedImmersion z]
    {s : Z} (hs : IsClosed ({z s} : Set X)) : IsClosed ({s} : Set Z) := by
  have hpre : z ⁻¹' {z s} = ({s} : Set Z) := by
    ext x
    exact z.isClosedEmbedding.injective.eq_iff
  rw [← hpre]
  exact hs.preimage z.continuous

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private theorem exists_collision_chart_polynomial {k : Type u} [Field k] [IsAlgClosed k] {N n : ℕ}
    {X Z T : Scheme.{u}} [IsIntegral Z] [IsIntegral T]
    (i : X ⟶ P k N) [IsClosedImmersion i]
    (z : Z ⟶ X) [IsClosedImmersion z] (t : T ⟶ X) [IsClosedImmersion t]
    {d e : ℕ} (hZ : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (hT : topologicalKrullDim T = (e : WithBot ℕ∞)) (a b j : Fin (N + 1)) :
    ∃ P₀ : MvPolynomial (Fin (n + 1) × Fin (N + 1)) k, P₀ ≠ 0 ∧
      ∀ (M : Fin (n + 1) → Fin (N + 1) → k),
        MvPolynomial.eval (fun ab => M ab.1 ab.2) P₀ ≠ 0 →
        ∃ E : Set (PrimeSpectrum (embeddedChartRing (t ≫ i) b)), IsClosed E ∧
          topologicalKrullDim E ≤ SchemeFoundations.ChowCycleSpecs.dimBound ((d : ℤ) + e - n) ∧
          ∀ (f : embeddedChartRing (z ≫ i) a →ₐ[k] k)
            (g : embeddedChartRing (t ≫ i) b →ₐ[k] k) (c : k),
            f (chartVector (z ≫ i) a j) - c * g (chartVector (t ≫ i) b j) ≠ 0 →
            (∀ r, ∑ l, M r l *
              (f (chartVector (z ≫ i) a l) - c * g (chartVector (t ≫ i) b l)) = 0) →
            PrimeSpectrum.comap g.toRingHom (IsLocalRing.closedPoint k) ∈ E := by
  classical
  let A := embeddedChartRing (z ≫ i) a
  let B := embeddedChartRing (t ≫ i) b
  have empty :
      ∀ (h : ¬Nonempty (Spec A) ∨ ¬Nonempty (Spec B)),
        ∀ (f : A →ₐ[k] k) (g : B →ₐ[k] k),
          PrimeSpectrum.comap g.toRingHom (IsLocalRing.closedPoint k) ∈
            (∅ : Set (PrimeSpectrum B)) := by
    rintro (hn | hn) f g
    · exact (hn ⟨PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k)⟩).elim
    · exact (hn ⟨PrimeSpectrum.comap g.toRingHom (IsLocalRing.closedPoint k)⟩).elim
  by_cases hA : Nonempty (Spec A)
  · by_cases hB : Nonempty (Spec B)
    · let : IsDomain A := embeddedChart_isDomain (z ≫ i) a
      let : IsDomain B := embeddedChart_isDomain (t ≫ i) b
      obtain ⟨hI, htr⟩ := affineTensor_domain_dimension (k := k) (A := A) (B := B)
        ((dim_embeddedChart (z ≫ i) a).trans hZ) ((dim_embeddedChart (t ≫ i) b).trans hT)
      let R := A ⊗[k] B
      have hAft : Algebra.FiniteType k A := embeddedChart_finiteType (z ≫ i) a
      have hBft : Algebra.FiniteType k B := embeddedChart_finiteType (t ≫ i) b
      have : Algebra.FiniteType k R := finiteType_tensor (k := k) (A := A) (B := B) hAft hBft
      let va (l : Fin (N + 1)) : R := (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)) (chartVector (z ≫ i) a l)
      let vb (l : Fin (N + 1)) : R := (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)) (chartVector (t ≫ i) b l)
      let ιB : B →ₐ[k] R := Algebra.TensorProduct.includeRight
      obtain ⟨p, hp, hgood⟩ := exists_secant_specialization_bound (m := n + 1) va vb j ιB
        (d + e) htr.le
      refine ⟨p, hp, ?_⟩
      intro M hM
      obtain ⟨E, hE, hdim, hpts⟩ := hgood M hM
      refine ⟨E, hE, ?_, ?_⟩
      · have heq : ((d + e : ℕ) : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = (d : ℤ) + e - n := by
          push_cast
          ring
        rwa [heq] at hdim
      · intro f g c hj hM
        have hcomm (x : A) (y : B) : Commute (f x) (g y) := Commute.all _ _
        let h : R →ₐ[k] k := Algebra.TensorProduct.lift f g hcomm
        have heA l : h (va l) = f (chartVector (z ≫ i) a l) :=
          AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft f g hcomm) _
        have heB l : h (vb l) = g (chartVector (t ≫ i) b l) :=
          AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeRight' f g hcomm) _
        have hres := hpts h c (by simpa only [heA, heB] using hj)
          (by simpa only [heA, heB] using hM)
        rw [show h.comp ιB = g from Algebra.TensorProduct.lift_comp_includeRight' f g hcomm] at hres
        exact hres
    · refine ⟨1, one_ne_zero, fun _ _ => ⟨∅, isClosed_empty, ?_, fun f g _ _ _ =>
        empty (Or.inr hB) f g⟩⟩
      exact dim_le_of_closed_cover isClosed_empty (fun a : Empty => a.elim)
        (fun a => a.elim) (Set.empty_subset _) _ (fun a => a.elim)
  · refine ⟨1, one_ne_zero, fun _ _ => ⟨∅, isClosed_empty, ?_, fun f g _ _ _ =>
      empty (Or.inl hA) f g⟩⟩
    exact dim_le_of_closed_cover isClosed_empty (fun a : Empty => a.elim)
      (fun a => a.elim) (Set.empty_subset _) _ (fun a => a.elim)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_collision_polynomial {k : Type u} [Field k] [IsAlgClosed k] {N n : ℕ}
    {X Z T : Scheme.{u}} [IsIntegral Z] [IsIntegral T]
    (i : X ⟶ P k N) [IsClosedImmersion i]
    (z : Z ⟶ X) [IsClosedImmersion z] (t : T ⟶ X) [IsClosedImmersion t]
    {d e : ℕ} (hZ : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (hT : topologicalKrullDim T = (e : WithBot ℕ∞)) :
    ∃ P₀ : MvPolynomial (Fin (n + 1) × Fin (N + 1)) k, P₀ ≠ 0 ∧
      ∀ (M : Fin (n + 1) → Fin (N + 1) → k),
        MvPolynomial.eval (fun ab => M ab.1 ab.2) P₀ ≠ 0 →
        ∀ (hM : LinearIndependent k (matrixForm M)),
          let L := projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hM
          ∀ (i' : X ⟶ L.domain.toScheme), i' ≫ L.domain.ι = i →
          ∀ (p : L.domain.toScheme ⟶ P k n), L.IsMap p →
            topologicalKrullDim (collisionClosure (i' ≫ p) z (Set.range t)) ≤
              SchemeFoundations.ChowCycleSpecs.dimBound ((d : ℤ) + e - n) := by
  classical
  let J := Fin (N + 1)
  have hh (u : J × J × J) := exists_collision_chart_polynomial (n := n) i z t hZ hT
    u.1 u.2.1 u.2.2
  choose P₀ hP₀ hgood using hh
  refine ⟨∏ u, P₀ u, Finset.prod_ne_zero_iff.mpr (fun u _ => hP₀ u), ?_⟩
  intro M hprod hM L i' hi' p hp
  have hval (a b j : J) : MvPolynomial.eval (fun ab => M ab.1 ab.2) (P₀ (a, b, j)) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff] at hprod
    exact hprod _ (Finset.mem_univ _)
  let F : Set X := {x | x ∈ Set.range t ∧ IsClosed ({x} : Set X) ∧
    ∃ s : Z, IsClosed ({z s} : Set X) ∧ z s ≠ x ∧ (i' ≫ p) (z s) = (i' ≫ p) x}
  have hFt : closure F ⊆ Set.range t :=
    t.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr fun _ hx => hx.1
  change topologicalKrullDim (closure F) ≤ _
  let eF : (t ⁻¹' closure F) ≃ₜ closure F :=
    (t.isClosedEmbedding.isEmbedding.restrictPreimage (closure F)).toHomeomorphOfSurjective
      (by rintro ⟨x, hx⟩; obtain ⟨y, rfl⟩ := hFt hx; exact ⟨⟨y, hx⟩, rfl⟩)
  rw [← IsHomeomorph.topologicalKrullDim_eq _ eF.isHomeomorph]
  apply dim_le_of_open_cover_subspace (U := fun b : J => Spec (embeddedChartRing (t ≫ i) b))
    (u := fun b => (embeddedChartInclusion (t ≫ i) b : Spec (embeddedChartRing (t ≫ i) b) → T))
    (fun b => (embeddedChartInclusion (t ≫ i) b).isOpenEmbedding)
    (exists_embeddedChart (t ≫ i))
  intro b
  let v := embeddedChartInclusion (t ≫ i) b
  have hpre : (v ⁻¹' (t ⁻¹' closure F)) = closure (v ⁻¹' (t ⁻¹' F)) := by
    rw [← v.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage v.continuous,
      t.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_inter_range, Set.inter_eq_left.mpr (fun _ hx => hx.1)]
  rw [hpre]
  have hE (u : J × J) := hgood (u.1, b, u.2) M (hval u.1 b u.2)
  choose E hclosed hdim hpts using hE
  apply dim_le_of_closed_cover isClosed_closure E hclosed _ _ hdim
  apply (isClosed_iUnion_of_finite hclosed).closure_subset_iff.mpr
  intro q hq
  change t (v q) ∈ F at hq
  obtain ⟨_, htq, s, hs, hne, hπ⟩ := hq
  obtain ⟨a, o, ho⟩ := exists_embeddedChart (z ≫ i) s
  obtain ⟨f, hf⟩ := exists_chartEvaluation (z ≫ i) a s (closed_preimage_point z hs) o ho
  obtain ⟨g, hg⟩ := exists_chartEvaluation (t ≫ i) b (v q) (closed_preimage_point t htq) q rfl
  let f' : projChartRing (k := k) a →ₐ[k] k :=
    ⟨f.toRingHom.comp (chartRestriction (z ≫ i) a), f.commutes⟩
  let g' : projChartRing (k := k) b →ₐ[k] k :=
    ⟨g.toRingHom.comp (chartRestriction (t ≫ i) b), g.commutes⟩
  have hs' := embeddedChart_point_formula (z ≫ i) a f
  have ht' := embeddedChart_point_formula (t ≫ i) b g
  rw [show PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k) = o from hf, ho] at hs'
  rw [show PrimeSpectrum.comap g.toRingHom (IsLocalRing.closedPoint k) = q from hg] at ht'
  have hf' : L.domain.ι (i' (z s)) = projChart (k := k) a
      (Spec.map (CommRingCat.ofHom f'.toRingHom) (IsLocalRing.closedPoint k)) := by
    change (i' ≫ L.domain.ι) (z s) = _
    rw [hi']
    exact hs'
  have hg' : L.domain.ι (i' (t (v q))) = projChart (k := k) b
      (Spec.map (CommRingCat.ofHom g'.toRingHom) (IsLocalRing.closedPoint k)) := by
    change (i' ≫ L.domain.ι) (t (v q)) = _
    rw [hi']
    exact ht'
  have hne' : i' (z s) ≠ i' (t (v q)) := by
    intro h
    apply hne
    apply i.isClosedEmbedding.injective
    have hfac (x : X) : L.domain.ι (i' x) = i x :=
      congrArg (fun f : X ⟶ P k N => f x) hi'
    exact (hfac (z s)).symm.trans ((congrArg L.domain.ι h).trans (hfac (t (v q))))
  obtain ⟨c, j, hj, hrow⟩ :=
    exists_pivot_of_collision M hM f' g' L rfl p hp _ _ hf' hg' hne' hπ
  exact Set.mem_iUnion.mpr ⟨(a, j), hg ▸ hpts (a, j) f g c hj hrow⟩

end Collisions

section SampleConditions

private theorem projectedPoint_isClosed {k : Type u} [Field k] [IsAlgClosed k] {N : ℕ}
    (v : Fin (N + 1) → k) (g : Coordinates k N)
    (hg : MvPolynomial.eval (v ∘ ULift.down) g ≠ 0) (hd : g ∈ grading k N 1) :
    IsClosed ({projectedPoint v g hg hd} : Set (P k N)) := by
  let e : Spec (.of k) ⟶ P k N := Spec.map (CommRingCat.ofHom (evaluationOnAway v g hg)) ≫
    Proj.awayι (grading k N) g hd Nat.one_pos
  have h : e ≫ (projectiveSpace k N).hom = 𝟙 _ := by
    change (_ ≫ Proj.awayι (grading k N) g hd Nat.one_pos) ≫
      (Proj.toSpecZero (grading k N) ≫ Spec.map (CommRingCat.ofHom
        (LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k (Index.{u} N)))) = _
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_id]
    apply congrArg Spec.map
    ext a
    let ha : MvPolynomial.C a ∈ grading k N (0 • 1) := MvPolynomial.isHomogeneous_C _ _
    change evaluationOnAway v g hg (HomogeneousLocalization.Away.mk (grading k N) hd 0
      (MvPolynomial.C a) ha) = a
    rw [evaluationOnAway_mk, pow_zero, div_one, MvPolynomial.eval_C]
  exact ((pointEquivClosedPoint (projectiveSpace k N).hom) ⟨e, h⟩).2

private theorem isClosed_projection_image {k : Type u} [Field k] [IsAlgClosed k] {N n : ℕ}
    {X : Scheme.{u}} (i : X ⟶ P k N) [IsClosedImmersion i]
    (L : Projection (k := k) N n) (i' : X ⟶ L.domain.toScheme)
    (hi' : i' ≫ L.domain.ι = i) (p : L.domain.toScheme ⟶ P k n) (hp : L.IsMap p)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    IsClosed ({(i' ≫ p) x} : Set (P k n)) := by
  obtain ⟨j, s, hs⟩ := exists_embeddedChart i x
  obtain ⟨f, hf⟩ := exists_chartEvaluation i j x hx s hs
  let f' : projChartRing (k := k) j →ₐ[k] k :=
    ⟨f.toRingHom.comp (chartRestriction i j), f.commutes⟩
  have h := embeddedChart_point_formula i j f
  rw [show PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k) = s from hf, hs] at h
  have he : L.domain.ι (i' x) = projChart (k := k) j
        (Spec.map (CommRingCat.ofHom f'.toRingHom) (IsLocalRing.closedPoint k)) := by
    change (i' ≫ L.domain.ι) x = _
    rw [hi']
    exact h
  obtain ⟨r, hr⟩ := exists_nonzero_applyForms L f' (he ▸ (i' x).2)
  have hd := projection_point_formula L p hp (i' x) j f' he r hr
  change IsClosed ({p (i' x)} : Set (P k n))
  rw [hd]
  exact projectedPoint_isClosed _ _ _ _

private theorem dim_bound_lt_zero_empty {X : Type*} [TopologicalSpace X] (S : Set X)
    {r : ℤ} (hr : r < 0) (h : topologicalKrullDim S ≤ SchemeFoundations.ChowCycleSpecs.dimBound r) :
    S = ∅ := by
  rw [SchemeFoundations.ChowCycleSpecs.dimBound, ite_eq_right (not_le.mpr hr)] at h
  by_contra! hn
  obtain ⟨x⟩ := hn.to_subtype
  let Z : IrreducibleCloseds S := ⟨closure ({x} : Set S),
    (isIrreducible_singleton (x := x)).closure, isClosed_closure⟩
  have hz : (0 : WithBot ℕ∞) ≤ topologicalKrullDim S :=
    Order.LTSeries.length_le_krullDim (RelSeries.singleton {ab | ab.1 < ab.2} Z)
  exact (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞))) (hz.trans h)

private theorem exists_sample_polynomial {k : Type u} [Field k] [IsAlgClosed k] {N n d : ℕ}
    {X Z : Scheme.{u}} [IsIntegral Z]
    (i : X ⟶ P k N) [IsClosedImmersion i] (z : Z ⟶ X) [IsClosedImmersion z]
    (hZ : topologicalKrullDim Z = (d : WithBot ℕ∞)) (hd : d < n)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ P₀ : MvPolynomial (Fin (n + 1) × Fin (N + 1)) k, P₀ ≠ 0 ∧
      ∀ (M : Fin (n + 1) → Fin (N + 1) → k),
        MvPolynomial.eval (fun ab => M ab.1 ab.2) P₀ ≠ 0 →
        ∀ (hM : LinearIndependent k (matrixForm M)),
          let L := projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hM
          ∀ (i' : X ⟶ L.domain.toScheme), i' ≫ L.domain.ι = i →
          ∀ (p : L.domain.toScheme ⟶ P k n), L.IsMap p →
            ∀ s : Z, (i' ≫ p) (z s) = (i' ≫ p) x → z s = x := by
  let f := i ≫ (projectiveSpace k N).hom
  let t := pointOfClosedPoint f x hx
  have : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id f t (pointOfClosedPoint_comp f x hx)
  have ht : Set.range t = {x} := by
    refine Set.range_eq_singleton fun s => pointOfClosedPoint_apply f x hx s
  have hdim : topologicalKrullDim (Spec (.of k)) = 0 := by
    change topologicalKrullDim (PrimeSpectrum k) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  obtain ⟨P₀, hp, hP⟩ := exists_collision_polynomial (n := n) i z t hZ hdim
  refine ⟨P₀, hp, ?_⟩
  intro M hMv hM L i' hi' p hp' s hs
  let π := i' ≫ p
  have hnot := dim_bound_lt_zero_empty (collisionClosure π z (Set.range t))
    (show (d : ℤ) + 0 - n < 0 by omega) (hP M hMv hM i' hi' p hp')
  let C : Set Z := (z ≫ π) ⁻¹' {π x}
  have hCx : IsClosed C := (isClosed_projection_image i L i' hi' p hp' x hx).preimage
    (z ≫ π).continuous
  have hcz : C ⊆ z ⁻¹' {x} := by
    have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (z ≫ f)
    rw [← hCx.closure_eq, ← JacobsonSpace.closure_inter_closedPoints_eq_closure hCx.isLocallyClosed]
    apply (hx.preimage z.continuous).closure_subset_iff.mpr
    intro s' hs'
    by_contra! hne
    have hq : x ∈ collisionClosure π z (Set.range t) :=
      subset_closure ⟨ht.symm ▸ Set.mem_singleton _, hx, s',
        by simpa only [Set.image_singleton] using z.isClosedEmbedding.isClosedMap _ hs'.2,
        hne, hs'.1⟩
    rw [hnot] at hq
    exact hq
  exact hcz hs

end SampleConditions


/-- Impose the collision and singleton conditions together with prescribed
nonvanishing conditions on the same projection matrix. -/
theorem exists_projection_with_collision_bounds {k : Type u} [Field k] [IsAlgClosed k]
    {N n d : ℕ} (hn : n ≤ N) (hd : d < n) {X Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Z] (i : X ⟶ P k N) [IsClosedImmersion i]
    (z : Z ⟶ X) [IsClosedImmersion z]
    (hX : topologicalKrullDim X = (n : WithBot ℕ∞))
    (hZ : topologicalKrullDim Z = (d : WithBot ℕ∞))
    {ι : Type u} [Finite ι] {T : ι → Scheme.{u}} [∀ j, IsIntegral (T j)]
    (t : ∀ j, T j ⟶ X) [∀ j, IsClosedImmersion (t j)]
    (tdim : ι → ℕ) (ht : ∀ j, topologicalKrullDim (T j) = (tdim j : WithBot ℕ∞))
    (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({x} : Set X))
    {κ : Type u} [Finite κ] (f : κ → MvPolynomial (Fin (n + 1) × Fin (N + 1)) k)
    (hf : ∀ a, f a ≠ 0) :
    ∃ (M : Fin (n + 1) → Fin (N + 1) → k) (hM : LinearIndependent k (matrixForm M)),
      let L := projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hM
      ∃ (i' : X ⟶ L.domain.toScheme), i' ≫ L.domain.ι = i ∧
        (∀ a, MvPolynomial.eval (fun ij => M ij.1 ij.2) (f a) ≠ 0) ∧
        ∀ (p : L.domain.toScheme ⟶ P k n), L.IsMap p →
          let π := i' ≫ p
          (∀ j, topologicalKrullDim (collisionClosure π z (Set.range (t j))) ≤
            SchemeFoundations.ChowCycleSpecs.dimBound ((d : ℤ) + tdim j - n)) ∧
          (∀ x ∈ S, ∀ s : Z, π (z s) = π x → z s = x) := by
  classical
  have H (j : ι) := exists_collision_polynomial (n := n) i z (t j) hZ (ht j)
  choose q hq htest using H
  have H' (x : S) := exists_sample_polynomial (n := n) i z hZ hd x.1 (hS x.1 x.2)
  choose w hw hsample using H'
  let family : ι ⊕ (S ⊕ κ) → MvPolynomial (Fin (n + 1) × Fin (N + 1)) k :=
    Sum.elim q (Sum.elim w f)
  have hfamily : ∀ a, family a ≠ 0 := by
    rintro (j | (x | a))
    · exact hq j
    · exact hw x
    · exact hf a
  obtain ⟨M, hM, i', hi', hvan⟩ :=
    exists_projection_disjoint_with_conditions i hn hX family hfamily
  refine ⟨M, hM, i', hi', (fun a => hvan (.inr (.inr a))), ?_⟩
  intro p hp
  refine ⟨(fun j => htest j M (hvan (.inl j)) hM i' hi' p hp),
    fun x hx => hsample ⟨x, hx⟩ M (hvan (.inr (.inl ⟨x, hx⟩))) hM i' hi' p hp⟩


open HomogeneousLocalization in
set_option backward.isDefEq.respectTransparency false in
private theorem multiply_coordinate_ratios_on_overlap {k : Type u} [Field k] {N : ℕ}
    {a b c : Coordinates k N} (ha : a ∈ grading k N 1) (hb : b ∈ grading k N 1)
    (hc : c ∈ grading k N 1) :
    awayMap (grading k N) hb (show a * b = a * b from rfl)
      (Away.mk (grading k N) ha 1 b (by simpa using hb)) *
    awayMap (grading k N) ha (mul_comm a b)
      (Away.mk (grading k N) hb 1 c (by simpa using hc)) =
    awayMap (grading k N) hb (show a * b = a * b from rfl)
      (Away.mk (grading k N) ha 1 c (by simpa using hc)) := by
  apply val_injective
  simp only [val_mul, awayMap_mk, Away.val_mk, pow_one, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  change (1 : Coordinates k N) * ((a * b) * (b * b * (c * a))) =
    1 * (((a * b) * (a * b)) * (c * b))
  ring


open LinearAlgebraicGroups.Specs.ProjectiveSpaces (coordinateRatio) in
private theorem chartVector_generates {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (i : X ⟶ P k N) [IsClosedImmersion i] (j : Fin (N + 1)) :
    Algebra.adjoin k (Set.range (chartVector i j)) = ⊤ := by
  let A := projChartRing (k := k) j
  let B := embeddedChartRing i j
  let a : A →ₐ[k] B := ⟨chartRestriction i j, fun _ => rfl⟩
  have hsurj : Function.Surjective a := by
    let m := (embeddedChart i j).isoSpec.inv ≫ pullback.snd i (projChart (k := k) j)
    have : IsClosedImmersion m := inferInstance
    let f := Spec.preimage m
    have hf : Spec.map f = m := Spec.map_preimage m
    have h := (IsClosedImmersion.isAffine_surjective_of_isAffine m).2
    rw [← hf] at h
    have hinvA : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of A)).inv :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv).surjective
    have hinvB : Function.Injective (Scheme.ΓSpecIso B).inv :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).injective
    have h' : Function.Surjective ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec.map f).appTop) := h.comp hinvA
    rw [← Scheme.ΓSpecIso_inv_naturality] at h'
    exact Function.Surjective.of_comp_left (f := (Scheme.ΓSpecIso B).inv) (g := f) h' hinvB
  obtain ⟨e, hC, hX⟩ := LinearAlgebraicGroups.ProjectiveSpaces.polynomialChartCoordinates
    k (Index.{u} N) (ULift.up j)
  let e' : MvPolynomial {l : Index.{u} N // l ≠ ULift.up j} k →ₐ[k] A :=
    ⟨e.toRingHom, hC⟩
  have hs : Function.Surjective (a.comp e') := hsurj.comp e.surjective
  let w : {l : Index.{u} N // l ≠ ULift.up j} → B := fun l => chartVector i j l.val.down
  have hw : MvPolynomial.aeval w = a.comp e' := by
    apply MvPolynomial.algHom_ext
    intro x
    rw [MvPolynomial.aeval_X]
    change chartVector i j x.val.down = a (e (MvPolynomial.X x))
    rw [hX]
    cases x.val
    rfl
  apply top_unique
  rw [← (AlgHom.range_eq_top _).mpr hs, ← hw, ← Algebra.adjoin_range_eq_range_aeval]
  apply Algebra.adjoin_mono
  intro x hx
  obtain ⟨l, hl⟩ := hx
  exact ⟨l.val.down, hl⟩


section ProjectionOverlap

open HomogeneousLocalization
open LinearAlgebraicGroups.Specs.ProjectiveSpaces (coordinateRatio)

private abbrev degreeOneRatio {k : Type u} [Field k] {N : ℕ}
    {a b : Coordinates k N} (ha : a ∈ grading k N 1) (hb : b ∈ grading k N 1) :
    Away (grading k N) a :=
  Away.mk (grading k N) ha 1 b (by simpa using hb)

set_option backward.isDefEq.respectTransparency false in
private theorem degreeOneRatio_val {k : Type u} [Field k] {N : ℕ}
    {a b : Coordinates k N} (ha : a ∈ grading k N 1) (hb : b ∈ grading k N 1) :
    (degreeOneRatio ha hb).val =
      (algebraMap (Coordinates k N) (Localization.Away a) b) * IsLocalization.Away.invSelf a := by
  rw [degreeOneRatio, Away.val_mk, Localization.mk_eq_mk']
  apply IsLocalization.mk'_eq_iff_eq_mul.mpr
  change _ = _ * algebraMap _ _ (a ^ 1)
  rw [pow_one, mul_assoc, mul_comm (IsLocalization.Away.invSelf a),
    IsLocalization.Away.mul_invSelf, mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem chartRatio_matrixForm {k : Type u} [Field k] {N m : ℕ}
    {X : Scheme.{u}} (i : X ⟶ P k N) [IsClosedImmersion i] (j : Fin (N + 1))
    (M : Fin m → Fin (N + 1) → k) (r : Fin m) :
    chartRestriction i j (degreeOneRatio (MvPolynomial.isHomogeneous_X k (ULift.up j))
      (matrixForm_homogeneous M r)) = ∑ l, M r l • chartVector i j l := by
  let a := coordinate k j
  let ha : a ∈ grading k N 1 := MvPolynomial.isHomogeneous_X _ _
  let alg := (algebraMap (Coordinates k N) (Localization.Away a))
  let d : Localization.Away a := IsLocalization.Away.invSelf a
  let f : projChartRing (k := k) j →ₐ[k] embeddedChartRing i j :=
    ⟨chartRestriction i j, fun _ => rfl⟩
  change f (degreeOneRatio ha (matrixForm_homogeneous M r)) =
    ∑ l, M r l • f (coordinateRatio k (Index.{u} N) (ULift.up j) (ULift.up l))
  have hsum : f (∑ l, algebraMap k (projChartRing (k := k) j) (M r l) *
        coordinateRatio k (Index.{u} N) (ULift.up j) (ULift.up l)) =
      ∑ l, M r l • f (coordinateRatio k (Index.{u} N) (ULift.up j) (ULift.up l)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul, f.commutes]
    exact (Algebra.smul_def (M r l) _).symm
  rw [← hsum]
  apply congrArg f
  apply val_injective
  rw [degreeOneRatio_val]
  change alg (matrixForm M r) * d = _
  rw [matrixForm, map_sum, Finset.sum_mul]
  change (∑ l, alg (MvPolynomial.C (M r l) * coordinate k l) * d) =
    (algebraMap (projChartRing (k := k) j) (Localization.Away a))
      (∑ l, algebraMap k (projChartRing (k := k) j) (M r l) *
        coordinateRatio k (Index.{u} N) (ULift.up j) (ULift.up l))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul]
  rw [map_mul]
  have hC : (algebraMap (projChartRing (k := k) j) (Localization.Away a))
      (algebraMap k (projChartRing (k := k) j) (M r l)) = alg (MvPolynomial.C (M r l)) := by
    change (HomogeneousLocalization.fromZeroRingHom (grading k N) (.powers a)
      (LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k _ (M r l))).val = _
    change Localization.mk (S := Submonoid.powers a) (MvPolynomial.C (M r l)) 1 = _
    exact Localization.mk_one_eq_algebraMap _
  rw [hC, mul_assoc]
  congr 1
  exact (degreeOneRatio_val ha (MvPolynomial.isHomogeneous_X k (ULift.up l))).symm

end ProjectionOverlap


section ProjectionAffineChart

open HomogeneousLocalization
open LinearAlgebraicGroups.Specs.ProjectiveSpaces (coordinateRatio)

private abbrev awayConstant {k : Type u} [Field k] {N : ℕ} (a : Coordinates k N) (c : k) :
    Away (grading k N) a :=
  fromZeroRingHom (grading k N) (.powers a)
    (LinearAlgebraicGroups.Specs.ProjectiveSpaces.constants k (Index.{u} N) c)

set_option backward.isDefEq.respectTransparency false in
private theorem projectionAwayMap_constant {k : Type u} [Field k] {N n : ℕ}
    (L : Projection (k := k) N n) (t : Coordinates k n) (c : k) :
    Away.map L.forms t (awayConstant t c) = awayConstant (L.forms t) c := by
  apply val_injective
  simp only [awayConstant, fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Away.map, map_mk, val_mk]
  change Localization.mk (L.forms (MvPolynomial.C c)) ⟨L.forms 1, _⟩ =
    Localization.mk (MvPolynomial.C c) 1
  simp only [L.map_C, map_one]
  rfl


private abbrev rowFunction {k : Type u} [Field k] {N m : ℕ} {X : Scheme.{u}}
    (i : X ⟶ P k N) [IsClosedImmersion i] (j : Fin (N + 1))
    (M : Fin m → Fin (N + 1) → k) (r : Fin m) : embeddedChartRing i j :=
  ∑ l, M r l • chartVector i j l

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem exists_projection_affine_chart {k : Type u} [Field k] {N n : ℕ}
    {X : Scheme.{u}} (i : X ⟶ P k N) [IsClosedImmersion i]
    (M : Fin (n + 1) → Fin (N + 1) → k) (hM : LinearIndependent k (matrixForm M))
    (j : Fin (N + 1)) :
    let L := projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hM
    ∀ (i' : X ⟶ L.domain.toScheme), i' ≫ L.domain.ι = i →
    ∀ (p : L.domain.toScheme ⟶ P k n), L.IsMap p →
    let B := embeddedChartRing i j
    let g := rowFunction i j M 0
    let F := Localization.Away g
    let u : Spec (.of F) ⟶ X :=
      Spec.map (CommRingCat.ofHom (algebraMap B F)) ≫ embeddedChartInclusion i j
    ∃ ψ : projChartRing (k := k) (0 : Fin (n + 1)) →ₐ[k] F,
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ projChart (k := k) (0 : Fin (n + 1)) = u ≫ i' ≫ p ∧
      ∀ r, algebraMap B F g * ψ
          (coordinateRatio k (Index.{u} n) (ULift.up 0) (ULift.up r)) =
        algebraMap B F (rowFunction i j M r) := by
  intro L i' hi' p hp B g F u
  let a := coordinate k j
  let l (r : Fin (n + 1)) := L.forms (coordinate k r)
  let ha : a ∈ grading k N 1 := MvPolynomial.isHomogeneous_X _ _
  let hl (r : Fin (n + 1)) : l r ∈ grading k N 1 :=
    L.forms.2 (MvPolynomial.isHomogeneous_X _ _)
  let b := l 0
  let hb := hl 0
  let A := projChartRing (k := k) j
  let C := Away (grading k N) (a * b)
  let aC : A →+* C := awayMap _ hb rfl
  let bC : Away (grading k N) b →+* C := awayMap _ ha (mul_comm a b)
  let : Algebra A C := aC.toAlgebra
  let r₀ := Away.isLocalizationElem ha hb
  have : IsLocalization.Away r₀ C := Away.isLocalization_mul ha hb rfl Nat.one_ne_zero
  let α : A →+* F := (algebraMap B F).comp (chartRestriction i j)
  have hh r : chartRestriction i j (degreeOneRatio ha (hl r)) = rowFunction i j M r := by
    change chartRestriction i j
      (degreeOneRatio ha (show L.forms (coordinate k r) ∈ grading k N 1 from hl r)) = _
    have hform : L.forms (coordinate k r) = matrixForm M r := projectionOfForms_coordinate _ _ _ _
    simp only [degreeOneRatio, hform]
    exact chartRatio_matrixForm i j M r
  have hα : α r₀ = algebraMap B F g := by
    change algebraMap B F (chartRestriction i j (Away.mk _ ha 1 (b ^ 1) _)) = _
    rw [show (Away.mk (grading k N) ha 1 (b ^ 1) (by simpa using hb)) =
      degreeOneRatio ha hb from by congr 1; exact pow_one b]
    rw [hh 0]
  let γ : C →+* F := IsLocalization.Away.lift (g := α) r₀
    (hα ▸ IsLocalization.Away.algebraMap_isUnit (S := F) g)
  have hγ : γ.comp aC = α := IsLocalization.Away.lift_comp r₀ _
  let φ := γ.comp bC
  let ψ := φ.comp (Away.map L.forms (coordinate k (0 : Fin (n + 1))))
  have hψC (c : k) : ψ (algebraMap k (projChartRing (k := k) (0 : Fin (n + 1))) c) =
      algebraMap k F c := by
    change γ (bC (Away.map L.forms (coordinate k (0 : Fin (n + 1)))
      (awayConstant (coordinate k (0 : Fin (n + 1))) c))) = _
    rw [projectionAwayMap_constant]
    have hbc : bC (awayConstant b c) = awayConstant (a * b) c :=
      awayMap_fromZeroRingHom _ ha (mul_comm a b) _
    have hac : aC (awayConstant a c) = awayConstant (a * b) c :=
      awayMap_fromZeroRingHom _ hb (show a * b = a * b from rfl) _
    change γ (bC (awayConstant b c)) = _
    rw [hbc, ← hac]
    change (γ.comp aC) (awayConstant a c) = _
    rw [hγ]
    exact (IsScalarTower.algebraMap_apply k B F c).symm
  have hf : Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι _ b hb Nat.one_pos = u ≫ i := by
    calc
      _ = Spec.map (CommRingCat.ofHom γ) ≫
          Spec.map (CommRingCat.ofHom bC) ≫ Proj.awayι _ b hb Nat.one_pos := by
          rw [← Spec.map_comp_assoc]
          rfl
      _ = Spec.map (CommRingCat.ofHom γ) ≫
          Spec.map (CommRingCat.ofHom aC) ≫ projChart (k := k) j := by
          have h1 := Proj.SpecMap_awayMap_awayι (grading k N) hb Nat.one_pos ha (mul_comm a b)
          have h2 := Proj.SpecMap_awayMap_awayι (grading k N) ha Nat.one_pos hb
            (show a * b = a * b from rfl)
          exact congrArg (fun f => Spec.map (CommRingCat.ofHom γ) ≫ f) (h1.trans h2.symm)
      _ = Spec.map (CommRingCat.ofHom α) ≫ projChart (k := k) j := by
          rw [← Spec.map_comp_assoc]
          change Spec.map (CommRingCat.ofHom (γ.comp aC)) ≫ _ = _
          rw [hγ]
      _ = u ≫ i := by
          change Spec.map (CommRingCat.ofHom α) ≫ projChart (k := k) j =
            (Spec.map (CommRingCat.ofHom (algebraMap B F)) ≫ embeddedChartInclusion i j) ≫ i
          rw [Category.assoc, embeddedChart_fac, ← Spec.map_comp_assoc]
          rfl
  obtain ⟨e, he₁, he₂⟩ := hp 0
  have he' : Spec.map (CommRingCat.ofHom φ) ≫ e = u ≫ i' := by
    apply (cancel_mono L.domain.ι).mp
    rw [Category.assoc, he₁, Category.assoc, hi']
    exact hf
  refine ⟨⟨ψ, hψC⟩, ?_, ?_⟩
  · rw [← Category.assoc, ← he']
    rw [Category.assoc, he₂, ← Spec.map_comp_assoc]
    rfl
  · intro r
    have hr := congrArg γ (multiply_coordinate_ratios_on_overlap ha hb (hl r))
    rw [map_mul] at hr
    change γ (aC (degreeOneRatio ha hb)) * γ (bC (degreeOneRatio hb (hl r))) =
      γ (aC (degreeOneRatio ha (hl r))) at hr
    have hγr (r : Fin (n + 1)) : γ (aC (degreeOneRatio ha (hl r))) =
        algebraMap B F (rowFunction i j M r) := by
      change (γ.comp aC) _ = _
      rw [hγ]
      change algebraMap B F (chartRestriction i j (degreeOneRatio ha (hl r))) = _
      rw [hh]
    rw [hγr 0, hγr r] at hr
    have hψ : ψ (coordinateRatio k (Index.{u} n) (ULift.up 0) (ULift.up r)) =
      γ (bC (degreeOneRatio hb (hl r))) := by
      change φ (Away.map L.forms (coordinate k (0 : Fin (n + 1)))
        (Away.mk _ (MvPolynomial.isHomogeneous_X k (ULift.up (0 : Fin (n + 1)))) 1
          (coordinate k r) _)) = _
      rw [Away.map_mk]
      rfl
    change algebraMap B F g * ψ
      (coordinateRatio k (Index.{u} n) (ULift.up 0) (ULift.up r)) = _
    rw [hψ]
    exact hr

end ProjectionAffineChart

open Specs.SchemeFoundations.MovingProjectionEtaleFromMinor
  (awayEvaluation rationalPoint etaleNeighborhoodOfChartType unramifiedAtOfCoordinateMinorType)
open LinearAlgebraicGroups.Specs.ProjectiveSpaces (coordinateRatio)

private theorem evaluation_is_rationalPoint {k B : Type u}
    [Field k] [CommRing B] [Algebra k B] (f : B →ₐ[k] k) :
    Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint k) = rationalPoint f := by
  apply PrimeSpectrum.ext
  change Ideal.comap f.toRingHom (IsLocalRing.maximalIdeal k) = RingHom.ker f.toRingHom
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

private theorem awayEvaluation_comap {k B : Type u}
    [Field k] [CommRing B] [Algebra k B] (f : B →ₐ[k] k) (g : B) (hg : f g ≠ 0) :
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g)))
      (rationalPoint (awayEvaluation f g hg)) = rationalPoint f := by
  apply PrimeSpectrum.ext
  ext b
  change awayEvaluation f g hg (algebraMap B (Localization.Away g) b) = 0 ↔ f b = 0
  rw [awayEvaluation, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private theorem finiteType_awayAlgHom {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k B]
    (g : B) (ψ : A →ₐ[k] Localization.Away g) : ψ.toRingHom.FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A)
  rw [show ψ.toRingHom.comp (algebraMap k A) = algebraMap k (Localization.Away g) from
    RingHom.ext ψ.commutes]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

open SchemeFoundations.Specs.IntegralSchemeDimension (residueFieldAlgebra) in
private theorem closedPoint_residue_trdeg {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : X) (hx : IsClosed ({x} : Set X)) :
    letI := residueFieldAlgebra p x
    Algebra.trdeg k (X.residueField x) = 0 := by
  let := residueFieldAlgebra p x
  let e := residueFieldIsoBase p x hx
  have htarget : Spec.map (Scheme.Spec.residueFieldIsoOfField (p x)).inv =
      (Spec (CommRingCat.of k)).fromSpecResidueField (p x) := by
    rw [Scheme.Spec.residueFieldIsoOfField_eq, Iso.trans_inv, Spec.map_comp]
    let : (p x).asIdeal.IsPrime := (p x).isPrime
    have h : (p x).asIdeal.algEquivResidueFieldOfField.symm.toRingEquiv.toCommRingCatIso.inv =
        CommRingCat.ofHom (algebraMap k (p x).asIdeal.ResidueField) := by
      ext a
      simp [Ideal.algEquivResidueFieldOfField_apply]
    rw [h]
    exact Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField _ _
  have he : e.inv = (Scheme.Spec.residueFieldIsoOfField (p x)).inv ≫ p.residueFieldMap x := by
    apply Spec.map_injective
    rw [SpecMap_residueFieldIsoBase_inv, Spec.map_comp, htarget,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hs : Function.Surjective (algebraMap k (X.residueField x)) := by
    change Function.Surjective ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation x).hom
    rw [← p.residueFieldIsoOfField_inv_residueFieldMap x, ← he]
    exact e.symm.commRingCatIsoToRingEquiv.surjective
  let : Algebra.IsAlgebraic k (X.residueField x) := ⟨fun a => by
    obtain ⟨b, rfl⟩ := hs a
    exact isAlgebraic_algebraMap b⟩
  exact trdeg_eq_zero

private theorem stalk_dimension_of_closedPoint {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] {n : ℕ} (hX : topologicalKrullDim X = (n : WithBot ℕ∞))
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = (n : WithBot ℕ∞) := by
  obtain ⟨d, h, r, hd, hh, hr, hsum⟩ := IntegralSchemeDimension.stalk_dimension k X p x
  have hdn : d = n := by exact_mod_cast hd.symm.trans hX
  have hr0 : r = 0 := by
    have eq := hr.symm.trans (closedPoint_residue_trdeg p x hx)
    exact_mod_cast eq
  have hhn : h = n := by simpa [hr0, hdn] using hsum
  simpa [hhn] using hh

attribute [local instance] RingHom.ker_isPrime in
private theorem regularLocalization_of_closedChart {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    {n : ℕ} (hX : topologicalKrullDim X = (n : WithBot ℕ∞))
    {B : Type u} [CommRing B] [Algebra k B] (e : Spec (.of B) ⟶ X) [IsOpenImmersion e]
    (f : B →ₐ[k] k) (s : Spec (.of B))
    (hs : rationalPoint f = s)
    (hx : IsClosed ({e s} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk (e s))] :
    IsRegularLocalRing (Localization.AtPrime (RingHom.ker f.toRingHom)) ∧
      ringKrullDim (Localization.AtPrime (RingHom.ker f.toRingHom)) = (n : WithBot ℕ∞) := by
  subst s
  let q : Spec (.of B) := rationalPoint f
  let φ := ((asIso (e.stalkMap q)) ≪≫ Spec.stalkIso (.of B) q).commRingCatIsoToRingEquiv
  exact ⟨IsRegularLocalRing.of_ringEquiv φ,
    (ringKrullDim_eq_of_ringEquiv φ).symm.trans (stalk_dimension_of_closedPoint p hX (e q) hx)⟩


attribute [local instance] RingHom.ker_isPrime in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_sample_tangent_polynomial {k : Type u} [Field k] [IsAlgClosed k]
    {N n : ℕ} {X : Scheme.{u}} [IsIntegral X]
    (i : X ⟶ P k N) [IsClosedImmersion i] [Smooth (i ≫ (projectiveSpace k N).hom)]
    (hX : topologicalKrullDim X = (n : WithBot ℕ∞)) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (j : Fin (N + 1)) (f : embeddedChartRing i j →ₐ[k] k)
      (q : MvPolynomial (Fin (n + 1) × Fin (N + 1)) k),
        embeddedChartInclusion i j (rationalPoint f) = x ∧ q ≠ 0 ∧
        ∀ M : Fin (n + 1) → Fin (N + 1) → k,
          MvPolynomial.eval (fun ij => M ij.1 ij.2) q ≠ 0 →
          let B := embeddedChartRing i j
          let g := rowFunction i j M 0
          let G := fun r : Fin n => rowFunction i j M r.succ
          let R := Localization.AtPrime (rationalPoint f).asIdeal
          f g ≠ 0 ∧
            Ideal.span (Set.range fun r : Fin n =>
              algebraMap B R (algebraMap k B (f g) * G r - algebraMap k B (f (G r)) * g)) =
              IsLocalRing.maximalIdeal R := by
  obtain ⟨j, s, hs⟩ := exists_embeddedChart i x
  obtain ⟨f, hf⟩ := exists_chartEvaluation i j x hx s hs
  have hpoint : rationalPoint f = s := (evaluation_is_rationalPoint f).symm.trans hf
  let p := i ≫ (projectiveSpace k N).hom
  have : Smooth p := inferInstanceAs (Smooth (i ≫ (projectiveSpace k N).hom))
  have : IsProper (projectiveSpace k N).hom := proj_proper
  have : QuasiCompact p := inferInstanceAs (QuasiCompact (i ≫ (projectiveSpace k N).hom))
  have : IsRegularLocalRing (X.presheaf.stalk (embeddedChartInclusion i j s)) :=
    ProperIntersectionTorCycle.smoothStalks p _
  have hxChart : IsClosed ({embeddedChartInclusion i j s} : Set X) := hs.symm ▸ hx
  obtain ⟨hreg, hdim⟩ :=
    regularLocalization_of_closedChart p hX (embeddedChartInclusion i j) f s hpoint hxChart
  have : IsRegularLocalRing (Localization.AtPrime (RingHom.ker f.toRingHom)) := hreg
  obtain ⟨q, hq, hminor⟩ := MovingProjectionTangentMinor.exists_tangent_avoidance_polynomial
    f (chartVector i j) (chartVector_generates i j) j (chartVector_pivot i j) hdim
  exact ⟨j, f, q, (congrArg (embeddedChartInclusion i j) hpoint).trans hs, hq, hminor⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem etale_near_sample
    (etaleNeighborhood : etaleNeighborhoodOfChartType.{u,u})
    (unramifiedAt : unramifiedAtOfCoordinateMinorType.{u,u,u})
    {k : Type u} [Field k] {N n : ℕ} {X : Scheme.{u}} (i : X ⟶ P k N) [IsClosedImmersion i]
    (M : Fin (n + 1) → Fin (N + 1) → k) (hM : LinearIndependent k (matrixForm M))
    (j : Fin (N + 1)) (f : embeddedChartRing i j →ₐ[k] k)
    (x : X) (hx : embeddedChartInclusion i j (rationalPoint f) = x)
    (hg : f (rowFunction i j M 0) ≠ 0)
    (hgen : Ideal.span (Set.range fun r : Fin n =>
      algebraMap (embeddedChartRing i j) (Localization.AtPrime (rationalPoint f).asIdeal)
        (algebraMap k (embeddedChartRing i j) (f (rowFunction i j M 0)) *
          rowFunction i j M r.succ - algebraMap k (embeddedChartRing i j)
          (f (rowFunction i j M r.succ)) * rowFunction i j M 0)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (rationalPoint f).asIdeal)) :
    let L := projectionOfForms (matrixForm M) (matrixForm_homogeneous M) hM
    ∀ (i' : X ⟶ L.domain.toScheme), i' ≫ L.domain.ι = i →
    ∀ (p : L.domain.toScheme ⟶ P k n), L.IsMap p →
    let π := i' ≫ p
    IsFinite π → Flat π → ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ π) := by
  intro L i' hi' p hp π hfinite hflat
  have : IsFinite π := hfinite
  have : Flat π := hflat
  let B := embeddedChartRing i j
  let g : B := rowFunction i j M 0
  let F := Localization.Away g
  let A := projChartRing (k := k) (0 : Fin (n + 1))
  let e : Spec (.of F) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap B F)) ≫ embeddedChartInclusion i j
  let j₀ := projChart (k := k) (0 : Fin (n + 1))
  have : IsNoetherianRing A := by
    obtain ⟨eq, _, _⟩ := LinearAlgebraicGroups.ProjectiveSpaces.polynomialChartCoordinates
      k (Index.{u} n) (ULift.up (0 : Fin (n + 1)))
    exact isNoetherianRing_of_ringEquiv _ eq
  have : IsOpenImmersion e := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B F))) :=
      IsOpenImmersion.of_isLocalization g
    dsimp [e]
    infer_instance
  have : IsOpenImmersion j₀ := by
    dsimp [j₀, projChart]
    infer_instance
  obtain ⟨ψ, hchart, hratio⟩ := exists_projection_affine_chart i M hM j i' hi' p hp
  let G : Fin n → B := fun r => rowFunction i j M r.succ
  let a : Fin n → A := fun r => coordinateRatio k (Index.{u} n) (ULift.up 0) (ULift.up r.succ)
  have htype : ψ.toRingHom.FiniteType := finiteType_awayAlgHom g ψ
  have hunram := unramifiedAt f g hg ψ htype G a (fun r => hratio r.succ) hgen
  have hfac : e ≫ π = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j₀ := by
    exact hchart.symm
  obtain ⟨U, hmem, hU⟩ := etaleNeighborhood f g hg ψ π e j₀ hfac hunram
  have hpoint : e (rationalPoint (awayEvaluation f g hg)) = x := by
    change embeddedChartInclusion i j
      (Spec.map (CommRingCat.ofHom (algebraMap B F)) (rationalPoint (awayEvaluation f g hg))) = x
    rw [awayEvaluation_comap]
    exact hx
  exact ⟨U, hpoint ▸ hmem, hU⟩

set_option maxHeartbeats 800000 in
/-- The centre choice and sample neighborhoods follow from the two local étale
criteria, with their full affine chart hypotheses. -/
theorem goodCentre_conditional
    (etaleNeighborhood : etaleNeighborhoodOfChartType.{u,u})
    (unramifiedAt : unramifiedAtOfCoordinateMinorType.{u,u,u}) : goodCentreType.{u} := by
  intro k _ _ N n d hn hd X Z _ _ i _ _ z _ hX hZ ι _ T _ t _ tdim ht S hS
  have hsample (s : S) := exists_sample_tangent_polynomial (n := n) i hX s.val
    (hS s.val s.property).1
  choose j f χ hpoint hχ hminor using hsample
  obtain ⟨M, hM, i', hi', hnonzero, hbound⟩ :=
    exists_projection_with_collision_bounds (Nat.le_of_lt hn) hd i z hX hZ t tdim ht S
      (fun x hx => (hS x hx).1) χ hχ
  refine ⟨_, i', hi', ?_⟩
  intro p hp
  obtain ⟨hcollision, hsingleton⟩ := hbound p hp
  refine ⟨hcollision, hsingleton, ?_⟩
  intro hfinite hflat x hx
  let s : S := ⟨x, hx⟩
  obtain ⟨hg, hgen⟩ := hminor s M (hnonzero s)
  exact etale_near_sample etaleNeighborhood unramifiedAt i M hM (j s) (f s)
    x (hpoint s) hg hgen i' hi' p hp hfinite hflat

end

end SchemeFoundations.MovingProjectionGoodCentre

universe v8_closure_c5d68032891d15fe_u0
theorem _root_.«SchemeFoundations».«MovingProjectionGoodCentre».«goodCentre» : _root_.«Specs».«SchemeFoundations».«MovingProjectionGoodCentre».«goodCentreType».{v8_closure_c5d68032891d15fe_u0} :=
  @_root_.«SchemeFoundations».«MovingProjectionGoodCentre».«goodCentre_conditional».{v8_closure_c5d68032891d15fe_u0} (@_root_.«SchemeFoundations».«MovingProjectionEtaleFromMinor».«etale_neighborhood_of_chart».{v8_closure_c5d68032891d15fe_u0, v8_closure_c5d68032891d15fe_u0}) (@_root_.«SchemeFoundations».«MovingProjectionEtaleFromMinor».«unramifiedAt_of_coordinate_minor».{v8_closure_c5d68032891d15fe_u0, v8_closure_c5d68032891d15fe_u0, v8_closure_c5d68032891d15fe_u0})
