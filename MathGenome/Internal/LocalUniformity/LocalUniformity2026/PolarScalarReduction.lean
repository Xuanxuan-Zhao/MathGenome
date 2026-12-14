import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PolarScalarReduction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvUnit
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PolarControlledQuotient
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.StdBasis

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolarControlledQuotient
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

open scoped BigOperators Manifold ContDiff commutatorElement

namespace LocalUniformity.PolarScalarReduction

open PolarSpec PolarScalarReductionSpec InvPolySpec InvMultidegreeDataSpec
  InvSizeSpec InvPolarizeSpec GradedSpec PolarControlledQuotientSpec

noncomputable section

universe u v w

private theorem controlledFiltration_mono {N : NilpotentLieGroup.{u,v}} {t r k d C D : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {A : ℝ}
    {L : Filtration N (totalDegreeSet r t)} (hA : 2 ≤ A) (hCD : C ≤ D)
    (hL : ControlledFiltration B A C L) : ControlledFiltration B A D L := by
  obtain ⟨hp, hQ⟩ := InvSize.boundsMonotone A C D hA hCD
  obtain ⟨hd, hconst, hsub⟩ := hL
  refine ⟨hd.trans hp, ?_, ?_⟩
  · intro i j l
    obtain ⟨q, hq, hh⟩ := hconst i j l
    exact ⟨q, hq, hh.trans hQ⟩
  · intro α hα
    obtain ⟨m, b, hd, hm, hh, hi, hs⟩ := hsub α hα
    exact ⟨m, b, hd.trans hp, hm.trans hp, fun i j => (hh i j).trans hQ, hi, hs⟩

private theorem commonDegree_mono {I : Type*} {t k r C D : ℕ} {A : ℝ}
    {f : I → (Fin r → ℝ) → ℂ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (hf : CommonDegreeIn t k A C f) : CommonDegreeIn t k A D f := by
  have hQ := (InvSize.boundsMonotone A C D hA hCD).2
  obtain ⟨P, d, Y, B, L, p, F, hL, hobs, hEq⟩ := hf
  refine ⟨P, d, Y, B, L, p, F, controlledFiltration_mono hA hCD hL, ?_, hEq⟩
  intro j
  obtain ⟨s, l, hs, hl, hsl, hn, hd⟩ := hobs j
  exact ⟨s, l, hs, hl, hsl.trans hQ, hn, hd⟩

/-- Simultaneous affine substitution preserves the entire family on its
original quotient, including the observables for each diagonal error. -/
theorem commonDegree_affine_conditional.{a} (haff : affineStatement.{0,0}) :
    commonDegreeAffineStatement.{a} := by
  intro r t k C
  obtain ⟨C', hC'⟩ := haff r t C
  refine ⟨C', ?_⟩
  intro I A f a hA hf ha
  obtain ⟨N, d, M, B, L, p, F, hL, hF, heval⟩ := hf
  obtain ⟨L', hL', hQ, hp'⟩ := hC' B A L p hA hL
  obtain ⟨p', hp'⟩ := hp' a ha
  refine ⟨N, d, M, B, L', p', F, hL', ?_, ?_⟩
  · intro j
    obtain ⟨s, l, hs, hl, hsl, hn, hd⟩ := hF j
    exact ⟨s, l, hs, hl, hsl.trans hQ, hn, hd⟩
  · intro j x
    change f j (a.eval x) = _
    rw [heval, Trajectory.eval, Trajectory.eval, hp']

/-- The common diagonal error remains controlled after arbitrary affine
substitution and after conjugation. The insertion identity uses this
single family of errors for every coordinate of the replacement vector. -/
theorem scalarInsertion_conditional (haff : affineStatement.{0,0}) :
    scalarInsertionStatement.{u,v} := by
  intro r t C c
  obtain ⟨D, hD⟩ := commonDegree_affine_conditional haff r t (t + 1) (max C c)
  refine ⟨D, ?_⟩
  intro N k L M φ η A P b f hA hdiag hf
  let a : AffineInput r := ⟨fun i => (f i).slope, fun i => (f i).offset⟩
  have ha : ∀ i j, (rationalHeight (a.slope i j) : ℝ) ≤ Q A (max C c) :=
    fun i j => (hf i j).trans ((InvSize.boundsMonotone A c _ hA (le_max_right _ _)).2)
  let s (x : Fin r → ℝ) := φ.eval (a.eval x)
  let Θ (x : Fin r → ℝ) :=
    P.χ (QuotientGroup.mk (P.trajectory.eval (diagonal (t := t) (a.eval x))))
  have herr : CommonDegreeIn t (t + 1) A D (fun j x => s x * conjugate (Θ x j)) :=
    hD A _ a hA (commonDegree_mono hA (le_max_left _ _) hdiag) ha
  refine ⟨P.controlled_χ.1, ?_, ?_⟩
  · obtain ⟨N', d', M', B', L', p', H, hL', hH, heval⟩ := herr
    refine ⟨N', d', M', B', L', p', fun j y => withConj b (H j y), hL', ?_, ?_⟩
    · intro j
      cases b
      · exact hH j
      · obtain ⟨s', l', hs', hl', hQ, hn, hd⟩ := hH j
        refine ⟨s', l', hs', hl', hQ, ?_, ?_⟩
        · intro y
          simpa [withConj, conjugate] using hn y
        · intro y z
          simpa [withConj, conjugate, ← map_sub] using hd y z
    · intro j x
      exact congrArg (withConj b) (heval j x)
  · intro x
    have h := congrArg (withConj b) (InvUnit.insertion _ P.m s Θ (fun _ => P.unit_χ _) x)
    change withConj b (s x) = ∑ j, withConj b (s x * conjugate (Θ x j)) * withConj b (Θ x j)
    cases b <;> simpa [withConj, conjugate, map_sum, map_mul] using h

private theorem Q_mul_le {A : ℝ} (hA : 2 ≤ A) (a b : ℕ) :
    Q A a * Q A b ≤ Q A (max a b + 1) := by
  have ha := (InvSize.boundsMonotone A a (max a b) hA (le_max_left _ _)).1
  have hb := (InvSize.boundsMonotone A b (max a b) hA (le_max_right _ _)).1
  unfold Q power at *
  rw [← Real.exp_add, Real.exp_le_exp, pow_succ]
  nlinarith [pow_nonneg (show 0 ≤ A by linarith) (max a b)]

private theorem commonDegree_reindex {I J : Type*} {t k r C : ℕ} {A : ℝ}
    {f : I → (Fin r → ℝ) → ℂ} (hf : CommonDegreeIn t k A C f) (e : J → I) :
    CommonDegreeIn t k A C (fun j => f (e j)) := by
  obtain ⟨P, d, Y, B, L, p, F, hL, hF, hEval⟩ := hf
  exact ⟨P, d, Y, B, L, p, fun j => F (e j), hL, fun j => hF (e j), fun j => hEval (e j)⟩

private theorem commonDegree_one {I J : Type*} {t k r C : ℕ} {A : ℝ}
    {f : I → (Fin r → ℝ) → ℂ} (hA : 2 ≤ A) (hf : CommonDegreeIn t k A C f) :
    CommonDegreeIn t k A C (fun (_ : J) (_ : Fin r → ℝ) => 1) := by
  obtain ⟨P, d, Y, B, L, p, _, hL, _, _⟩ := hf
  have hQ : 1 ≤ Q A C := Real.one_le_exp (pow_nonneg (by linarith) _)
  refine ⟨P, d, Y, B, L, p, fun _ _ => 1, hL, fun _ => ?_, fun _ _ => rfl⟩
  exact ⟨1, 0, zero_le_one, le_rfl, by simpa using hQ, by simp, by simp⟩

private theorem sum_commonDegree_family {I J : Type*} [Fintype I]
    {t k r C countBound : ℕ} {A : ℝ} (hA : 2 ≤ A)
    (hI : (Fintype.card I : ℝ) ≤ Q A countBound)
    {f : J × I → (Fin r → ℝ) → ℂ} (hf : CommonDegreeIn t k A C f) :
    CommonDegreeIn t k A (max countBound C + 1) (fun j x => ∑ i, f (j, i) x) := by
  classical
  obtain ⟨N, d, M, B, L, p, F, hL, hF, hEq⟩ := hf
  refine ⟨N, d, M, B, L, p, (fun j y => ∑ i, F (j, i) y),
    controlledFiltration_mono hA ((le_max_right _ _).trans (Nat.le_succ _)) hL, ?_, ?_⟩
  · intro j
    have hj : ∀ i : I, ControlledObservable B A C (F (j, i)) := fun i => hF (j, i)
    choose s l hs hl hSize hNorm hDist using hj
    refine ⟨∑ i, s i, ∑ i, l i, Finset.sum_nonneg (fun i _ => hs i),
      Finset.sum_nonneg (fun i _ => hl i), ?_, ?_, ?_⟩
    · rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _i : I, Q A C := Finset.sum_le_sum (fun i _ => hSize i)
        _ = (Fintype.card I : ℝ) * Q A C := by simp
        _ ≤ Q A countBound * Q A C := mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le
        _ ≤ Q A (max countBound C + 1) := Q_mul_le hA countBound C
    · intro y
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hNorm i y)
    · intro y z
      change ‖(∑ i, F (j, i) y) - ∑ i, F (j, i) z‖ ≤ (∑ i, l i) * B.quotientDistance y z
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hDist i y z)
  · intro j x
    exact Finset.sum_congr rfl fun i _ => hEq (j, i) x

/-- Summing observables on their common quotient leaves the trajectory and group unchanged. -/
theorem sum_commonDegree_conditional : sumCommonDegreeStatement.{w} := by
  intro I _ t k r C countBound A hA hI f hf
  exact sum_commonDegree_family hA hI
    (commonDegree_reindex hf (fun a : Unit × I => a.2))

private theorem replacement (haff : affineStatement.{0,0}) (r t C c : ℕ) :
    ∃ D : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ}
      {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
      (P : PolarizedTests φ η A C) (f : Factor t r),
      2 ≤ A → DiagonalErrorIn P → f.Bounded A c →
      ∃ (g : Factor t r) (m : ℕ) (E : Fin m → (Fin r → ℝ) → ℂ)
        (a : Fin (P.coordCount f.kind) → Fin m → Fin (P.coordCount g.kind)),
        g.kind ≠ .scalar ∧ g.Bounded A c ∧ g.tensor = f.tensor ∧
        (m : ℝ) ≤ Q A C ∧ CommonDegreeIn t (t + 1) A D E ∧
        ∀ j x, P.eval f j x = ∑ i, E i x * P.eval g (a j i) x := by
  obtain ⟨D, hD⟩ := scalarInsertion_conditional.{u,v} haff r t C c
  refine ⟨D, ?_⟩
  intro N k L M φ η A P f hA hdiag hf
  obtain ⟨kind, b, forms⟩ := f
  have hQ : 1 ≤ Q A C := Real.one_le_exp (pow_nonneg (by linarith) _)
  have hOne : CommonDegreeIn t (t + 1) A D (fun (_ : Fin 1) (_ : Fin r → ℝ) => 1) := by
    let z : Fin 2 → AffineForm r := fun _ => ⟨0, 0⟩
    have hz : ∀ i j, (rationalHeight ((z i).slope j) : ℝ) ≤ Q A c := by
      intro i j
      change (rationalHeight (0 : ℚ) : ℝ) ≤ Q A c
      have hc : 1 ≤ Q A c := Real.one_le_exp (pow_nonneg (by linarith) _)
      simpa only [show rationalHeight (0 : ℚ) = 1 by decide, Nat.cast_one] using hc
    exact commonDegree_one hA (hD P false z hA hdiag hz).2.1
  cases kind with
  | scalar =>
    change (Fin 2 → AffineForm r) at forms
    let dforms : Fin (t + 1) → AffineForm r := Fin.cons (forms 0) (fun _ => forms 1)
    let g : Factor t r := ⟨.polarized, b, dforms⟩
    obtain ⟨hm, hE, hEq⟩ := hD P b forms hA hdiag hf
    refine ⟨g, P.m, _, (fun _ i => i), by simp [g], ?_, ?_, hm, hE, ?_⟩
    · intro i j
      change (rationalHeight ((dforms i).slope j) : ℝ) ≤ Q A c
      refine Fin.cases ?_ (fun l => ?_) i
      · simpa only [dforms, Fin.cons_zero] using (hf (0 : Fin 2) j)
      · simpa only [dforms, Fin.cons_succ] using (hf (1 : Fin 2) j)
    · have hs : g.slopes = (⟨.scalar, b, forms⟩ : Factor t r).slopes := by
        change (fun i => (dforms i).slope) =
          (Fin.cons (forms 0).slope (fun _ => (forms 1).slope) : Fin (t + 1) → Fin r → ℚ)
        funext i
        refine Fin.cases ?_ (fun l => ?_) i <;> simp only [dforms, Fin.cons_zero, Fin.cons_succ]
      change _ • symmetrizedTensor g.slopes =
        _ • symmetrizedTensor (⟨.scalar, b, forms⟩ : Factor t r).slopes
      rw [hs]
      rfl
    · intro j x
      have he : (fun i => (dforms i).eval x) =
          diagonal (t := t) (fun i => (forms i).eval x) := by
        funext i
        refine Fin.cases ?_ (fun l => ?_) i <;> simp only [dforms, diagonal, Fin.cons_zero, Fin.cons_succ]
      change withConj b (φ.eval (fun i => (forms i).eval x)) =
        ∑ i, _ * withConj b (P.χ (QuotientGroup.mk
          (P.trajectory.eval (fun l => (dforms l).eval x))) i)
      rw [he]
      exact hEq x
  | polarized =>
    exact ⟨⟨.polarized, b, forms⟩, 1, (fun _ _ => 1), (fun j _ => j),
      by simp, hf, rfl, by simpa using hQ, hOne, by simp⟩
  | rescaled =>
    exact ⟨⟨.rescaled, b, forms⟩, 1, (fun _ _ => 1), (fun j _ => j),
      by simp, hf, rfl, by simpa using hQ, hOne, by simp⟩

private def CommonDegreeProducts : Prop :=
  ∀ t k r n C : ℕ, ∃ D : ℕ, ∀ {J : Type} {A : ℝ}
    (f : Fin n → J → (Fin r → ℝ) → ℂ),
    2 ≤ A → (∀ i, CommonDegreeIn t k A C (f i)) →
    CommonDegreeIn t k A D (fun j x => ∏ i, f i j x)

private theorem Q_pow_le {A : ℝ} (hA : 2 ≤ A) (C n : ℕ) :
    Q A C ^ n ≤ Q A (C + n) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.add_zero]
    exact Real.one_le_exp (pow_nonneg (by linarith) _)
  | succ n ih =>
    rw [pow_succ, Nat.add_succ]
    calc
      _ ≤ Q A (C + n) * Q A C :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ ≤ Q A (C + n + 1) := by
        simpa only [max_eq_left (Nat.le_add_right C n)] using Q_mul_le hA (C + n) C

private theorem scalarReduction_of_commonProducts (haff : affineStatement.{0,0}) (products : CommonDegreeProducts) :
    scalarReductionStatement.{u,v} := by
  classical
  intro t r n C c D
  obtain ⟨D₀, hrep⟩ := replacement.{u,v} haff r t C c
  obtain ⟨D₁, hprod⟩ := products t (t + 1) r (n + 1) (max D D₀)
  refine ⟨max (C + n) D₁ + 1, ?_⟩
  intro N k L M φ η A P hA hdiag hvec F hF hten
  choose G m E a hG hb ht hm hE heq using fun i => hrep P (F i) hA hdiag (hF i)
  have htenG : productTensor G = 0 := by
    rw [← hten]
    exact Finset.sum_congr rfl (fun i _ => ht i)
  let J := ∀ i, Fin (P.coordCount (F i).kind)
  let K := ∀ i, Fin (m i)
  let v : (∀ i, Fin (P.coordCount (G i).kind)) → (Fin r → ℝ) → ℂ :=
    fun j x => ∏ i, P.eval (G i) (j i) x
  let h : Fin (n + 1) → J × K → (Fin r → ℝ) → ℂ :=
    Fin.cons (fun j => v (fun i => a i (j.1 i) (j.2 i))) (fun i j => E i (j.2 i))
  have hmodels : ∀ i, CommonDegreeIn t (t + 1) A (max D D₀) (h i) := by
    refine Fin.cases ?_ (fun i => ?_)
    · exact commonDegree_mono hA (le_max_left _ _) <|
        commonDegree_reindex (hvec G hb hG htenG) (fun (j : J × K) i => a i (j.1 i) (j.2 i))
    · exact commonDegree_mono hA (le_max_right _ _) <|
        commonDegree_reindex (hE i) (fun j : J × K => j.2 i)
  have hcard : (Fintype.card K : ℝ) ≤ Q A (C + n) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp only [Fintype.card_fin]
    exact (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hm i)).trans
      ((by simp : (∏ _ : Fin n, Q A C) = Q A C ^ n).le.trans (Q_pow_le hA C n))
  have hsum := sum_commonDegree_family hA hcard (hprod h hA hmodels)
  have hid : (fun (j : J) x => ∑ l : K, ∏ i, h i (j, l) x) =
      (fun j x => ∏ i, P.eval (F i) (j i) x) := by
    funext j x
    symm
    calc
      _ = ∏ i, ∑ l, E i l x * P.eval (G i) (a i (j i) l) x :=
        Finset.prod_congr rfl (fun i _ => heq i (j i) x)
      _ = ∑ l : K, ∏ i, E i (l i) x * P.eval (G i) (a i (j i) (l i)) x :=
        Fintype.prod_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.prod_mul_distrib, Fin.prod_univ_succ]
        simp [h, v, mul_comm]

  exact hid ▸ hsum

private abbrev ProductAlgebra {n : ℕ} (N : Fin n → NilpotentLieGroup.{0,0}) :=
  (i : Fin n) → (N i).Model

private local instance productRealLieBracket {n : ℕ} (N : Fin n → NilpotentLieGroup.{0,0}) :
    InvBCHSpec.RealLieBracket (ProductAlgebra N) where
  bracket x y j := @Bracket.bracket (N j).Algebra (N j).Algebra
    (inferInstance : Bracket (N j).Algebra (N j).Algebra) (x j) (y j)
  add_lie x y z := funext fun j =>
    @add_lie (N j).Algebra (N j).Algebra _ _ _ (x j) (y j) (z j)
  lie_add x y z := funext fun j =>
    @lie_add (N j).Algebra (N j).Algebra _ _ _ (x j) (y j) (z j)
  lie_self x := funext fun j =>
    @lie_self (N j).Algebra (inferInstance : LieRing (N j).Algebra) (x j)
  leibniz_lie x y z := funext fun j =>
    @leibniz_lie (N j).Algebra (N j).Algebra (N j).Algebra _ _ _ _ _ (x j) (y j) (z j)
  lie_smul a x y := funext fun j => by
    let b := (inferInstance : Bracket (N j).Algebra (N j).Algebra)
    change b.bracket (x j) (a • y j) = a • b.bracket (x j) (y j)
    exact @lie_smul ℝ (N j).Algebra (N j).Algebra _ _ _ _ _ _ _ a (x j) (y j)

private def factorLieHom {n : ℕ} (N : Fin n → NilpotentLieGroup.{0,0}) (i : Fin n) :
    (ProductAlgebra N) →ₗ⁅ℝ⁆ (N i).Algebra where
  toLinearMap := LinearMap.proj (φ := fun j => (N j).Model) i
  map_lie' := fun {_ _} => rfl

private theorem productCutoff {n : ℕ} (N : Fin n → NilpotentLieGroup.{0,0})
    (s : ℕ) (h : ∀ i, (N i).lowerCentral (s + 1) = ⊥) :
    LieModule.lowerCentralSeries ℝ (ProductAlgebra N)
      (ProductAlgebra N) s = ⊥ := by
  classical
  apply bot_unique
  intro z hz
  change z = 0
  funext i
  let e := factorLieHom N i
  have he : Function.Surjective e := fun y => ⟨Pi.single (M := fun j => (N j).Model) i y, by
    change Pi.single (M := fun j => (N j).Model) i y i = y
    exact Pi.single_eq_same (M := fun j => (N j).Model) i y⟩
  have hi : e z ∈ (N i).lowerCentral (s + 1) := by
    unfold NilpotentLieGroup.lowerCentral
    rw [Nat.add_sub_cancel, ← LieIdeal.lowerCentralSeries_map_eq s (f := e) he]
    exact LieIdeal.mem_map (f := e) hz
  rw [h i] at hi
  have hz0 : e z = 0 := (LieSubmodule.mem_bot (L := (N i).Algebra) (M := (N i).Algebra) (e z)).mp hi
  exact hz0

private theorem height_zero {A : ℝ} {C : ℕ} (hA : 2 ≤ A) :
    RationalEntryHeightAtMost 0 (Q A C) :=
  ⟨0, by simp, by
    have hh : LocalUniformity.rationalHeight 0 = 1 := by decide
    rw [hh, Nat.cast_one]
    exact Real.one_le_exp (pow_nonneg (by linarith) _)⟩

private def packedBasis {n : ℕ} {N : Fin n → NilpotentLieGroup.{0,0}} {d : Fin n → ℕ}
    (b : ∀ i, Module.Basis (Fin (d i)) ℝ (N i).Algebra) :
    Module.Basis (Fin (∑ i, d i)) ℝ (ProductAlgebra N) :=
  (Pi.basis (Ms := fun i => (N i).Model) b).reindex finSigmaFinEquiv

private theorem height_one {A : ℝ} {C : ℕ} (hA : 2 ≤ A) :
    RationalEntryHeightAtMost 1 (Q A C) :=
  ⟨1, by simp, by
    rw [show rationalHeight 1 = 1 by decide, Nat.cast_one]
    exact Real.one_le_exp (pow_nonneg (by linarith) _)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem packedBasis_repr {n : ℕ} {N : Fin n → NilpotentLieGroup.{0,0}}
    {d : Fin n → ℕ} (b : ∀ i, Module.Basis (Fin (d i)) ℝ (N i).Algebra)
    (z : ProductAlgebra N) (i : Fin n) (j : Fin (d i)) :
    (packedBasis b).repr z (finSigmaFinEquiv ⟨i,j⟩) = (b i).repr (z i) j := by
  simp [packedBasis]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem packedBasis_apply {n : ℕ} {N : Fin n → NilpotentLieGroup.{0,0}}
    {d : Fin n → ℕ} (b : ∀ i, Module.Basis (Fin (d i)) ℝ (N i).Algebra)
    (i : Fin n) (j : Fin (d i)) :
    packedBasis b (finSigmaFinEquiv ⟨i,j⟩) =
      Pi.single (M := fun i => (N i).Model) i (b i j) := by
  classical
  simp [packedBasis]
  rfl

private theorem rationalBasis_of_spanning {E : Type} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (V : Submodule ℝ E) (S : Set E) {H : ℝ}
    (hspan : Submodule.span ℝ S = V)
    (hheight : ∀ v ∈ S, ∀ j, RationalEntryHeightAtMost (b.repr v j) H) :
    HasRationalBasis b V H := by
  let : FiniteDimensional ℝ E := Module.Finite.of_basis b
  obtain ⟨f, hf, hfs, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let a := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (hfs.trans hspan))
  exact ⟨_, a, fun i j => by
    change RationalEntryHeightAtMost (b.repr (a i : E) j) H
    simpa only [a, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
      using hheight _ (hf i) j⟩

private theorem rationalBasis_of_controlled {E : Type} [AddCommGroup E] [Module ℝ E]
    {d C : ℕ} (b : Module.Basis (Fin d) ℝ E) (V : Submodule ℝ E) {A : ℝ}
    (h : ControlledSubspace A C (V.map b.equivFun.toLinearMap)) :
    HasRationalBasis b V (Q A C) := by
  obtain ⟨m, q, _, _, hq, _, hspan⟩ := h
  let f (j : Fin m) := b.equivFun.symm (fun l => (q l j : ℝ))
  refine rationalBasis_of_spanning b V (Set.range f) ?_ ?_
  · apply Submodule.map_injective_of_injective b.equivFun.injective
    rw [Submodule.map_span, ← hspan, ← Set.range_comp]
    have he : (b.equivFun.toLinearMap ∘ f) = (fun j l => (q l j : ℝ)) := by
      funext j
      exact b.equivFun.apply_symm_apply _
    rw [he]
  · rintro _ ⟨i, rfl⟩ j
    refine ⟨q j i, ?_, hq j i⟩
    rw [← Module.Basis.equivFun_apply, show f i = b.equivFun.symm _ from rfl,
      LinearEquiv.apply_symm_apply]

private theorem rationalBasis_of_tail {N : NilpotentLieGroup.{0,0}} {k d C : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d)
    (L : BchSpec.LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = X.lieLayer i) {A : ℝ} (hA : 2 ≤ A)
    (i : ℕ) : HasRationalBasis B.basis (L.layer i).toSubmodule (Q A C) := by
  classical
  obtain ⟨j, _, hj⟩ := B.adapted_tail i
  refine rationalBasis_of_spanning B.basis _ (B.basis '' {l | j ≤ l.val}) ?_ ?_
  · apply SetLike.coe_injective
    exact (hL i).trans hj |>.symm
  · rintro _ ⟨l, _, rfl⟩ m
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    split
    · exact height_one hA
    · exact height_zero hA

set_option backward.isDefEq.respectTransparency false in
private theorem rationalBasis_pi {n : ℕ} {N : Fin n → NilpotentLieGroup.{0,0}}
    {d : Fin n → ℕ} {C : ℕ} {A : ℝ} (hA : 2 ≤ A)
    (b : ∀ i, Module.Basis (Fin (d i)) ℝ (N i).Algebra)
    (V : ∀ i, Submodule ℝ (N i).Algebra)
    (h : ∀ i, HasRationalBasis (b i) (V i) (Q A C)) :
    HasRationalBasis (packedBasis b) (Submodule.pi Set.univ V) (Q A C) := by
  classical
  choose m a ha using h
  let e : (∀ i, V i) ≃ₗ[ℝ] Submodule.pi Set.univ V :=
    { toFun := fun x => ⟨fun i => x i, fun i _ => (x i).property⟩
      invFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let a' := ((Pi.basis a).reindex finSigmaFinEquiv).map e
  refine ⟨_, a', ?_⟩
  intro j l
  obtain ⟨⟨i,u⟩,rfl⟩ := finSigmaFinEquiv.surjective j
  obtain ⟨⟨l,w⟩,rfl⟩ := finSigmaFinEquiv.surjective l
  rw [packedBasis_repr]
  have he : (a' (finSigmaFinEquiv ⟨i,u⟩)).val l =
      ((Pi.single (M := fun i => V i) i (a i u)) l : (N l).Algebra) := by
    simp [a', e]
  have hentry : RationalEntryHeightAtMost
      ((b l).repr ((Pi.single (M := fun i => V i) i (a i u)) l : (N l).Algebra) w) (Q A C) := by
    by_cases hli : l = i
    · subst l
      rw [Pi.single_eq_same]
      exact ha i u w
    · rw [Pi.single_eq_of_ne hli]
      simpa only [Submodule.coe_zero, map_zero, Finsupp.zero_apply] using height_zero (C := C) hA
  exact (congrArg (fun z : (N l).Algebra =>
    RationalEntryHeightAtMost ((b l).repr z w) (Q A C)) he).mpr hentry

private theorem rationalBasis_bot {n : ℕ} {N : Fin n → NilpotentLieGroup.{0,0}}
    {d : ℕ} (b : Module.Basis (Fin d) ℝ (ProductAlgebra N)) (H : ℝ) :
    HasRationalBasis b ⊥ H :=
  rationalBasis_of_spanning b ⊥ ∅ Submodule.span_empty (by simp)

private def ordinaryProduct {n k : ℕ} {N : Fin n → NilpotentLieGroup.{0,0}}
    (T : ∀ i, BchSpec.LieFiltration (N i) k) (j : ℕ) :
    LieSubalgebra ℝ (ProductAlgebra N) :=
  { Submodule.pi Set.univ (fun i => (T i).layer j |>.toSubmodule) with
    lie_mem' := fun hx hy i hi => (T i).layer j |>.lie_mem (hx i hi) (hy i hi) }

open InvMultiSpec
open private totalLayer_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private def polynomialLayer {N : NilpotentLieGroup.{0,0}} {t r : ℕ}
    (L : Filtration N (totalDegreeSet r t)) (j : ℕ) : Submodule ℝ N.Algebra :=
  if j = 0 then ⊤ else totalLayer L j

private theorem polynomialLayer_lie {N : NilpotentLieGroup.{0,0}} {t r : ℕ}
    (L : Filtration N (totalDegreeSet r t)) (i j : ℕ) {x y : N.Algebra}
    (hx : x ∈ polynomialLayer L i) (hy : y ∈ polynomialLayer L j) :
    ⁅x,y⁆ ∈ polynomialLayer L (i + j) := by
  have hideal (j : ℕ) (x y : N.Algebra) (hy : y ∈ totalLayer L j) : ⁅x,y⁆ ∈ totalLayer L j := by
    rw [totalLayer_eq] at hy
    exact (iSup_le (fun α z hz => by
      change ⁅x,z⁆ ∈ totalLayer L j
      rw [totalLayer_eq]
      exact (le_iSup (fun β : {β // β ∈ (totalDegreeSet r t).indices ∧ max 1 j ≤ totalDegree β} =>
        L.layer β.val) α) (by
          simpa only [zero_add] using L.bracket_mem (α := 0)
            (show x ∈ L.layer 0 by simp [L.layer_zero]) hz)) :
      (⨆ α : {α // α ∈ (totalDegreeSet r t).indices ∧ max 1 j ≤ totalDegree α},
        L.layer α.val) ≤ (totalLayer L j).comap (LieAlgebra.ad ℝ N.Algebra x)) hy
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · simp [polynomialLayer, hj]
    · simpa [polynomialLayer, hj] using hideal j x y (by simpa [polynomialLayer, hj] using hy)
  · by_cases hj : j = 0
    · subst j
      simp only [polynomialLayer, hi, ↓reduceIte, add_zero] at hx ⊢
      rw [← lie_skew]
      exact Submodule.neg_mem _ (hideal i y x hx)
    · have hij : i + j ≠ 0 := by omega
      simp only [polynomialLayer, hi, hj, hij, ↓reduceIte] at hx hy ⊢
      exact (InvMulti.totalLayers L).2.2.2.1 i j x y hx hy

private theorem polynomialLayer_rational {N : NilpotentLieGroup.{0,0}} {t r k d C : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d)
    {L : Filtration N (totalDegreeSet r t)} {A : ℝ} (hA : 2 ≤ A)
    (h : ControlledFiltration B A C L) (j : ℕ) :
    HasRationalBasis B.basis (polynomialLayer L j) (Q A C) := by
  by_cases hj : j = 0
  · simp only [polynomialLayer, hj, ↓reduceIte]
    refine rationalBasis_of_spanning B.basis ⊤ (Set.range B.basis) B.basis.span_eq ?_
    classical
    rintro _ ⟨l,rfl⟩ m
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    split
    · exact height_one hA
    · exact height_zero hA
  · simpa only [polynomialLayer, hj, ↓reduceIte] using
      rationalBasis_of_controlled B.basis _ (InvMulti.controlledTotalLayers B h j)

set_option backward.isDefEq.respectTransparency false in
private theorem commonDegreeProducts (hquot : productQuotientStatement.{0}) :
    CommonDegreeProducts := by
  classical
  intro t k r n C
  let E := C + n
  obtain ⟨D, hD⟩ := hquot k k t t r n E
  refine ⟨D, ?_⟩
  intro J A F hA hF
  choose N d X B L p f hL hf heval using hF
  choose T hT using fun i => Bch.logarithmFiltration (N i) k (X i).toFilteredLieGroup
  let S := ordinaryProduct T
  let W (j : ℕ) : Submodule ℝ (ProductAlgebra N) :=
    Submodule.pi Set.univ (fun i => polynomialLayer (L i) j)
  let b := packedBasis (fun i => (B i).basis)
  let I : LieIdeal ℝ (ProductAlgebra N) := ⊥
  let c (α : MultiIndex r t) : ProductAlgebra N := fun i => (p i).coefficient α
  have hclass i := lowerCentral_eq_bot (T i)
  have hCE : C ≤ E := Nat.le_add_right _ _
  have hFE i := controlledFiltration_mono hA hCE (hL i)
  have hcount : ControlledCount A E (∑ i, d i) := by
    have hn : (n : ℝ) ≤ A ^ n :=
      (by exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self : n ≤ (2 : ℕ) ^ n) :
        (n : ℝ) ≤ (2 : ℝ) ^ n).trans
        (pow_le_pow_left₀ (by norm_num) hA _)
    change (↑(∑ i, d i) : ℝ) ≤ A ^ E
    rw [Nat.cast_sum, show E = C + n from rfl, pow_add]
    calc
      _ ≤ ∑ _ : Fin n, A ^ C := Finset.sum_le_sum fun i _ => (hL i).1
      _ = (n : ℝ) * A ^ C := by simp
      _ ≤ A ^ C * A ^ n := by
        rw [mul_comm (A ^ C) (A ^ n)]
        exact mul_le_mul_of_nonneg_right hn (pow_nonneg (by linarith) _)
  have hS0 : S 0 = ⊤ := by
    ext x
    change (∀ i ∈ Set.univ, x i ∈ (T i).layer 0) ↔ _
    simp [(T _).layer_zero]
  have hS1 : S 1 = ⊤ := by
    ext x
    change (∀ i ∈ Set.univ, x i ∈ (T i).layer 1) ↔ _
    simp [(T _).layer_one]
  have hSmono : Antitone S := fun _ _ hij _ hx i hi => (T i).decreasing hij (hx i hi)
  have hStriv (j : ℕ) (hj : k < j) : S j = ⊥ := by
    ext x
    change (∀ i ∈ Set.univ, x i ∈ (T i).layer j) ↔ _
    simp [(T _).trivial _ hj, funext_iff]
  have hSbr (i j : ℕ) (x y : ProductAlgebra N) (hx : x ∈ S i) (hy : y ∈ S j) :
      ⁅x,y⁆ ∈ S (i + j) :=
    fun l hl => (T l).bracket_mem i j (hx l hl) (hy l hl)
  have hSrat (j : ℕ) (_ : j ≤ k) : HasRationalBasis b (S j).toSubmodule (Q A E) :=
    rationalBasis_pi hA _ _ (fun i => rationalBasis_of_tail (B i) (T i) (fun l => (hT i l).1) hA j)
  have hW0 : W 0 = ⊤ := by
    ext x
    simp [W, polynomialLayer]
  have hWmono : Antitone W := by
    intro i j hij x hx l hl
    have hz := hx l hl
    by_cases hi : i = 0
    · simp [polynomialLayer, hi]
    · have hj : j ≠ 0 := by omega
      simp only [polynomialLayer, hi, hj, ↓reduceIte] at hz ⊢
      exact (InvMulti.totalLayers (L l)).2.1 hij hz
  have hWbr (i j : ℕ) (x y : ProductAlgebra N) (hx : x ∈ W i) (hy : y ∈ W j) :
      ⁅x,y⁆ ∈ W (i + j) :=
    fun l hl => polynomialLayer_lie (L l) i j (hx l hl) (hy l hl)
  have hWrat (j : ℕ) (_ : j ≤ t) : HasRationalBasis b (W j) (Q A E) :=
    rationalBasis_pi hA _ _ (fun i => polynomialLayer_rational (B i) hA (hFE i) j)
  have hWtriv (j : ℕ) (hj : t < j) : W j ≤ I.toSubmodule := by
    intro z hz
    change z = 0
    funext i
    change z i = 0
    have hi : z i ∈ polynomialLayer (L i) j := hz i (Set.mem_univ i)
    have hj₀ : j ≠ 0 := by omega
    simpa only [polynomialLayer, hj₀, ↓reduceIte,
      (InvMulti.totalLayers (L i)).2.2.1 j hj, Submodule.mem_bot] using hi
  have hc (α : MultiIndex r t) : c α ∈ W (totalDegree α.val) := by
    intro i _
    by_cases hα : totalDegree α.val = 0
    · simp [polynomialLayer, hα]
    · simp only [polynomialLayer, hα, ↓reduceIte]
      exact (InvMulti.totalLayers (L i)).2.2.2.2.1 α.val α.property
        (Nat.pos_of_ne_zero hα) ((p i).mem_layer α)
  have hI (z : ProductAlgebra N) (hz : z ∈ I) (x : ProductAlgebra N) : ⁅z,x⁆ = 0 := by
    change z = 0 at hz
    rw [hz, zero_lie]
  have hproj (i : Fin n) (j : Fin (∑ i, d i)) (l : Fin (d i)) :
      RationalEntryHeightAtMost ((B i).basis.repr (factorLieHom N i (b j)) l) (Q A E) := by
    obtain ⟨⟨m,u⟩,rfl⟩ := finSigmaFinEquiv.surjective j
    change RationalEntryHeightAtMost ((B i).basis.repr
      ((packedBasis (fun i => (B i).basis) (finSigmaFinEquiv ⟨m,u⟩)) i) l) (Q A E)
    rw [packedBasis_apply]
    by_cases hi : i = m
    · subst m
      rw [Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
      split
      · exact height_one hA
      · exact height_zero hA
    · rw [Pi.single_eq_of_ne hi, map_zero, Finsupp.zero_apply]
      exact height_zero hA
  have hConst (j l m : Fin (∑ i, d i)) :
      RationalEntryHeightAtMost (b.repr ⁅b j,b l⁆ m) (Q A E) := by
    obtain ⟨⟨i,u⟩,rfl⟩ := finSigmaFinEquiv.surjective j
    obtain ⟨⟨j,v⟩,rfl⟩ := finSigmaFinEquiv.surjective l
    obtain ⟨⟨l,w⟩,rfl⟩ := finSigmaFinEquiv.surjective m
    dsimp only [b]
    rw [packedBasis_repr, packedBasis_apply, packedBasis_apply]
    change RationalEntryHeightAtMost ((B l).basis.repr
      (@Bracket.bracket (N l).Algebra (N l).Algebra _
        (Pi.single (M := fun i => (N i).Model) i ((B i).basis u) l)
        (Pi.single (M := fun i => (N i).Model) j ((B j).basis v) l)) w) (Q A E)
    by_cases hi : l = i
    · subst l
      by_cases hj : i = j
      · subst j
        simpa only [Pi.single_eq_same] using (hFE i).2.1 u v w
      · simpa only [Pi.single_eq_of_ne hj, lie_zero, map_zero, Finsupp.zero_apply] using
          height_zero (C := E) hA
    · simpa only [Pi.single_eq_of_ne hi, zero_lie, map_zero, Finsupp.zero_apply] using
        height_zero (C := E) hA
  obtain ⟨G, P, a, q, Y, Z, m, B₀, g, π, v, lift, L₀, p₀, hm, hL₀, hq, hqD,
      hgrid, hY, hsur, hZ, hker, hright, hlift, hπ, hg, hgΓ, hL₀eq, hp₀, hfamily⟩ :=
    hD A hA b S N d X B (factorLieHom N) W I c (productCutoff N k hclass)
      hS0 hS1 hSmono hStriv hSbr hcount hConst hSrat
      (fun i => ⟨hclass i, (hFE i).1, (hFE i).2.1, hproj i⟩)
      hW0 hWmono hWbr hWrat (rationalBasis_bot b _) hI hWtriv hc
  have hObs (j : J) (i : Fin n) : ControlledObservable (B i) A E (f i j) := by
    obtain ⟨s,l,hs,hl,hsl,hn,hd⟩ := hf i j
    exact ⟨s,l,hs,hl,hsl.trans (InvSize.boundsMonotone A C E hA hCE).2,hn,hd⟩
  have hInvariant (j : J) (z : I) (x : ∀ i, (N i).G) :
      (∏ i, f i j (QuotientGroup.mk ((N i).exp (factorLieHom N i z.val) * x i))) =
        ∏ i, f i j (QuotientGroup.mk (x i)) := by
    have hz : z.val = 0 := z.property
    apply Finset.prod_congr rfl
    intro i _
    rw [hz, map_zero, (ExpDerivative.exponential (N i)).1.1, one_mul]
  obtain ⟨H, hH, heq⟩ := hfamily (fun j i => f i j) hObs hInvariant
  refine ⟨P, m, Z, B₀, L₀, p₀, H, hL₀, hH, ?_⟩
  intro j x
  let z : ProductAlgebra N := ∑ α : MultiIndex r t, monomial α.val x • c α
  change (∏ i, F i j x) = H j (QuotientGroup.mk (P.exp (p₀.logPolynomial x)))
  rw [hp₀ x, ← hπ z, heq j (G.exp (a z))]
  apply Finset.prod_congr rfl
  intro i _
  rw [heval i, hg i z]
  congr 3
  simp only [z, Trajectory.eval, Trajectory.logPolynomial, map_sum, map_smul]
  rfl

/-- Tensor-preserving diagonal insertion, followed by one fixed-index
product quotient and a sum of observables on that quotient. -/
theorem scalarReduction_conditional
    (haff : affineStatement.{0,0}) (hquot : productQuotientStatement.{0}) :
    scalarReductionStatement.{u,v} :=
  scalarReduction_of_commonProducts haff (commonDegreeProducts hquot)

end

end LocalUniformity.PolarScalarReduction

universe v8_closure_37a450cb4aacb04d_u0 v8_closure_37a450cb4aacb04d_u1
theorem _root_.«LocalUniformity».«PolarScalarReduction».«commonDegree_affine» : _root_.«LocalUniformity».«PolarScalarReductionSpec».«commonDegreeAffineStatement».{v8_closure_37a450cb4aacb04d_u0} :=
  @_root_.«LocalUniformity».«PolarScalarReduction».«commonDegree_affine_conditional».{v8_closure_37a450cb4aacb04d_u0} (@_root_.«LocalUniformity».«InvPolarize».«affine».{0, 0})
theorem _root_.«LocalUniformity».«PolarScalarReduction».«scalarInsertion» : _root_.«LocalUniformity».«PolarScalarReductionSpec».«scalarInsertionStatement».{v8_closure_37a450cb4aacb04d_u0, v8_closure_37a450cb4aacb04d_u1} :=
  @_root_.«LocalUniformity».«PolarScalarReduction».«scalarInsertion_conditional».{v8_closure_37a450cb4aacb04d_u0, v8_closure_37a450cb4aacb04d_u1} (@_root_.«LocalUniformity».«InvPolarize».«affine».{0, 0})
theorem _root_.«LocalUniformity».«PolarScalarReduction».«scalarReduction» : _root_.«LocalUniformity».«PolarScalarReductionSpec».«scalarReductionStatement».{v8_closure_37a450cb4aacb04d_u0, v8_closure_37a450cb4aacb04d_u1} :=
  @_root_.«LocalUniformity».«PolarScalarReduction».«scalarReduction_conditional».{v8_closure_37a450cb4aacb04d_u0, v8_closure_37a450cb4aacb04d_u1} (@_root_.«LocalUniformity».«InvPolarize».«affine».{0, 0}) (@_root_.«LocalUniformity».«PolarControlledQuotient».«productQuotient».{0})
theorem _root_.«LocalUniformity».«PolarScalarReduction».«sum_commonDegree» : _root_.«LocalUniformity».«PolarScalarReductionSpec».«sumCommonDegreeStatement».{v8_closure_37a450cb4aacb04d_u0} :=
  @_root_.«LocalUniformity».«PolarScalarReduction».«sum_commonDegree_conditional».{v8_closure_37a450cb4aacb04d_u0}
