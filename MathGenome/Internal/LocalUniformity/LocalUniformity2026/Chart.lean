import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Chart
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Basic

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
open scoped BigOperators Manifold

namespace LocalUniformity.Chart

open ChartSpec

universe u v
noncomputable section

private theorem repr_fromCoords {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (x : Fin d → ℝ) :
    (fun j => b.repr (fromCoords b x) j) = x := by
  change (fun j => b.repr (∑ i, x i • b i) j) = x
  rw [← b.equivFun_symm_apply, ← b.equivFun_apply, b.equivFun.apply_symm_apply]

theorem inversion_conditional
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hp : BchSpec.integerPowerStatement.{u,v}) : inversionStatement.{u,v} := by
  classical
  refine ⟨1, 0, ?_⟩
  intro N d M b hM
  have hfun : (fun x => logCoords b (N.exp (fromCoords b x))⁻¹) =
      fun x : Fin d → ℝ => -x := by
    funext x j
    have h := hp N (N.exp (fromCoords b x)) (-1)
    unfold NilpotentLieGroup.realPower at h
    rw [(hd N).1 (fromCoords b x)] at h
    push_cast at h
    rw [neg_one_smul, zpow_neg_one] at h
    have hx := congrFun (repr_fromCoords b x) j
    rw [← h]
    change b.repr (N.log (N.exp (-fromCoords b x))) j = -x j
    rw [(hd N).1 (-fromCoords b x)]
    simpa using congrArg Neg.neg hx
  rw [hfun]
  let H := RationalOpsSpec.iteratedBudget d M 0
  have hMH : M ≤ H := by
    simp [H, RationalOpsSpec.iteratedBudget]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hH : 1 ≤ H := hM.trans hMH
  change ∃ p : Fin d → MvPolynomial (Fin d) ℚ,
    (∀ j, (p j).totalDegree ≤ 1) ∧
    (∀ j a, RationalOpsSpec.height ((p j).coeff a) ≤ H) ∧
    (∃ q : ℕ, 0 < q ∧ q ≤ H ∧ ∀ j a, ∃ z : ℤ, (p j).coeff a = (z : ℚ) / q) ∧
    (∀ x j, (-x : Fin d → ℝ) j = eval (p j) x) ∧
    ∀ x : Fin d → ℝ, ‖x‖ ≤ (M : ℝ) →
      ‖-x‖ ≤ (H : ℝ) ∧ ∃ L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ),
        HasFDerivAt (fun x => -x) L x ∧ ‖L‖ ≤ (H : ℝ)
  refine ⟨fun j => -MvPolynomial.X j, ?_, ?_, ⟨1, by decide, hH, ?_⟩, ?_, ?_⟩
  · simp [MvPolynomial.totalDegree_neg]
  · intro j a
    rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_X]
    split <;> simpa [RationalOpsSpec.height] using hH
  · intro j a
    rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_X]
    split
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · intro x j
    simp [eval]
  · intro x hx
    have hMH' : (M : ℝ) ≤ H := by exact_mod_cast hMH
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
    let L := -(ContinuousLinearMap.id ℝ (Fin d → ℝ))
    refine ⟨by simpa using hx.trans hMH', L, ?_, ?_⟩
    · exact L.hasFDerivAt
    · have hL : ‖L‖ ≤ 1 := by
        simpa [L] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Fin d → ℝ))
      exact hL.trans hH'


open LieAlgebrasAndRepresentations LieAlgebrasAndRepresentations.NilpotentBCH
open scoped LocalUniformity.BchPolynomialSpec

private abbrev Coordinates (ι : Type) (d : ℕ) := Fin d → MvPolynomial ι ℚ

private def Represents {ι : Type} {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (p : Coordinates ι d)
    (f : (ι → ℝ) → N.Algebra) : Prop :=
  ∀ x j, eval (p j) x = b.repr (f x) j

private theorem represents_variables {ι : Type} {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (v : Fin d → ι) :
    Represents b (fun j => MvPolynomial.X (v j)) (fun x => fromCoords b fun j => x (v j)) := by
  intro x j
  simpa [eval] using (congrFun (repr_fromCoords b (fun i => x (v i))) j).symm

private noncomputable def structureTable {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M) :
    Fin d → Fin d → Fin d → ℚ :=
  fun i j l => (h i j l).choose

private theorem structureTable_cast {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M) (i j l : Fin d) :
    (structureTable h i j l : ℝ) = b.repr ⁅b i, b j⁆ l :=
  (h i j l).choose_spec.1

private def polynomialBracket {ι : Type} {d : ℕ} (c : Fin d → Fin d → Fin d → ℚ)
    (p q : Coordinates ι d) : Coordinates ι d :=
  fun l => ∑ i, ∑ j, p i * q j * MvPolynomial.C (c i j l)

private theorem represents_bracket {ι : Type} {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M)
    {p q : Coordinates ι d} {f g : (ι → ℝ) → N.Algebra}
    (hp : Represents b p f) (hq : Represents b q g) :
    Represents b (polynomialBracket (structureTable h) p q) (fun x => ⁅f x, g x⁆) := by
  intro x l
  have hsum : ⁅f x, g x⁆ =
      ∑ i, ∑ j, (b.repr (f x) i * b.repr (g x) j) • ⁅b i, b j⁆ := by
    conv_lhs =>
      rw [← b.sum_repr (f x), ← b.sum_repr (g x)]
    simp only [sum_lie_sum, smul_lie, lie_smul, smul_smul, mul_comm]
  simp only [polynomialBracket, eval, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C]
  change ∑ i, ∑ j, eval (p i) x * eval (q j) x * (structureTable h i j l : ℝ) =
    b.repr ⁅f x, g x⁆ l
  simp only [hp x, hq x, structureTable_cast, hsum, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem represents_add {ι : Type} {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} {p q : Coordinates ι d}
    {f g : (ι → ℝ) → N.Algebra} (hp : Represents b p f) (hq : Represents b q g) :
    Represents b (fun j => p j + q j) (fun x => f x + g x) := by
  intro x j
  rw [show eval (p j + q j) x = eval (p j) x + eval (q j) x from MvPolynomial.eval₂_add ..,
    hp x j, hq x j, map_add, Finsupp.add_apply]

private theorem represents_scale {ι : Type} {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} {p : Coordinates ι d}
    {f : (ι → ℝ) → N.Algebra} (hp : Represents b p f) (a : ℚ) :
    Represents b (fun j => MvPolynomial.C a * p j) (fun x => (a : ℝ) • f x) := by
  intro x j
  change (MvPolynomial.C a * p j).eval₂ (Rat.castHom ℝ) x = _
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    show (p j).eval₂ (Rat.castHom ℝ) x = b.repr (f x) j from hp x j,
    map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

private def polynomialWord {ι α : Type} {d : ℕ} (c : Fin d → Fin d → Fin d → ℚ)
    (p : α → Coordinates ι d) : Word α → Coordinates ι d
  | .letter i => p i
  | .bracket a b => polynomialBracket c (polynomialWord c p a) (polynomialWord c p b)

private theorem represents_word {ι α : Type} {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M)
    {p : α → Coordinates ι d} {f : α → (ι → ℝ) → N.Algebra}
    (hp : ∀ a, Represents b (p a) (f a)) (w : Word α) :
    Represents b (polynomialWord (structureTable h) p w)
      (fun x => w.eval (k := ℝ) (fun a => f a x)) := by
  induction w with
  | letter i => exact hp i
  | bracket a b ha hb => exact represents_bracket h ha hb


private theorem represents_neg {ι : Type} {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} {p : Coordinates ι d}
    {f : (ι → ℝ) → N.Algebra} (hp : Represents b p f) :
    Represents b (fun j => -p j) (fun x => -f x) := by
  intro x j
  rw [show eval (-p j) x = -eval (p j) x from MvPolynomial.eval₂_neg ..,
    hp x j, map_neg, Finsupp.neg_apply]

private theorem represents_zero {ι : Type} {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) :
    Represents (ι := ι) b (fun _ => 0) (fun _ => 0) := by
  intro x j
  simp [eval]

private def polynomialBch {ι : Type} {d : ℕ} (c : Fin d → Fin d → Fin d → ℚ)
    (s : ℕ) (p q : Coordinates ι d) : Coordinates ι d := fun j =>
  ((BchPolynomialSpec.polynomialValue s).map fun a =>
    MvPolynomial.C a.1 *
      polynomialWord c (fun t i => MvPolynomial.C (t 0) * p i + MvPolynomial.C (t 1) * q i)
        a.2 j).sum

private theorem rational_word_eval {α : Type} {N : NilpotentLieGroup.{u,v}}
    (f : α → N.Algebra) (w : Word α) :
    w.eval (k := ℚ) f = w.eval (k := ℝ) f := by
  induction w with
  | letter i => rfl
  | bracket a b ha hb => simp only [Word.eval, ha, hb]

private theorem represents_bch {ι : Type} {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M)
    {p q : Coordinates ι d} {f g : (ι → ℝ) → N.Algebra}
    (hp : Represents b p f) (hq : Represents b q g) (s : ℕ) :
    Represents b (polynomialBch (structureTable h) s p q)
      (fun x => BchPolynomialSpec.lawValue s (f x) (g x)) := by
  intro x j
  change eval _ x = b.repr ((truncatedPolynomial ℚ s).eval (inputMap (f x) (g x))) j
  unfold polynomialBch BchPolynomialSpec.polynomialValue NilpotentBCH.Polynomial.eval
  induction truncatedPolynomial ℚ s with
  | nil => simp [eval]
  | cons a rest ih =>
    have hw := represents_word h
      (fun t : FormalBCH.Two ℚ => represents_add (represents_scale hp (t 0))
        (represents_scale hq (t 1))) a.2
    have hterm := represents_scale hw a.1 x j
    change eval (_ * _) x = b.repr ((a.1 : ℝ) •
      a.2.eval (k := ℝ) (fun t : FormalBCH.Two ℚ => (t 0 : ℝ) • f x + (t 1 : ℝ) • g x)) j at hterm
    rw [← rational_word_eval] at hterm
    simp only [List.map_cons, List.sum_cons, map_add, Finsupp.add_apply]
    rw [show eval (_ + _) x = eval _ x + eval _ x from MvPolynomial.eval₂_add .., ih]
    exact congrArg (fun r : ℝ => r + _) hterm

private theorem log_exp_inverse {N : NilpotentLieGroup.{u,v}}
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hp : BchSpec.integerPowerStatement.{u,v}) (g : N.G) : N.log g⁻¹ = -N.log g := by
  have h := hp N g (-1)
  unfold NilpotentLieGroup.realPower at h
  push_cast at h
  rw [neg_one_smul, zpow_neg_one] at h
  rw [← h, (hd N).1 (-N.log g)]

private theorem bch_word_lengths_bounded (s : ℕ) :
    ∃ K : ℕ, ∀ a ∈ BchPolynomialSpec.polynomialValue s, a.2.length ≤ K := by
  refine ⟨((BchPolynomialSpec.polynomialValue s).map fun a => a.2.length).foldr max 0, ?_⟩
  induction BchPolynomialSpec.polynomialValue s with
  | nil => simp
  | cons a rest ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_max_left ..
    · exact (ih t ht).trans (le_max_right ..)

private def polynomialAdPower {ι : Type} {d : ℕ} (c : Fin d → Fin d → Fin d → ℚ)
    (p q : Coordinates ι d) : ℕ → Coordinates ι d
  | 0 => q
  | n + 1 => polynomialBracket c p (polynomialAdPower c p q n)

private theorem represents_adPower {ι : Type} {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M)
    {p q : Coordinates ι d} {f g : (ι → ℝ) → N.Algebra}
    (hp : Represents b p f) (hq : Represents b q g) (n : ℕ) :
    Represents b (polynomialAdPower (structureTable h) p q n)
      (fun x => ((LieAlgebra.ad ℝ N.Algebra (f x)) ^ n) (g x)) := by
  induction n with
  | zero =>
    simpa [polynomialAdPower] using hq
  | succ n ih =>
    simpa only [polynomialAdPower, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
      using represents_bracket h hp ih

private def polynomialAdjoint {ι : Type} {d : ℕ} (c : Fin d → Fin d → Fin d → ℚ)
    (s : ℕ) (p q : Coordinates ι d) : Coordinates ι d := fun j =>
  ∑ n ∈ Finset.range s,
    MvPolynomial.C (1 / (n.factorial : ℚ)) * polynomialAdPower c p q n j

private theorem represents_adjoint_sum {ι : Type} {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M)
    {p q : Coordinates ι d} {f g : (ι → ℝ) → N.Algebra}
    (hp : Represents b p f) (hq : Represents b q g) (s : ℕ) :
    Represents b (polynomialAdjoint (structureTable h) s p q)
      (fun x => ∑ n ∈ Finset.range s, (1 / (n.factorial : ℝ)) •
        ((LieAlgebra.ad ℝ N.Algebra (f x)) ^ n) (g x)) := by
  intro x j
  unfold polynomialAdjoint eval
  simp only [MvPolynomial.eval₂_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have ht := represents_scale (represents_adPower h hp hq n) (1 / (n.factorial : ℚ)) x j
  simpa only [eval, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using ht

private def evaluateProduct {ι : Type} (w : List ι) (x : ι → ℝ) : ℝ :=
  (w.map x).prod

private theorem productValueDerivative {ι : Type} [Fintype ι] (w : List ι)
    (B : ℝ) (hB : 1 ≤ B) (x : ι → ℝ) (hx : ‖x‖ ≤ B) :
    ‖evaluateProduct w x‖ ≤ B ^ w.length ∧
    ∃ L : (ι → ℝ) →L[ℝ] ℝ, HasFDerivAt (evaluateProduct w) L x ∧
      ‖L‖ ≤ (w.length : ℝ) * B ^ w.length := by
  have hB0 : 0 ≤ B := by positivity
  induction w with
  | nil =>
    refine ⟨by simp [evaluateProduct], 0, ?_, by simp⟩
    change HasFDerivAt (fun _ : ι → ℝ => (1 : ℝ)) 0 x
    exact hasFDerivAt_const (𝕜 := ℝ) 1 x
  | cons i w ih =>
    obtain ⟨hv, L, hL, hLd⟩ := ih
    let P : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hP : ‖P‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro y
      simpa [P] using norm_le_pi_norm y i
    have hxi : ‖x i‖ ≤ B := (norm_le_pi_norm x i).trans hx
    have heq : evaluateProduct (i :: w) = fun y => y i * evaluateProduct w y := rfl
    rw [heq]
    refine ⟨?_, x i • L + evaluateProduct w x • P, ?_, ?_⟩
    · rw [norm_mul, List.length_cons, pow_succ']
      exact mul_le_mul hxi hv (norm_nonneg _) hB0
    · exact (P.hasFDerivAt (x := x)).mul hL
    · calc
        ‖x i • L + evaluateProduct w x • P‖
            ≤ ‖x i‖ * ‖L‖ + ‖evaluateProduct w x‖ * ‖P‖ := by
              simpa only [norm_smul] using
                norm_add_le (x i • L) (evaluateProduct w x • P)
        _ ≤ B * ((w.length : ℝ) * B ^ w.length) + B ^ w.length * 1 := by
              gcongr
        _ ≤ ((i :: w).length : ℝ) * B ^ (i :: w).length := by
              rw [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ']
              have hh : B ^ w.length ≤ B * B ^ w.length := by
                simpa using mul_le_mul_of_nonneg_right hB (pow_nonneg hB0 _)
              rw [add_mul, one_mul]
              rw [mul_left_comm]
              simpa using add_le_add_left hh ((w.length : ℝ) * (B * B ^ w.length))


private def termPolynomial {ι : Type} (t : ℚ × List ι) : MvPolynomial ι ℚ :=
  MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod

private def termSum {ι : Type} (ts : List (ℚ × List ι)) : MvPolynomial ι ℚ :=
  (ts.map termPolynomial).sum

private theorem term_eval {ι : Type} (t : ℚ × List ι) (x : ι → ℝ) :
    eval (termPolynomial t) x = (t.1 : ℝ) * evaluateProduct t.2 x := by
  have hprod (w : List ι) :
      eval (w.map (MvPolynomial.X (R := ℚ))).prod x = evaluateProduct w x := by
    induction w with
    | nil => simp [eval, evaluateProduct]
    | cons i w ih =>
      simpa only [List.map_cons, List.prod_cons, eval, evaluateProduct, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X] using congrArg (x i * ·) ih
  unfold termPolynomial
  change _ = _
  rw [show eval (MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod) x =
    (t.1 : ℝ) * eval (t.2.map MvPolynomial.X).prod x from
      (MvPolynomial.eval₂_mul _ _).trans (by rw [MvPolynomial.eval₂_C]; rfl)]
  rw [hprod]

private theorem termSumValueDerivative {ι : Type} [Fintype ι]
    (ts : List (ℚ × List ι)) (B : ℝ) (hB : 1 ≤ B) (x : ι → ℝ) (hx : ‖x‖ ≤ B)
    (D : ℕ) (hD : ∀ t ∈ ts, t.2.length ≤ D) :
    let A := (ts.map fun t => ‖(t.1 : ℝ)‖).sum * B ^ D
    ‖eval (termSum ts) x‖ ≤ A ∧
      ∃ L : (ι → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => eval (termSum ts) y) L x ∧
        ‖L‖ ≤ (D : ℝ) * A := by
  have hB0 : 0 ≤ B := by positivity
  induction ts with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_mul, mul_zero]
    have hzero : (fun y => eval (termSum ([] : List (ℚ × List ι))) y) = fun _ => (0 : ℝ) := by
      funext y
      simp [eval, termSum]
    rw [hzero]
    exact ⟨by simp [termSum, eval], 0, hasFDerivAt_const (𝕜 := ℝ) 0 x, by simp⟩
  | cons t ts ih =>
    have ht : t.2.length ≤ D := hD t (by simp)
    have hs : ∀ a ∈ ts, (a : ℚ × List ι).2.length ≤ D := fun a ha => hD a (by simp [ha])
    obtain ⟨hp, P, hP, hdP⟩ := productValueDerivative t.2 B hB x hx
    obtain ⟨hv, L, hL, hdL⟩ := ih hs
    have hF : (fun y => eval (termSum (t :: ts)) y) =
        fun y => (t.1 : ℝ) * evaluateProduct t.2 y + eval (termSum ts) y := by
      funext y
      change eval (termPolynomial t + termSum ts) y = _
      rw [show eval (termPolynomial t + termSum ts) y =
          eval (termPolynomial t) y + eval (termSum ts) y from MvPolynomial.eval₂_add ..,
        term_eval]
    have hpow : B ^ t.2.length ≤ B ^ D := pow_le_pow_right₀ hB ht
    have ht' : (t.2.length : ℝ) ≤ D := by exact_mod_cast ht
    let A := (ts.map fun t => ‖(t.1 : ℝ)‖).sum * B ^ D
    change ‖_‖ ≤ (‖(t.1 : ℝ)‖ + (ts.map fun t => ‖(t.1 : ℝ)‖).sum) * B ^ D ∧ _
    simp only [List.map_cons, List.sum_cons, add_mul]
    change ‖_‖ ≤ ‖(t.1 : ℝ)‖ * B ^ D + A ∧
      ∃ L', HasFDerivAt (fun y => eval (termSum (t :: ts)) y) L' x ∧
        ‖L'‖ ≤ (D : ℝ) * (‖(t.1 : ℝ)‖ * B ^ D + A)
    rw [show eval (termSum (t :: ts)) x = _ from congrFun hF x, hF]
    refine ⟨?_, (t.1 : ℝ) • P + L, (hP.const_mul _).add hL, ?_⟩
    · refine (norm_add_le ..).trans ?_
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hp.trans hpow) (norm_nonneg _)) hv
    · calc
        ‖(t.1 : ℝ) • P + L‖ ≤ ‖(t.1 : ℝ)‖ * ‖P‖ + ‖L‖ := by
          simpa only [norm_smul] using norm_add_le ((t.1 : ℝ) • P) L
        _ ≤ ‖(t.1 : ℝ)‖ * ((D : ℝ) * B ^ D) + (D : ℝ) * A := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hdP.trans ?_) (norm_nonneg _)) hdL
          exact mul_le_mul ht' hpow (pow_nonneg hB0 _) (Nat.cast_nonneg D)
        _ = (D : ℝ) * (‖(t.1 : ℝ)‖ * B ^ D + A) := by ring


private def exponents {ι : Type} (w : List ι) : ι →₀ ℕ :=
  (w.map fun i => Finsupp.single i 1).sum

private theorem termPolynomial_eq_monomial {ι : Type} (t : ℚ × List ι) :
    termPolynomial t = MvPolynomial.monomial (exponents t.2) t.1 := by
  rcases t with ⟨a, w⟩
  have aux : (w.map (MvPolynomial.X (R := ℚ))).prod = MvPolynomial.monomial (exponents w) 1 := by
    induction w with
    | nil => simp [exponents]
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul, exponents, List.sum_cons]
  simp only [termPolynomial, aux, MvPolynomial.C_mul_monomial, mul_one]

private theorem exponents_degree {ι : Type} (w : List ι) :
    (exponents w).sum (fun _ n => n) = w.length := by
  induction w with
  | nil => simp [exponents]
  | cons i w ih =>
    change (Finsupp.single i 1 + exponents w).sum (fun _ n => n) = w.length + 1
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih, Finsupp.sum_single_index (by rfl)]
    omega

private theorem termSum_degree {ι : Type} (ts : List (ℚ × List ι)) (D : ℕ)
    (hD : ∀ t ∈ ts, t.2.length ≤ D) : (termSum ts).totalDegree ≤ D := by
  induction ts with
  | nil => simp [termSum]
  | cons t ts ih =>
    change (termPolynomial t + termSum ts).totalDegree ≤ D
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih (fun t ht => hD t (by simp [ht]))))
    rw [termPolynomial_eq_monomial]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    change (exponents t.2).sum (fun _ n => n) ≤ D
    rw [exponents_degree]
    exact hD t (by simp)

private theorem termSum_coeff {ι : Type} [DecidableEq ι] (ts : List (ℚ × List ι)) (a : ι →₀ ℕ) :
    (termSum ts).coeff a = (ts.map fun t => if exponents t.2 = a then t.1 else 0).sum := by
  induction ts with
  | nil => simp [termSum]
  | cons t ts ih =>
    change (termPolynomial t + termSum ts).coeff a = _
    simp [termPolynomial_eq_monomial, MvPolynomial.coeff_monomial, ih]

private theorem termSum_denominator {ι : Type} (ts : List (ℚ × List ι)) (a : ι →₀ ℕ)
    (q : ℕ) (h : ∀ t ∈ ts, ∃ z : ℤ, t.1 = (z : ℚ) / q) :
    ∃ z : ℤ, (termSum ts).coeff a = (z : ℚ) / q := by
  classical
  rw [termSum_coeff]
  induction ts with
  | nil => exact ⟨0, by simp⟩
  | cons t ts ih =>
    obtain ⟨z, hz⟩ := h t (by simp)
    obtain ⟨y, hy⟩ := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons, hy]
    split
    · exact ⟨z + y, by rw [hz, Int.cast_add, add_div]⟩
    · exact ⟨y, by rw [zero_add]⟩

private theorem termSum_height {ι : Type} (ts : List (ℚ × List ι)) (a : ι →₀ ℕ)
    (M : ℕ) (hM : 1 ≤ M) (h : ∀ t ∈ ts, RationalOpsSpec.height t.1 ≤ M) :
    RationalOpsSpec.height ((termSum ts).coeff a) ≤ RationalOpsSpec.sumBound ts.length M := by
  classical
  let xs : Fin ts.length → ℚ := fun i => if exponents ts[i].2 = a then ts[i].1 else 0
  have hxs : RationalOpsSpec.Bounded M xs := by
    intro i
    unfold xs
    split
    · exact h _ (List.getElem_mem _)
    · simpa [RationalOpsSpec.height] using hM
  have hcoef : (termSum ts).coeff a = ∑ i, xs i := by
    rw [← List.sum_ofFn, termSum_coeff]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [xs]
  simpa [hcoef] using (RationalOps.sumProduct xs M hM hxs).1

private theorem rational_norm_le_height (a : ℚ) :
    ‖(a : ℝ)‖ ≤ (RationalOpsSpec.height a : ℝ) := by
  have hden : (1 : ℝ) ≤ a.den := by exact_mod_cast a.pos
  rw [Rat.cast_def, norm_div, Real.norm_natCast, Real.norm_eq_abs]
  refine (div_le_self (by positivity) hden).trans ?_
  have hc : (a.num.natAbs : ℝ) = |(a.num : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [← hc]
  exact_mod_cast le_max_left a.num.natAbs a.den

/-- Converts estimates for expanded monomials into the coordinate estimate,
including a single denominator shared by all output coordinates. -/
private theorem boundedMap_of_termSums {ι : Type} [Fintype ι] {d M D C L A : ℕ}
    (f : (ι → ℝ) → Fin d → ℝ) (ts : Fin d → List (ℚ × List ι))
    (hM : 1 ≤ M) (hA : 1 ≤ A) (hL : ∀ j, (ts j).length ≤ L)
    (hterm : ∀ j t, t ∈ ts j → t.2.length ≤ D ∧ RationalOpsSpec.height t.1 ≤ A)
    (hf : ∀ x j, f x j = eval (termSum (ts j)) x)
    (hh : RationalOpsSpec.sumBound L A ≤ RationalOpsSpec.iteratedBudget d M C)
    (hq : A ^ (d * L) ≤ RationalOpsSpec.iteratedBudget d M C)
    (hv : max 1 D * L * A * M ^ D ≤ RationalOpsSpec.iteratedBudget d M C) :
    BoundedMap d M D C f := by
  let H := RationalOpsSpec.iteratedBudget d M C
  let a : (Σ j : Fin d, Fin (ts j).length) → ℚ := fun i => (ts i.1)[i.2].1
  have ha (i : Σ j : Fin d, Fin (ts j).length) : (a i).den ≤ A :=
    (le_max_right _ _).trans (hterm _ _ (List.getElem_mem _)).2
  obtain ⟨q, hq', hqpos, hclear⟩ := RationalOps.commonDenominator a A hA ha
  have hcard : Fintype.card (Σ j : Fin d, Fin (ts j).length) ≤ d * L := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
      (g := fun _ : Fin d => L) (fun j _ => hL j)
  refine ⟨fun j => termSum (ts j), fun j => termSum_degree _ _ (fun t ht => (hterm j t ht).1),
    ?_, ⟨q, hqpos, hq'.trans ((Nat.pow_le_pow_right hA hcard).trans hq), ?_⟩, hf, ?_⟩
  · intro j e
    refine (termSum_height (ts j) e A hA (fun t ht => (hterm j t ht).2)).trans (?_ : _ ≤ H)
    refine Nat.le_trans ?_ hh
    unfold RationalOpsSpec.sumBound
    exact Nat.mul_le_mul (max_le_max_left _ (hL j)) (Nat.pow_le_pow_right hA (hL j))
  · intro j e
    refine termSum_denominator _ _ _ (fun t ht => ?_)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
    rw [← hi]
    exact hclear ⟨j, i⟩
  · intro x hx
    have hscalar (j : Fin d) :
        ‖f x j‖ ≤ (H : ℝ) ∧ ∃ P : (ι → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => f y j) P x ∧
          ‖P‖ ≤ (H : ℝ) := by
      have hfun : (fun y => f y j) = fun y => eval (termSum (ts j)) y :=
        funext fun y => hf y j
      rw [hf x j, hfun]
      have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
      obtain ⟨hval, P, hd, hnorm⟩ :=
        termSumValueDerivative (ts j) M hM' x hx D (fun t ht => (hterm j t ht).1)
      have hsum : ((ts j).map fun t => ‖(t.1 : ℝ)‖).sum ≤ (L : ℝ) * A := by
        have haux : ∀ l : List (ℚ × List ι),
            (∀ t ∈ l, ‖(t.1 : ℝ)‖ ≤ A) → (l.map fun t => ‖(t.1 : ℝ)‖).sum ≤ (l.length : ℝ) * A := by
          intro l hl
          induction l with
          | nil => simp
          | cons t l ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
              add_mul, one_mul]
            exact (add_le_add (hl t (by simp)) (ih fun t ht => hl t (by simp [ht]))).trans_eq
              (add_comm _ _)
        refine (haux (ts j) (fun t ht => (rational_norm_le_height t.1).trans ?_)).trans ?_
        · exact_mod_cast (hterm j t ht).2
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL j) (by positivity)
      have hbudget : max 1 (D : ℝ) * L * A * (M : ℝ) ^ D ≤ (H : ℝ) := by
        exact_mod_cast hv
      refine ⟨hval.trans (?_ : _ ≤ (H : ℝ)), P, hd, hnorm.trans (?_ : _ ≤ (H : ℝ))⟩
      · apply le_trans _ hbudget
        calc
          _ ≤ ((L : ℝ) * A) * (M : ℝ) ^ D :=
            mul_le_mul_of_nonneg_right hsum (by positivity)
          _ ≤ _ := by
            have hmax : (1 : ℝ) ≤ max 1 (D : ℝ) := le_max_left _ _
            calc
              _ = 1 * L * A * (M : ℝ) ^ D := by ring
              _ ≤ _ := by gcongr
      · apply le_trans _ hbudget
        calc
          _ ≤ (D : ℝ) * (((L : ℝ) * A) * (M : ℝ) ^ D) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsum (by positivity)) (by positivity)
          _ = (D : ℝ) * L * A * (M : ℝ) ^ D := by ring
          _ ≤ _ := by have hmax : (D : ℝ) ≤ max 1 (D : ℝ) := le_max_right _ _; gcongr
    choose P hP hPN using fun j => (hscalar j).2
    exact ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => (hscalar j).1),
      ContinuousLinearMap.pi P, hasFDerivAt_pi.mpr hP,
      ContinuousLinearMap.norm_pi_le_of_le hPN (by positivity)⟩


/-- Degree and coefficient height for each monomial, with a bound on the number of
monomials before collecting equal exponents. -/
private def HasTermBounds {ι : Type} (d M D E : ℕ) (p : MvPolynomial ι ℚ) : Prop :=
  ∃ ts : List (ℚ × List ι), termSum ts = p ∧ ts.length ≤ (d + 2) ^ E ∧
    ∀ t ∈ ts, t.2.length ≤ D ∧ RationalOpsSpec.height t.1 ≤ ((d + 2) * M) ^ E

private theorem termBounds_mono {ι : Type} {d M D E D' E' : ℕ} {p : MvPolynomial ι ℚ}
    (h : HasTermBounds d M D E p) (hM : 1 ≤ M) (hD : D ≤ D') (hE : E ≤ E') :
    HasTermBounds d M D' E' p := by
  obtain ⟨ts, hp, hl, ht⟩ := h
  have hbase : 1 ≤ (d + 2) * M := Nat.mul_pos (by omega) hM
  exact ⟨ts, hp, hl.trans (Nat.pow_le_pow_right (by omega) hE),
    fun t h => ⟨(ht t h).1.trans hD, (ht t h).2.trans (Nat.pow_le_pow_right hbase hE)⟩⟩

private theorem termBounds_C {ι : Type} {d M E : ℕ} {a : ℚ}
    (ha : RationalOpsSpec.height a ≤ ((d + 2) * M) ^ E) :
    HasTermBounds (ι := ι) d M 0 E (MvPolynomial.C a) := by
  refine ⟨[(a, [])], ?_, ?_, ?_⟩
  · simp [termSum, termPolynomial]
  · simpa using Nat.one_le_pow E (d + 2) (by omega)
  · simpa using ha

private theorem termBounds_X {ι : Type} (d M : ℕ) (i : ι) :
    HasTermBounds d M 1 0 (MvPolynomial.X i) := by
  refine ⟨[(1, [i])], ?_, by simp, ?_⟩
  · simp [termSum, termPolynomial]
  · simp [RationalOpsSpec.height]

private theorem termSum_append {ι : Type} (a b : List (ℚ × List ι)) :
    termSum (a ++ b) = termSum a + termSum b := by
  simp [termSum]

private def multiplyTerms {ι : Type} (a b : ℚ × List ι) : ℚ × List ι :=
  (a.1 * b.1, a.2 ++ b.2)

private theorem termPolynomial_mul {ι : Type} (a b : ℚ × List ι) :
    termPolynomial (multiplyTerms a b) = termPolynomial a * termPolynomial b := by
  simp only [termPolynomial, multiplyTerms, MvPolynomial.C_mul, List.map_append, List.prod_append]
  ring

private theorem termSum_leftMul {ι : Type} (a : ℚ × List ι) (qs : List (ℚ × List ι)) :
    termSum (qs.map (multiplyTerms a)) = termPolynomial a * termSum qs := by
  induction qs with
  | nil => simp [termSum]
  | cons b qs ih =>
    change termPolynomial (multiplyTerms a b) + termSum (qs.map (multiplyTerms a)) =
      termPolynomial a * (termPolynomial b + termSum qs)
    rw [termPolynomial_mul, ih, mul_add]

private theorem termSum_mul {ι : Type} (ps qs : List (ℚ × List ι)) :
    termSum (ps.flatMap fun a => qs.map (multiplyTerms a)) = termSum ps * termSum qs := by
  induction ps with
  | nil => simp [termSum]
  | cons a ps ih =>
    rw [List.flatMap_cons, termSum_append, termSum_leftMul, ih]
    change _ = (termPolynomial a + termSum ps) * termSum qs
    rw [add_mul]

private theorem termBounds_mul {ι : Type} {d M D E D' E' : ℕ}
    {p q : MvPolynomial ι ℚ} (hp : HasTermBounds d M D E p) (hq : HasTermBounds d M D' E' q) :
    HasTermBounds d M (D + D') (E + E') (p * q) := by
  obtain ⟨ps, rfl, ha, hps⟩ := hp
  obtain ⟨qs, rfl, hb, hqs⟩ := hq
  have hl : (ps.flatMap fun a => qs.map (multiplyTerms a)).length = ps.length * qs.length := by
    clear ha hps
    induction ps with
    | nil => simp
    | cons a ps ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
        Nat.add_mul, one_mul]
      omega
  refine ⟨_, termSum_mul ps qs, ?_, ?_⟩
  · rw [hl, pow_add]
    exact Nat.mul_le_mul ha hb
  · intro t ht
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    refine ⟨by simpa [multiplyTerms] using Nat.add_le_add (hps a ha).1 (hqs b hb).1, ?_⟩
    rw [pow_add]
    exact ((RationalOps.arithmetic a.1 b.1).1).trans
      (Nat.mul_le_mul (hps a ha).2 (hqs b hb).2)

private theorem termBounds_listSum {ι α : Type} {d M D E A : ℕ}
    (l : List α) (f : α → MvPolynomial ι ℚ) (hM : 1 ≤ M) (hA : l.length ≤ (d + 2) ^ A)
    (hf : ∀ i ∈ l, HasTermBounds d M D E (f i)) :
    HasTermBounds d M D (A + E) (l.map f).sum := by
  classical
  let ts (i : α) : List (ℚ × List ι) :=
    if hi : i ∈ l then (hf i hi).choose else []
  have hts (i : α) (hi : i ∈ l) :
      termSum (ts i) = f i ∧ (ts i).length ≤ (d + 2) ^ E ∧
        ∀ t ∈ ts i, t.2.length ≤ D ∧ RationalOpsSpec.height t.1 ≤ ((d + 2) * M) ^ E := by
    simp only [ts, dite_eq_left hi]
    exact (hf i hi).choose_spec
  have hsum (l' : List α) (h' : ∀ i ∈ l', i ∈ l) :
      termSum (l'.flatMap ts) = (l'.map f).sum ∧
      (l'.flatMap ts).length ≤ l'.length * (d + 2) ^ E := by
    induction l' with
    | nil => simp [termSum]
    | cons i l' ih =>
      have hi := hts i (h' i (by simp))
      obtain ⟨he, hlen⟩ := ih (fun j hj => h' j (by simp [hj]))
      simp only [List.flatMap_cons, termSum_append, List.map_cons, List.sum_cons,
        List.length_append, List.length_cons, hi.1, he, true_and, Nat.add_mul, one_mul]
      exact (Nat.add_le_add hi.2.1 hlen).trans_eq (add_comm _ _)
  have hl := hsum l (fun _ hi => hi)
  refine ⟨l.flatMap ts, hl.1, ?_, ?_⟩
  · rw [pow_add]
    exact hl.2.trans (Nat.mul_le_mul_right _ hA)
  · intro t ht
    obtain ⟨i, hi, hit⟩ := List.mem_flatMap.mp ht
    have hbase : 1 ≤ (d + 2) * M := Nat.mul_pos (by omega) hM
    exact ⟨(hts i hi).2.2 t hit |>.1, ((hts i hi).2.2 t hit).2.trans
      (Nat.pow_le_pow_right hbase (by omega))⟩

private theorem termBounds_sum {ι : Type} {d M D E : ℕ}
    (f : Fin d → MvPolynomial ι ℚ) (hM : 1 ≤ M)
    (hf : ∀ i, HasTermBounds d M D E (f i)) :
    HasTermBounds d M D (1 + E) (∑ i, f i) := by
  convert termBounds_listSum (List.ofFn (fun i : Fin d => i)) f hM
    (A := 1) (by simp) (fun i _ => hf i) using 1
  simp [List.map_ofFn, List.sum_ofFn, Function.comp_def]

private theorem termBounds_bracket {ι : Type} {d M D E D' E' : ℕ}
    {c : Fin d → Fin d → Fin d → ℚ} {p q : Coordinates ι d} (hM : 1 ≤ M)
    (hc : ∀ i j l, RationalOpsSpec.height (c i j l) ≤ M)
    (hp : ∀ j, HasTermBounds d M D E (p j)) (hq : ∀ j, HasTermBounds d M D' E' (q j))
    (l : Fin d) : HasTermBounds d M (D + D') (E + E' + 3) (polynomialBracket c p q l) := by
  have hbase : M ≤ (d + 2) * M := Nat.le_mul_of_pos_left _ (by omega)
  have hbound (i j : Fin d) : HasTermBounds d M (D + D') (E + E' + 1)
      (p i * q j * MvPolynomial.C (c i j l)) := by
    simpa only [add_zero] using termBounds_mul (termBounds_mul (hp i) (hq j))
      (termBounds_C (E := 1) (by simpa using (hc i j l).trans hbase))
  have ht := termBounds_sum (fun i => ∑ j, p i * q j * MvPolynomial.C (c i j l)) hM
    (fun i => termBounds_sum _ hM (hbound i))
  have he : 1 + (1 + (E + E' + 1)) = E + E' + 3 := by omega
  simpa only [he, polynomialBracket] using ht


private theorem termBudget {d M D E : ℕ} (hM : 1 ≤ M) :
    let B := (d + 2) * M
    let L := (d + 2) ^ E
    let A := B ^ E
    let H := RationalOpsSpec.iteratedBudget d M (2 * E + 2 * D + 3)
    RationalOpsSpec.sumBound L A ≤ H ∧ A ^ (d * L) ≤ H ∧
      max 1 D * L * A * M ^ D ≤ H := by
  intro B L A H
  have hB : 1 ≤ B := Nat.mul_pos (by omega) hM
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hbase : d + 2 ≤ B := by simpa [B] using Nat.mul_le_mul_left (d + 2) hM
  have hM' : M ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have hE : E ≤ L := (Nat.lt_pow_self (n := E) (by omega)).le
  have hpow (n : ℕ) (hn : n ≤ 3 * (2 * E + 2 * D + 3)) :
      (d + 2) ^ n ≤ (d + 2) ^ (3 * (2 * E + 2 * D + 3)) :=
    Nat.pow_le_pow_right (by omega) hn
  have hsum : E + E * L ≤ (d + 2) ^ (2 * E + 1) := calc
    _ ≤ L + L * L := Nat.add_le_add hE (Nat.mul_le_mul_right L hE)
    _ ≤ (d + 2) * (L * L) := by
      have hh : L ≤ L * L := by simpa using Nat.mul_le_mul_left L hL
      calc
        _ ≤ L * L + L * L := Nat.add_le_add_right hh _
        _ = 2 * (L * L) := by ring
        _ ≤ _ := by gcongr; omega
    _ = _ := by simp [L, pow_add, two_mul]; ring
  have hden : E * (d * L) ≤ (d + 2) ^ (2 * E + 1) := calc
    _ ≤ L * ((d + 2) * L) :=
      Nat.mul_le_mul hE (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by simp [L, pow_add, two_mul]; ring
  change RationalOpsSpec.sumBound L A ≤ B ^ ((d + 2) ^ (3 * (2 * E + 2 * D + 3))) ∧
    A ^ (d * L) ≤ B ^ ((d + 2) ^ (3 * (2 * E + 2 * D + 3))) ∧
    max 1 D * L * A * M ^ D ≤ B ^ ((d + 2) ^ (3 * (2 * E + 2 * D + 3)))
  have hLB : L ≤ B ^ E := Nat.pow_le_pow_left hbase _
  refine ⟨?_, ?_, ?_⟩
  · rw [RationalOpsSpec.sumBound, max_eq_right hL]
    calc
      _ ≤ B ^ (E + E * L) := by
        rw [pow_add, pow_mul]
        exact Nat.mul_le_mul_right _ hLB
      _ ≤ _ := Nat.pow_le_pow_right hB (hsum.trans (hpow _ (by omega)))
  · change (B ^ E) ^ (d * L) ≤ _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hB (hden.trans (hpow _ (by omega)))
  · have hD : max 1 D ≤ B ^ D :=
      max_le (Nat.one_le_pow _ _ hB) (Nat.lt_pow_self (n := D) (by omega)).le
    calc
      _ ≤ B ^ D * B ^ E * B ^ E * B ^ D :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hD hLB) (le_refl _))
          (Nat.pow_le_pow_left hM' _)
      _ = B ^ (2 * E + 2 * D) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right hB ((Nat.lt_pow_self (by omega)).le.trans (hpow _ (by omega)))

private theorem boundedMap_of_termBounds {ι : Type} [Fintype ι] {d M D E : ℕ}
    (f : (ι → ℝ) → Fin d → ℝ) (p : Coordinates ι d) (hM : 1 ≤ M)
    (hp : ∀ j, HasTermBounds d M D E (p j)) (hf : ∀ x j, f x j = eval (p j) x) :
    BoundedMap d M D (2 * E + 2 * D + 3) f := by
  choose ts hts hlen hterm using hp
  obtain ⟨hh, hq, hv⟩ := termBudget (D := D) (E := E) (d := d) hM
  refine boundedMap_of_termSums f ts hM (Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hM))
    hlen hterm (fun x j => (hf x j).trans (congrArg (fun p => eval p x) (hts j).symm)) hh hq hv

private theorem structureTable_height {N : NilpotentLieGroup.{u,v}} {d M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M) (i j l : Fin d) :
    RationalOpsSpec.height (structureTable h i j l) ≤ M := by
  change rationalHeight ((h i j l).choose) ≤ M
  exact_mod_cast (h i j l).choose_spec.2

private theorem word_length_pos {α : Type} (w : Word α) : 0 < w.length := by
  induction w with
  | letter => simp [Word.length]
  | bracket a b ha hb => simp only [Word.length]; omega

private theorem termBounds_word {ι α : Type} {d M D E : ℕ}
    {c : Fin d → Fin d → Fin d → ℚ} {p : α → Coordinates ι d} (hM : 1 ≤ M)
    (hc : ∀ i j l, RationalOpsSpec.height (c i j l) ≤ M)
    (hp : ∀ i j, HasTermBounds d M D E (p i j))
    (w : Word α) (l : Fin d) :
    HasTermBounds d M (w.length * D) ((E + 3) * w.length - 3) (polynomialWord c p w l) := by
  induction w generalizing l with
  | letter i => simpa [Word.length, polynomialWord] using hp i l
  | bracket a b ha hb =>
    have hl (w : Word α) : 3 ≤ (E + 3) * w.length := by
      have hp := word_length_pos w
      calc
        3 ≤ (E + 3) * 1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    have hE : ((E + 3) * a.length - 3) + ((E + 3) * b.length - 3) + 3 =
        (E + 3) * (a.length + b.length) - 3 := by rw [Nat.mul_add]; have := hl a; have := hl b; omega
    have hh := termBounds_bracket hM hc ha hb l
    rw [hE] at hh
    change HasTermBounds d M ((a.length + b.length) * D) _ _
    rw [Nat.add_mul]
    exact hh

theorem lieBracket_conditional : lieBracketStatement.{u,v} := by
  intro r
  refine ⟨r, 2 * (3 * r) + 2 * r + 3, ?_⟩
  intro N d M b w hw hM hb
  let p : Fin r → Coordinates (Fin r × Fin d) d := fun a j => MvPolynomial.X (a, j)
  refine boundedMap_of_termBounds _ (polynomialWord (structureTable hb) p w) hM ?_ ?_
  · intro j
    refine termBounds_mono
      (termBounds_word hM (structureTable_height hb) (fun a j => termBounds_X d M (a, j)) w j)
      hM (by simpa using hw) ?_
    exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left 3 hw)
  · intro x j
    exact (represents_word hb (fun a => represents_variables b (fun i => (a, i))) w x j).symm


private theorem termBounds_add {ι : Type} {d M D E : ℕ} {p q : MvPolynomial ι ℚ}
    (hM : 1 ≤ M) (hp : HasTermBounds d M D E p) (hq : HasTermBounds d M D E q) :
    HasTermBounds d M D (1 + E) (p + q) := by
  simpa using termBounds_listSum [p, q] id hM (A := 1) (by simp)
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)

private theorem termBounds_neg {ι : Type} {d M D E : ℕ} {p : MvPolynomial ι ℚ}
    (hp : HasTermBounds d M D E p) : HasTermBounds d M D E (-p) := by
  have hc := termBounds_C (ι := ι) (d := d) (M := M) (E := 0) (a := -1)
    (by simp [RationalOpsSpec.height])
  simpa using termBounds_mul hc hp

private def wordLetters {α : Type} : Word α → List α
  | .letter i => [i]
  | .bracket a b => wordLetters a ++ wordLetters b

private theorem word_uniformBounds {ι α : Type} {d M D E : ℕ}
    {c : Fin d → Fin d → Fin d → ℚ} {p : α → Coordinates ι d}
    (hM : 1 ≤ M) (hc : ∀ i j l, RationalOpsSpec.height (c i j l) ≤ M)
    (w : Word α) (K : ℕ) (hK : w.length ≤ K)
    (hleaf : ∀ a ∈ wordLetters w, ∀ j, HasTermBounds d M D E (p a j))
    (l : Fin d) :
    HasTermBounds d M (K * D) ((E + 3) * K) (polynomialWord c p w l) := by
  classical
  let q (a : α) : Coordinates ι d := fun j => if a ∈ wordLetters w then p a j else 0
  have hq (a : α) (j : Fin d) : HasTermBounds d M D E (q a j) := by
    unfold q
    split
    · exact hleaf a (by assumption) j
    · exact ⟨[], rfl, by simp, by simp⟩
  have heq (t : Word α) (ht : ∀ a ∈ wordLetters t, a ∈ wordLetters w) :
      polynomialWord c q t = polynomialWord c p t := by
    induction t with
    | letter a =>
      funext j
      have ha : a ∈ wordLetters w := ht a (by simp [wordLetters])
      simp [q, ha, polynomialWord]
    | bracket a b ha hb =>
      simp only [polynomialWord]
      rw [ha (fun i hi => ht i (by simp [wordLetters, hi])),
        hb (fun i hi => ht i (by simp [wordLetters, hi]))]
  rw [← heq w (fun _ h => h)]
  refine termBounds_mono (termBounds_word hM hc hq w l) hM (Nat.mul_le_mul_right D hK) ?_
  exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left _ hK)

private theorem list_nat_bound {α : Type} (l : List α) (f : α → ℕ) :
    ∃ A : ℕ, l.length ≤ A ∧ ∀ a ∈ l, f a ≤ A := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨A, hA, hf⟩ := ih
    refine ⟨max (A + 1) (f a), (Nat.succ_le_succ hA).trans (le_max_left _ _), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_max_right _ _
    · exact (hf b hb).trans (by omega)

private def bchConstants (s : ℕ) : List ℚ :=
  (BchPolynomialSpec.polynomialValue s).flatMap fun a =>
    a.1 :: (wordLetters a.2).flatMap (fun t => [t 0, t 1])

private theorem bchConstants_bound (s : ℕ) :
    ∃ A : ℕ, (BchPolynomialSpec.polynomialValue s).length ≤ A ∧
      ∀ a ∈ bchConstants s, RationalOpsSpec.height a ≤ A := by
  obtain ⟨A, _, hA⟩ := list_nat_bound (bchConstants s) RationalOpsSpec.height
  exact ⟨max A (BchPolynomialSpec.polynomialValue s).length, le_max_right _ _,
    fun a ha => (hA a ha).trans (le_max_left _ _)⟩

private theorem termBounds_bch {ι : Type} {d M D E : ℕ}
    {c : Fin d → Fin d → Fin d → ℚ} {p q : Coordinates ι d} (hM : 1 ≤ M)
    (hc : ∀ i j l, RationalOpsSpec.height (c i j l) ≤ M)
    (hp : ∀ j, HasTermBounds d M D E (p j)) (hq : ∀ j, HasTermBounds d M D E (q j))
    (s K A : ℕ) (hK : ∀ a ∈ BchPolynomialSpec.polynomialValue s, a.2.length ≤ K)
    (hA : (BchPolynomialSpec.polynomialValue s).length ≤ A)
    (hconst : ∀ a ∈ bchConstants s, RationalOpsSpec.height a ≤ A) (l : Fin d) :
    HasTermBounds d M (K * D) (A + (A + (1 + (A + E) + 3) * K))
      (polynomialBch c s p q l) := by
  have hbase : 1 < (d + 2) * M :=
    (show 1 < d + 2 by omega).trans_le (by simpa using Nat.mul_le_mul_left (d + 2) hM)
  have hconstant (a : ℚ) (ha : a ∈ bchConstants s) :
      HasTermBounds (ι := ι) d M 0 A (MvPolynomial.C a) :=
    termBounds_C ((hconst a ha).trans (Nat.lt_pow_self hbase).le)
  unfold polynomialBch
  refine termBounds_listSum _ _ hM (hA.trans (Nat.lt_pow_self (by omega)).le) ?_
  intro a ha
  have hcoef := hconstant a.1 (List.mem_flatMap.mpr ⟨a, ha, by simp⟩)
  have hw := word_uniformBounds hM hc (p := fun t j =>
    MvPolynomial.C (t 0) * p j + MvPolynomial.C (t 1) * q j) (E := 1 + (A + E))
    (D := D) a.2 K (hK a ha) ?_ l
  · simpa only [zero_add] using termBounds_mul hcoef hw
  · change ∀ t ∈ wordLetters a.2, _
    intro t ht j
    have hc₀ := hconstant (t 0) (List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩)
    have hc₁ := hconstant (t 1) (List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩)
    simpa only [zero_add] using termBounds_add hM (termBounds_mul hc₀ (hp j))
      (termBounds_mul hc₁ (hq j))

theorem multiplication_conditional
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) : multiplicationStatement.{u,v} := by
  intro s
  obtain ⟨K, hK⟩ := bch_word_lengths_bounded s
  obtain ⟨A, hA, hconst⟩ := bchConstants_bound s
  let E := A + (A + (1 + (A + 0) + 3) * K)
  refine ⟨K * 1, 2 * E + 2 * (K * 1) + 3, ?_⟩
  intro N d M b hs hM hb
  dsimp only
  have h (x : Fin 2 × Fin d → ℝ) (j : Fin d) :
      logCoords b (N.exp (fromCoords b (fun i => x (0, i))) *
          N.exp (fromCoords b (fun i => x (1, i)))) j =
        b.repr (BchPolynomialSpec.lawValue s (fromCoords b (fun i => x (0, i)))
          (fromCoords b (fun i => x (1, i)))) j := by
    change b.repr (N.log (_ * _)) j = _
    rw [hc N s hs, (hd N).1 (fromCoords b _), (hd N).1 (fromCoords b _)]
  refine ⟨?_, h⟩
  let p : Coordinates (Fin 2 × Fin d) d := fun j => MvPolynomial.X (0, j)
  let q : Coordinates (Fin 2 × Fin d) d := fun j => MvPolynomial.X (1, j)
  refine boundedMap_of_termBounds _ (polynomialBch (structureTable hb) s p q) hM ?_ ?_
  · exact termBounds_bch hM (structureTable_height hb) (fun j => termBounds_X d M (0, j))
      (fun j => termBounds_X d M (1, j)) s K A hK hA hconst
  · intro x j
    exact (h x j).trans
      (represents_bch hb (represents_variables b (fun i => (0, i)))
        (represents_variables b (fun i => (1, i))) s x j).symm


private theorem termBounds_adPower {ι : Type} {d M : ℕ}
    {c : Fin d → Fin d → Fin d → ℚ} {p q : Coordinates ι d} (hM : 1 ≤ M)
    (hc : ∀ i j l, RationalOpsSpec.height (c i j l) ≤ M)
    (hp : ∀ j, HasTermBounds d M 1 0 (p j)) (hq : ∀ j, HasTermBounds d M 1 0 (q j))
    (n : ℕ) (l : Fin d) :
    HasTermBounds d M (n + 1) (3 * n) (polynomialAdPower c p q n l) := by
  induction n generalizing l with
  | zero => simpa [polynomialAdPower] using hq l
  | succ n ih =>
    have hD : 1 + (n + 1) = n + 1 + 1 := by omega
    have hE : 0 + 3 * n + 3 = 3 * (n + 1) := by omega
    simpa only [hD, hE, polynomialAdPower] using termBounds_bracket hM hc hp ih l

theorem adjoint_conditional (ha : BchSpec.adjointStatement.{u,v}) : adjointStatement.{u,v} := by
  intro s
  obtain ⟨A, hsA, hA⟩ := list_nat_bound (List.range s)
    (fun n => RationalOpsSpec.height (1 / (n.factorial : ℚ)))
  let E := A + (A + 3 * s)
  refine ⟨s, 2 * E + 2 * s + 3, ?_⟩
  intro N d M b hs hM hb
  let p : Coordinates (Fin 2 × Fin d) d := fun j => MvPolynomial.X (0, j)
  let q : Coordinates (Fin 2 × Fin d) d := fun j => MvPolynomial.X (1, j)
  refine boundedMap_of_termBounds (D := s) (E := E) _ (polynomialAdjoint (structureTable hb) s p q) hM ?_ ?_
  · intro j
    have hbase : 1 < (d + 2) * M :=
      (show 1 < d + 2 by omega).trans_le (by simpa using Nat.mul_le_mul_left (d + 2) hM)
    let f : ℕ → MvPolynomial (Fin 2 × Fin d) ℚ := fun n =>
      MvPolynomial.C (1 / (n.factorial : ℚ)) * polynomialAdPower (structureTable hb) p q n j
    have hsum : (List.map f (List.range s)).sum = polynomialAdjoint (structureTable hb) s p q j := by
      rw [polynomialAdjoint]
      rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [f]
    rw [← hsum]
    refine termBounds_listSum (A := A) (E := A + 3 * s) _ _ hM (hsA.trans (Nat.lt_pow_self (by omega)).le) ?_
    intro n hn
    have hconst := termBounds_C (ι := Fin 2 × Fin d) (M := M) (d := d) (E := A)
      ((hA n hn).trans (Nat.lt_pow_self hbase).le)
    have hpow := termBounds_adPower (p := p) (q := q) hM (structureTable_height hb)
      (fun j => termBounds_X d M (0, j)) (fun j => termBounds_X d M (1, j)) n j
    have hmul : HasTermBounds d M (0 + (n + 1)) (A + 3 * n) (f n) :=
      termBounds_mul hconst hpow
    refine termBounds_mono hmul hM ?_ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 3 (List.mem_range.mp hn).le) A)
    simpa using Nat.succ_le_of_lt (List.mem_range.mp hn)
  · intro x j
    change b.repr (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
      (fun g : N.G => N.exp (fromCoords b (fun i => x (0, i))) * g *
        (N.exp (fromCoords b (fun i => x (0, i))))⁻¹) (1 : N.G)
        (fromCoords b (fun i => x (1, i)))) j = _
    rw [ha N s hs]
    exact (represents_adjoint_sum hb (represents_variables b (fun i => (0, i)))
      (represents_variables b (fun i => (1, i))) s x j).symm

private def polynomialGroupWord {ι α : Type} {d : ℕ} (c : Fin d → Fin d → Fin d → ℚ)
    (s : ℕ) (p : α → Coordinates ι d) : Word α → Coordinates ι d
  | .letter i => p i
  | .bracket a b =>
    let A := polynomialGroupWord c s p a
    let B := polynomialGroupWord c s p b
    let law := polynomialBch c s
    law (law (law A B) (fun j => -A j)) (fun j => -B j)

private theorem represents_polynomialGroupWord {ι α : Type} {N : NilpotentLieGroup.{u,v}}
    {d M : ℕ} {b : Module.Basis (Fin d) ℝ N.Algebra} (h : RationalBasis b M)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    {f : α → (ι → ℝ) → N.Algebra} {p : α → Coordinates ι d}
    (hf : ∀ a, Represents b (p a) (f a)) (w : Word α) :
    Represents b (polynomialGroupWord (structureTable h) s p w)
      (fun x => N.log (evalGroupWord (fun a => N.exp (f a x)) w)) := by
  induction w with
  | letter i =>
    intro x j
    change eval (p i j) x = b.repr (N.log (N.exp (f i x))) j
    rw [(hd N).1 (f i x)]
    exact hf i x j
  | bracket a b ha hb =>
    have hrep := represents_bch h
      (represents_bch h (represents_bch h ha hb s) (represents_neg ha) s)
      (represents_neg hb) s
    intro x j
    refine (hrep x j).trans ?_
    simp only [evalGroupWord, commutatorElement_def, hc N s hs, log_exp_inverse hd hp]

private theorem groupWord_uniformBudget (s : ℕ) :
    ∀ r, ∃ D E : ℕ, ∀ {ι α : Type} {d M : ℕ}
      {c : Fin d → Fin d → Fin d → ℚ} {p : α → Coordinates ι d},
      1 ≤ M → (∀ i j l, RationalOpsSpec.height (c i j l) ≤ M) →
      (∀ a j, HasTermBounds d M 1 0 (p a j)) →
      ∀ w : Word α, w.length ≤ r → ∀ j,
        HasTermBounds d M D E (polynomialGroupWord c s p w j) := by
  obtain ⟨K, hK⟩ := bch_word_lengths_bounded s
  obtain ⟨A, hA, hC⟩ := bchConstants_bound s
  let nextD (D : ℕ) := D + K * D
  let nextE (E : ℕ) := E + (A + (A + (1 + (A + E) + 3) * K))
  have hmonoD (D : ℕ) : D ≤ nextD D := Nat.le_add_right ..
  have hmonoE (E : ℕ) : E ≤ nextE E := Nat.le_add_right ..
  intro r
  induction r with
  | zero =>
    refine ⟨1, 0, ?_⟩
    intro ι α d M c p hM hc hp w hw j
    have := word_length_pos w
    omega
  | succ r ih =>
    obtain ⟨D, E, ih⟩ := ih
    let D₁ := max 1 D
    let E₁ := E
    refine ⟨nextD (nextD (nextD D₁)), nextE (nextE (nextE E₁)), ?_⟩
    intro ι α d M c p hM hc hp w hw j
    have law {D E : ℕ} {p q : Coordinates ι d}
        (hp : ∀ j, HasTermBounds d M D E (p j)) (hq : ∀ j, HasTermBounds d M D E (q j)) (j : Fin d) :
        HasTermBounds d M (nextD D) (nextE E) (polynomialBch c s p q j) :=
      termBounds_mono (termBounds_bch hM hc hp hq s K A hK hA hC j) hM
        (Nat.le_add_left ..) (Nat.le_add_left ..)
    cases w with
    | letter a =>
      exact termBounds_mono (hp a j) hM
        ((le_max_left _ _).trans ((hmonoD _).trans ((hmonoD _).trans (hmonoD _)))) (Nat.zero_le _)
    | bracket a b =>
      have ha := word_length_pos a
      have hb := word_length_pos b
      simp only [Word.length] at hw
      have hpa (j : Fin d) := termBounds_mono (ih hM hc hp a (by omega) j) hM
        (le_max_right 1 D) (le_refl E₁)
      have hpb (j : Fin d) := termBounds_mono (ih hM hc hp b (by omega) j) hM
        (le_max_right 1 D) (le_refl E₁)
      apply law
      · apply law
        · exact law hpa hpb
        · intro l
          exact termBounds_mono (termBounds_neg (hpa l)) hM (hmonoD _) (hmonoE _)
      · intro l
        exact termBounds_mono (termBounds_neg (hpb l)) hM
          ((hmonoD _).trans (hmonoD _)) ((hmonoE _).trans (hmonoE _))

theorem groupBracket_conditional
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) : groupBracketStatement.{u,v} := by
  intro s r
  obtain ⟨D, E, hb⟩ := groupWord_uniformBudget s r
  refine ⟨D, 2 * E + 2 * D + 3, ?_⟩
  intro N d M b w hs hw hM h
  let p : Fin r → Coordinates (Fin r × Fin d) d := fun a j => MvPolynomial.X (a, j)
  refine boundedMap_of_termBounds _ (polynomialGroupWord (structureTable h) s p w) hM ?_ ?_
  · exact hb hM (structureTable_height h) (fun a j => termBounds_X d M (a, j)) w hw
  · intro x j
    exact (represents_polynomialGroupWord h hd hp hc s hs
      (fun a => represents_variables b (fun i => (a, i))) w x j).symm


private theorem exponential_zero {N : NilpotentLieGroup.{u,v}}
    (hp : BchSpec.integerPowerStatement.{u,v}) : N.exp 0 = (1 : N.G) := by
  have h := hp N 1 0
  simpa [NilpotentLieGroup.realPower] using h

private theorem bch_axis {N : NilpotentLieGroup.{u,v}}
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (x : N.Algebra) :
    BchPolynomialSpec.lawValue s x 0 = x ∧ BchPolynomialSpec.lawValue s 0 x = x := by
  have h₁ := hc N s hs (N.exp x) (N.exp 0)
  have h₂ := hc N s hs (N.exp 0) (N.exp x)
  rw [(hd N).1 x, (hd N).1 0, exponential_zero hp, mul_one, (hd N).1 x] at h₁
  rw [(hd N).1 x, (hd N).1 0, exponential_zero hp, one_mul, (hd N).1 x] at h₂
  exact ⟨h₁.symm, h₂.symm⟩

private def nonlinearBch {N : NilpotentLieGroup.{u,v}} (s : ℕ) (x y : N.Algebra) : N.Algebra :=
  NilpotentBCH.Polynomial.eval (inputMap (k := ℚ) x y)
    ((BchPolynomialSpec.polynomialValue s).filter fun a =>
      match a.2 with | .letter _ => false | .bracket _ _ => true)

private theorem axis_word_scalar {α : Type} {N : NilpotentLieGroup.{u,v}}
    (a : α → ℝ) (x : N.Algebra) (w : Word α) :
    ∃ c : ℝ, w.eval (k := ℚ) (fun t => a t • x) = c • x := by
  induction w with
  | letter t => exact ⟨a t, rfl⟩
  | bracket l r hl hr =>
    obtain ⟨c, hc⟩ := hl
    obtain ⟨d, hd⟩ := hr
    exact ⟨0, by simp only [Word.eval, hc, hd, smul_lie, lie_smul, lie_self, smul_zero, zero_smul]⟩

private theorem bch_split_axes {N : NilpotentLieGroup.{u,v}} (s : ℕ) (x y : N.Algebra) :
    BchPolynomialSpec.lawValue s x y =
      BchPolynomialSpec.lawValue s x 0 + BchPolynomialSpec.lawValue s 0 y + nonlinearBch s x y := by
  change (BchPolynomialSpec.polynomialValue s).eval (inputMap x y) =
    (BchPolynomialSpec.polynomialValue s).eval (inputMap x 0) +
    (BchPolynomialSpec.polynomialValue s).eval (inputMap 0 y) + nonlinearBch s x y
  unfold nonlinearBch
  induction BchPolynomialSpec.polynomialValue s with
  | nil => simp [NilpotentBCH.Polynomial.eval]
  | cons a rest ih =>
    change (a.1 • a.2.eval (k := ℚ) (inputMap x y)) + NilpotentBCH.Polynomial.eval (inputMap x y) rest = _
    rw [ih]
    obtain ⟨q, w⟩ := a
    cases w with
    | letter t =>
      simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, NilpotentBCH.Polynomial.eval,
        List.map_cons, List.sum_cons, Word.eval, inputMap, LinearMap.coe_mk, AddHom.coe_mk, smul_zero,
        zero_add, add_zero, smul_add]
      abel
    | bracket a b =>
      have h₁ : (⇑(inputMap x (0 : N.Algebra))) = fun t : FormalBCH.Two ℚ => (t 0 : ℝ) • x := by
        funext t
        change (t 0 : ℝ) • x + (t 1 : ℝ) • (0 : N.Algebra) = _
        simp
      have h₂ : (⇑(inputMap (0 : N.Algebra) y)) = fun t : FormalBCH.Two ℚ => (t 1 : ℝ) • y := by
        funext t
        change (t 0 : ℝ) • (0 : N.Algebra) + (t 1 : ℝ) • y = _
        simp
      have hzero (f : FormalBCH.Two ℚ → ℝ) (z : N.Algebra) :
          (Word.bracket a b).eval (k := ℚ) (fun t => f t • z) = 0 := by
        obtain ⟨c, hc⟩ := axis_word_scalar f z a
        obtain ⟨d, hd⟩ := axis_word_scalar f z b
        simp only [Word.eval, hc, hd, smul_lie, lie_smul, lie_self, smul_zero]
      simp only [List.filter_cons, ite_true, NilpotentBCH.Polynomial.eval, List.map_cons, List.sum_cons,
        h₁, h₂, hzero, smul_zero, zero_add]
      abel

private theorem nonlinearBch_eq {N : NilpotentLieGroup.{u,v}}
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (x y : N.Algebra) :
    nonlinearBch s x y = BchPolynomialSpec.lawValue s x y - x - y := by
  rw [bch_split_axes s x y, (bch_axis hd hp hc s hs x).1, (bch_axis hd hp hc s hs y).2]
  abel

private theorem bracket_sub_mem_next {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (L : BchSpec.LieFiltration N k) {n : ℕ} {x x' y y' : N.Algebra}
    (hx : x - x' ∈ L.layer n) (hy : y - y' ∈ L.layer n) :
    ⁅x, y⁆ - ⁅x', y'⁆ ∈ L.layer (n + 1) := by
  have htop (z : N.Algebra) : z ∈ L.layer 1 := by rw [L.layer_one]; trivial
  have h₁ := L.bracket_mem n 1 hx (htop y)
  have h₂ := L.bracket_mem 1 n (htop x') hy
  rw [Nat.add_comm 1 n] at h₂
  have h := (L.layer (n + 1)).add_mem h₁ h₂
  rw [sub_lie, lie_sub] at h
  convert h using 1
  abel

private theorem word_sub_mem {N : NilpotentLieGroup.{u,v}} {k : ℕ} {α : Type}
    (L : BchSpec.LieFiltration N k) {n : ℕ} {f g : α → N.Algebra}
    (h : ∀ a, f a - g a ∈ L.layer n) (w : Word α) :
    w.eval (k := ℚ) f - w.eval (k := ℚ) g ∈ L.layer n := by
  induction w with
  | letter a => exact h a
  | bracket a b ha hb => exact L.decreasing (Nat.le_succ n) (bracket_sub_mem_next L ha hb)

private theorem nonlinearBch_sub_mem_next {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (L : BchSpec.LieFiltration N k) {n s : ℕ} {x x' y y' : N.Algebra}
    (hx : x - x' ∈ L.layer n) (hy : y - y' ∈ L.layer n) :
    nonlinearBch s x y - nonlinearBch s x' y' ∈ L.layer (n + 1) := by
  have hinput (t : FormalBCH.Two ℚ) : inputMap x y t - inputMap x' y' t ∈ L.layer n := by
    change (t 0 : ℝ) • x + (t 1 : ℝ) • y - ((t 0 : ℝ) • x' + (t 1 : ℝ) • y') ∈ _
    convert (L.layer n).add_mem ((L.layer n).smul_mem (t 0 : ℝ) hx)
      ((L.layer n).smul_mem (t 1 : ℝ) hy) using 1
    simp only [smul_sub]
    abel
  unfold nonlinearBch
  induction BchPolynomialSpec.polynomialValue s with
  | nil => simp [NilpotentBCH.Polynomial.eval]
  | cons a l ih =>
    rcases a with ⟨r, w⟩
    cases w with
    | letter t =>
      simpa only [List.filter_cons, Bool.false_eq_true, ↓reduceIte] using ih
    | bracket a b =>
      simp only [List.filter_cons, ite_true, NilpotentBCH.Polynomial.eval, List.map_cons, List.sum_cons]
      have hab := bracket_sub_mem_next L (word_sub_mem L hinput a) (word_sub_mem L hinput b)
      have h := (L.layer (n + 1)).add_mem ((L.layer (n + 1)).smul_mem (r : ℝ) hab) ih
      simp only [smul_sub, NilpotentBCH.Polynomial.eval] at h
      change (r : ℝ) • (⁅a.eval (k := ℚ) (inputMap x y), b.eval (k := ℚ) (inputMap x y)⁆ : N.Algebra)
        + _ - ((r : ℝ) • (⁅a.eval (k := ℚ) (inputMap x' y'), b.eval (k := ℚ) (inputMap x' y')⁆ : N.Algebra)
        + _) ∈ _
      convert h using 1
      abel


private def suffixPairs {ι : Type} : List ι → List (ι × List ι)
  | [] => []
  | i :: is => (i, is) :: suffixPairs is

private theorem suffixPairs_length {ι : Type} (l : List ι) : (suffixPairs l).length = l.length := by
  induction l with
  | nil => rfl
  | cons i is ih => simp [suffixPairs, ih]

private theorem suffixPairs_tail_length {ι : Type} {l : List ι} {p : ι × List ι}
    (h : p ∈ suffixPairs l) : p.2.length ≤ l.length := by
  induction l with
  | nil => simp [suffixPairs] at h
  | cons i is ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact (ih h).trans (Nat.le_succ _)

private def orderedLaw {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (s : ℕ)
    (x : Fin d → ℝ) (l : List (Fin d)) : N.Algebra :=
  l.foldr (fun i z => BchPolynomialSpec.lawValue s (x i • b i) z) 0

/-- Sum the contributions of all factors using the previous layer approximation
to each suffix. The only recursive dependence is on the layer index. -/
private def orderedApproximation {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (s : ℕ) (x : Fin d → ℝ) :
    ℕ → List (Fin d) → N.Algebra
  | 0, _ => 0
  | n + 1, l => ((suffixPairs l).map fun (i, is) =>
      BchPolynomialSpec.lawValue s (x i • b i) (orderedApproximation b s x n is) -
        orderedApproximation b s x n is).sum

private theorem orderedApproximation_sub_mem {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (L : BchSpec.LieFiltration N k)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (x : Fin d → ℝ) (n : ℕ) (l : List (Fin d)) :
    orderedApproximation b s x n l - orderedLaw b s x l ∈ L.layer (n + 1) := by
  induction n generalizing l with
  | zero => rw [L.layer_one]; trivial
  | succ n ih =>
    induction l with
    | nil => simp [orderedApproximation, orderedLaw, suffixPairs]
    | cons i is hi =>
      let z := x i • b i
      let a := orderedApproximation b s x n is
      let p := orderedLaw b s x is
      let u := orderedApproximation b s x (n + 1) is
      change (BchPolynomialSpec.lawValue s z a - a) + u - BchPolynomialSpec.lawValue s z p ∈ _
      have hzz : z - z ∈ L.layer (n + 1) := by simp
      have hdiff := nonlinearBch_sub_mem_next (s := s) L hzz (ih is)
      simp only [nonlinearBch_eq hd hp hc s hs] at hdiff
      have hh := (L.layer (n + 1 + 1)).add_mem hdiff hi
      convert hh using 1
      abel

private theorem orderedLaw_eq_log {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (x : Fin d → ℝ) (l : List (Fin d)) :
    orderedLaw b s x l = N.log ((l.map fun i => N.exp (x i • b i)).prod) := by
  induction l with
  | nil =>
    change 0 = N.log 1
    rw [← exponential_zero hp, (hd N).1 0]
    rfl
  | cons i is ih =>
    change BchPolynomialSpec.lawValue s (x i • b i) (orderedLaw b s x is) =
      N.log (N.exp (x i • b i) * (is.map fun i => N.exp (x i • b i)).prod)
    rw [hc N s hs, (hd N).1 (x i • b i), ih]

private def polynomialSingle {ι : Type} {d : ℕ} (p : Coordinates ι d) (i : Fin d) :
    Coordinates ι d :=
  fun j => if i = j then p i else 0

private theorem represents_single {ι : Type} {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) {p : Coordinates ι d} {g : (ι → ℝ) → Fin d → ℝ}
    (hp : ∀ x j, eval (p j) x = g x j) (i : Fin d) :
    Represents b (polynomialSingle p i) (fun x => g x i • b i) := by
  intro x j
  simp only [polynomialSingle, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, smul_eq_mul]
  split
  · simpa using hp x i
  · simp [eval]

private def polynomialOrdered {ι : Type} {d : ℕ} (c : Fin d → Fin d → Fin d → ℚ)
    (s : ℕ) (p : Coordinates ι d) : ℕ → List (Fin d) → Coordinates ι d
  | 0, _ => fun _ => 0
  | n + 1, l => fun j => ((suffixPairs l).map fun (i, is) =>
      polynomialBch c s (polynomialSingle p i) (polynomialOrdered c s p n is) j -
        polynomialOrdered c s p n is j).sum

private theorem represents_listSum {ι α : Type} {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (l : List α)
    {p : α → Coordinates ι d} {f : α → (ι → ℝ) → N.Algebra}
    (h : ∀ a ∈ l, Represents b (p a) (f a)) :
    Represents b (fun j => (l.map fun a => p a j).sum) (fun x => (l.map fun a => f a x).sum) := by
  induction l with
  | nil => exact represents_zero b
  | cons a l ih =>
    exact represents_add (h a (by simp)) (ih fun a ha => h a (by simp [ha]))

private theorem represents_orderedApproximation {ι : Type} {N : NilpotentLieGroup.{u,v}}
    {d M : ℕ} {b : Module.Basis (Fin d) ℝ N.Algebra} (hb : RationalBasis b M)
    {p : Coordinates ι d} {g : (ι → ℝ) → Fin d → ℝ}
    (hp : ∀ x j, eval (p j) x = g x j) (s n : ℕ) (l : List (Fin d)) :
    Represents b (polynomialOrdered (structureTable hb) s p n l)
      (fun x => orderedApproximation b s (g x) n l) := by
  induction n generalizing l with
  | zero => exact represents_zero b
  | succ n ih =>
    refine represents_listSum (suffixPairs l) ?_
    intro a _
    simp only [sub_eq_add_neg]
    exact represents_add (represents_bch hb (represents_single b hp a.1) (ih a.2) s)
      (represents_neg (ih a.2))


private theorem termBounds_zero {ι : Type} (d M D E : ℕ) :
    HasTermBounds (ι := ι) d M D E 0 :=
  ⟨[], rfl, by simp, by simp⟩

private theorem ordered_uniformBudget (s : ℕ) :
    ∀ n D E, ∃ D' E' : ℕ, ∀ {ι : Type} {d M : ℕ}
      {c : Fin d → Fin d → Fin d → ℚ} {p : Coordinates ι d},
      1 ≤ M → (∀ i j l, RationalOpsSpec.height (c i j l) ≤ M) →
      (∀ j, HasTermBounds d M D E (p j)) →
      ∀ l : List (Fin d), l.length ≤ d → ∀ j,
        HasTermBounds d M D' E' (polynomialOrdered c s p n l j) := by
  obtain ⟨K, hK⟩ := bch_word_lengths_bounded s
  obtain ⟨A, hA, hC⟩ := bchConstants_bound s
  intro n D E
  induction n with
  | zero =>
    exact ⟨0, 0, fun hM hc hp l hl j => termBounds_zero ..⟩
  | succ n ih =>
    obtain ⟨D₀, E₀, ih⟩ := ih
    let D₁ := max D D₀
    let E₁ := max E E₀
    let D₂ := max D₁ (K * D₁)
    let E₂ := max E₁ (A + (A + (1 + (A + E₁) + 3) * K))
    refine ⟨D₂, 1 + (1 + E₂), ?_⟩
    intro ι d M c p hM hc hp l hl j
    change HasTermBounds d M D₂ (1 + (1 + E₂))
      (((suffixPairs l).map fun (i, is) => polynomialBch c s (polynomialSingle p i)
        (polynomialOrdered c s p n is) j - polynomialOrdered c s p n is j).sum)
    refine termBounds_listSum _ _ hM (A := 1) (by simpa [suffixPairs_length] using Nat.le_add_right_of_le hl) ?_
    rintro ⟨i, is⟩ hmem
    have hlen : is.length ≤ d := (suffixPairs_tail_length hmem).trans hl
    have ha (i j : Fin d) : HasTermBounds d M D₁ E₁ (polynomialSingle p i j) := by
      unfold polynomialSingle
      split
      · exact termBounds_mono (hp _) hM (le_max_left ..) (le_max_left ..)
      · exact termBounds_zero ..
    have hb (j : Fin d) : HasTermBounds d M D₁ E₁ (polynomialOrdered c s p n is j) :=
      termBounds_mono (ih hM hc hp is hlen j) hM (le_max_right ..) (le_max_right ..)
    change HasTermBounds d M D₂ (1 + E₂)
      (polynomialBch c s (polynomialSingle p i) (polynomialOrdered c s p n is) j -
        polynomialOrdered c s p n is j)
    rw [sub_eq_add_neg]
    exact termBounds_add hM
      (termBounds_mono (termBounds_bch hM hc (ha i) hb s K A hK hA hC j) hM
        (le_max_right ..) (le_max_right ..))
      (termBounds_mono (termBounds_neg (hb j)) hM (le_max_left ..) (le_max_left ..))

private def orderedCoordinates {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (s : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => b.repr (orderedLaw b s x (List.ofFn id)) j

private theorem orderedCoordinates_eq {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (x : Fin d → ℝ) :
    orderedCoordinates b s x = logCoords b (orderedExponential (fun i => b i) x) := by
  funext j
  simp [orderedCoordinates, orderedLaw_eq_log b hd hp hc s hs, logCoords, orderedExponential,
    List.map_ofFn]

private theorem orderedApproximation_eq {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (L : BchSpec.LieFiltration N k)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (x : Fin d → ℝ) (l : List (Fin d)) :
    orderedApproximation b s x k l = orderedLaw b s x l := by
  have h := orderedApproximation_sub_mem b L hd hp hc s hs x k l
  rw [L.trivial (k + 1) (Nat.lt_succ_self _)] at h
  exact sub_eq_zero.mp (by simpa using h)

private theorem eval_polynomialOrdered {ι : Type} {N : NilpotentLieGroup.{u,v}} {d k M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (hb : RationalBasis b M) (L : BchSpec.LieFiltration N k)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    {p : Coordinates ι d} {g : (ι → ℝ) → Fin d → ℝ}
    (hg : ∀ x j, eval (p j) x = g x j) (x : ι → ℝ) (j : Fin d) :
    eval (polynomialOrdered (structureTable hb) s p k (List.ofFn id) j) x =
      orderedCoordinates b s (g x) j := by
  exact (represents_orderedApproximation hb hg s k (List.ofFn id) x j).trans
    (congrArg (fun v => b.repr v j) (orderedApproximation_eq b L hd hp hc s hs (g x) _))


private theorem fromCoords_repr {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (z : N.Algebra) :
    fromCoords b (fun j => b.repr z j) = z :=
  b.sum_repr z

private theorem fromCoords_sub {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (a b' : Fin d → ℝ) :
    fromCoords b (a - b') = fromCoords b a - fromCoords b b' := by
  simp only [fromCoords, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem fromCoords_zero {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) : fromCoords b 0 = 0 := by
  simp [fromCoords]

private theorem coordinateDifference_mem_layer {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (L : BchSpec.LieFiltration N k)
    {n : ℕ} {I : Set (Fin d)}
    (hI : (L.layer n : Set N.Algebra) = (Submodule.span ℝ (b '' I) : Set N.Algebra))
    {x y : Fin d → ℝ} (h : fromCoords b (x - y) ∈ L.layer n) (i : Fin d) :
    x i • b i - y i • b i ∈ L.layer n := by
  classical
  by_cases hi : i ∈ I
  · rw [← sub_smul]
    exact (L.layer n).smul_mem _ (by
      change b i ∈ (L.layer n : Set N.Algebra)
      rw [hI]
      exact Submodule.subset_span ⟨i, hi, rfl⟩)
  · change fromCoords b (x - y) ∈ (L.layer n : Set N.Algebra) at h
    rw [hI] at h
    have hs := b.repr_support_subset_of_mem_span I h
    have hz : b.repr (fromCoords b (x - y)) i = 0 := by
      by_contra hn
      exact hi (hs (Finsupp.mem_support_iff.mpr hn))
    have hc := congrFun (repr_fromCoords b (x - y)) i
    rw [hc] at hz
    rw [← sub_smul]
    change (x - y) i • b i ∈ _
    simp [hz]

private theorem orderedLaw_triangular {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (L : BchSpec.LieFiltration N k)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    {n : ℕ} {x y : Fin d → ℝ}
    (h : ∀ i, x i • b i - y i • b i ∈ L.layer n) (l : List (Fin d)) :
    let z := orderedLaw b s x l - orderedLaw b s y l
    z ∈ L.layer n ∧ z - (l.map fun i => x i • b i - y i • b i).sum ∈ L.layer (n + 1) := by
  induction l with
  | nil => simp [orderedLaw]
  | cons i l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    let a := x i • b i
    let a' := y i • b i
    let b₁ := orderedLaw b s x l
    let b₂ := orderedLaw b s y l
    let z := BchPolynomialSpec.lawValue s a b₁ - BchPolynomialSpec.lawValue s a' b₂
    let e := z - (a - a') - (b₁ - b₂)
    have he : e ∈ L.layer (n + 1) := by
      have h' := nonlinearBch_sub_mem_next (s := s) L (h i) ih₁
      simp only [nonlinearBch_eq hd hp hc s hs] at h'
      convert h' using 1
      dsimp [e, z]
      abel
    have he' := L.decreasing (Nat.le_succ n) he
    refine ⟨?_, ?_⟩
    · change z ∈ L.layer n
      convert (L.layer n).add_mem he' ((L.layer n).add_mem (h i) ih₁) using 1
      dsimp [e]
      abel
    · change z - ((a - a') + (l.map fun i => x i • b i - y i • b i).sum) ∈ _
      convert (L.layer (n + 1)).add_mem he ih₂ using 1
      dsimp [e]
      abel

private theorem orderedCoordinates_triangular {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (L : BchSpec.LieFiltration N k)
    (hL : ∀ n, ∃ I : Set (Fin d),
      (L.layer n : Set N.Algebra) = (Submodule.span ℝ (b '' I) : Set N.Algebra))
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    {n : ℕ} {x y : Fin d → ℝ} (hx : fromCoords b (x - y) ∈ L.layer n) :
    fromCoords b (orderedCoordinates b s x - orderedCoordinates b s y) -
      fromCoords b (x - y) ∈ L.layer (n + 1) := by
  obtain ⟨I, hI⟩ := hL n
  have h := (orderedLaw_triangular b L hd hp hc s hs
    (coordinateDifference_mem_layer b L hI hx) (List.ofFn id)).2
  rw [fromCoords_sub]
  unfold orderedCoordinates
  rw [fromCoords_repr, fromCoords_repr]
  simpa [List.map_ofFn, List.sum_ofFn, fromCoords, sub_smul] using h

/-- Correct the residual in the current layer. The next residual lies one layer deeper. -/
private def inverseApproximation {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (s : ℕ) (y : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | n + 1 =>
    let x := inverseApproximation b s y n
    x + (y - orderedCoordinates b s x)

private theorem inverseApproximation_error {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (L : BchSpec.LieFiltration N k)
    (hL : ∀ n, ∃ I : Set (Fin d),
      (L.layer n : Set N.Algebra) = (Submodule.span ℝ (b '' I) : Set N.Algebra))
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (y : Fin d → ℝ) (n : ℕ) :
    fromCoords b (y - orderedCoordinates b s (inverseApproximation b s y n)) ∈ L.layer (n + 1) := by
  induction n with
  | zero => rw [L.layer_one]; trivial
  | succ n ih =>
    let x := inverseApproximation b s y n
    let x' := inverseApproximation b s y (n + 1)
    have hx : x' - x = y - orderedCoordinates b s x := by
      change x + (y - orderedCoordinates b s x) - x = _
      abel
    have h := orderedCoordinates_triangular b L hL hd hp hc s hs
      (x := x') (y := x) (by rw [hx]; exact ih)
    rw [hx, fromCoords_sub, fromCoords_sub] at h
    have hh : fromCoords b (y - orderedCoordinates b s x') =
        -(fromCoords b (orderedCoordinates b s x') - fromCoords b (orderedCoordinates b s x) -
          (fromCoords b y - fromCoords b (orderedCoordinates b s x))) := by
      rw [fromCoords_sub]
      abel
    change fromCoords b (y - orderedCoordinates b s x') ∈ _
    rw [hh]
    exact (L.layer (n + 1 + 1)).neg_mem h

private theorem orderedCoordinates_injective {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (L : BchSpec.LieFiltration N k)
    (hL : ∀ n, ∃ I : Set (Fin d),
      (L.layer n : Set N.Algebra) = (Submodule.span ℝ (b '' I) : Set N.Algebra))
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    Function.Injective (orderedCoordinates b s) := by
  intro x y heq
  have hm (n : ℕ) : fromCoords b (x - y) ∈ L.layer (n + 1) := by
    induction n with
    | zero => rw [L.layer_one]; trivial
    | succ n ih =>
      have h := orderedCoordinates_triangular b L hL hd hp hc s hs ih
      rw [heq, sub_self, fromCoords_zero, zero_sub] at h
      simpa using (L.layer (n + 1 + 1)).neg_mem h
  have h := hm k
  rw [L.trivial (k + 1) (Nat.lt_succ_self _)] at h
  have hz : fromCoords b (x - y) = 0 := by simpa using h
  have hh := repr_fromCoords b (x - y)
  rw [hz] at hh
  apply sub_eq_zero.mp
  funext j
  simpa using congrFun hh.symm j


private theorem inverseApproximation_rightInverse {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (L : BchSpec.LieFiltration N k)
    (hL : ∀ n, ∃ I : Set (Fin d),
      (L.layer n : Set N.Algebra) = (Submodule.span ℝ (b '' I) : Set N.Algebra))
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    Function.RightInverse (fun y => inverseApproximation b s y k) (orderedCoordinates b s) := by
  intro y
  have h := inverseApproximation_error b L hL hd hp hc s hs y k
  rw [L.trivial (k + 1) (Nat.lt_succ_self _)] at h
  have hz : fromCoords b (y - orderedCoordinates b s (inverseApproximation b s y k)) = 0 :=
    by simpa using h
  have hh := repr_fromCoords b (y - orderedCoordinates b s (inverseApproximation b s y k))
  rw [hz] at hh
  symm
  apply sub_eq_zero.mp
  funext j
  simpa using congrFun hh.symm j

private theorem orderedCoordinates_zero {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    orderedCoordinates b s 0 = 0 := by
  have h (l : List (Fin d)) : orderedLaw b s 0 l = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change BchPolynomialSpec.lawValue s ((0 : ℝ) • b i) (orderedLaw b s 0 l) = _
      rw [zero_smul, ih, (bch_axis hd hp hc s hs 0).1]
  funext j
  simp [orderedCoordinates, h]

private def polynomialInverse {d : ℕ} (c : Fin d → Fin d → Fin d → ℚ)
    (s k : ℕ) : ℕ → Coordinates (Fin d) d
  | 0 => fun _ => 0
  | n + 1 => fun j =>
    let p := polynomialInverse c s k n
    p j + (MvPolynomial.X j - polynomialOrdered c s p k (List.ofFn id) j)

private theorem eval_polynomialInverse {N : NilpotentLieGroup.{u,v}} {d k M : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (hb : RationalBasis b M) (L : BchSpec.LieFiltration N k)
    (hd : BchSpec.diffeomorphismStatement.{u,v}) (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v}) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (n : ℕ) (x : Fin d → ℝ) (j : Fin d) :
    eval (polynomialInverse (structureTable hb) s k n j) x = inverseApproximation b s x n j := by
  induction n generalizing x j with
  | zero => simp [polynomialInverse, inverseApproximation, eval]
  | succ n ih =>
    have h := eval_polynomialOrdered hb L hd hp hc s hs ih x j
    change eval (polynomialInverse (structureTable hb) s k n j +
      (MvPolynomial.X j - polynomialOrdered (structureTable hb) s
        (polynomialInverse (structureTable hb) s k n) k (List.ofFn id) j)) x = _
    unfold eval at h ⊢
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
    rw [h, show (polynomialInverse (structureTable hb) s k n j).eval₂ (Rat.castHom ℝ) x =
      inverseApproximation b s x n j from ih x j]
    rfl

private theorem inverse_uniformBudget (s k : ℕ) :
    ∀ n, ∃ D E : ℕ, ∀ {d M : ℕ} {c : Fin d → Fin d → Fin d → ℚ},
      1 ≤ M → (∀ i j l, RationalOpsSpec.height (c i j l) ≤ M) →
      ∀ j, HasTermBounds d M D E (polynomialInverse c s k n j) := by
  intro n
  induction n with
  | zero => exact ⟨0, 0, fun _ _ _ => termBounds_zero ..⟩
  | succ n ih =>
    obtain ⟨D₀, E₀, ih⟩ := ih
    obtain ⟨D₁, E₁, horder⟩ := ordered_uniformBudget s k D₀ E₀
    let D := max (max 1 D₀) D₁
    let E := max E₀ E₁
    refine ⟨D, 1 + (1 + E), ?_⟩
    intro d M c hM hc j
    have hp := ih hM hc
    have hq := horder hM hc hp (List.ofFn id) (by simp) j
    have hv := termBounds_mono (D' := D) (termBounds_X d M j) hM
      ((le_max_left 1 D₀).trans (le_max_left ..)) (Nat.zero_le E)
    have hq' := termBounds_mono (D' := D) (E' := E) (termBounds_neg hq) hM (le_max_right (max 1 D₀) D₁)
      (le_max_right E₀ E₁)
    change HasTermBounds d M D (1 + (1 + E)) (polynomialInverse c s k n j +
      (MvPolynomial.X j - polynomialOrdered c s (polynomialInverse c s k n) k (List.ofFn id) j))
    rw [sub_eq_add_neg]
    exact termBounds_add hM (termBounds_mono (hp j) hM
      ((le_max_right 1 D₀).trans (le_max_left ..))
      ((le_max_left E₀ E₁).trans (Nat.le_add_left ..))) (termBounds_add hM hv hq')

theorem coordinateChanges_conditional
    (hd : BchSpec.diffeomorphismStatement.{u,v})
    (hp : BchSpec.integerPowerStatement.{u,v})
    (hc : BchSpec.coordinateLawStatement.{u,v})
    (hf : BchSpec.logarithmFiltrationStatement.{u,v}) : coordinateChangesStatement.{u,v} := by
  intro s k
  obtain ⟨D₀, E₀, h₀⟩ := ordered_uniformBudget s k 1 0
  obtain ⟨D₁, E₁, h₁⟩ := inverse_uniformBudget s k k
  let D := max D₀ D₁
  let E := max E₀ E₁
  refine ⟨D, 2 * E + 2 * D + 3, ?_⟩
  intro N d M F b hs hM hb hF
  obtain ⟨L, hL⟩ := hf N k F
  have hadapted (n : ℕ) : ∃ I : Set (Fin d),
      (L.layer n : Set N.Algebra) = (Submodule.span ℝ (b '' I) : Set N.Algebra) := by
    rw [(hL n).1]
    exact hF n
  have heq : (fun x => logCoords b (orderedExponential (fun i => b i) x)) =
      orderedCoordinates b s := funext fun x => (orderedCoordinates_eq b hd hp hc s hs x).symm
  dsimp only
  rw [heq]
  let inv := fun y => inverseApproximation b s y k
  have hr : Function.RightInverse inv (orderedCoordinates b s) :=
    inverseApproximation_rightInverse b L hadapted hd hp hc s hs
  have hi := orderedCoordinates_injective b L hadapted hd hp hc s hs
  have hz := orderedCoordinates_zero b hd hp hc s hs
  refine ⟨inv, fun x => hi (hr (orderedCoordinates b s x)), hr, ?_, ?_, (congrFun heq 0).trans hz,
    hi ((hr 0).trans hz.symm)⟩
  · let p : Coordinates (Fin d) d := fun j => MvPolynomial.X j
    refine boundedMap_of_termBounds (D := D) (E := E) _
      (polynomialOrdered (structureTable hb) s p k (List.ofFn id)) hM ?_ ?_
    · intro j
      exact termBounds_mono (h₀ hM (structureTable_height hb) (fun j => termBounds_X d M j)
        (List.ofFn id) (by simp) j) hM (le_max_left ..) (le_max_left ..)
    · intro x j
      exact (eval_polynomialOrdered hb L hd hp hc s hs
        (p := p) (g := id) (by intro x j; simp [p, eval]) x j).symm
  · refine boundedMap_of_termBounds (D := D) (E := E) _
      (polynomialInverse (structureTable hb) s k k) hM ?_ ?_
    · intro j
      exact termBounds_mono (h₁ hM (structureTable_height hb) j) hM (le_max_right ..) (le_max_right ..)
    · intro x j
      exact (eval_polynomialInverse hb L hd hp hc s hs k x j).symm


theorem transport_conditional : transportStatement.{u,v} := by
  intro N N' d e M b b' lift project hM hb hLift hProject hBracket i j l
  let c := structureTable hb
  let a : Fin e → Fin d → ℚ := fun i p => (hLift i p).choose
  let z : Fin d → Fin e → ℚ := fun p l => (hProject p l).choose
  let term : Fin d × Fin d × Fin d → ℚ :=
    fun (p, q, r) => a i p * a j q * c p q r * z r l
  have ha (i : Fin e) (p : Fin d) : (a i p : ℝ) = b.repr (lift (b' i)) p :=
    (hLift i p).choose_spec.1
  have hz (p : Fin d) (l : Fin e) : (z p l : ℝ) = b'.repr (project (b p)) l :=
    (hProject p l).choose_spec.1
  refine ⟨∑ ijk, term ijk, ?_, ?_⟩
  · have hsum : ⁅lift (b' i), lift (b' j)⁆ =
        ∑ p, ∑ q, (b.repr (lift (b' i)) p * b.repr (lift (b' j)) q) • ⁅b p, b q⁆ := by
      conv_lhs => rw [← b.sum_repr (lift (b' i)), ← b.sum_repr (lift (b' j))]
      simp only [sum_lie_sum, smul_lie, lie_smul, smul_smul, mul_comm]
    have hproj (x : N.Algebra) :
        b'.repr (project x) l = ∑ r, b.repr x r * b'.repr (project (b r)) l := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [← hBracket, hsum]
    simp only [Fintype.sum_prod_type, Rat.cast_sum, term, Rat.cast_mul,
      ha, hz, c, structureTable_cast, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    have hprojBracket (p q : Fin d) := hproj ⁅b p, b q⁆
    simp_rw [hprojBracket, Finset.mul_sum, mul_assoc]
  · have ha' (i : Fin e) (p : Fin d) : RationalOpsSpec.height (a i p) ≤ M := by
      change rationalHeight ((hLift i p).choose) ≤ M
      exact_mod_cast (hLift i p).choose_spec.2
    have hz' (p : Fin d) (l : Fin e) : RationalOpsSpec.height (z p l) ≤ M := by
      change rationalHeight ((hProject p l).choose) ≤ M
      exact_mod_cast (hProject p l).choose_spec.2
    have hH (a b : ℚ) (A B : ℕ) (ha : RationalOpsSpec.height a ≤ A)
        (hb : RationalOpsSpec.height b ≤ B) : RationalOpsSpec.height (a * b) ≤ A * B :=
      (RationalOps.arithmetic a b).1.trans (Nat.mul_le_mul ha hb)
    let B := (d + 2) * M
    have hMB : M ≤ B := Nat.le_mul_of_pos_left _ (by omega)
    have hB : 1 ≤ B := hM.trans hMB
    have hh (t : Fin d × Fin d × Fin d) : RationalOpsSpec.height (term t) ≤ B ^ 4 := by
      rcases t with ⟨p, q, r⟩
      have h := hH _ _ _ _ (hH _ _ _ _ (hH _ _ _ _ (ha' i p) (ha' j q))
        (structureTable_height hb p q r)) (hz' r l)
      refine h.trans ?_
      calc
        _ = M ^ 4 := by ring
        _ ≤ B ^ 4 := Nat.pow_le_pow_left hMB _
    have hcard : Fintype.card (Fin d × Fin d × Fin d) ≤ (d + 2) ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      calc
        _ ≤ (d + 2) * ((d + 2) * (d + 2)) := by gcongr <;> omega
        _ = (d + 2) ^ 3 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
    obtain ⟨hbudget, _, _⟩ := termBudget (d := d) (D := 0) (E := 4) hM
    have hsum := (RationalOps.sumProduct term (B ^ 4) (Nat.one_le_pow _ _ hB) hh).1
    have h := hsum.trans <| (Nat.mul_le_mul (max_le_max_left 1 hcard)
      (Nat.pow_le_pow_right (Nat.one_le_pow _ _ hB) hcard)).trans hbudget
    change (rationalHeight (∑ ijk, term ijk) : ℝ) ≤ _
    exact_mod_cast (show rationalHeight (∑ ijk, term ijk) ≤ _ from h)

end

end LocalUniformity.Chart

universe v8_closure_a7ece3814043f52f_u0 v8_closure_a7ece3814043f52f_u1
theorem _root_.«LocalUniformity».«Chart».«adjoint» : _root_.«LocalUniformity».«ChartSpec».«adjointStatement».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} :=
  @_root_.«LocalUniformity».«Chart».«adjoint_conditional».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} (@_root_.«LocalUniformity».«Bch».«adjoint».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1})
theorem _root_.«LocalUniformity».«Chart».«coordinateChanges» : _root_.«LocalUniformity».«ChartSpec».«coordinateChangesStatement».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} :=
  @_root_.«LocalUniformity».«Chart».«coordinateChanges_conditional».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}) (@_root_.«LocalUniformity».«Bch».«logarithmFiltration».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1})
theorem _root_.«LocalUniformity».«Chart».«groupBracket» : _root_.«LocalUniformity».«ChartSpec».«groupBracketStatement».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} :=
  @_root_.«LocalUniformity».«Chart».«groupBracket_conditional».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1})
theorem _root_.«LocalUniformity».«Chart».«inversion» : _root_.«LocalUniformity».«ChartSpec».«inversionStatement».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} :=
  @_root_.«LocalUniformity».«Chart».«inversion_conditional».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}) (@_root_.«LocalUniformity».«Bch».«integerPower».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1})
theorem _root_.«LocalUniformity».«Chart».«lieBracket» : _root_.«LocalUniformity».«ChartSpec».«lieBracketStatement».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} :=
  @_root_.«LocalUniformity».«Chart».«lieBracket_conditional».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}
theorem _root_.«LocalUniformity».«Chart».«multiplication» : _root_.«LocalUniformity».«ChartSpec».«multiplicationStatement».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} :=
  @_root_.«LocalUniformity».«Chart».«multiplication_conditional».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} (@_root_.«LocalUniformity».«Bch».«diffeomorphism».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}) (@_root_.«LocalUniformity».«Bch».«coordinateLaw».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1})
theorem _root_.«LocalUniformity».«Chart».«transport» : _root_.«LocalUniformity».«ChartSpec».«transportStatement».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1} :=
  @_root_.«LocalUniformity».«Chart».«transport_conditional».{v8_closure_a7ece3814043f52f_u0, v8_closure_a7ece3814043f52f_u1}
