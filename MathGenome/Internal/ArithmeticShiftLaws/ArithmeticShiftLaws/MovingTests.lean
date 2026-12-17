import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MovingTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GridTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MarkTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.CommRing
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PolyStability
open Filter MeasureTheory Finset
open scoped BigOperators InnerProductSpace Classical

namespace ArithmeticShiftLaws.MovingTests

open CoreSpec MaxDetScaleSpec PhaseClassSpec AffineSignCount MovingTestsSpec
open PolyStabilitySpec NormalizeDataSpec BandDetectionSpec BinExperimentSpec BalancedColour.Specs
open MvPolynomial

noncomputable section

open private pa_const pa_of_eventual from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
open private average_indicator from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MarkTables
open private factorization_primePart from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts

private def comparison (test : Bool) : ℝ → ℂ :=
  if test then positiveIndicator else zeroIndicator

private theorem comparison_range (test : Bool) (x : ℝ) :
    comparison test x = 0 ∨ comparison test x = 1 := by
  classical
  cases test <;> simp [comparison, positiveIndicator, zeroIndicator, ite_eq_left_iff,
    ite_eq_right_iff] <;> first | exact le_or_gt x 0 | exact (em (x = 0)).symm

private theorem comparison_bound (test : Bool) (x : ℝ) : ‖comparison test x‖ ≤ 1 := by
  rcases comparison_range test x with h | h <;> simp [h]

private theorem comparison_stable (test : Bool) {x y : ℝ} {c : ℝ}
    (hc : c < 1) (h : |y - x| ≤ c * |x|) : comparison test y = comparison test x := by
  classical
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hh : |y - x| < -x :=
      h.trans_lt (by rw [abs_of_neg hx]; nlinarith)
    have hy : y < 0 := by linarith [(abs_lt.mp hh).2]
    cases test <;> simp [comparison, positiveIndicator, zeroIndicator,
      hx.ne, hy.ne, hx.not_gt, hy.not_gt]
  · have hy : y = 0 := by simpa using h
    rw [hy]
  · have hh : |y - x| < x :=
      h.trans_lt (by rw [abs_of_pos hx]; nlinarith)
    have hy : 0 < y := by linarith [(abs_lt.mp hh).1]
    cases test <;> simp [comparison, positiveIndicator, zeroIndicator, hx, hy, hx.ne', hy.ne']

private theorem eval_complex {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (x : Row m) :
    WideAnnulusSpec.evaluate (p.map Complex.ofRealHom) x = (value p x : ℂ) := by
  rw [WideAnnulusSpec.evaluate, ← eval₂_eq_eval_map]
  exact (map_eval₂Hom (f := RingHom.id ℝ) (g := fun i => x i) Complex.ofRealHom p).symm

private theorem binary_class (N : ℕ → ℕ) (hN : IsCutoffSequence N) (T : ℕ → ℕ → ℂ)
    (hT : ∀ j n, T j n = 0 ∨ T j n = 1) (hPA : IsPhaseApproximable N T) :
    InPhaseApproximationClass N hN T := by
  constructor
  · intro ε hε
    refine ⟨1, fun j => ?_⟩
    have he : {n | (1 : ℝ) < ‖T j n‖} = ∅ := by
      ext n
      obtain h | h := hT j n <;> simp [h]
    rw [he, measure_empty]
    exact ENNReal.ofReal_pos.mpr hε
  · intro ψ
    have h := phaseApproximable_add N hN (fun _ _ => ψ 0)
      (fun j n => (ψ 1 - ψ 0) * T j n) (pa_const N (ψ 0))
      (phaseApproximable_smul N hN _ T hPA)
    convert h using 1
    funext j n
    obtain ht | ht := hT j n <;> simp [ht]

private theorem pa_finset_prod {ι : Type} (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (S : Finset ι) (T : ι → ℕ → ℕ → ℂ) (hT : ∀ i, IsPhaseApproximable N (T i)) :
    IsPhaseApproximable N (fun j n => ∏ i ∈ S, T i j n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using pa_const N (1 : ℂ)
  | @insert i S hi ih =>
    simpa only [Finset.prod_insert hi] using phaseApproximable_mul N hN _ _ (hT i) ih

private theorem bit_match (b : Bool) (x : Bool) :
    (if b then (if x then (1 : ℂ) else 0) else 1 - (if x then 1 else 0)) =
      if x = b then 1 else 0 := by
  cases b <;> cases x <;> simp

private theorem binary_rule {ι : Type} [Fintype ι]
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (bits : ℕ → ℕ → ι → Bool)
    (hbits : ∀ i, IsPhaseApproximable N (fun j n => if bits j n i then 1 else 0))
    (rule : (ι → Bool) → Bool) :
    IsPhaseApproximable N (fun j n => if rule (bits j n) then 1 else 0) := by
  classical
  let G (a : ι → Bool) (j n : ℕ) : ℂ := ∏ i, if bits j n i = a i then 1 else 0
  have hG (a : ι → Bool) : IsPhaseApproximable N (G a) := by
    apply pa_finset_prod N hN
    intro i
    simp only [← bit_match (a i) (bits _ _ i)]
    cases ha : a i
    · simp only [Bool.false_eq_true, ite_false, sub_eq_add_neg]
      exact phaseApproximable_add N hN _ _ (pa_const N 1)
        (by simpa only [neg_one_mul] using phaseApproximable_smul N hN (-1) _ (hbits i))
    · simpa using hbits i
  let e := Fintype.equivFin (ι → Bool)
  have h := phaseApproximable_linearCombination N hN _
    (fun i => if rule (e.symm i) then (1 : ℂ) else 0)
    (fun i => G (e.symm i)) (fun i => hG _)
  convert h using 1
  funext j n
  symm
  trans ∑ a : ι → Bool, (if rule a then (1 : ℂ) else 0) * G a j n
  · exact e.symm.sum_comp (fun a => (if rule a then (1 : ℂ) else 0) * G a j n)
  rw [Finset.sum_eq_single (bits j n)]
  · simp [G]
  · intro a _ ha
    have hex : ∃ i, bits j n i ≠ a i := by
      by_contra! he
      exact ha (funext he).symm
    obtain ⟨i, hi⟩ := hex
    have hz : G a j n = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hz, mul_zero]
  · simp


private theorem totalDegree_affine_substitution {ι κ : Type} (p : MvPolynomial ι ℝ)
    (g : ι → MvPolynomial κ ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [bind₁, aeval_eq_eval₂Hom, algebraMap_eq, coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow (g i) (s i)).trans (by have := hg i; nlinarith)).trans
      (le_totalDegree hs))

private def roundedTable {N m L : ℕ} {Q : Finset ℕ}
    (p : MvPolynomial (Fin m) ℝ) (test : Bool) (base : Fin L → Row m)
    (mark : MarkTables.Label N Q → Row m) (l : Fin L) (n : ℕ) : ℂ :=
  comparison test (value p (base l +
    ∑ i : Fin (MarkTables.active N Q n).card, mark (MarkTables.ordered rfl i)))

private def roundedTable_family {N m L D : ℕ} {Q : Finset ℕ}
    (p : MvPolynomial (Fin m) ℝ) (hp : p.totalDegree ≤ D) (test : Bool)
    (base : Fin L → Row m) (mark : MarkTables.Label N Q → Row m) :
    MarkTestsSpec.TestFamily N Q m L (fun _ => 1) (fun _ => D)
      (roundedTable p test base mark) := by
  let g (k : ℕ) (l : Fin L) (i : Fin m) : MvPolynomial (Fin k × Fin m) ℝ :=
    C (base l i) + ∑ j : Fin k, X (j, i)
  let dec (b : Fin 1 → Bool × Bool) : ℂ :=
    if (if test then (b 0).2 else !(b 0).1 && !(b 0).2) then 1 else 0
  have hdec (x : ℝ) : dec (fun _ => threeWaySign x) = comparison test x := by
    classical
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · cases test <;> simp [dec, threeWaySign, positiveSign, comparison, positiveIndicator,
        zeroIndicator, hx.not_gt, hx.ne, hx]
    · cases test <;> simp [dec, threeWaySign, positiveSign, comparison, positiveIndicator,
        zeroIndicator]
    · cases test <;> simp [dec, threeWaySign, positiveSign, comparison, positiveIndicator,
        zeroIndicator, hx.not_gt, hx.ne', hx]
  have heval (k) (l : Fin L) (x : Fin k → MarkTables.Label N Q) :
      MarkTables.evaluate (fun _ => bind₁ (g k l) p) dec (fun j i => mark (x j) i) =
        comparison test (value p (base l + ∑ j, mark (x j))) := by
    unfold MarkTables.evaluate
    rw [show (fun _ : Fin 1 => threeWaySign _) =
        (fun _ => threeWaySign (value p (base l + ∑ j, mark (x j)))) by
      funext _
      congr 1
      rw [← aeval_eq_eval, aeval_bind₁]
      simp [g, value, aeval_eq_eval, PiLp.add_apply]]
    exact hdec _
  refine ⟨fun b i => mark b i, fun k l _ => bind₁ (g k l) p, ?_, fun _ _ => dec, ?_, ?_⟩
  · intro k l i
    refine (totalDegree_affine_substitution p _ (fun j => ?_)).trans hp
    exact (totalDegree_add _ _).trans (max_le (by simp)
      (totalDegree_finsetSum_le fun _ _ => by simp))
  · intro k l x _ σ
    change MarkTables.evaluate (fun _ => bind₁ (g k l) p) dec
        (fun j i => mark ((x ∘ σ) j) i) =
      MarkTables.evaluate (fun _ => bind₁ (g k l) p) dec (fun j i => mark (x j) i)
    simp only [heval, Function.comp_apply, Equiv.sum_comp σ (fun j => mark (x j))]
  · intro l n _
    exact (heval _ _ _).symm

private theorem sum_active {N n : ℕ} {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (hn : n ∈ Icc 1 N) {E : Type} [AddCommMonoid E] (f : ℕ → ℕ → E)
    (hf : ∀ p ∈ Q, f p 0 = 0) :
    (∑ i : Fin (MarkTables.active N Q n).card,
      f (MarkTables.ordered rfl i).val.1 (MarkTables.ordered rfl i).val.2) =
      ∑ p ∈ Q, f p (primeExponent p n) := by
  classical
  let a := MarkTables.active N Q n
  let ord : Fin a.card → MarkTables.Label N Q := MarkTables.ordered rfl
  have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun p => 0 < primeExponent p n)]
  have hz : (∑ p ∈ Q.filter (fun p => ¬ 0 < primeExponent p n), f p (primeExponent p n)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hpQ, hp0⟩ := Finset.mem_filter.mp hp
    rw [show primeExponent p n = 0 by omega, hf p hpQ]
  rw [hz, add_zero]
  refine Finset.sum_bij (fun i _ => (ord i).val.1) ?_ ?_ ?_ ?_
  · intro i _
    have h := MarkTables.mem_active_iff.mp (MarkTables.ordered_mem (show a.card = a.card from rfl) i)
    have hb := (MarkTables.mem_labels_iff hQ).mp (ord i).property
    exact Finset.mem_filter.mpr ⟨hb.1, h ▸ hb.2.1⟩
  · intro i _ j _ hij
    exact MarkTables.ordered_prime_injective (show a.card = a.card from rfl) hij
  · intro p hp
    obtain ⟨hpQ, hp0⟩ := Finset.mem_filter.mp hp
    have hpow : p ^ primeExponent p n ≤ N :=
      (Nat.le_of_dvd hpos (((hQ p hpQ).pow_dvd_iff_le_factorization hpos.ne').2 le_rfl)).trans (Finset.mem_Icc.mp hn).2
    let b : MarkTables.Label N Q :=
      ⟨(p, primeExponent p n), (MarkTables.mem_labels_iff hQ).2 ⟨hpQ, hp0, hpow⟩⟩
    obtain ⟨i, hi⟩ := MarkTables.exists_ordered_eq (show a.card = a.card from rfl)
      ((MarkTables.mem_active_iff (b := b)).mpr rfl)
    exact ⟨i, Finset.mem_univ _, congrArg (fun b : MarkTables.Label N Q => b.val.1) hi⟩
  · intro i _
    rw [MarkTables.mem_active_iff.mp (MarkTables.ordered_mem (show a.card = a.card from rfl) i)]


private theorem replace_primePart {n m y : ℕ} {Q E : Finset ℕ}
    (hQ : IsPrimeSet Q) (hEQ : E ⊆ Q) (A : ℕ → Row m) :
    replaceLargePowers y A (CoreSpec.primePart E n) =
      ∑ p ∈ Q, if p ∈ E ∧ 0 < primeExponent p n then
        replaceLargePowers y A (p ^ primeExponent p n) else 0 := by
  classical
  let L : ℕ → ℕ → Row m := fun p k => if p ≤ y then A (p ^ k) else k • A p
  let f (p : ℕ) := (CoreSpec.primePart E n).factorization p
  have hf p : f p = if p ∈ E then primeExponent p n else 0 :=
    factorization_primePart E (fun q hq => hQ q (hEQ hq)) n p
  have hs : (CoreSpec.primePart E n).primeFactors = Q.filter (fun p => p ∈ E ∧ 0 < primeExponent p n) := by
    ext p
    change p ∈ (CoreSpec.primePart E n).factorization.support ↔ _
    rw [Finsupp.mem_support_iff, Finset.mem_filter]
    change f p ≠ 0 ↔ _
    rw [hf]
    by_cases hp : p ∈ E
    · simp [hp, hEQ hp, Nat.pos_iff_ne_zero]
    · simp [hp]
  change (∑ p ∈ (CoreSpec.primePart E n).primeFactors.filter (· ∉ (∅ : Finset ℕ)), L p (f p)) = _
  rw [hs, Finset.filter_true_of_mem (fun _ _ => Finset.notMem_empty _), ← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpQ, hpE, hk⟩ := Finset.mem_filter.mp hp
  rw [hf, ite_eq_left hpE]
  exact ((primePowerSum_spec (∅ : Finset ℕ) L).2.2 p _ (hQ p hpQ)
    (Finset.notMem_empty _) hk).symm

private theorem sum_marks {N n d : ℕ} (Q S : Finset ℕ) (hS : S ⊆ N.primesLE)
    (hSQ : S ⊆ Q) (w : ℕ → Row d) (hw : ∀ p, w p ≠ 0 → p ∈ S) :
    (∑ p ∈ N.primesLE, (primeExponent p n : ℝ) • w p) =
      ∑ p ∈ Q, (primeExponent p n : ℝ) • w p := by
  have hzero : ∀ p ∉ S, (primeExponent p n : ℝ) • w p = 0 := by
    intro p hp
    rw [show w p = 0 from not_not.mp (mt (hw p) hp), smul_zero]
  exact (Finset.sum_subset hS (fun p _ => hzero p)).symm.trans
    (Finset.sum_subset hSQ (fun p _ => hzero p))

private theorem complex_degree {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    (p.map Complex.ofRealHom).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [support_map_of_injective p Complex.ofReal_injective]

private theorem row_comparison_stability {m d : ℕ} (test : Bool)
    (p : MvPolynomial (Fin m) ℝ) (J : Row d →ₗ[ℝ] Row m) (b : Row m)
    (q : WideAnnulusSpec.Polynomial d) (v u : Row d) (ρ : ℝ)
    (hρ : 0 < ρ) (hu : ‖u‖ < ρ)
    (he : ∀ w, WideAnnulusSpec.evaluate q w =
      WideAnnulusSpec.evaluate (p.map Complex.ofRealHom) (J w + b))
    (hs : ‖WideAnnulusSpec.evaluate q (v + u) - WideAnnulusSpec.evaluate q v‖ ≤
      ‖u‖ / ρ * ‖WideAnnulusSpec.evaluate q v‖) :
    comparison test (value p (J (v + u) + b)) = comparison test (value p (J v + b)) := by
  apply comparison_stable test ((div_lt_one hρ).2 hu)
  simpa only [he, eval_complex, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hs


open GridTestsSpec

private theorem mean_mono {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 N, f n ≤ g n) : prefixAverage N f ≤ prefixAverage N g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem mean_sum {ι : Type} [Fintype ι] (N : ℕ) (f : ι → ℕ → ℝ) :
    prefixAverage N (fun n => ∑ i, f i n) = ∑ i, prefixAverage N (f i) := by
  unfold prefixAverage CoreSpec.prefixAverage
  rw [Finset.sum_comm (s := Icc 1 N), Finset.sum_div]

private theorem mean_add (N : ℕ) (f g : ℕ → ℝ) :
    prefixAverage N (fun n => f n + g n) = prefixAverage N f + prefixAverage N g := by
  simp only [prefixAverage, CoreSpec.prefixAverage, Finset.sum_add_distrib, add_div]

private theorem mean_scale (N : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    prefixAverage N (fun n => a * f n) = a * prefixAverage N f := by
  simp only [prefixAverage, CoreSpec.prefixAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_indicator_finset (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    prefixAverage N (fun n => if n ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) / N := by
  simp only [prefixAverage, CoreSpec.prefixAverage, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [show (Icc 1 N).filter (· ∈ S) = S by
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn => hS hn]

private theorem mean_const {N : ℕ} (hN : 0 < N) (a : ℝ) :
    prefixAverage N (fun _ => a) = a := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [prefixAverage, CoreSpec.prefixAverage, h, mul_comm]

private theorem low_strip_shift (d J N : ℕ) (hJ : 0 < J) (hN : 0 < N)
    (θ h : ℝ) (hθ : 0 ≤ θ) (W : ℕ → Point d) (ε : ℝ)
    (hε : 2 * d * θ + 2 * d / (J : ℝ) ≤ ε) :
    ∃ s : Fin d → Fin J, prefixAverage N (fun n => if strip θ h s (W n) then 1 else 0) ≤ ε := by
  classical
  let S := Fin d → Fin J
  let f (s : S) (n : ℕ) : ℝ := if strip θ h s (W n) then 1 else 0
  have hc : (Fintype.card S : ℝ) = (J : ℝ) ^ d := by simp [S]
  have hpos : 0 < (Fintype.card S : ℝ) := by rw [hc]; positivity
  have hsum : (∑ s, prefixAverage N (f s)) ≤ Fintype.card S * ε := by
    rw [← mean_sum, ← mean_const hN (Fintype.card S * ε)]
    apply mean_mono
    intro n _
    simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs := (GridTests.stripFraction d J hJ θ h hθ (W n)).trans hε
    rw [← hc, div_le_iff₀ hpos, mul_comm ε] at hs
    exact hs
  by_contra! hbad
  have hnon : (Finset.univ : Finset S).Nonempty := by
    exact ⟨fun _ => ⟨0, hJ⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset S)) hnon
    (fun s _ => hbad s)
  exact (not_lt_of_ge hsum) (by simpa using hlt)

private theorem remainder_additive {d : ℕ} (W : ℕ → Row d)
    (hW : ∀ u v : ℕ, 0 < u → 0 < v → W (u * v) + W 1 = W u + W v) :
    IsAdditive (fun n i => W n i - W 1 i : ℕ → Point d) := by
  intro u v hu hv _
  funext i
  have he := congrArg (fun x : Row d => x i) (hW u v hu hv)
  change W (u * v) i + W 1 i = W u i + W v i at he
  change W (u * v) i - W 1 i = (W u i - W 1 i) + (W v i - W 1 i)
  linarith

private def PrefixApprox (N M : ℕ) (T : ℕ → ℂ) (ε : ℝ) : Prop :=
  ∃ (c : Fin M → ℂ) (v : Fin M → Phase),
    (∀ i, ‖c i‖ ≤ (M : ℝ)) ∧ (∀ i, IsMultiplicative (v i)) ∧
    prefixAverage N (fun n => ‖T n - ∑ i, c i * (v i n : ℂ)‖) ≤ ε

private theorem prefixApprox_index {N : ℕ} {ι : Type} [Fintype ι] (T : ℕ → ℂ) (ε : ℝ)
    (c : ι → ℂ) (v : ι → Phase) (hc : ∀ i, ‖c i‖ ≤ (Fintype.card ι : ℝ))
    (hv : ∀ i, IsMultiplicative (v i))
    (he : prefixAverage N (fun n => ‖T n - ∑ i, c i * (v i n : ℂ)‖) ≤ ε) :
    PrefixApprox N (Fintype.card ι) T ε := by
  let e := Fintype.equivFin ι
  refine ⟨c ∘ e.symm, v ∘ e.symm, fun i => hc _, fun i => hv _, ?_⟩
  have hs (n : ℕ) : (∑ i, (c ∘ e.symm) i * ((v ∘ e.symm) i n : ℂ)) =
      ∑ i, c i * (v i n : ℂ) := e.symm.sum_comp (fun i => c i * (v i n : ℂ))
  simpa only [hs] using he

private theorem prefixApprox_widen {N M K : ℕ} (hMK : M ≤ K) {T : ℕ → ℂ} {ε : ℝ}
    (h : PrefixApprox N M T ε) :
    PrefixApprox N K T ε := by
  obtain ⟨c, v, hc, hv, he⟩ := h
  let e : Fin M ↪ Fin K := Fin.castLEEmb hMK
  let c' : Fin K → ℂ := Function.extend e c (fun _ => 0)
  let v' : Fin K → Phase := Function.extend e v (fun _ _ => 1)
  have hc' (i : Fin M) : c' (e i) = c i := e.injective.extend_apply ..
  have hv' (i : Fin M) : v' (e i) = v i := e.injective.extend_apply ..
  refine ⟨c', v', ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      rw [hc']
      exact (hc a).trans (by exact_mod_cast hMK)
    · simp [c', Function.extend_apply' _ _ _ hi]
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      rw [hv']
      exact hv _
    · rw [show v' i = fun _ => 1 from Function.extend_apply' _ _ _ hi]
      exact ⟨rfl, fun _ _ _ _ _ => by simp⟩
  · have hs (n : ℕ) : (∑ i, c' i * (v' i n : ℂ)) = ∑ i, c i * (v i n : ℂ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (f := fun i =>
        c' i * (v' i n : ℂ)), Finset.sum_map]
      · simp only [hc', hv']
      · intro i _ hi
        have hi' : i ∉ Set.range e := by simpa using hi
        simp [c', Function.extend_apply' _ _ _ hi']
    simpa only [hs] using he


/-- Round the translated additive remainder, and combine the grid characters
with the phase expansions of the exact-prime-power tables. -/
private theorem grid_approximation (m D d : ℕ) (V M ρ ε : ℝ)
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (N : ℕ) (_hN : 0 < N)
      (Q : Finset ℕ), IsPrimeSet Q → (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ M →
      ∀ (p : MvPolynomial (Fin m) ℝ), p.totalDegree ≤ D →
      ∀ (test : Bool) (base : Row d → Row m) (mark : MarkTables.Label N Q → Row m)
        (W : ℕ → Row d),
        (∀ u v : ℕ, 0 < u → 0 < v → W (u * v) + W 1 = W u + W v) →
        prefixAverage N (fun n => ‖W n‖ ^ 2) ≤ V →
        ∀ (T : ℕ → ℂ), (∀ n, ‖T n‖ ≤ 1) →
        ∀ (bad : Finset ℕ), bad ⊆ Icc 1 N → (bad.card : ℝ) ≤ 2 * ε * N →
        (∀ n ∈ Icc 1 N \ bad, ∀ w : Row d, ‖w - W n‖ < ρ →
          roundedTable p test (fun _ : Fin 1 => base w) mark 0 n = T n) →
        PrefixApprox N C T (10 * ε) := by
  classical
  obtain ⟨R, hR, hbox⟩ := GridTests.momentBox d V ε hV hε
  let θ := min (1 / 4 : ℝ) (ε / (4 * (d + 1)))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ' : θ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * (d + 1) / ε + 1)
  have hJ0 : 0 < J := by
    have : (0 : ℝ) < J := lt_trans (by positivity) hJ
    exact_mod_cast this
  have hstrip : 2 * d * θ + 2 * d / (J : ℝ) ≤ ε := by
    have hd : (0 : ℝ) ≤ d := by positivity
    have hd' : (0 : ℝ) < d + 1 := by positivity
    have h₁ : 2 * (d : ℝ) * θ ≤ ε / 2 := by
      have hθle := (le_div_iff₀ (show 0 < 4 * ((d : ℝ) + 1) by positivity)).mp
        (min_le_right (1 / 4 : ℝ) (ε / (4 * (d + 1))))
      nlinarith
    have h₂ : 2 * (d : ℝ) / J ≤ ε / 2 := by
      rw [div_le_iff₀ (show (0 : ℝ) < J by exact_mod_cast hJ0)]
      have hj := (div_lt_iff₀ hε).mp
        (show 4 * ((d : ℝ) + 1) / ε < J by linarith)
      linarith
    linarith
  obtain ⟨K, h, hh, _, _, hrep, w, hw, hws, hwall, hFourier⟩ :=
    GridTests.periodicGrid d J hJ0 R ρ θ hR hρ hθ hθ'
  let Cell := Fin d → Fin (2 * K + 1)
  let L := Fintype.card Cell
  let e : Cell ≃ Fin L := Fintype.equivFin Cell
  have hL : 0 < L := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩
  let δ := ε / L
  have hδ : 0 < δ := by positivity
  obtain ⟨B, freq, coeff, _, hc, hF⟩ := hFourier δ hδ
  obtain ⟨H, hmarks⟩ := MarkTests.finiteApproximation m L (fun _ => 1) (fun _ => D)
    M 1 δ hM (by norm_num) hδ
  let ι := Fin L × Fin B × Fin H
  refine ⟨Fintype.card ι, ?_⟩
  intro N hN Q hQ hmass p hp test base mark W hW hmoment T hT bad hbad hbadCard hgood
  let X (n : ℕ) : Point d := fun i => W n i
  let box : Set ℕ := {n | ∃ i, R < |X n i|}
  have hbm : prefixAverage N (fun n => GridTestsSpec.squaredLength (X n)) ≤ V :=
    by simpa [GridTestsSpec.squaredLength, X, EuclideanSpace.real_norm_sq_eq] using hmoment
  have hboxε := hbox N hN X hbm
  have hboxMean : prefixAverage N (fun n => if n ∈ box then 1 else 0) ≤ ε := by
    rw [average_indicator N hN box, one_mul]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hboxε.le).trans
      (ENNReal.toReal_ofReal hε.le).le
  obtain ⟨s, hs⟩ := low_strip_shift d J N hJ0 hN θ h hθ.le X ε hstrip
  let g (l : Fin L) : Row d := WithLp.toLp 2 (representative h s (e.symm l))
  let Vtab := roundedTable p test (fun l => base (g l)) mark
  have htab l n : ‖Vtab l n‖ ≤ 1 := comparison_bound _ _
  obtain ⟨c, v, hcoeff, hv, _, hG, hGerr⟩ := hmarks N Q hN hQ hmass Vtab
    (roundedTable_family p hp test _ mark) (fun l n _ => htab l n)
  let G l n := ∑ b : Fin H, c l b * (v b n : ℂ)
  let period := (2 * (K : ℝ) + 1) * h
  let z n := turns period (X n)
  let E (l : Fin L) (n : ℕ) : ℂ := w s (e.symm l) (z n)
  have hEnon l n : 0 ≤ w s (e.symm l) (z n) := hw _ _ _
  have hEsum n : (∑ l : Fin L, w s (e.symm l) (z n)) = 1 :=
    (e.symm.sum_comp (fun a => w s a (z n))).trans (hws s _)
  have hE l n : ‖E l n‖ ≤ 1 := by
    rw [show E l n = (w s (e.symm l) (z n) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hEnon l n)]
    exact (Finset.single_le_sum (fun b _ => hEnon b n) (Finset.mem_univ l)).trans_eq (hEsum n)
  let S n := ∑ l : Fin L, E l n * Vtab l n
  have hS n : ‖S n‖ ≤ 1 := calc
    _ ≤ ∑ l : Fin L, ‖E l n * Vtab l n‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin L, w s (e.symm l) (z n) := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul, show E l n = (w s (e.symm l) (z n) : ℂ) from rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hEnon l n)]
      exact mul_le_of_le_one_right (hEnon l n) (htab l n)
    _ = 1 := hEsum n
  have hgeom : prefixAverage N (fun n => ‖T n - S n‖) ≤ 8 * ε := by
    let ib n : ℝ := if n ∈ bad then 1 else 0
    let it n : ℝ := if n ∈ box then 1 else 0
    let is n : ℝ := if strip θ h s (X n) then 1 else 0
    have hib : prefixAverage N ib ≤ 2 * ε := by
      rw [show prefixAverage N ib = (bad.card : ℝ) / N from mean_indicator_finset N bad hbad,
        div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)]
      exact hbadCard
    have hm : prefixAverage N (fun n => ‖T n - S n‖) ≤
        prefixAverage N (fun n => 2 * ib n + (2 * it n + 2 * is n)) := by
      apply mean_mono
      intro n hn
      have hle : ‖T n - S n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hT n, hS n])
      by_cases hb : n ∈ bad
      · exact hle.trans (by simp [ib, hb]; positivity)
      by_cases ht : n ∈ box
      · exact hle.trans (by simp [ib, it, hb, ht]; positivity)
      by_cases hst : strip θ h s (X n)
      · simpa [ib, it, is, hb, ht, hst] using hle
      have hdist : ‖g (e (cell K h s (X n))) - W n‖ < ρ := by
        have hr := hrep s (X n) (fun i => le_of_not_gt (fun hi => ht ⟨i, hi⟩))
        have hsq : ‖g (e (cell K h s (X n))) - W n‖ ^ 2 < ρ ^ 2 := by
          rw [← norm_sub_rev, EuclideanSpace.real_norm_sq_eq]
          simpa [g, X, GridTestsSpec.squaredLength] using hr
        exact (sq_lt_sq₀ (norm_nonneg _) hρ.le).mp hsq
      have heq : S n = T n := by
        have he (l : Fin L) : E l n = if e (cell K h s (X n)) = l then 1 else 0 := by
          have hsource := hwall s (e.symm l) (X n) hst
          change (w s (e.symm l) (turns period (X n)) : ℂ) = _
          rw [hsource]
          by_cases hl : e (cell K h s (X n)) = l
          · simp [show cell K h s (X n) = e.symm l from e.eq_symm_apply.mpr hl]
          · simp [hl, show cell K h s (X n) ≠ e.symm l from
              fun hl' => hl (e.eq_symm_apply.mp hl')]
        simp only [S, he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        exact hgood n (Finset.mem_sdiff.mpr ⟨hn, hb⟩) _ hdist
      simp [heq, ib, it, is, hb, ht, hst]
    refine hm.trans ?_
    simp only [mean_add, mean_scale]
    linarith
  let A : ℕ → Point d := fun n i => W n i - W 1 i
  have hA : IsAdditive A := remainder_additive W hW
  have hdecomp n : z n = turns period (X 1 + A n) := by
    apply congrArg (turns period)
    funext i
    simp [X, A]
  have hphase (l : Fin L) :
      ∃ (a : Fin B → ℂ) (u : Fin B → Phase),
        (∀ j, ‖a j‖ ≤ B ∧ IsMultiplicative (u j)) ∧
        ∀ n, ‖E l n - ∑ j, a j * (u j n : ℂ)‖ < δ := by
    obtain ⟨a, u, hau, he⟩ := GridTests.phaseSums d B period (w s (e.symm l)) δ
      (freq s (e.symm l)) (coeff s (e.symm l)) (hF s (e.symm l)) (X 1) A hA
    refine ⟨a, u, fun j => ⟨(hau j).1.trans_le (hc _ _ _), (hau j).2.1⟩, fun n => ?_⟩
    simpa only [E, hdecomp n] using he n
  choose a u hau hU using hphase
  let U l n := ∑ j : Fin B, a l j * (u l j n : ℂ)
  let c' (i : ι) := a i.1 i.2.1 * c i.1 i.2.2
  let v' (i : ι) : Phase := fun n => u i.1 i.2.1 n * v i.2.2 n
  apply prefixApprox_index T (10 * ε) c' v'
  · intro i
    rw [norm_mul]
    calc
      _ ≤ (B : ℝ) * H := mul_le_mul ((hau _ _).1) (hcoeff _ _) (norm_nonneg _) (by positivity)
      _ ≤ (Fintype.card ι : ℝ) := by
        have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
        simp only [ι, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        exact le_mul_of_one_le_left (by positivity) hL'
  · intro i
    obtain ⟨hu1, hum⟩ := (hau i.1 i.2.1).2
    obtain ⟨hv1, hvm⟩ := hv i.2.2
    refine ⟨by simp [v', hu1, hv1], fun b c hb hc hbc => ?_⟩
    simp only [v', hum b c hb hc hbc, hvm b c hb hc hbc]
    ac_rfl
  · have hexp n : (∑ i, c' i * (v' i n : ℂ)) = ∑ l : Fin L, U l n * G l n := by
      simp only [ι, Fintype.sum_prod_type, c', v', Circle.coe_mul, U, G, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [hexp]
    have hpoint (n : ℕ) : ‖S n - ∑ l : Fin L, U l n * G l n‖ ≤
         ∑ l : Fin L, (‖Vtab l n - G l n‖ + δ) := by
      change ‖(∑ l : Fin L, E l n * Vtab l n) - ∑ l : Fin L, U l n * G l n‖ ≤ _
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [show E l n * Vtab l n - U l n * G l n =
        E l n * (Vtab l n - G l n) + (E l n - U l n) * G l n by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hE l n))
        ((mul_le_of_le_one_right (norm_nonneg _) (hG l n)).trans (hU l n).le)
    calc
      _ ≤ prefixAverage N (fun n => ‖T n - S n‖ +
          ∑ l : Fin L, (‖Vtab l n - G l n‖ + δ)) :=
        mean_mono (fun n _ => (norm_sub_le_norm_sub_add_norm_sub (T n) (S n) _).trans
          (add_le_add_right (hpoint n) _))
      _ ≤ 10 * ε := by
        rw [mean_add, mean_sum]
        have herr : (∑ l : Fin L, prefixAverage N (fun n => ‖Vtab l n - G l n‖ + δ)) ≤
            (L : ℝ) * (δ + δ) := by
          calc
            _ ≤ ∑ _l : Fin L, (δ + δ) := by
              apply Finset.sum_le_sum
              intro l _
              rw [mean_add, mean_const hN]
              exact add_le_add_left (hGerr l) δ
            _ = _ := by simp; ring
        have hδL : (L : ℝ) * (δ + δ) = 2 * ε := by
          dsimp [δ]
          field_simp
          norm_num
        linarith


private theorem uniform_comparison (hPoly : polyStabilityStatement) (m D : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ C N₀ : ℕ, ∀ N ≥ N₀, ∀ (A : ℕ → Row m) (p : MvPolynomial (Fin m) ℝ),
      IsAdditive A → p.totalDegree ≤ D → ∀ test : Bool,
      PrefixApprox N C (fun n => comparison test (value p (A n))) (10 * ε) := by
  classical
  obtain ⟨y, α, β, ηmin, M, V, ρ, N₀, w, Cf, Cg, _, _, _, _, hM, hV, hρ, hN₀,
    _, _, _, hnorm⟩ := hPoly m D ε hε hε'
  have hg (d : Fin (m + 2)) := grid_approximation m D d V (2 * M) ρ ε hV.le
    (by positivity) hρ hε
  choose C hC using hg
  refine ⟨Finset.univ.sup C, N₀, fun N hN A p hA hp test => ?_⟩
  have hNpos : 0 < N := by omega
  let A' := replaceLargePowers y A
  obtain ⟨hA', _, hrep, data, J, _, _, _, _, he, hpol⟩ := hnorm N hN A hA
  let E := data.exceptions
  let S := data.markSupport
  let Q := E ∪ S
  let Y n := matrixMul data.B (primeContribution (primePool N α E) data.coordinates.labels n)
  let r := CoreSpec.primePart E
  let W := data.rows.remainder N
  let wmark := data.rows.mark N
  let center := data.rows.center N
  let testRow n := comparison test (value p (A n))
  have hQsub : Q ⊆ N.primesLE := Finset.union_subset data.exceptions_subset data.markSupport_subset
  have hQ : IsPrimeSet Q := fun z hz => (Nat.mem_primesLE.mp (hQsub hz)).2
  have hEQ : E ⊆ Q := Finset.subset_union_left
  have hSQ : S ⊆ Q := Finset.subset_union_right
  have hmass : (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ 2 * M := by
    have hsum : bandMass Q + bandMass (E ∩ S) = bandMass E + bandMass S := by
      exact Finset.sum_union_inter
    have hnon : 0 ≤ bandMass (E ∩ S) := by unfold bandMass; positivity
    have hb : bandMass Q ≤ 2 * M := by linarith [data.mass_bound, data.mark_mass]
    simpa [bandMass, one_div] using hb
  let d : Fin (m + 2) := ⟨data.d, Nat.lt_succ_of_le data.dim_le⟩
  have hh := hpol (0 : Row m) (p.map Complex.ofRealHom) ((complex_degree p).trans_le hp)
  obtain ⟨_, q, _, _, hqe, _, bad', hbad', hcard', hstab, _⟩ := hh
  have hqe' r v : WideAnnulusSpec.evaluate (q r) v =
      WideAnnulusSpec.evaluate (p.map Complex.ofRealHom) (J v + A' r) := by
    simpa only [inner_zero_left, Real.exp_zero, Complex.ofReal_one, one_mul] using hqe r v
  let bad₀ := (Icc 1 N).filter fun n => A' n ≠ A n
  let bad := bad₀ ∪ bad'
  have hbad : bad ⊆ Icc 1 N := Finset.union_subset (Finset.filter_subset _ _) hbad'
  have hcard : (bad.card : ℝ) ≤ 2 * ε * N := by
    have hb : (bad.card : ℝ) ≤ (bad₀.card : ℝ) + (bad'.card : ℝ) := by
      exact_mod_cast Finset.card_union_le bad₀ bad'
    change (bad₀.card : ℝ) ≤ ε * N at hrep
    linarith
  let mark (p k : ℕ) : Row m :=
    J ((k : ℝ) • wmark p) + if p ∈ E then A' (p ^ k) else 0
  let base (w : Row data.d) : Row m := J (center + w)
  let labels (b : MarkTables.Label N Q) := mark b.val.1 b.val.2
  have hzero (p : ℕ) (_ : p ∈ Q) : mark p 0 = 0 := by
    simp [mark, additive_one A' hA']
  have htable (n : ℕ) (hn : n ∈ Icc 1 N) (w : Row data.d) :
      roundedTable p test (fun _ : Fin 1 => base w) labels 0 n =
      comparison test (value p (J (Y n + (w - W n)) + A' (r n))) := by
    unfold roundedTable
    congr 2
    change base w + (∑ i : Fin (MarkTables.active N Q n).card,
      mark (MarkTables.ordered rfl i).val.1 (MarkTables.ordered rfl i).val.2) = _
    rw [sum_active hQ hn mark hzero]
    have hmp : (∑ p ∈ Q, if p ∈ E then A' (p ^ primeExponent p n) else 0) =
        A' (r n) := by
      have hr : A' (r n) = ∑ p ∈ Q, if p ∈ E ∧ 0 < primeExponent p n then
          A' (p ^ primeExponent p n) else 0 := replace_primePart hQ hEQ A
      rw [hr]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hk : 0 < primeExponent p n
      · simp [hk]
      · simp [show primeExponent p n = 0 by omega, additive_one A' hA']
    have hms := sum_marks (n := n) Q S data.markSupport_subset hSQ wmark data.mark_supported
    simp only [base, mark, Finset.sum_add_distrib, hmp, ← map_sum, ← hms]
    rw [← add_assoc, ← map_add]
    have hd := data.decomposition n hn
    change Y n = center + (∑ p ∈ N.primesLE, (primeExponent p n : ℝ) • wmark p) + W n at hd
    rw [hd]
    congr 2; abel
  apply prefixApprox_widen (M := C d) (Finset.le_sup (Finset.mem_univ d))
  apply hC d N hNpos Q hQ hmass p hp test base labels W data.remainder_translated
    data.moment testRow (fun n => comparison_bound test _) bad hbad hcard
  intro n hn w hw
  obtain ⟨hn, hnb⟩ := Finset.mem_sdiff.mp hn
  have hn₀ : A' n = A n := by
    by_contra hne
    exact hnb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hne⟩))
  have hn' : n ∈ Icc 1 N \ bad' :=
    Finset.mem_sdiff.mpr ⟨hn, fun hb => hnb (Finset.mem_union_right _ hb)⟩
  rw [htable n hn w, row_comparison_stability test p J (A' (r n)) (q (r n))
    (Y n) (w - W n) ρ hρ hw (hqe' _) (hstab n hn' _ hw.le)]
  change comparison test (value p (J (Y n) + A' (r n))) =
      comparison test (value p (A n))
  rw [← he n hn]
  exact congrArg (comparison test ∘ value p) hn₀

theorem movingComparisons_conditional (hPoly : polyStabilityStatement) :
    movingComparisonsStatement := by
  intro N hN m D A P hA hP test
  let T j n := comparison test (value (P j) (A j n))
  change IsPhaseApproximable N T ∧ InPhaseApproximationClass N hN T
  have hPA : IsPhaseApproximable N T := by
    refine ⟨⟨1, fun j n _ => comparison_bound test _⟩, fun ε hε => ?_⟩
    let δ := min (ε / 20) (1 / 8)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    obtain ⟨C, N₀, h⟩ := uniform_comparison hPoly m D δ hδ
      ((min_le_right _ _).trans_lt (by norm_num))
    have hp (j : ℕ) : ∃ (c : Fin C → ℂ) (v : Fin C → Phase),
        (∀ i, ‖c i‖ ≤ (C : ℝ)) ∧ (∀ i, IsMultiplicative (v i)) ∧
        (N₀ ≤ N j → prefixAverage (N j) (fun n => ‖T j n - ∑ i, c i * (v i n : ℂ)‖) ≤ 10 * δ) := by
      by_cases hj : N₀ ≤ N j
      · obtain ⟨c, v, hc, hv, herr⟩ := h (N j) hj (A j) (P j) (hA j) (hP j) test
        exact ⟨c, v, hc, hv, fun _ => herr⟩
      · exact ⟨fun _ => 0, fun _ _ => 1, by simp, fun _ => ⟨rfl, fun _ _ _ _ _ => by simp⟩,
          fun hh => (hj hh).elim⟩
    choose c v hc hv herr using hp
    refine ⟨C, c, v, hc, hv, ?_⟩
    have hev := hN.2.eventually (eventually_ge_atTop N₀)
    have hle := limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (fun j =>
        show 0 ≤ prefixAverage (N j) (fun n => ‖T j n - ∑ i, c j i * (v j i n : ℂ)‖)
        from by unfold prefixAverage CoreSpec.prefixAverage; positivity))
      (hev.mono fun j hj => herr j hj)
    exact hle.trans_lt (by have : δ ≤ ε / 20 := min_le_left _ _; linarith)
  exact ⟨hPA, binary_class N hN T (fun j n => comparison_range test _) hPA⟩

theorem movingBooleanTests_conditional (hPoly : polyStabilityStatement) :
    movingBooleanTestsStatement := by
  classical
  intro N hN m D k A P hA hP rule
  let bits (j n : ℕ) (i : Fin k × Bool) :=
    positiveSign (if i.2 then value (P i.1 j) (A j n) else -value (P i.1 j) (A j n))
  have hbits (i : Fin k × Bool) :
      IsPhaseApproximable N (fun j n => if bits j n i then 1 else 0) := by
    let p (j : ℕ) := if i.2 then P i.1 j else -P i.1 j
    have hp (j : ℕ) : (p j).totalDegree ≤ D := by
      cases hi : i.2 <;> simpa [p, hi, totalDegree_neg] using hP i.1 j
    have h := (movingComparisons_conditional hPoly N hN m D A p hA hp true).1
    convert h using 1
    funext j n
    cases hi : i.2 <;> simp [bits, p, hi, positiveSign, positiveIndicator, value]
  let decode (b : Fin k × Bool → Bool) : Bool := rule (fun i => (b (i, false), b (i, true)))
  let T j n := if rule (fun i => threeWaySign (value (P i j) (A j n))) then (1 : ℂ) else 0
  have h : IsPhaseApproximable N T := by
    convert binary_rule N hN bits hbits decode using 1
    funext j n
    simp only [T, decode, bits, threeWaySign, Bool.false_eq_true, ite_false, ite_true]
    split <;> simp_all
  exact ⟨h, binary_class N hN T (fun j n => by dsimp [T]; split <;> simp) h⟩

end

end ArithmeticShiftLaws.MovingTests

theorem _root_.«ArithmeticShiftLaws».«MovingTests».«movingBooleanTests» : _root_.«ArithmeticShiftLaws».«MovingTestsSpec».«movingBooleanTestsStatement» :=
  @_root_.«ArithmeticShiftLaws».«MovingTests».«movingBooleanTests_conditional» (@_root_.«ArithmeticShiftLaws».«PolyStability».«polyStability»)
theorem _root_.«ArithmeticShiftLaws».«MovingTests».«movingComparisons» : _root_.«ArithmeticShiftLaws».«MovingTestsSpec».«movingComparisonsStatement» :=
  @_root_.«ArithmeticShiftLaws».«MovingTests».«movingComparisons_conditional» (@_root_.«ArithmeticShiftLaws».«PolyStability».«polyStability»)
