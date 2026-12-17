import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Inadmissible
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.APhaseEstimates
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WeightedExclusion
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace ArithmeticShiftLaws

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

open private large_prefix prefix_norm_le delta_extend from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WeightedExclusion

private theorem twist_add (r s : ℝ) : twist (r + s) = twist r * twist s := by
  apply ShiftLimits.Phase.ext
  intro n
  change Circle.exp ((r + s) * Real.log (n : ℝ)) =
    Circle.exp (r * Real.log (n : ℝ)) * Circle.exp (s * Real.log (n : ℝ))
  rw [add_mul, Circle.exp_add]

private theorem untwist_phase (g : CompletePhase) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (r s : ℝ) (M : ℕ) :
    primeDistance M (fun n => (g * twist s) n) (fun n => (characterStar χ * twist r) n) =
      primeDistance M (fun n => g n) (fun n => (characterStar χ * twist (r - s)) n) := by
  unfold primeDistance CharacterPhaseSpec.primeDistance
  apply Finset.sum_congr rfl
  intro p _
  have hr : twist r = twist (r - s) * twist s := by rw [← twist_add, sub_add_cancel]
  have he : ((characterStar χ * twist r) p : ℂ) =
      ((characterStar χ * twist (r-s)) p : ℂ) * (twist s p : ℂ) := by
    rw [hr, ← mul_assoc]
    simp only [ShiftLimits.Phase.mul_eval, Circle.coe_mul]
  change ‖((g * twist s) p : ℂ) - ((characterStar χ * twist r) p : ℂ)‖ ^ 2 / (p : ℝ) =
    ‖(g p : ℂ) - ((characterStar χ * twist (r - s)) p : ℂ)‖ ^ 2 / (p : ℝ)
  rw [he]
  change ‖(g p : ℂ) * (twist s p : ℂ) -
    ((characterStar χ * twist (r - s)) p : ℂ) * (twist s p : ℂ)‖ ^ 2 / (p : ℝ) = _
  rw [← sub_mul, norm_mul, Circle.norm_coe, mul_one]

/-- Continuous position weights reduce to a large correlation on a positive prefix. -/
private theorem weightedInadmissible {I : Type*} (N : ℕ → ℕ+)
    (f : ℕ → I → CompletePhase) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hInv : PhaseInverseEstimate) (hStable : StabilizedComparisonTests N f)
    {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h) (a : Fin k → CharacterExponent I)
    (i : Fin k) (hi : a i ∉ admissibleExponents N f)
    (s : ℕ → Fin k → ℝ) (L : ℝ) (e : ℕ) (hL : 0 ≤ L)
    (hs : ∀ j, |s j i| ≤ L * ((N j : ℕ) : ℝ) ^ e)
    (d : ℕ+) (ψ : ℤ → ℂ) (hψ : Function.Periodic ψ ((d : ℕ) : ℤ))
    (hb : ∀ n, ‖ψ n‖ ≤ 1) (W : ℝ → ℂ) (hW : ContinuousOn W (Icc 0 1)) :
    Tendsto (fun j => CoreSpec.prefixAverage (N j : ℕ) fun n =>
      W ((n : ℝ) / (N j : ℕ)) *
        (ψ (n : ℤ) * ∏ l, (((characterMonomial (f j) (a l) * twist (s j l)).circleExtend
          ((n : ℤ) + h l)) : ℂ))) atTop (𝓝 0) := by
  classical
  let g (j : ℕ) (l : Fin k) := characterMonomial (f j) (a l) * twist (s j l)
  let b (j n : ℕ) : ℂ := ψ (n : ℤ) * ∏ l, ((g j l).circleExtend ((n : ℤ) + h l) : ℂ)
  have hb' (j n : ℕ) : ‖b j n‖ ≤ 1 := by
    simpa [b, norm_mul, norm_prod, Circle.norm_coe] using hb (n : ℤ)
  have hI (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp [Nat.succ_le_iff]
  change Tendsto (fun j => CoreSpec.prefixAverage (N j : ℕ)
    fun n => W ((n : ℝ) / (N j : ℕ)) * b j n) atTop (𝓝 0)
  by_contra hlim
  rw [Metric.tendsto_nhds] at hlim
  push Not at hlim
  obtain ⟨δ, hδ, hlarge⟩ := hlim
  obtain ⟨ε, hε, hprefix⟩ := large_prefix W hW hδ
  obtain ⟨A, N₀, hA, htest⟩ := hInv k h d ε (by have := i.isLt; omega) hh hε
  obtain ⟨C, hC⟩ := exists_nat_ge (A + L + 4 / ε)
  let D := max 1 (max C (max (max 2 k) e))
  have hD : 1 ≤ D := le_max_left _ _
  have hDC : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDe : e ≤ D := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hDk : max 2 k ≤ D := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hCD : A + L + 4 / ε ≤ (D : ℝ) := hC.trans (Nat.cast_le.mpr hDC)
  have hD_A : A ≤ (D : ℝ) := by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 4) hε.le]
  have hD_AL : A + L ≤ (D : ℝ) := by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 4) hε.le]
  have hfail : ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N j) (characterMonomial (f j) (a i)) D := by
    rcases hStable (a i) D hD with hyes | hno
    · exact (hi ⟨D, hD, hyes⟩).elim
    · exact hno
  have hevent : ∀ᶠ j in atTop, (N₀ : ℝ) / ε ≤ ((N j : ℕ) : ℝ) :=
    tendsto_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN) _
  have hfreq := hlarge.and_eventually (hfail.and hevent)
  obtain ⟨j, hj, hjfail, hjN⟩ := hfreq.exists
  let n := (N j : ℕ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (N j).pos
  rw [dist_zero_right, CoreSpec.prefixAverage, hI] at hj
  obtain ⟨M, hMn, hbig⟩ := hprefix n (N j).pos (b j) (hb' j) hj
  have hlower := hbig.trans (prefix_norm_le (b j) (hb' j) M)
  have hMR := (mul_pos hε hn).trans_le hlower
  let m : ℕ+ := ⟨M, by exact_mod_cast hMR⟩
  have hm₀ : N₀ ≤ M := by
    have hh₀ := (div_le_iff₀ hε).mp hjN
    exact_mod_cast (hh₀.trans (by simpa [n, mul_comm] using hlower) : (N₀ : ℝ) ≤ M)
  have hcorr : ε ≤ ‖weightedPhaseCorrelation M ψ h (g j)‖ := by
    change ε ≤ ‖CoreSpec.prefixAverage M (b j)‖
    rw [CoreSpec.prefixAverage, hI, norm_div, Complex.norm_natCast, le_div_iff₀ hMR]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMn) hε.le).trans hbig
  obtain ⟨q, χ, r, hq, hr, hdist⟩ := htest m ψ (g j) hm₀ hψ hb hcorr i
  apply hjfail
  refine ⟨hD, q, χ, r - s j i, Nat.cast_le.mp (hq.trans hD_A), ?_, ?_⟩
  · have ho : 1 ≤ (n : ℝ) := by exact_mod_cast (N j).pos
    have hpow : (M : ℝ) ^ max 2 k ≤ (n : ℝ) ^ D :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hMn) _).trans
        (pow_le_pow_right₀ ho hDk)
    have hpow' : (n : ℝ) ^ e ≤ (n : ℝ) ^ D := pow_le_pow_right₀ ho hDe
    calc
      |r - s j i| ≤ |r| + |s j i| := abs_sub _ _
      _ ≤ A * (M : ℝ) ^ max 2 k + L * (n : ℝ) ^ e := add_le_add hr (hs j)
      _ ≤ (A + L) * (n : ℝ) ^ D := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hpow hA.le)
          (mul_le_mul_of_nonneg_left hpow' hL)
      _ ≤ (D : ℝ) * (n : ℝ) ^ D := mul_le_mul_of_nonneg_right hD_AL (by positivity)
  · have hratio : (n : ℝ) / M ≤ 1 / ε := by
      apply (div_le_iff₀ hMR).mpr
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hε).mpr (by simpa [mul_comm] using hlower)
    have hdist' :
        primeDistance M (fun p => characterMonomial (f j) (a i) p)
          (fun p => (characterStar χ * twist (r - s j i)) p) ≤ A := by
      rw [← untwist_phase (characterMonomial (f j) (a i)) χ r (s j i)]
      exact hdist
    calc
      _ ≤ primeDistance M (fun p => characterMonomial (f j) (a i) p)
          (fun p => (characterStar χ * twist (r - s j i)) p) + 4 * ((n : ℝ) / M) :=
        delta_extend hMn m.pos _ _
      _ ≤ A + 4 * (1 / ε) := add_le_add hdist' (mul_le_mul_of_nonneg_left hratio (by norm_num))
      _ ≤ (D : ℝ) := by
        rw [mul_one_div]
        linarith

open InadmissibleSpec

private abbrev FrequencyExponent (J : Type*) := ℤ →₀ (J →₀ ℤ)

private def frequencyMonomial {J : Type*} (b : FrequencyExponent J)
    (T : ℤ → J → Circle) : Circle :=
  b.prod fun h z => characterMonomial (T h) z

private theorem continuous_character {X I : Type*} [TopologicalSpace X] (x : X → I → Circle)
    (hx : ∀ i, Continuous (fun p => x p i)) (a : CharacterExponent I) :
    Continuous (fun p => characterMonomial (x p) a) :=
  continuous_finsetProd _ fun i _ => (hx i).zpow _

private theorem continuous_moment {I J : Type*} {k : ℕ} (h : Fin k → ℤ)
    (a : Fin k → CharacterExponent I) : Continuous (moment (J := J) h a) :=
  continuous_finsetProd _ fun i _ => continuous_subtype_val.comp (continuous_character _ (fun l =>
    (continuous_apply l).comp (continuous_fst.comp
      ((continuous_apply (h i)).comp continuous_snd.snd))) (a i))

private theorem norm_moment {I J : Type*} {k : ℕ} (h : Fin k → ℤ)
    (a : Fin k → CharacterExponent I) (x : JointPoint I J) : ‖moment h a x‖ = 1 := by
  simp [moment, norm_prod]

private def PolynomialBound (N : ℕ → ℕ+) (v : ℕ → ℝ) : Prop :=
  ∃ (L : ℝ) (e : ℕ), 0 ≤ L ∧ ∀ j, |v j| ≤ L * ((N j : ℕ) : ℝ) ^ e

private theorem polynomialBound_of_growth {J : Type*} {N : ℕ → ℕ+} {t : ℕ → J → ℝ}
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t) (l : J) :
    PolynomialBound N (fun j => t j l) := by
  obtain ⟨C, hC, ht⟩ := ht l
  obtain ⟨e, he⟩ := exists_nat_ge C
  refine ⟨C, e, by linarith, fun j => (ht j).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (N j).pos) he

private theorem PolynomialBound.add {N : ℕ → ℕ+} {u v : ℕ → ℝ}
    (hu : PolynomialBound N u) (hv : PolynomialBound N v) :
    PolynomialBound N (fun j => u j + v j) := by
  obtain ⟨C, a, hC, hu⟩ := hu
  obtain ⟨D, b, hD, hv⟩ := hv
  refine ⟨C + D, max a b, add_nonneg hC hD, fun j => ?_⟩
  have hx : 1 ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
  refine (abs_add_le _ _).trans ((add_le_add (hu j) (hv j)).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left _ _)) hC)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right _ _)) hD)

private theorem polynomialBound_sum {J : Type*} {N : ℕ → ℕ+} {t : ℕ → J → ℝ}
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t) (z : J →₀ ℤ) :
    PolynomialBound N (fun j => z.sum fun l m => (m : ℝ) * t j l) := by
  classical
  change PolynomialBound N (fun j => ∑ l ∈ z.support, (z l : ℝ) * t j l)
  generalize z.support = H
  induction H using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, fun j => by simp⟩
  | @insert l H hl ih =>
    simp only [Finset.sum_insert hl]
    obtain ⟨C, e, hC, hCe⟩ := polynomialBound_of_growth ht l
    have hs : PolynomialBound N (fun j => (z l : ℝ) * t j l) :=
      ⟨|↑(z l)| * C, e, mul_nonneg (abs_nonneg _) hC, fun j => by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCe j) (abs_nonneg _)⟩
    exact hs.add ih

private theorem signed_frequency {J : Type*} (t : J → ℝ) (z : J →₀ ℤ) (n : ℤ) :
    characterMonomial (fun l => BackgroundSpec.frequencyPhase (t l) n) z =
      (twist (z.sum fun l m => (m : ℝ) * t l)).circleExtend n := by
  classical
  by_cases hn : 0 < n
  · have hn' : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
    change (∏ l ∈ z.support, BackgroundSpec.frequencyPhase (t l) n ^ z l) =
      Circle.exp ((∑ l ∈ z.support, (z l : ℝ) * t l) * Real.log (n.toNat : ℝ))
    rw [hn', Finset.sum_mul]
    simp only [BackgroundSpec.frequencyPhase, ite_eq_left hn, ← Circle.exp_zsmul, zsmul_eq_mul,
      mul_assoc]
    exact (congrArg Additive.toMul (map_sum Circle.expHom _ _)).symm
  · have hz : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    simp [characterMonomial, CharacterDataSpec.characterMonomial, Finsupp.prod,
      BackgroundSpec.frequencyPhase, hn, ShiftLimits.Phase.circleExtend, hz]

private theorem continuous_frequencyMonomial {J : Type*} (b : FrequencyExponent J) :
    Continuous (frequencyMonomial b) :=
  continuous_finsetProd _ fun h _ =>
    continuous_character _ (fun l => (continuous_apply l).comp (continuous_apply h)) (b h)

/-- Combine the phase character and every retained frequency at each distinct shift
before invoking the periodic weighted estimate. -/
private theorem groupedCancellation {I J : Type*} (N : ℕ → ℕ+)
    (f : ℕ → I → CompletePhase) (t : ℕ → J → ℝ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hInv : PhaseInverseEstimate) (hStable : StabilizedComparisonTests N f)
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t)
    {k : ℕ} (h : Fin k → ℤ) (hh : Function.Injective h) (a : Fin k → CharacterExponent I)
    (i : Fin k) (hi : a i ∉ admissibleExponents N f) (b : FrequencyExponent J)
    (d : ℕ+) (ψ : ℤ → ℂ) (hψ : Function.Periodic ψ ((d : ℕ) : ℤ))
    (hb : ∀ n, ‖ψ n‖ ≤ 1) (W : ℝ → ℂ) (hW : ContinuousOn W (Icc 0 1)) :
    Tendsto (fun j => CoreSpec.prefixAverage (N j : ℕ) fun n =>
      W ((n : ℝ) / (N j : ℕ)) * (ψ n *
        (moment h a ((n : OrdinaryV89.ProfiniteInt), (n : ℝ) / (N j : ℕ),
          ShiftLimits.ProcessSpec.shiftedRow (jointRow (f j) (t j)) n) *
        (frequencyMonomial b (fun u l => BackgroundSpec.frequencyPhase (t j l) ((n : ℤ) + u)) : ℂ))))
      atTop (𝓝 0) := by
  classical
  let H := Finset.univ.image h ∪ b.support
  let a' (u : ℤ) : CharacterExponent I := if hu : u ∈ range h then a hu.choose else 0
  have ha' (l : Fin k) : a' (h l) = a l := by
    unfold a'
    rw [dite_eq_left (mem_range_self l)]
    exact congrArg a (hh (mem_range_self l).choose_spec)
  let e := H.equivFin.symm
  let h' (v : Fin H.card) := (e v).val
  let i' := e.symm ⟨h i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have he' : h' i' = h i := congrArg Subtype.val (e.apply_symm_apply _)
  let s (j : ℕ) (u : ℤ) := (b u).sum fun l m => (m : ℝ) * t j l
  obtain ⟨C, E, hC, hCE⟩ := polynomialBound_sum ht (b (h' i'))
  have hc := weightedInadmissible N f hN hInv hStable h'
    (Subtype.val_injective.comp e.injective) (a' ∘ h') i'
    (by simpa [Function.comp_apply, he', ha'] using hi)
    (fun j l => s j (h' l)) C E hC hCE d ψ hψ hb W hW
  refine hc.congr (fun j => ?_)
  apply congrArg (fun z : ℂ => z / ((N j : ℕ) : ℂ))
  apply Finset.sum_congr rfl
  intro n _
  apply congrArg (fun z : ℂ => W ((n : ℝ) / (N j : ℕ)) * (ψ n * z))
  let F (u : ℤ) := ((characterMonomial (f j) (a' u)).circleExtend ((n : ℤ) + u) : ℂ)
  let T (u : ℤ) := ((twist (s j u)).circleExtend ((n : ℤ) + u) : ℂ)
  have hF : moment h a ((n : OrdinaryV89.ProfiniteInt), (n : ℝ) / (N j : ℕ),
      ShiftLimits.ProcessSpec.shiftedRow (jointRow (f j) (t j)) n) = ∏ u ∈ H, F u := by
    rw [← Finset.prod_subset (Finset.subset_union_left (s₂ := b.support))]
    · rw [Finset.prod_image (fun l _ v _ huv => hh huv)]
      unfold moment
      apply Finset.prod_congr rfl
      intro v _
      simp only [F, ha', ShiftLimits.Phase.circleExtend, ShiftLimits.ProcessSpec.shiftedRow, jointRow]
      exact congrArg Circle.coeHom (characterMonomial_eval (f j) (a v) _).symm
    · intro u _ hu
      have hu' : u ∉ range h := by simpa using hu
      have hzero : a' u = 0 := dite_eq_right hu'
      unfold F
      rw [hzero, show characterMonomial (f j) 0 = 1 from characterMonomial_zero (f j)]
      exact Circle.coe_one
  have hT : ((frequencyMonomial b (fun u l => BackgroundSpec.frequencyPhase (t j l)
      ((n : ℤ) + u)) : Circle) : ℂ) = ∏ u ∈ H, T u := by
    rw [← Finset.prod_subset (Finset.subset_union_right (s₁ := Finset.univ.image h))]
    · simp only [frequencyMonomial, Finsupp.prod, signed_frequency, T, s]
      exact map_prod Circle.coeHom _ _
    · intro u _ hu
      have hu' := Finsupp.notMem_support_iff.mp hu
      change ((twist (s j u)).circleExtend ((n : ℤ) + u) : ℂ) = 1
      dsimp [s]
      rw [hu', Finsupp.sum_zero_index]
      change (Circle.exp (0 * Real.log ((((n : ℤ) + u).toNat : ℕ) : ℝ)) : ℂ) = 1
      simp
  rw [hF, hT, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort (s := H)]
  refine Fintype.prod_equiv e _ _ fun l => ?_
  change (((characterMonomial (f j) (a' (h' l)) * twist (s j (h' l))).circleExtend
      ((n : ℤ) + h' l)) : ℂ) = F (h' l) * T (h' l)
  simp only [F, T, ShiftLimits.Phase.circleExtend, ShiftLimits.Phase.mul_eval, Circle.coe_mul]

private abbrev CompactBackground (J : Type*) :=
  OrdinaryV89.ProfiniteInt × unitInterval × (ℤ → J → Circle)

private abbrev CompactJoint (I J : Type*) :=
  OrdinaryV89.ProfiniteInt × unitInterval × (ℤ → (I → Circle) × (J → Circle))

private def clamped {I J : Type*} (x : JointPoint I J) : CompactJoint I J :=
  (x.1, Set.projIcc 0 1 (by norm_num) x.2.1, x.2.2)

private theorem continuous_clamped {I J : Type*} : Continuous (@clamped I J) :=
  continuous_fst.prodMk ((continuous_projIcc.comp continuous_snd.fst).prodMk continuous_snd.snd)

private def unclamped {I J : Type*} (x : CompactJoint I J) : JointPoint I J :=
  (x.1, x.2.1.val, x.2.2)

private theorem continuous_unclamped {I J : Type*} : Continuous (@unclamped I J) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk continuous_snd.snd)

private def compactBackground {I J : Type*} (x : CompactJoint I J) : CompactBackground J :=
  (x.1, x.2.1, fun h => (x.2.2 h).2)

private theorem continuous_compactBackground {I J : Type*} :
    Continuous (@compactBackground I J) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_pi fun h => continuous_snd.comp ((continuous_apply h).comp continuous_snd.snd)))

private structure PeriodicResidueWeight where
  weight : C(OrdinaryV89.ProfiniteInt, ℂ)
  period : ℕ+
  periodic : Function.Periodic (fun n : ℤ => weight (n : OrdinaryV89.ProfiniteInt)) ((period : ℕ) : ℤ)
  norm_le_one : ∀ z, ‖weight z‖ ≤ 1

private def backgroundTest {J : Type*} (w : PeriodicResidueWeight) (W : C(unitInterval, ℂ))
    (b : FrequencyExponent J) : C(CompactBackground J, ℂ) :=
  ⟨fun x => W x.2.1 * (w.weight x.1 * (frequencyMonomial b x.2.2 : ℂ)),
    (W.continuous.comp continuous_snd.fst).mul ((w.weight.continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_frequencyMonomial b).comp continuous_snd.snd)))⟩

open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

set_option synthInstance.maxSize 256 in
private theorem integral_test_zero {I J : Type*} [Countable I] [Countable J] (N : ℕ → ℕ+)
    (f : ℕ → I → CompletePhase) (t : ℕ → J → ℝ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hInv : PhaseInverseEstimate)
    (hStable : StabilizedComparisonTests N f)
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t)
    (μ : ProbabilityMeasure (JointPoint I J))
    (hμ : Tendsto (fun j => ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
      (jointRow (f j) (t j)) (N j)) atTop (𝓝 μ))
    {k : ℕ} (h : Fin k → ℤ) (a : Fin k → CharacterExponent I)
    (hh : Function.Injective h) (i : Fin k) (hi : a i ∉ admissibleExponents N f)
    (w : PeriodicResidueWeight) (W : C(unitInterval, ℂ)) (b : FrequencyExponent J) :
    ∫ x, (moment h a (unclamped x)) * backgroundTest w W b (compactBackground x)
        ∂((μ.map clamped : ProbabilityMeasure (CompactJoint I J)) : Measure _) = 0 := by
  let empirical (j : ℕ) := ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
    (jointRow (f j) (t j)) (N j)
  have hcl : Tendsto (fun j => (empirical j).map clamped) atTop (𝓝 (μ.map clamped)) :=
    (ProbabilityMeasure.continuous_map (f := clamped) continuous_clamped).continuousAt.tendsto.comp hμ
  let G : C(CompactJoint I J, ℂ) :=
    ⟨_, ((continuous_moment h a).comp continuous_unclamped).mul
      ((backgroundTest w W b).continuous.comp continuous_compactBackground)⟩
  have htest := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hcl
    (BoundedContinuousFunction.mkOfCompact G)
  let W' (x : ℝ) := W (Set.projIcc 0 1 (by norm_num) x)
  have hW' : Continuous W' := W.continuous.comp continuous_projIcc
  have hc := groupedCancellation N f t hN hInv hStable ht h hh a i hi b w.period _
    w.periodic (fun n => w.norm_le_one n) W' hW'.continuousOn
  apply tendsto_nhds_unique htest
  refine hc.congr (fun j => ?_)
  change _ = ∫ x, G x ∂(((empirical j).map clamped : ProbabilityMeasure (CompactJoint I J)) : Measure _)
  rw [ProbabilityMeasure.toMeasure_map, integral_map continuous_clamped.measurable.aemeasurable
    G.continuous.aestronglyMeasurable]
  unfold empirical ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
    (show AEStronglyMeasurable (fun x => G (clamped x)) _ from
      (G.continuous.comp continuous_clamped).aestronglyMeasurable),
    integral_uniformPrefix, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [CoreSpec.prefixAverage, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  change _ = moment h a _ * (W' _ * (w.weight _ * _))
  have hm : moment h a (unclamped (clamped ((n : OrdinaryV89.ProfiniteInt),
      (n : ℝ) / (N j : ℕ), ShiftLimits.ProcessSpec.shiftedRow (jointRow (f j) (t j)) n))) =
      moment h a ((n : OrdinaryV89.ProfiniteInt), (n : ℝ) / (N j : ℕ),
        ShiftLimits.ProcessSpec.shiftedRow (jointRow (f j) (t j)) n) := rfl
  rw [hm]
  simp only [compactBackground, clamped, ShiftLimits.ProcessSpec.shiftedRow, jointRow]
  push_cast
  ring

private theorem frequencyMonomial_zero {J : Type*} (T : ℤ → J → Circle) :
    frequencyMonomial 0 T = 1 := Finsupp.prod_zero_index

private theorem frequencyMonomial_add {J : Type*} (b c : FrequencyExponent J)
    (T : ℤ → J → Circle) :
    frequencyMonomial (b + c) T = frequencyMonomial b T * frequencyMonomial c T :=
  Finsupp.prod_add_index' (fun h => characterMonomial_zero (T h))
    (fun h => characterMonomial_add (T h))

private theorem frequencyMonomial_neg {J : Type*} (b : FrequencyExponent J)
    (T : ℤ → J → Circle) :
    frequencyMonomial (-b) T = (frequencyMonomial b T)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← frequencyMonomial_add, neg_add_cancel, frequencyMonomial_zero]

private def PeriodicResidueWeight.one : PeriodicResidueWeight :=
  ⟨1, 1, fun _ => rfl, by simp⟩

private def PeriodicResidueWeight.mul (w v : PeriodicResidueWeight) : PeriodicResidueWeight :=
  ⟨w.weight * v.weight, w.period * v.period, by
    have hw := w.periodic.nat_mul (v.period : ℕ)
    have hv := v.periodic.nat_mul (w.period : ℕ)
    rw [mul_comm] at hw
    exact (Int.natCast_mul _ _).symm ▸ hw.mul hv,
    fun z => by
      rw [ContinuousMap.mul_apply, norm_mul]
      simpa using mul_le_mul (w.norm_le_one z) (v.norm_le_one z) (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)⟩

private def PeriodicResidueWeight.conj (w : PeriodicResidueWeight) : PeriodicResidueWeight :=
  ⟨star w.weight, w.period, w.periodic.comp star,
    fun z => by simpa only [ContinuousMap.star_apply, norm_star] using w.norm_le_one z⟩

private def PeriodicResidueWeight.indicator (d : ℕ+) (r : ZMod (d : ℕ)) :
    PeriodicResidueWeight := by
  classical
  letI : NeZero (d : ℕ) := ⟨d.ne_zero⟩
  let R := OrdinaryV89.ProfiniteInt.residue (d : ℕ)
  refine ⟨⟨fun z => if R z = r then 1 else 0,
    (continuous_of_discreteTopology (f := fun s : ZMod (d : ℕ) =>
      if s = r then (1 : ℂ) else 0)).comp (OrdinaryV89.ProfiniteInt.continuous_residue _)⟩,
    d, fun n => ?_, fun z => by
      change ‖(if R z = r then (1 : ℂ) else 0)‖ ≤ 1
      split <;> simp⟩
  have hr : R ((n + ((d : ℕ) : ℤ) : ℤ) : OrdinaryV89.ProfiniteInt) =
      R (n : OrdinaryV89.ProfiniteInt) := by
    rw [map_intCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, map_intCast]
  exact congrArg (fun s => if s = r then 1 else 0) hr

private def backgroundTests (J : Type*) : Set C(CompactBackground J, ℂ) :=
  {F | ∃ w W b, F = backgroundTest w W b}

private def backgroundAlgebra (J : Type*) : StarSubalgebra ℂ C(CompactBackground J, ℂ) where
  carrier := Submodule.span ℂ (backgroundTests J)
  add_mem' := Submodule.add_mem _
  algebraMap_mem' c := Submodule.subset_span (by
    refine ⟨PeriodicResidueWeight.one, ContinuousMap.const _ c, 0, ?_⟩
    ext x
    simp [backgroundTest, PeriodicResidueWeight.one, frequencyMonomial_zero])
  mul_mem' := by
    intro f g hf hg
    change f * g ∈ Submodule.span ℂ (backgroundTests J)
    exact LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (Submodule.span ℂ (backgroundTests J)) (backgroundTests J) (backgroundTests J)
      (LinearMap.mul ℂ C(CompactBackground J, ℂ)) (by
      rintro _ ⟨w,W,b,rfl⟩ _ ⟨v,V,c,rfl⟩
      apply Submodule.subset_span
      refine ⟨w.mul v, W * V, b + c, ?_⟩
      ext x
      simp only [backgroundTest, ContinuousMap.coe_mk, ContinuousMap.mul_apply,
        frequencyMonomial_add, Circle.coe_mul, PeriodicResidueWeight.mul]
      simp only [LinearMap.mul_apply', ContinuousMap.mul_apply, ContinuousMap.coe_mk]
      ring) _ _ hf hg
  star_mem' := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,W,b,rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨w.conj, star W, -b, ?_⟩
      ext x
      simp only [ContinuousMap.star_apply, backgroundTest, ContinuousMap.coe_mk,
        star_mul', frequencyMonomial_neg, Circle.coe_inv_eq_conj, PeriodicResidueWeight.conj]
      rfl
    | zero =>
      rw [star_zero]
      exact (Submodule.span ℂ (backgroundTests J)).zero_mem
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

private theorem backgroundAlgebra_separates (J : Type*) :
    (backgroundAlgebra J).SeparatesPoints := by
  classical
  intro x y hxy
  suffices h : ∃ w W b, backgroundTest (J := J) w W b x ≠ backgroundTest w W b y by
    obtain ⟨w,W,b,h⟩ := h
    refine ⟨_, ⟨backgroundTest w W b, ?_, rfl⟩, h⟩
    exact Submodule.subset_span (show backgroundTest w W b ∈ backgroundTests J from ⟨w,W,b,rfl⟩)
  by_cases hz : x.1 = y.1
  · by_cases hu : x.2.1 = y.2.1
    · have ht : x.2.2 ≠ y.2.2 := fun ht => hxy (Prod.ext hz (Prod.ext hu ht))
      obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hj
      refine ⟨PeriodicResidueWeight.one, 1, Finsupp.single j (Finsupp.single l 1), ?_⟩
      simpa [backgroundTest, PeriodicResidueWeight.one, frequencyMonomial,
        characterMonomial, CharacterDataSpec.characterMonomial, Finsupp.prod_single_index,
        characterMonomial_zero] using (not_congr Circle.coe_inj).2 hl
    · let W : C(unitInterval, ℂ) := ⟨fun u => (u.val : ℂ),
        Complex.continuous_ofReal.comp continuous_subtype_val⟩
      refine ⟨PeriodicResidueWeight.one, W, 0, ?_⟩
      simpa [backgroundTest, W, PeriodicResidueWeight.one, frequencyMonomial_zero] using (fun he : x.2.1.val = y.2.1.val => hu (Subtype.ext he))
  · have hres : ∃ d : ℕ+, ∃ r : ZMod (d : ℕ),
        OrdinaryV89.ProfiniteInt.residue (d : ℕ) x.1 = r ∧
          OrdinaryV89.ProfiniteInt.residue (d : ℕ) y.1 ≠ r := by
      by_contra! hn
      apply hz
      apply OrdinaryV89.ProfiniteInt.ext_of_residue
      intro d hd
      exact (hn ⟨d, Nat.pos_of_ne_zero hd.out⟩ _ rfl).symm
    obtain ⟨d,r,hx,hy⟩ := hres
    refine ⟨PeriodicResidueWeight.indicator d r, 1, 0, ?_⟩
    simp [backgroundTest, PeriodicResidueWeight.indicator, hx, hy, frequencyMonomial_zero]

/-- The background tests generate a separating star algebra. Extend cancellation
first to continuous functions and then, in the background L² space, to indicators. -/
private theorem compactSetIntegralZero {I J : Type*} [Countable I] [Countable J]
    (P : ProbabilityMeasure (CompactJoint I J))
    {k : ℕ} (h : Fin k → ℤ) (a : Fin k → CharacterExponent I)
    (htest : ∀ w W (b : FrequencyExponent J), ∫ x, moment h a (unclamped x) *
      backgroundTest w W b (compactBackground x) ∂(P : Measure _) = 0)
    (S : Set (CompactBackground J)) (hS : MeasurableSet S) :
    ∫ x in compactBackground ⁻¹' S, moment h a (unclamped x) ∂(P : Measure _) = 0 := by
  let p : Measure (CompactJoint I J) := P
  let Y := @compactBackground I J
  let ν := p.map Y
  let m : C(CompactJoint I J, ℂ) := ⟨moment h a ∘ unclamped,
    (continuous_moment h a).comp continuous_unclamped⟩
  have hY : Measurable Y := continuous_compactBackground.measurable
  let mp : MeasurePreserving Y p ν := ⟨hY, rfl⟩
  let pull : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 p :=
    (Lp.compMeasurePreservingₗᵢ ℂ Y mp).toContinuousLinearMap
  let m₂ := ContinuousMap.toLp 2 p ℂ m
  let L : Lp ℂ 2 ν →L[ℂ] ℂ :=
    ((ContinuousLinearMap.mul ℂ ℂ).lpPairing p 2 2 m₂).comp pull
  have hL (g : Lp ℂ 2 ν) : L g = ∫ x, m x * g (Y x) ∂p := by
    change (ContinuousLinearMap.mul ℂ ℂ).lpPairing p 2 2 m₂ (pull g) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) p m, Lp.coeFn_compMeasurePreserving g mp]
      with x hx hy
    have hy' : pull g x = g (Y x) := hy
    change m₂ x * pull g x = _
    rw [hx, hy']
  let Lc := L.comp (ContinuousMap.toLp 2 ν ℂ)
  have hLc (G : C(CompactBackground J, ℂ)) :
      Lc G = ∫ x, m x * G (Y x) ∂p := by
    change L (ContinuousMap.toLp 2 ν ℂ G) = _
    rw [hL]
    apply integral_congr_ae
    exact (mp.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν G)).mono fun x he =>
      congrArg (fun y => m x * y) he
  have hspan : Submodule.span ℂ (backgroundTests J) ≤ LinearMap.ker Lc.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,W,b,rfl⟩
    exact (hLc _).trans (htest w W b)
  have hclosed : IsClosed {G | Lc G = 0} := isClosed_eq Lc.continuous continuous_const
  have hclosure : closure (backgroundAlgebra J : Set C(CompactBackground J, ℂ)) ⊆
      {G | Lc G = 0} := closure_minimal hspan hclosed
  have hLc₀ (G : C(CompactBackground J, ℂ)) : Lc G = 0 := by
    apply hclosure
    change G ∈ (backgroundAlgebra J).topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (backgroundAlgebra_separates J)]
    exact Set.mem_univ G
  have hden := ContinuousMap.toLp_denseRange (α := CompactBackground J) (E := ℂ)
    (p := 2) ν ℂ (by norm_num)
  have hL₀ (g : Lp ℂ 2 ν) : L g = 0 := by
    have hs : range (ContinuousMap.toLp 2 ν ℂ : C(CompactBackground J, ℂ) →L[ℂ] _) ⊆
        {g | L g = 0} := by
      rintro _ ⟨G,rfl⟩
      exact hLc₀ G
    exact closure_minimal hs (isClosed_eq L.continuous continuous_const) (hden g)
  let g : Lp ℂ 2 ν := indicatorConstLp 2 hS (measure_ne_top ν S) 1
  have hg := hL g
  rw [hL₀] at hg
  rw [← integral_indicator (hY hS)]
  refine (integral_congr_ae ?_).trans hg.symm
  have hgcoe : (g : CompactBackground J → ℂ) =ᵐ[ν] S.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have hcoe := mp.quasiMeasurePreserving.ae hgcoe
  filter_upwards [hcoe] with x hx
  change (Y ⁻¹' S).indicator (fun x => m x) x = m x * g (Y x)
  rw [show g (Y x) = S.indicator (fun _ => (1 : ℂ)) (Y x) from hx]
  by_cases hmem : Y x ∈ S
  · rw [indicator_of_mem hmem, mul_one, indicator_of_mem (show x ∈ Y ⁻¹' S from hmem)]
  · rw [indicator_of_notMem hmem, mul_zero, indicator_of_notMem (show x ∉ Y ⁻¹' S from hmem)]

private theorem compactification_recovers {I J : Type*} [Countable I] [Countable J]
    (N : ℕ → ℕ+) (rows : ℕ → ℤ → (I → Circle) × (J → Circle))
    (μ : ProbabilityMeasure (JointPoint I J))
    (hμ : Tendsto (fun j => ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw (rows j) (N j))
      atTop (𝓝 μ)) :
    (μ.map clamped).map unclamped = μ := by
  let empirical (j : ℕ) := ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw (rows j) (N j)
  have hpos : Tendsto (fun j => (empirical j).map (fun x => x.2.1)) atTop
      (𝓝 (μ.map (fun x => x.2.1))) :=
    (ProbabilityMeasure.continuous_map continuous_snd.fst).continuousAt.tendsto.comp hμ
  have hone (j : ℕ) :
      ((empirical j).map (fun x => x.2.1) : Measure ℝ) (Icc 0 1) = 1 := by
    have hs : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
    simp only [empirical, ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_apply measurable_snd.fst hs,
      Measure.map_apply (measurable_of_countable _) (measurable_snd.fst hs)]
    apply (ae_iff_prob_eq_one (by measurability)).mp
    have hae : ∀ᵐ n ∂(ComplexShiftLimits.ShiftSpec.uniformPrefix (N j) : Measure ℕ),
        n ∈ Set.Icc 1 (N j : ℕ) := by
      change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 (N j : ℕ)), _
      exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    exact hae.mono fun n hn => ⟨by positivity,
      (div_le_one (by exact_mod_cast (N j).pos)).2 (by exact_mod_cast hn.2)⟩
  have hbound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hpos (F := Icc (0 : ℝ) 1) isClosed_Icc
  simp_rw [hone, limsup_const] at hbound
  have hm : ((μ.map (fun x => x.2.1)) : Measure ℝ) (Icc 0 1) = 1 :=
    le_antisymm prob_le_one hbound
  have hae : ∀ᵐ x ∂(μ : Measure (JointPoint I J)), x.2.1 ∈ Icc (0 : ℝ) 1 := by
    apply (ae_map_iff measurable_snd.fst.aemeasurable measurableSet_Icc).mp
    rw [← ProbabilityMeasure.toMeasure_map]
    exact (ae_iff_prob_eq_one (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).mem).mpr hm
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_unclamped.measurable continuous_clamped.measurable]
  exact (Measure.map_congr (hae.mono fun x hx => by
    simp [Function.comp_apply, clamped, unclamped, Set.projIcc_of_mem _ hx])).trans Measure.map_id

set_option linter.style.haveILetI false in
/-- Saturating the background field adds only events equal almost surely to
events already tested. Work with the completed ambient measure for conditioning. -/
private theorem condExp_zero_completed {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {m : Ω → ℂ} (hm : Integrable m P)
    (htest : ∀ s, MeasurableSet[G] s → ∫ x in s, m x ∂P = 0) :
    P.completion[m | @ComplexShiftLimits.EntropySpec.completedField Ω mΩ P G] =ᵐ[P.completion] 0 := by
  let M := @NullMeasurableSpace.instMeasurableSpace Ω mΩ P
  letI : MeasurableSpace Ω := mΩ
  let Pc : @Measure Ω M := P.completion
  let B := @ComplexShiftLimits.EntropySpec.completedField Ω mΩ P G
  have hM : mΩ ≤ M := fun _ h => h.nullMeasurableSet
  have hB : B ≤ M := fun _ ⟨s, hs, he⟩ => ⟨s, hG _ hs, he⟩
  have ht : @Measure.trim Ω mΩ M Pc hM = P :=
    @Measure.ext Ω mΩ _ _ fun _ hs => trim_measurableSet_eq hM hs
  have : IsFiniteMeasure Pc := ⟨@measure_lt_top Ω mΩ P _ univ⟩
  have : SigmaFinite (Pc.trim hB) := (isFiniteMeasure_trim (μ := Pc) hB).toSigmaFinite
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (μ := Pc) hB
    (integrable_of_integrable_trim hM (ht.symm ▸ hm))
    (fun _ _ _ => integrable_zero _ _ _) ?_ stronglyMeasurable_zero.aestronglyMeasurable
  rintro s ⟨s', hs', he⟩ _
  have he' : s =ᵐ[P.completion] s' := he
  have hsm := hG _ hs'
  change (∫ x in s, (0 : ℂ) ∂P.completion) = ∫ x in s, m x ∂P.completion
  rw [integral_zero, setIntegral_congr_set he']
  symm
  calc
    (∫ x in s', m x ∂P.completion) = ∫ x, s'.indicator m x ∂P.completion :=
      (integral_indicator (hM _ hsm)).symm
    _ = ∫ x, s'.indicator m x ∂P := ?_
    _ = ∫ x in s', m x ∂P := integral_indicator hsm
    _ = 0 := htest _ hs'
  have hi := (hm.indicator hsm).aestronglyMeasurable
  rw [← ht] at hi
  exact (integral_trim_ae hM hi).trans (congrArg (fun μ : @Measure Ω mΩ =>
    ∫ x, s'.indicator m x ∂μ) ht)

theorem inadmissibleConditionalMoment : inadmissibleConditionalMomentStatement := by
  intro I J _ _ N f t μ hInv hStable ht hlim k h a hh ⟨i, hi⟩
  let P : Measure (JointPoint I J) := μ
  let Y := @background I J
  let ν : ProbabilityMeasure (CompactJoint I J) := μ.map clamped
  have hν : (ν.map unclamped : Measure (JointPoint I J)) = P :=
    congrArg ProbabilityMeasure.toMeasure (compactification_recovers N _ μ hlim.2)
  have hY : Measurable Y :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      (Measurable.of_eval fun h => measurable_snd.comp ((measurable_pi_apply h).comp measurable_snd.snd)))
  have hzero (S : Set (CompactBackground J)) (hS : MeasurableSet S) :=
    compactSetIntegralZero ν h a
      (integral_test_zero N f t hlim.1 hInv hStable ht μ hlim.2 h a hh i hi) S hS
  have htest (S : Set (BackgroundSpec.Point J)) (hS : MeasurableSet S) :
      ∫ x in Y ⁻¹' S, moment h a x ∂P = 0 := by
    let F (x : CompactBackground J) : BackgroundSpec.Point J := (x.1, x.2.1.val, x.2.2)
    have hF : Measurable F := measurable_fst.prodMk
      ((continuous_subtype_val.measurable.comp measurable_snd.fst).prodMk measurable_snd.snd)
    have he : unclamped ⁻¹' (Y ⁻¹' S) = compactBackground ⁻¹' (F ⁻¹' S) := rfl
    rw [← hν, ProbabilityMeasure.toMeasure_map, Measure.restrict_map continuous_unclamped.measurable (hY hS),
      integral_map continuous_unclamped.measurable.aemeasurable
        (continuous_moment h a).aestronglyMeasurable, he]
    exact hzero _ (hF hS)
  have hm : Integrable (moment (J := J) h a) P :=
    Integrable.of_bound (continuous_moment h a).aestronglyMeasurable 1
      (Eventually.of_forall fun x => (norm_moment h a x).le)
  exact condExp_zero_completed hY.comap_le hm (fun _ ⟨S, hS, he⟩ => he ▸ htest S hS)

end
end ArithmeticShiftLaws
