import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_LP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.HilbertSigns
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SignSquare
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TypeOptimal
import Mathlib.Analysis.Normed.Module.HahnBanach
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace JointAnalysis.AN08.TypeLp
open Rademacher SignLaw SignSquare
open private Z Z_mem Z_norm lpPow from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SignSquare
universe u

theorem classicalCases : Specs.JointAnalysis.AN08.TypeLp.classicalCasesType.{u} :=
  ⟨hilbert_type_cotype, @TypeOptimal.optimal, TypeOptimal.examples, TypeOptimal.endpoints⟩

private lemma quadratic_sq {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ} (x : Fin N → X) :
    quadraticMean x = Real.sqrt (𝔼 w, ‖signSum x w‖ ^ 2) := by
  simp only [quadraticMean, moment, Real.rpow_two, Real.sqrt_eq_rpow, expectation]

theorem endpoints (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    hasType X 1 1 ∧ hasCotype X ⊤ 1 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro N x
    simp only [quadratic_sq, listNorm, div_one, Real.rpow_one, one_mul]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, Finset.expect_le Finset.univ_nonempty ?_⟩
    intro w _
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp [sign, apply_ite norm]
  · refine ⟨le_top, ?_⟩
    intro N x
    simp only [cotypeNorm, ite_true, one_mul, quadratic_sq]
    rw [← Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), coe_nnnorm]
    obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ (x i)
    apply Real.le_sqrt_of_sq_le
    calc
      _ = (g (x i)) ^ 2 := by rw [hx]; rfl
      _ ≤ ∑ j, ‖g (x j)‖ ^ 2 := by
        simpa [Real.norm_eq_abs] using Finset.single_le_sum
          (f := fun j => ‖g (x j)‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ = _ := (expectation_norm_signSum_sq (fun j => g (x j))).symm
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro w _
        apply pow_le_pow_left₀ (norm_nonneg _)
        have h := g.le_of_opNorm_le hg (signSum x w)
        simpa [signSum, map_sum] using h

theorem changeMoment :
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ K : ℝ, 0 < K ∧
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
    (∀ {N : ℕ} (x : Fin N → X), moment b (signSum x) ≤ K * moment a (signSum x)) ∧
    (∀ p T : ℝ, p ∈ Set.Icc (1 : ℝ) 2 → 0 ≤ T →
      (∀ {N : ℕ} (x : Fin N → X), moment a (signSum x) ≤ T * listNorm p x) →
      ∀ {N : ℕ} (x : Fin N → X), moment b (signSum x) ≤ (K*T) * listNorm p x) ∧
    (∀ (q : ℝ≥0∞) (C : ℝ), 2 ≤ q → 0 ≤ C →
      (∀ {N : ℕ} (x : Fin N → X), cotypeNorm q x ≤ C * moment b (signSum x)) →
      ∀ {N : ℕ} (x : Fin N → X), cotypeNorm q x ≤ (C*K) * moment a (signSum x)) := by
  intro a b ha hb
  obtain ⟨K, hK, h⟩ := D01_KAHANE.kahane.{u} a b ha hb
  refine ⟨K, hK, ?_⟩
  intro X _ _
  refine ⟨fun x => h X _ x, ?_, ?_⟩
  · intro p T _ _ ht N x
    rw [mul_assoc]
    exact (h X N x).trans (mul_le_mul_of_nonneg_left (ht x) hK.le)
  · intro q C _ hC hc N x
    rw [mul_assoc]
    exact (hc x).trans (mul_le_mul_of_nonneg_left (h X N x) hC)

variable {α : Type u} [MeasurableSpace α] {μ : Measure α}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}

omit [Fact (1 ≤ p)] in
private lemma normSquare {f : α → ℝ} (hf : MemLp f p μ) :
    lpNorm (fun t => ‖f t‖ ^ (2:ℝ)) (p / 2) μ = lpNorm f p μ ^ 2 := by
  rw [← toReal_eLpNorm, eLpNorm_norm_rpow f hf.aestronglyMeasurable zero_lt_two,
    ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel (by norm_num) (by norm_num),
    ← ENNReal.toReal_rpow, Real.rpow_two, toReal_eLpNorm]

private lemma square_upper (h2 : 2 ≤ p) (x : Fin N → Lp ℝ p μ) :
    lpNorm (square x) p μ ≤ listNorm 2 x := by
  have hq : 1 ≤ p / 2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num)), one_mul]
    exact h2
  let f := fun i t => ‖x i t‖ ^ (2:ℝ)
  have hf : ∀ i ∈ Finset.univ, MemLp (f i) (p/2) μ := by
    intro i _
    simpa [f] using (Lp.memLp (x i)).norm_rpow_div 2
  have he : (fun t => ‖square x t‖ ^ (2:ℝ)) = ∑ i, f i := by
    funext t
    simp only [square, Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity :
      0 ≤ ∑ i, (x i t)^2), Finset.sum_apply, f]
  simp only [listNorm, Real.rpow_two, ← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  rw [← normSquare (mem_square x), he]
  refine (lpNorm_sum_le hf hq).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold f
  rw [normSquare (Lp.memLp (x i)), Lp.norm_def, toReal_eLpNorm]

private lemma point_lower {r : ℝ} (h2 : 2 ≤ r) (a : Fin N → ℝ) (s : Finset (Fin N)) :
    ∑ i ∈ s, ‖a i‖ ^ r ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) ^ r := by
  have hr : 0 < r := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (add_le_add le_rfl ih).trans ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg _),
      ← Real.rpow_mul (show 0 ≤ ∑ j ∈ s, a j ^ 2 by positivity),
      ← Real.rpow_mul (show 0 ≤ a i ^ 2 + ∑ j ∈ s, a j ^ 2 by positivity)]
    exact Real.add_rpow_le_rpow_add (sq_nonneg _) (by positivity) (by linarith)

private lemma square_lower (hp : p ≠ ∞) (h2 : 2 ≤ p.toReal) (x : Fin N → Lp ℝ p μ) :
    listNorm p.toReal x ≤ lpNorm (square x) p μ := by
  have hr := p.toReal_pos_iff_ne_top.mpr hp
  have h0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  let f := fun i t => ‖x i t‖ ^ p.toReal
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) μ := fun i _ =>
    (Lp.memLp (x i)).integrable_norm_rpow h0 hp
  apply (Real.rpow_le_rpow_iff (by unfold listNorm; positivity) lpNorm_nonneg hr).mp
  rw [lpPow hp (mem_square x), listNorm, one_div, Real.rpow_inv_rpow (by positivity) hr.ne']
  calc
    _ = ∫ t, ∑ i, f i t ∂μ := by
      rw [integral_finsetSum _ hi]
      apply Finset.sum_congr rfl
      intro i _
      rw [Lp.norm_def, toReal_eLpNorm, lpPow hp (Lp.memLp (x i))]
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum _ hi) ((mem_square x).integrable_norm_rpow h0 hp)
      intro t
      simp only [Real.norm_of_nonneg (show 0 ≤ square x t from Real.sqrt_nonneg _)]
      exact point_lower h2 (fun i => x i t) _

private lemma moment_upper (hp : p ≠ ∞) (x : Fin N → Lp ℝ p μ)
    {B : ℝ} (hB : 0 < B) (hb : ∀ a : Fin N → ℝ,
      moment p.toReal (signSum a) ≤ B * Real.sqrt (∑ i, a i ^ 2)) :
    moment p.toReal (signSum x) ≤ B * lpNorm (square x) p μ := by
  have hr := p.toReal_pos_iff_ne_top.mpr hp
  have h0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  let f := fun w t => ‖Z x w t‖ ^ p.toReal
  have hi : ∀ w ∈ Finset.univ, Integrable (f w) μ := fun w _ =>
    (Z_mem x w).integrable_norm_rpow h0 hp
  have hm : MemLp (B • square x) p μ := (mem_square x).const_smul B
  have hn : B * lpNorm (square x) p μ = lpNorm (B • square x) p μ := by
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hB.le]
  rw [hn, moment, expectation_eq, one_div]
  apply (Real.rpow_le_rpow_iff (by positivity) lpNorm_nonneg hr).mp
  rw [Real.rpow_inv_rpow (by positivity) hr.ne', lpPow hp hm]
  calc
    _ = ∫ t, (∑ w, f w t) / 2 ^ N ∂μ := by
      rw [integral_div, integral_finsetSum _ hi]
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      rw [← Z_norm x w, lpPow hp (Z_mem x w)]
    _ ≤ _ := by
      apply integral_mono ((integrable_finsetSum _ hi).div_const _) (hm.integrable_norm_rpow h0 hp)
      intro t
      have h := hb (fun i => x i t)
      rw [moment, expectation_eq, one_div] at h
      have hh := Real.rpow_le_rpow (by positivity) h hr.le
      rw [Real.rpow_inv_rpow (by positivity) hr.ne'] at hh
      simp only [Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hB.le (show 0 ≤ square x t from Real.sqrt_nonneg _))]
      exact hh

theorem lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧
      ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α),
        hasType (Lp ℝ p μ) (min 2 p.toReal) T ∧ hasCotype (Lp ℝ p μ) (max 2 p) C := by
  obtain ⟨A, hA, _, hs⟩ := SignSquare.bounds.{u}
  have hr := p.toReal_pos_iff_ne_top.mpr hp
  have h1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  rcases le_total p 2 with h2 | h2
  · have hr2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) h2
    rw [min_eq_right hr2, max_eq_left h2]
    refine ⟨1, A⁻¹, zero_lt_one, inv_pos.mpr hA, ?_⟩
    intro α _ μ
    refine ⟨⟨⟨h1, hr2⟩, ?_⟩, ⟨le_rfl, ?_⟩⟩
    · intro N x
      obtain ⟨hu, hv, _⟩ := (hs hp x).2.2 h2
      rw [one_mul]
      exact hu.trans hv
    · intro N x
      simp only [cotypeNorm, ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_ofNat]
      exact ((hs hp x).2.2 h2).2.2.trans ((le_inv_mul_iff₀ hA).mpr (hs hp x).2.1)
  · have hr2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp h2
    obtain ⟨_, B, _, hB, hb⟩ := D01_KHINTCHINE.khintchine p.toReal hr
    rw [min_eq_left hr2, max_eq_right h2]
    refine ⟨B, A⁻¹, hB, inv_pos.mpr hA, ?_⟩
    intro α _ μ
    refine ⟨⟨by norm_num, ?_⟩, ⟨h2, ?_⟩⟩
    · intro N x
      exact (D01_KAHANE.moment_mono (signSum x) zero_lt_two hr2).trans
        ((moment_upper hp x hB (fun a => (hb N a).2)).trans
          (mul_le_mul_of_nonneg_left (square_upper h2 x) hB.le))
    · intro N x
      rw [cotypeNorm, ite_eq_right hp]
      exact (square_lower hp hr2 x).trans ((le_inv_mul_iff₀ hA).mpr (hs hp x).2.1)

end JointAnalysis.AN08.TypeLp
