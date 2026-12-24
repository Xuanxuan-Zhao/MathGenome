import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInclusionLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CClosePairs
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFarPairs
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFirstRow
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMoments
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMomentDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CVariation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDriving
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCommonCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftCompare
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace YeChenExp

private theorem sum_sq_eq_diagonal_add_pairs (I : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ I, f i) ^ 2 =
      (∑ i ∈ I, f i ^ 2) + 2 * ∑ i ∈ I, ∑ j ∈ I with i < j, f i * f j := by
  classical
  let upper : ℕ → ℕ → ℝ := fun i j => if i < j then f i * f j else 0
  let diag : ℕ → ℕ → ℝ := fun i j => if i = j then f i ^ 2 else 0
  have hsplit (i j : ℕ) : f i * f j = diag i j + upper i j + upper j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [diag, upper, h, h.ne, not_lt_of_ge h.le]
    · simp [diag, upper, pow_two]
    · simp [diag, upper, h, h.ne', not_lt_of_ge h.le, mul_comm]
  have hd : (∑ i ∈ I, ∑ j ∈ I, diag i j) = ∑ i ∈ I, f i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [diag, Finset.sum_ite_eq, hi]
  have hu : (∑ i ∈ I, ∑ j ∈ I, upper i j) =
      ∑ i ∈ I, ∑ j ∈ I with i < j, f i * f j := by
    simp only [upper, Finset.sum_filter]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, f i * f j := by
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ I, ∑ j ∈ I, (diag i j + upper i j + upper j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => upper j i), hd, hu]
      ring

private theorem integral_sum_sq_eq_diagonal_add_pairs {X : Type*} [MeasurableSpace X]
    (ω : Measure X) (I : Finset ℕ) (A : ℕ → X → ℝ)
    (hA : ∀ i ∈ I, Measurable (A i))
    (hsq : ∀ i ∈ I, Integrable (fun q => A i q ^ 2) ω) :
    Integrable (fun q => (∑ i ∈ I, A i q) ^ 2) ω ∧
      (∫ q, (∑ i ∈ I, A i q) ^ 2 ∂ω) =
        (∑ i ∈ I, ∫ q, A i q ^ 2 ∂ω) +
          2 * ∑ i ∈ I, ∑ j ∈ I with i < j, ∫ q, A i q * A j q ∂ω := by
  classical
  have hmul (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) :
      Integrable (fun q => A i q * A j q) ω := by
    apply ((hsq i hi).add (hsq j hj)).mono' ((hA i hi).mul (hA j hj)).aestronglyMeasurable
    filter_upwards with q
    change |A i q * A j q| ≤ A i q ^ 2 + A j q ^ 2
    simp only [abs_le]
    constructor <;> nlinarith [sq_nonneg (A i q + A j q), sq_nonneg (A i q - A j q)]
  have hd := integrable_finsetSum I hsq
  have hp (i : ℕ) (hi : i ∈ I) :
      Integrable (fun q => ∑ j ∈ I with i < j, A i q * A j q) ω :=
    integrable_finsetSum _ fun j hj => hmul i j hi (Finset.mem_filter.mp hj).1
  have ht := (integrable_finsetSum I hp).const_mul (2 : ℝ)
  simp_rw [sum_sq_eq_diagonal_add_pairs]
  refine ⟨hd.add ht, ?_⟩
  rw [integral_add hd ht, integral_const_mul, integral_finsetSum I hsq,
    integral_finsetSum I hp]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_finsetSum _ fun j hj => hmul i j hi (Finset.mem_filter.mp hj).1

/-- Reindex the finite-height pairs by lag separation. The larger row sum can contain extra terms because subtraction is truncated on natural numbers. -/
private theorem pairs_sum_le_by_separation (I : Finset ℕ) (b : ℕ)
    (Y : ℕ → ℕ → ℝ≥0∞) (L : ℝ≥0∞) (F : ℕ → ℕ → ℝ)
    (hF : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ F i j)
    (hzero : ∀ i ∈ I, ∀ j ∈ I, i < j → b ≤ j - i → F i j = 0) :
    (∑ i ∈ I, ∑ j ∈ I with i < j, F i j) ≤
      (∑ i ∈ I, ∑ j ∈ I with i < j ∧ j - i < b ∧ L < Y j (j - i), F i j) +
      (∑ k ∈ Finset.Ico 1 b, ∑ j ∈ I with j - k ∈ I ∧ Y j k ≤ L, F (j - k) j) := by
  classical
  let close : ℕ → ℕ → ℝ := fun i j =>
    if i < j ∧ j - i < b ∧ L < Y j (j - i) then F i j else 0
  let far : ℕ → ℕ → ℝ := fun i j =>
    if i < j ∧ j - i < b ∧ Y j (j - i) ≤ L then F i j else 0
  have hsplit (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      (if i < j then F i j else 0) = close i j + far i j := by
    by_cases hij : i < j
    · by_cases hb : j - i < b
      · by_cases hy : Y j (j - i) ≤ L
        · simp [close, far, hij, hb, hy, not_lt_of_ge hy]
        · simp [close, far, hij, hb, hy, lt_of_not_ge hy]
      · simp [close, far, hij, hb, hzero i hi j hj hij (le_of_not_gt hb)]
    · simp [close, far, hij]
  have hrow (j : ℕ) (hj : j ∈ I) :
      (∑ i ∈ I, far i j) ≤
        ∑ k ∈ Finset.Ico 1 b, if j - k ∈ I ∧ Y j k ≤ L then F (j - k) j else 0 := by
    let B := I.filter fun i => i < j ∧ j - i < b ∧ Y j (j - i) ≤ L
    let G := fun k => if j - k ∈ I ∧ Y j k ≤ L then F (j - k) j else 0
    have hinj : Set.InjOn (fun i : ℕ => j - i) (↑B : Set ℕ) := by
      intro i hi d hd he
      have hi' := (Finset.mem_filter.mp (show i ∈ B from hi)).2.1
      have hd' := (Finset.mem_filter.mp (show d ∈ B from hd)).2.1
      change j - i = j - d at he
      omega
    have hsub : B.image (fun i => j - i) ⊆ Finset.Ico 1 b := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨_, hij, hb, _⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, hb⟩
    change _ ≤ ∑ k ∈ Finset.Ico 1 b, G k
    calc
      _ = ∑ i ∈ B, F i j := (Finset.sum_filter _ _).symm
      _ = ∑ i ∈ B, G (j - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hiI, hij, _, hy⟩ := Finset.mem_filter.mp hi
        have hsub : j - (j - i) = i := by omega
        simp [G, hsub, hiI, hy]
      _ = ∑ k ∈ B.image (fun i => j - i), G k := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
        unfold G
        split
        · rename_i hk
          exact hF _ hk.1 _ hj
        · exact le_rfl
  simp_rw [Finset.sum_filter]
  calc
    _ = (∑ i ∈ I, ∑ j ∈ I, close i j) + (∑ i ∈ I, ∑ j ∈ I, far i j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => hsplit i hi j hj
    _ ≤ _ := by
      refine add_le_add (le_refl _) ?_
      rw [Finset.sum_comm (f := fun i j => far i j),
        Finset.sum_comm (f := fun k j =>
          if j - k ∈ I ∧ Y j k ≤ L then F (j - k) j else 0)]
      exact Finset.sum_le_sum fun j hj => hrow j hj

private theorem integral_le_of_weight_and_exception {X : Type*} [MeasurableSpace X]
    (ω : Measure X) [IsFiniteMeasure ω] (f α : X → ℝ) (B : Set X) (C : ℝ)
    (hB : MeasurableSet B) (hf : Integrable f ω)
    (hfsq : Integrable (fun x => f x ^ 2) ω) (hα : Integrable α ω)
    (hf₀ : ∀ᵐ x ∂ω, 0 ≤ f x) (hα₀ : ∀ᵐ x ∂ω, 0 ≤ α x) (hC : 0 ≤ C)
    (hgood : ∀ᵐ x ∂ω, x ∉ B → f x ≤ C * α x) :
    (∫ x, f x ∂ω) ≤ C * (∫ x, α x ∂ω) +
      Real.sqrt ((ω B).toReal) * Real.sqrt (∫ x, f x ^ 2 ∂ω) := by
  have hgood' : (∫ x in Bᶜ, f x ∂ω) ≤ C * (∫ x, α x ∂ω) := by
    calc
      _ ≤ ∫ x in Bᶜ, C * α x ∂ω := by
        apply integral_mono_ae hf.integrableOn (hα.const_mul C).integrableOn
        filter_upwards [ae_restrict_of_ae (s := Bᶜ) hgood, ae_restrict_mem hB.compl] with x hx hxb
        exact hx hxb
      _ = C * (∫ x in Bᶜ, α x ∂ω) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hα hα₀) hC
  have hbad : (∫ x in B, f x ∂ω) ≤
      Real.sqrt ((ω B).toReal) * Real.sqrt (∫ x, f x ^ 2 ∂ω) := by
    have hfB : MemLp f 2 (ω.restrict B) :=
      (memLp_two_iff_integrable_sq hf.integrableOn.aestronglyMeasurable).2 hfsq.integrableOn
    have h1 : MemLp (fun _ : X => (1 : ℝ)) 2 (ω.restrict B) := memLp_const _
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_restrict_of_ae hf₀) (Eventually.of_forall fun _ => zero_le_one) (by simpa using hfB)
      (by simpa using h1)
    simp only [mul_one, Real.rpow_ofNat, integral_const, smul_eq_mul,
      Measure.real, Measure.restrict_apply_univ, ← Real.sqrt_eq_rpow] at h
    calc
      _ ≤ Real.sqrt (∫ x in B, f x ^ 2 ∂ω) * Real.sqrt ((ω B).toReal) := by simpa using h
      _ = Real.sqrt ((ω B).toReal) * Real.sqrt (∫ x in B, f x ^ 2 ∂ω) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (setIntegral_le_integral hfsq (Eventually.of_forall fun _ => sq_nonneg _)))
        (Real.sqrt_nonneg _)
  rw [← integral_add_compl hB hf, add_comm]
  exact add_le_add hgood' hbad

open Specs.YeChenExp.CShiftData Specs.YeChenExp.CMomentDef
  Specs.YeChenExp.CClosePairs in
/-- Combine the diagonal and close contribution with the sum of the far contributions. -/
private theorem comparison_second_moment {X : Type*} [MeasurableSpace X]
    {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
    (ω : Measure X) (A : ℕ → X → ℝ) (L B C : ℝ)
    (hA : ∀ i ∈ shiftMiddle c Γ s g, Measurable (A i) ∧
      (∀ q, 0 ≤ A i q) ∧ Integrable (fun q => A i q ^ 2) ω)
    (hzero : ∀ i ∈ shiftMiddle c Γ s g, ∀ j ∈ shiftMiddle c Γ s g,
      i < j → shiftBlock g ≤ j - i → ∀ q, A i q * A j q = 0)
    (hclose :
      (∑ i ∈ shiftMiddle c Γ s g, ∫ q, A i q ^ 2 ∂ω) +
        2 * (∑ i ∈ shiftMiddle c Γ s g, ∑ j ∈ (closePartners c Γ s g L i).filter
          (fun j => i < j), ∫ q, A i q * A j q ∂ω) ≤ B)
    (hfar : ∀ k, 1 ≤ k → k < shiftBlock g →
      (∑ j ∈ (shiftMiddle c Γ s g).filter
        (fun j => j - k ∈ shiftMiddle c Γ s g ∧ momentLagGreen c Γ s g j k ≤ ENNReal.ofReal L),
        ∫ q, A (j - k) q * A j q ∂ω) ≤
        C * (min (momentLagGreen c Γ s g (shiftMiddleFirst c Γ s g) k)
          (ENNReal.ofReal L)).toReal ^ 2)
    (hC : 0 ≤ C) :
    let I := shiftMiddle c Γ s g
    let b := shiftBlock g
    let Y := momentLagGreen c Γ s g
    Integrable (fun q => (∑ i ∈ I, A i q) ^ 2) ω ∧
    (∫ q, (∑ i ∈ I, A i q) ^ 2 ∂ω) ≤
      B + 2 * C * (∑ k ∈ Finset.Icc 1 b,
        (min (Y (shiftMiddleFirst c Γ s g) k) (ENNReal.ofReal L)).toReal ^ 2) := by
  classical
  dsimp only
  let I := shiftMiddle c Γ s g
  let b := shiftBlock g
  let Y := momentLagGreen c Γ s g
  let F := fun i j => ∫ q, A i q * A j q ∂ω
  let T := fun k => (min (Y (shiftMiddleFirst c Γ s g) k) (ENNReal.ofReal L)).toReal ^ 2
  obtain ⟨hInt, hEq⟩ := integral_sum_sq_eq_diagonal_add_pairs ω I A
    (fun i hi => (hA i hi).1) (fun i hi => (hA i hi).2.2)
  refine ⟨hInt, ?_⟩
  have hpair := pairs_sum_le_by_separation I b Y (ENNReal.ofReal L) F
    (fun i hi j hj => integral_nonneg fun q =>
      mul_nonneg ((hA i hi).2.1 q) ((hA j hj).2.1 q))
    (fun i hi j hj hij hgap => by
      change (∫ q, A i q * A j q ∂ω) = 0
      simp [hzero i hi j hj hij hgap])
  have hclose_eq (i : ℕ) :
      (I.filter (fun j => i < j ∧ j - i < b ∧ ENNReal.ofReal L < Y j (j - i))) =
        (closePartners c Γ s g L i).filter (fun j => i < j) := by
    ext j
    simp only [closePartners, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hij, hk, hy⟩
      exact ⟨⟨hj, hij.ne, by simpa [max_eq_right hij.le, min_eq_left hij.le] using hk,
        by simpa [max_eq_right hij.le, min_eq_left hij.le] using hy⟩, hij⟩
    · rintro ⟨⟨hj, _, hk, hy⟩, hij⟩
      exact ⟨hj, hij, by simpa [max_eq_right hij.le, min_eq_left hij.le] using hk,
        by simpa [max_eq_right hij.le, min_eq_left hij.le] using hy⟩
  simp_rw [hclose_eq] at hpair
  have hsum :
      (∑ k ∈ Finset.Ico 1 b, ∑ j ∈ I with j - k ∈ I ∧ Y j k ≤ ENNReal.ofReal L,
        F (j - k) j) ≤ C * ∑ k ∈ Finset.Icc 1 b, T k := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico 1 b, C * T k := by
        apply Finset.sum_le_sum
        intro k hk
        exact hfar k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hC
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩)
          (fun _ _ _ => sq_nonneg _)
  rw [hEq]
  linarith [hpair, hsum, hclose]

section ComparisonGeometry
open scoped Classical

open Specs.YeChenExp.CShiftData Specs.YeChenExp.CEnergyDef Specs.YeChenExp.CPuzzleDef
  Specs.YeChenExp.CInclusionLoss Specs.YeChenExp.Geometry
open private central_subset from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CProgression
open private chainRadius_mono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncCompare
open private chain_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private shift_lag_data shift_piece_nested from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftCompare

private theorem inclusion_momentChain_finite {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hdef : PuzzlePieceDefined c Γ (s.m + s.hi) 0) :
    IsFiniteDomainChain (momentChain c Γ s) := by
  have hp := centralPrefix_of_avoids he.1 hdef
  have hs := he.2.2.2.1
  have ht (i : Fin (s.hi - s.lo + 1)) : s.m + (s.lo + i.val) ≤ s.m + s.hi := by
    have := i.isLt
    omega
  refine ⟨?_, ?_⟩
  · intro i j hij
    apply central_subset he.1 hp _ (ht j)
    exact Nat.add_le_add_left (Nat.add_le_add_left (show i.val ≤ j.val from hij) _) _
  · intro i
    have hd := hp _ (ht i)
    obtain ⟨ho, hsc, hproper⟩ := puzzlePiece_domain he.1 hd
    exact ⟨ho.2.1, hsc, hproper, mem_connectedComponentIn hd⟩

private theorem inclusion_chainTime_mono {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) : Monotone (chainTime Ω) := by
  intro i j hij
  exact Real.log_le_log
    (div_pos (conformalRadius_pos (chain_riemann (hΩ.2 0)))
      (conformalRadius_pos (chain_riemann (hΩ.2 i))))
    (div_le_div_of_nonneg_left (conformalRadius_pos (chain_riemann (hΩ.2 0))).le
      (conformalRadius_pos (chain_riemann (hΩ.2 j)))
      (chainRadius_mono (hΩ.2 j) (hΩ.2 i) (hΩ.1 hij)))

private theorem inclusion_moment_time_data {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (hΩ : IsFiniteDomainChain (momentChain c Γ s))
    (hg : IsShiftProgression c Γ s g) :
    let K := momentTime c Γ s g
    (∀ i ≤ g.N, K i ∈ Icc 0 (chainEndTime (momentChain c Γ s))) ∧
      (∀ i j, i ≤ j → j ≤ g.N → K i ≤ K j) := by
  let r : ℕ → ℕ := fun i => shiftLag g i - s.lo
  have hlag (i : ℕ) (hi : i ≤ g.N) :
      s.lo ≤ shiftLag g i ∧ shiftLag g i ≤ s.hi := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hg.2.2.2.2.2.1 i hi).1
    exact ⟨(Nat.le_add_right _ _).trans hlo, hhi⟩
  have hr (i : ℕ) (hi : i ≤ g.N) : r i < s.hi - s.lo + 1 := by
    have := (hlag i hi).2
    dsimp [r]
    omega
  let idx (i : ℕ) (hi : i ≤ g.N) : Fin (s.hi - s.lo + 1) := ⟨r i, hr i hi⟩
  have htime (i : ℕ) (hi : i ≤ g.N) :
      momentTime c Γ s g i = chainTime (momentChain c Γ s) (idx i hi) := by
    have hpiece : momentChain c Γ s (idx i hi) = shiftPiece c Γ s g i := by
      change centralPiece c Γ (s.m + (s.lo + (shiftLag g i - s.lo))) =
        puzzlePiece c Γ (s.m + shiftLag g i) (shiftMark c s g i)
      rw [Nat.add_sub_of_le (hlag i hi).1]
      exact (connectedComponentIn_eq (hg.2.2.2.2.2.1 i hi).2.2).symm
    change Real.log (centralRadius c Γ (s.m + s.lo) /
      conformalRadius (shiftPiece c Γ s g i) 0) =
        Real.log (centralRadius c Γ (s.m + s.lo) /
          conformalRadius (momentChain c Γ s (idx i hi)) 0)
    rw [hpiece]
  have hmono := inclusion_chainTime_mono hΩ
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [htime i hi]
    have hzero : chainTime (momentChain c Γ s) 0 = 0 := by
      change Real.log (chainInitialRadius (momentChain c Γ s) /
        chainInitialRadius (momentChain c Γ s)) = 0
      have hR : 0 < chainInitialRadius (momentChain c Γ s) :=
        conformalRadius_pos (chain_riemann (hΩ.2 0))
      rw [div_self hR.ne', Real.log_one]
    exact ⟨hzero ▸ hmono (Fin.zero_le _), hmono (Fin.le_last _)⟩
  · intro i j hij hj
    rw [htime i (hij.trans hj), htime j hj]
    exact hmono (Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.mul_le_mul_right g.d hij) _) _)

private theorem inclusion_active_geometry {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {U : ℝ → Set ℂ}
    (hΩ : IsFiniteDomainChain (momentChain c Γ s))
    (hg : IsShiftProgression c Γ s g)
    (hU : IsChainInterpolation (momentChain c Γ s) U)
    (hend : shiftMiddleLast c Γ s g + 2 * shiftBlock g ≤ g.N)
    {K : ℝ} (hK : K ∈ Icc 0 (chainEndTime (momentChain c Γ s))) :
    let H := inclusionActive c Γ s g K
    (∀ i ∈ H, ∀ j ∈ H, i ≤ j →
      shiftLag g (j + shiftBlock g) < shiftLag g (i + shiftBlock g) + g.T) ∧
    (∀ i ∈ H, i + shiftBlock g ≤ g.N ∧
      shiftPiece c Γ s g (i + shiftBlock g) ⊆ U K ∧ U K ⊆ shiftPiece c Γ s g i) := by
  dsimp only
  let b := shiftBlock g
  have hindex (i : ℕ) (hi : i ∈ inclusionActive c Γ s g K) :
      i + b ≤ g.N ∧ K ∈ Ico (momentTime c Γ s g i) (momentTime c Γ s g (i + b)) := by
    have hi' := Finset.mem_filter.mp hi
    have hn : (shiftMiddle c Γ s g).Nonempty := ⟨i, hi'.1⟩
    have himax : i ≤ shiftMiddleLast c Γ s g := by
      unfold shiftMiddleLast Specs.YeChenExp.CShiftData.shiftMiddleLast
      rw [dite_eq_left hn]
      exact Finset.le_max' _ _ hi'.1
    exact ⟨by omega, hi'.2⟩
  obtain ⟨hKt, hmono⟩ := inclusion_moment_time_data hΩ hg
  refine ⟨?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨hiN, hiK⟩ := hindex i hi
    obtain ⟨hjN, hjK⟩ := hindex j hj
    have hji : j < i + b := by
      by_contra! h
      exact (hiK.2.trans_le (hmono _ _ h (by omega))).not_ge hjK.1
    have hd := hg.2.2.1
    have hb : b * g.d = g.T := Nat.div_mul_cancel hg.2.2.2.1
    have hmul := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hji b) hd
    change g.t₀ + (j + b) * g.d < g.t₀ + (i + b) * g.d + g.T
    simpa only [Nat.add_mul, hb, Nat.add_assoc] using Nat.add_lt_add_left hmul g.t₀
  · intro i hi
    obtain ⟨hiN, hiK⟩ := hindex i hi
    have hiN' : i ≤ g.N := by omega
    refine ⟨hiN, ?_, ?_⟩
    · change Specs.YeChenExp.CShiftData.shiftPiece c Γ s g (i + b) ⊆ U K
      rw [← momentTime_realizes_piece c Γ s g U hg hU _ hiN]
      exact hU.1 hK (hKt _ hiN) hiK.2.le
    · change U K ⊆ Specs.YeChenExp.CShiftData.shiftPiece c Γ s g i
      rw [← momentTime_realizes_piece c Γ s g U hg hU _ hiN']
      exact hU.1 (hKt _ hiN') hK hiK.1

private theorem inclusion_radius_mono_at {U V : Set ℂ} {z : ℂ}
    (hU : IsChainDomain U) (hV : IsChainDomain V) (hz : z ∈ U) (hUV : U ⊆ V) :
    conformalRadius U z ≤ conformalRadius V z := by
  have hUR := isRiemannComponent_of_domain hU.1 hU.2.1 hU.2.2.1 hz
  have hVR := isRiemannComponent_of_domain hV.1 hV.2.1 hV.2.2.1 (hUV hz)
  have hm : MapsTo id (connectedComponentIn U z) (connectedComponentIn V (id z)) :=
    fun _ hw => connectedComponentIn_mono _ hUV hw
  have hh : D12Complex.HolomorphicOn (connectedComponentIn U z) id :=
    ⟨hUR.1.connectedComponentIn, fun _ _ => differentiableAt_id⟩
  simpa using conformalRadius_comp_le hUR hVR hh hm

private theorem inclusion_active_radius_height {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {U : ℝ → Set ℂ}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) {K : ℝ} (hU : IsChainDomain (U K))
    {i : ℕ} (hi : i + shiftBlock g ≤ g.N)
    (hbelow : shiftPiece c Γ s g (i + shiftBlock g) ⊆ U K)
    (habove : U K ⊆ shiftPiece c Γ s g i) {a θ : ℝ} (haθ : 0 ≤ a * θ)
    (heRatio : a * θ ≤ shiftRadiusRatio c Γ s g i (shiftBlock g))
    (hv : (shiftGreenAtZero c Γ s g i (shiftBlock g)).toReal ≤ 1) :
    let z := shiftPoint c s g i
    let ρ := Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + shiftBlock g))
    a * θ * conformalRadius (U K) z ≤ ρ ∧
      ρ ≤ conformalRadius (U K) z ∧
      z ∈ U K ∧ s.rStar ≤ ‖z‖ ∧ green (U K) 0 z ≤ ENNReal.ofReal 1 := by
  dsimp only
  let b := shiftBlock g
  let z := shiftPoint c s g i
  let V := shiftPiece c Γ s g (i + b)
  let W := shiftPiece c Γ s g i
  have hi' : i ≤ g.N := by omega
  obtain ⟨hVo, hVs, hVp, hV0, hzV, hzne, hlag⟩ := shift_lag_data he hg hi
  obtain ⟨hWo, hWs, hWp, hW0, _, _, _⟩ := shift_lag_data he hg hi'
  have hV : IsChainDomain V := ⟨hVo, hVs, hVp, hV0⟩
  have hW : IsChainDomain W := ⟨hWo, hWs, hWp, hW0⟩
  have hzU : z ∈ U K := hbelow hzV
  have hzW : z ∈ W := habove hzU
  have hWr := conformalRadius_pos (isRiemannComponent_of_domain hWo hWs hWp hzW)
  have hlower : a * θ * conformalRadius W z ≤ conformalRadius V z :=
    (le_div_iff₀ hWr).mp heRatio
  refine ⟨?_, inclusion_radius_mono_at hV hU hzV hbelow, hzU, he.2.2.2.2.2.2 _ hlag, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (inclusion_radius_mono_at hU hW hzU habove) haθ).trans hlower
  · have hmono : green (U K) 0 z ≤ green W 0 z :=
      planeGreenExtended_mono (chain_riemann hU) (chain_riemann hW) habove
    refine hmono.trans ?_
    change Specs.YeChenExp.Green.planeGreenExtended W 0 z ≤ _
    rw [planeGreenExtended_of_ne (show z ≠ 0 from hzne)]
    exact ENNReal.ofReal_le_ofReal hv

open private green_height_retained from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
open private height_le_shift_sigma from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftCompare

/-- The total radius drop controls the drop between the two availability endpoints. Green-height retention then bounds the height in the outer piece from the small height in the inner piece. -/
private theorem inclusion_outer_height {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hdef : PuzzlePieceDefined c Γ (s.m + s.hi) 0)
    (hΩ : IsFiniteDomainChain (momentChain c Γ s)) (hg : IsShiftProgression c Γ s g)
    (j₀ : ℝ)
    (hretain : ∀ {U V : Set ℂ} {w : ℂ}, IsRiemannComponent U 0 → IsRiemannComponent V 0 →
      V ⊆ U → w ≠ 0 → Real.log (conformalRadius U 0 / conformalRadius V 0) ≤ j₀ →
      (1 : ℝ) ≤ Specs.YeChenExp.Green.planeGreen U 0 w →
      w ∈ V ∧ (1 : ℝ) / 2 ≤ Specs.YeChenExp.Green.planeGreen V 0 w)
    (hJ : shiftRadiusDrop c Γ s ≤ j₀) (hσ : shiftSigma c Γ s < 1 / 2)
    (i : ℕ) (hi : i + shiftBlock g ≤ g.N) :
    (shiftGreenAtZero c Γ s g i (shiftBlock g)).toReal ≤ 1 := by
  let b := shiftBlock g
  let W := shiftPiece c Γ s g i
  let V := shiftPiece c Γ s g (i + b)
  let z := shiftPoint c s g i
  have hi' : i ≤ g.N := by omega
  obtain ⟨hWo, hWs, hWp, hW0, _, _, _⟩ := shift_lag_data he hg hi'
  obtain ⟨hVo, hVs, hVp, hV0, _, hzn, hlag⟩ := shift_lag_data he hg hi
  have hWR := chain_riemann (show IsChainDomain W from ⟨hWo, hWs, hWp, hW0⟩)
  have hVR := chain_riemann (show IsChainDomain V from ⟨hVo, hVs, hVp, hV0⟩)
  have hpos₀ := conformalRadius_pos (chain_riemann (hΩ.2 0))
  have hposW := conformalRadius_pos hWR
  have hposV := conformalRadius_pos hVR
  have hsub : V ⊆ W := shift_piece_nested he.1 (by omega) hW0 hV0
  obtain ⟨ht, _⟩ := inclusion_moment_time_data hΩ hg
  have htW := (ht i hi').1
  have hJtime : chainEndTime (momentChain c Γ s) = shiftRadiusDrop c Γ s :=
    momentChain_endTime c Γ s he.2.2.2.1
  have htV := ((ht (i + b) hi).2).trans (le_of_eq hJtime)
  change 0 ≤ Real.log (centralRadius c Γ (s.m + s.lo) / conformalRadius W 0) at htW
  change Real.log (centralRadius c Γ (s.m + s.lo) / conformalRadius V 0) ≤ _ at htV
  change 0 < centralRadius c Γ (s.m + s.lo) at hpos₀
  have hr : Real.log (conformalRadius W 0 / conformalRadius V 0) ≤ j₀ := by
    rw [Real.log_div hpos₀.ne' hposV.ne'] at htV
    rw [Real.log_div hpos₀.ne' hposW.ne'] at htW
    rw [Real.log_div hposW.ne' hposV.ne']
    linarith
  by_contra! hv
  have hrz := (hretain hWR hVR hsub hzn hr hv.le).2
  have hh := height_le_shift_sigma he hdef hlag
  exact hσ.not_ge (hrz.trans hh)

open Specs.YeChenExp.CCommonCount (commonDomain_multiplicity_type)

/-- Transfer the common-domain count on active lags to the index set of available marks. -/
private theorem inclusion_active_multiplicity {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {p : ShiftParameters} {U : ℝ → Set ℂ} {K a κ : ℝ}
    {H : Finset ℕ} {C : ℝ}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g)
    (hcount : ∀ lo' hi' : ℕ,
      s.lo ≤ lo' → lo' ≤ hi' → hi' ≤ s.hi →
      (hi' : ℝ) ≤ (1 + p.η) * (lo' : ℝ) →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc lo' hi' →
      (∀ t ∈ S,
        0 ∈ lagPiece c Γ s.x s.q s.m t ∧ lagPoint c s.x s.q t ∈ U K ∧
        a * shiftTheta p c Γ s * conformalRadius (U K) (lagPoint c s.x s.q t) ≤
          Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m t ∧
        Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m t ≤
          conformalRadius (U K) (lagPoint c s.x s.q t)) →
      ∀ w : ℂ,
        (↑(S.filter fun t => w ∈ hyperbolicBall (U K) (lagPoint c s.x s.q t)
          (ENNReal.ofReal (κ * shiftTheta p c Γ s))).card : ℝ) ≤ C * shiftLog p c Γ s)
    (hshort : ∀ i ∈ H, ∀ j ∈ H, i ≤ j →
      (shiftLag g (j + shiftBlock g) : ℝ) ≤ (1 + p.η) * (shiftLag g (i + shiftBlock g) : ℝ))
    (hmark : ∀ i ∈ H,
      i + shiftBlock g ≤ g.N ∧ shiftPoint c s g i ∈ U K ∧
      a * shiftTheta p c Γ s * conformalRadius (U K) (shiftPoint c s g i) ≤
        Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + shiftBlock g)) ∧
      Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + shiftBlock g)) ≤
        conformalRadius (U K) (shiftPoint c s g i))
    (hCL : 0 ≤ C * shiftLog p c Γ s) :
    ∀ w : ℂ, (↑(H.filter (fun i => w ∈ hyperbolicBall (U K) (shiftPoint c s g i)
      (ENNReal.ofReal (κ * shiftTheta p c Γ s)))).card : ℝ) ≤ C * shiftLog p c Γ s := by
  classical
  intro w
  by_cases hn : H.Nonempty
  · let first := H.min' hn
    let last := H.max' hn
    let lag := fun i => shiftLag g (i + shiftBlock g)
    have hi := H.min'_mem hn
    have hj := H.max'_mem hn
    have hs : StrictMono lag := fun i j hij =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
        (Nat.add_lt_add_right hij (shiftBlock g)) hg.2.2.1) _
    have hlag (i : ℕ) (hi : i ∈ H) : lag i ∈ Finset.Icc s.lo s.hi :=
      (shift_lag_data he hg (hmark i hi).1).2.2.2.2.2.2
    have hle : first ≤ last := H.min'_le _ hj
    have hS : H.image lag ⊆ Finset.Icc (lag first) (lag last) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_Icc.mpr ⟨hs.monotone (H.min'_le _ hi), hs.monotone (H.le_max' _ hi)⟩
    have hh := hcount (lag first) (lag last) (Finset.mem_Icc.mp (hlag first hi)).1
      (hs.monotone hle) (Finset.mem_Icc.mp (hlag last hj)).2
      (hshort first hi last hj hle) (H.image lag) hS (by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
        exact ⟨(shift_lag_data he hg (hmark i hi).1).2.2.2.1, (hmark i hi).2⟩) w
    have hc : (H.image lag).filter (fun t => w ∈ hyperbolicBall (U K) (lagPoint c s.x s.q t)
        (ENNReal.ofReal (κ * shiftTheta p c Γ s))) =
        (H.filter (fun i => w ∈ hyperbolicBall (U K) (shiftPoint c s g i)
          (ENNReal.ofReal (κ * shiftTheta p c Γ s)))).image lag := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, ht⟩
        exact ⟨i, ⟨hi, ht⟩, rfl⟩
      · rintro ⟨i, ⟨hi, ht⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, ht⟩
    rw [hc, Finset.card_image_of_injective _ hs.injective] at hh
    exact hh
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using hCL

open Specs.YeChenExp.CTruncDef (chainDirectionalLoss centeredGreen)
open Specs.YeChenExp.CTruncation (chainTruncation_marked_bound_type)

/-- Apply the directional bound to a finite enumeration of the available marks. -/
private theorem inclusion_good_direction
    {U : ℝ → Set ℂ} {r K ρ N C : ℝ} {ξ : Specs.YeChenExp.Base.T}
    (htrunc : ∀ (m : ℕ) (z : Fin m → ℂ),
      (∀ i, z i ∈ U K ∧ r ≤ ‖z i‖ ∧ centeredGreen (U K) (z i) ≤ ENNReal.ofReal 1) →
      (∀ w : ℂ, (↑(Finset.univ.filter (fun i =>
        w ∈ hyperbolicBall (U K) (z i) (ENNReal.ofReal ρ))).card : ℝ) ≤ N) →
      (∑ i, (centeredGreen (U K) (z i)).toReal * chainPoissonKernel (chainChart U K (z i)) ξ.val)
        ≤ C * N * (ρ ^ 2)⁻¹ * chainDirectionalLoss U r K ξ)
    (H : Finset ℕ) (z : ℕ → ℂ)
    (hmark : ∀ i ∈ H, z i ∈ U K ∧ r ≤ ‖z i‖ ∧ centeredGreen (U K) (z i) ≤ ENNReal.ofReal 1)
    (hcount : ∀ w : ℂ, (↑(H.filter (fun i =>
      w ∈ hyperbolicBall (U K) (z i) (ENNReal.ofReal ρ))).card : ℝ) ≤ N) :
    (∑ i ∈ H, (centeredGreen (U K) (z i)).toReal * chainPoissonKernel (chainChart U K (z i)) ξ.val)
      ≤ C * N * (ρ ^ 2)⁻¹ * chainDirectionalLoss U r K ξ := by
  classical
  let e := H.equivFin.symm
  let w := fun i : Fin H.card => z (e i)
  have hc (y : ℂ) : (↑(Finset.univ.filter (fun i =>
      y ∈ hyperbolicBall (U K) (w i) (ENNReal.ofReal ρ))).card : ℝ) ≤ N := by
    let f (i : ℕ) : ℕ := if y ∈ hyperbolicBall (U K) (z i) (ENNReal.ofReal ρ) then 1 else 0
    have heq : (∑ i : Fin H.card, f (e i)) = ∑ i ∈ H, f i :=
      (e.sum_comp fun i => f i).trans (Finset.sum_subtype H (fun _ => Iff.rfl) f).symm
    rw [Finset.card_filter]
    change (↑(∑ i : Fin H.card, f (e i)) : ℝ) ≤ N
    rw [heq]
    simpa only [Finset.card_filter] using hcount y
  let f (z : ℂ) := (centeredGreen (U K) z).toReal *
    chainPoissonKernel (chainChart U K z) ξ.val
  have heq : (∑ i : Fin H.card, f (w i)) = ∑ i ∈ H, f (z i) :=
    (e.sum_comp fun i => f (z i)).trans (Finset.sum_subtype H (fun _ => Iff.rfl) (fun i => f (z i))).symm
  change (∑ i ∈ H, f (z i)) ≤ _
  rw [← heq]
  exact htrunc H.card w (fun i => hmark _ (e i).property) hc

private theorem inclusion_moment_sum_active {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {U : ℝ → Set ℂ} {K : ℝ} {ξ : Specs.YeChenExp.Base.T} :
    momentSum c Γ s g U K ξ =
      ∑ i ∈ inclusionActive c Γ s g K,
        (centeredGreen (U K) (shiftPoint c s g i)).toReal *
          chainPoissonKernel (chainChart U K (shiftPoint c s g i)) ξ.val := by
  classical
  unfold momentSum Specs.YeChenExp.CMomentDef.momentSum inclusionActive
  rw [Finset.sum_filter]
  rfl

end ComparisonGeometry

private theorem radius_deficit_le_exp {e β : ℕ → ℝ} {b i : ℕ} {a : ℝ}
    (he₀ : 0 ≤ e 0) (he : ∀ j < i, e j ≤ 1)
    (hstep : ∀ j < i, a * (1 - e j) * β (j + b) ^ 2 ≤ e (j + 1) - e j) :
    1 - e i ≤ Real.exp (-a * ∑ j ∈ Finset.range i, β (j + b) ^ 2) := by
  induction i with
  | zero => simpa using he₀
  | succ i ih =>
    have hp := ih (fun j hj => he j (by omega)) (fun j hj => hstep j (by omega))
    have hstep' := hstep i (by omega)
    have hbound := Real.add_one_le_exp (-a * β (i + b) ^ 2)
    have hnonneg : 0 ≤ 1 - e i := sub_nonneg.mpr (he i (by omega))
    rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    calc
      _ ≤ (1 - e i) * (1 - a * β (i + b) ^ 2) := by linarith
      _ ≤ (1 - e i) * Real.exp (-a * β (i + b) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hnonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

private theorem inverse_scale_log_bound {θ C₀ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC₀ : Real.exp 1 ≤ C₀) :
    1 ≤ Real.log (C₀ / θ) ∧ Real.log (C₀ / θ) ≤ C₀ * θ⁻¹ := by
  have hp := (Real.exp_pos (1 : ℝ)).trans_le hC₀
  have hq : 0 < C₀ / θ := div_pos hp hθ
  refine ⟨(Real.le_log_iff_exp_le hq).2 ?_, ?_⟩
  · exact hC₀.trans ((le_div_iff₀ hθ).2 (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hθ1)]))
  · rw [← div_eq_mul_inv]
    linarith [Real.log_le_sub_one_of_pos hq]

open Specs.YeChenExp.CShiftData in
/-- A lower prefix energy and the block energy bound force a one-block lag span to be short in the sense of the counting hypothesis. -/
private theorem inclusion_short_lag_window {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {Dₛ η δ E : ℝ} (hD : 0 < Dₛ) (hη : 0 < η)
    (hg : IsShiftProgression c Γ s g)
    (hblock : ∀ i, i + shiftBlock g ≤ g.N →
      shiftPrefixEnergy c Γ s g (i + shiftBlock g) - shiftPrefixEnergy c Γ s g i ≤ Dₛ)
    (hsmall : (1 + η) * Dₛ ≤ η * (δ * E))
    {i j : ℕ} (hi : i + shiftBlock g ≤ g.N)
    (hPi : δ * E ≤ shiftPrefixEnergy c Γ s g i)
    (hij : i ≤ j) (hspan : j - i ≤ shiftBlock g) :
    (shiftLag g j : ℝ) ≤ (1 + η) * (shiftLag g i : ℝ) := by
  let b := shiftBlock g
  let P := shiftPrefixEnergy c Γ s g
  have hbT : b * g.d = g.T := Nat.div_mul_cancel hg.2.2.2.1
  have hb : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    simp [hb0] at hbT
    exact hg.1.ne' hbT.symm
  have hzero : P 0 = 0 := by simp [P, Specs.YeChenExp.CShiftData.shiftPrefixEnergy]
  have hmono : Monotone P := monotone_nat_of_le_succ fun k => by
    change (∑ j ∈ Finset.range k, _) ≤ ∑ j ∈ Finset.range (k + 1), _
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (shiftHeight c Γ s g k)]
  have hprefix : ∀ k, k * b ≤ g.N → P (k * b) ≤ k * Dₛ := by
    intro k
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      rw [Nat.succ_mul]
      intro hk
      have hstep := hblock (k * b) hk
      have hl := ih (by omega)
      push_cast
      linarith
  have hle : i ≤ (i / b + 1) * b := by
    have hrem := Nat.mod_lt i hb
    have hdiv := Nat.mod_add_div i b
    rw [Nat.add_mul, one_mul, Nat.mul_comm b (i / b)] at *
    omega
  have hge : (i / b + 1) * b ≤ i + b := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self i b) _
  have hcast : (i / b : ℕ) * g.T ≤ shiftLag g i := by
    rw [← hbT, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self i b)).trans (Nat.le_add_left _ _)
  have hTp : (0 : ℝ) < g.T := by exact_mod_cast hg.1
  have hq : ((i / b : ℕ) : ℝ) ≤ (shiftLag g i : ℝ) / g.T := by
    apply (le_div_iff₀ hTp).2
    exact_mod_cast hcast
  have hP := (hmono hle).trans (hprefix _ (hge.trans hi))
  push_cast at hP
  have hP' : P i ≤ ((shiftLag g i : ℝ) / g.T + 1) * Dₛ :=
    hP.trans (mul_le_mul_of_nonneg_right (add_le_add_left hq 1) hD.le)
  have ht : (g.T : ℝ) ≤ η * (shiftLag g i : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (hPi.trans hP') hη.le
    have hd : 1 ≤ η * ((shiftLag g i : ℝ) / g.T) := by
      apply le_of_mul_le_mul_right _ hD
      nlinarith [hsmall, hh]
    have hd' : (1 : ℝ) ≤ (η * (shiftLag g i : ℝ)) / g.T := by
      simpa [mul_div_assoc] using hd
    simpa using (le_div_iff₀ hTp).mp hd'
  have hj : shiftLag g j ≤ shiftLag g i + g.T := by
    change g.t₀ + j * g.d ≤ (g.t₀ + i * g.d) + g.T
    rw [← hbT]
    have h := Nat.mul_le_mul_right g.d (show j ≤ i + b by omega)
    rw [Nat.add_mul] at h
    omega
  have hj' : (shiftLag g j : ℝ) ≤ (shiftLag g i : ℝ) + g.T := by exact_mod_cast hj
  linarith

open Specs.YeChenExp.CTruncDef (chainDirectionalLoss) in
private theorem inclusion_directional_integral :
    ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
      {U : ℝ → Set ℂ} {ν : ChainDrivingKernel} {r : ℝ},
      IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
      HasChainVariation U (chainEndTime Ω) ν → 0 < r →
      let J := chainEndTime Ω
      let ω := chainDrivingMeasure J ν
      let α := fun q : ℝ × Specs.YeChenExp.Base.T => chainDirectionalLoss U r q.1 q.2
      (∃ α₀ : ℝ × Specs.YeChenExp.Base.T → ℝ, Measurable α₀ ∧ α₀ =ᵐ[ω] α) ∧
      Integrable α ω ∧ (∀ᵐ q ∂ω, 0 ≤ α q) ∧
      (∫ q, α q ∂ω) ≤ min J (C * (chainInitialRadius Ω / r)) ∧
      ω {q | 1 / 2 < α q} ≤ ENNReal.ofReal (2 * min J (C * (chainInitialRadius Ω / r))) := by
  classical
  obtain ⟨_, C, hC, h⟩ := chainDirectionalTruncation
  refine ⟨C, hC, ?_⟩
  intro n Ω U ν r hΩ hU hν hr
  dsimp only
  let J := chainEndTime Ω
  let ω := chainDrivingMeasure J ν
  let S := Icc (0 : ℝ) J
  let α := fun q : ℝ × Specs.YeChenExp.Base.T => chainDirectionalLoss U r q.1 q.2
  obtain ⟨hα, _, _, hinitial, hm, _, _, hmean, _⟩ := h hΩ hU hν r hr
  obtain ⟨hfinite, hmass, _⟩ := chainDrivingMeasure_integrals J ν hν.1
  let : IsFiniteMeasure ω := hfinite
  have hω : ∀ᵐ q ∂ω, q.1 ∈ S := by
    let : ProbabilityTheory.IsMarkovKernel ν := hν.1
    exact Measure.ae_compProd_of_ae_fst ν measurableSet_Icc (ae_restrict_mem measurableSet_Icc)
  let V := S ×ˢ (univ : Set Specs.YeChenExp.Base.T)
  have hV : MeasurableSet V := measurableSet_Icc.prod MeasurableSet.univ
  let α₀ := V.indicator α
  have hmeas : Measurable α₀ := by
    apply measurable_of_restrict_of_restrict_compl hV
    · let e : ↑V → S × Specs.YeChenExp.Base.T :=
        fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
      have he : Measurable e :=
        ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
          (measurable_snd.comp measurable_subtype_coe)
      have heq : V.domRestrict α₀ =
          (fun q : S × Specs.YeChenExp.Base.T => chainDirectionalLoss U r q.1 q.2) ∘ e := by
        funext q
        exact indicator_of_mem q.2 α
      rw [heq]
      exact hm.comp he
    · have heq : Vᶜ.domRestrict α₀ = fun _ => 0 := by
        funext q
        exact indicator_of_notMem q.2 α
      rw [heq]
      exact measurable_const
  have hae : α₀ =ᵐ[ω] α :=
    hω.mono fun q hq => indicator_of_mem (show q ∈ V from ⟨hq, mem_univ _⟩) α
  have hαae : ∀ᵐ q ∂ω, α q ∈ Icc (0 : ℝ) 1 :=
    hω.mono fun q hq => (hα q.1 hq).2.2 q.2
  have hInt : Integrable α ω := by
    apply (integrable_const (1 : ℝ)).mono' (hmeas.aestronglyMeasurable.congr hae)
    filter_upwards [hαae] with q hq
    exact (Real.norm_of_nonneg hq.1).symm ▸ hq.2
  have hnonneg : ∀ᵐ q ∂ω, 0 ≤ α q := hαae.mono fun _ hq => hq.1
  have hmassJ : ω.real univ ≤ J := by
    have hJ : 0 ≤ J := by
      have hmono := inclusion_chainTime_mono hΩ (Fin.zero_le (Fin.last n))
      change Real.log (chainInitialRadius Ω / chainInitialRadius Ω) ≤ J at hmono
      simpa using hmono
    simp [Measure.real, show ω univ = ENNReal.ofReal J from hmass, ENNReal.toReal_ofReal hJ]
  have hbound : (∫ q, α q ∂ω) ≤ min J (C * (chainInitialRadius Ω / r)) := by
    refine le_min ?_ (hmean.trans hinitial)
    have hM := integral_mono_ae hInt (integrable_const (1 : ℝ))
      (hαae.mono fun _ hq => hq.2)
    exact hM.trans (by simpa using hmassJ)
  refine ⟨⟨α₀, hmeas, hae⟩, hInt, hnonneg, hbound, ?_⟩
  have hmkv := mul_meas_ge_le_lintegral₀ hInt.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal (1 / 2 : ℝ))
  have hsub : {q | 1 / 2 < α q} ⊆
      {q | ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal (α q)} :=
    fun q hq => ENNReal.ofReal_le_ofReal hq.le
  have hli : (∫⁻ q, ENNReal.ofReal (α q) ∂ω) = ENNReal.ofReal (∫ q, α q ∂ω) :=
    (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
  have ht : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc
    ω {q | 1 / 2 < α q} = ENNReal.ofReal 2 *
        (ENNReal.ofReal (1 / 2 : ℝ) * ω {q | 1 / 2 < α q}) := by rw [← mul_assoc, ht, one_mul]
    _ ≤ ENNReal.ofReal 2 * (∫⁻ q, ENNReal.ofReal (α q) ∂ω) :=
      mul_le_mul_right ((mul_le_mul_right (measure_mono hsub) _).trans hmkv) _
    _ ≤ _ := by rw [hli, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by linarith)

section UniformReduction

open Specs.YeChenExp.CShiftData Specs.YeChenExp.CShiftCompare

private theorem comparison_eventually_small {l : Filter ℕ} {p : ShiftParameters} {cs : ℕ → ℂ}
    {Γs : ℕ → Set ℂ} {S : ℕ → ShiftInterval} (hS : IsShiftComparisonFamily l p cs Γs S)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n in l, shiftSigma (cs n) (Γs n) (S n) < 1 / 2 ∧
      D * shiftSigma (cs n) (Γs n) (S n) ^ (1 / 2 : ℝ) ≤ ε * shiftEnergy (cs n) (Γs n) (S n) := by
  obtain ⟨hE₀, _, _, _, _, _, hdata, hlim, hlittle⟩ := hS
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hlittle.bound (div_pos hε hD)] with n hσ hr
  let c := cs n
  let Γ := Γs n
  let s := S n
  obtain ⟨_, _, _, _, hE, hEE, hσ₀⟩ := hdata n
  have hE₀pos : 0 < p.E₀ := by linarith
  have hθ : 0 < shiftTheta p c Γ s := div_pos hE hE₀pos
  have hθ1 : shiftTheta p c Γ s ≤ 1 := (div_le_one hE₀pos).2 hEE
  have hpow : shiftSigma c Γ s ^ (1 / 2 : ℝ) ≤ shiftSigma c Γ s ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hσ₀ ((le_of_lt hσ).trans (by norm_num)) (by norm_num)
  change ‖shiftSigma c Γ s ^ (1 / 8 : ℝ)‖ ≤ ε / D * ‖shiftTheta p c Γ s ^ 4‖ at hr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hσ₀.le _), Real.norm_of_nonneg (pow_nonneg hθ.le _)] at hr
  have hθ4 : shiftTheta p c Γ s ^ 4 ≤ shiftTheta p c Γ s :=
    by simpa using (pow_le_pow_of_le_one hθ.le hθ1 (show 1 ≤ (4 : ℕ) by norm_num))
  have hθE : shiftTheta p c Γ s ≤ shiftEnergy c Γ s := div_le_self hE.le hE₀
  refine ⟨hσ, ?_⟩
  calc
    _ ≤ D * (ε / D * (shiftTheta p c Γ s ^ 4)) :=
      mul_le_mul_of_nonneg_left (hpow.trans hr) hD.le
    _ = ε * shiftTheta p c Γ s ^ 4 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hθ4.trans hθE) hε.le

/-- Iterate the one-step radius gain and convert the exponential bound on the deficit into a lower bound for the radius ratio. -/
private theorem inclusion_shift_radius_lower {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {p : ShiftParameters} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (hE : 0 < shiftEnergy c Γ s) (hE₀ : 1 ≤ p.E₀) (hEE : shiftEnergy c Γ s ≤ p.E₀)
    (hinit : 0 < shiftRadiusRatio c Γ s g 0 (shiftBlock g))
    (hUpper : ∀ j, j + shiftBlock g ≤ g.N → shiftRadiusRatio c Γ s g j (shiftBlock g) ≤ 1)
    (hstep : ∀ j, j + shiftBlock g < g.N →
      let e := shiftRadiusRatio c Γ s g j (shiftBlock g)
      a * (1 - e) * shiftHeight c Γ s g (j + shiftBlock g) ^ 2 ≤
        shiftRadiusRatio c Γ s g (j + 1) (shiftBlock g) - e)
    {i : ℕ} (hi : i + shiftBlock g ≤ g.N)
    (hB : δ * shiftEnergy c Γ s / 2 ≤
      shiftPrefixEnergy c Γ s g (i + shiftBlock g) - shiftPrefixEnergy c Γ s g (shiftBlock g)) :
    (a * δ / 2 * p.E₀ / (1 + a * δ / 2 * p.E₀)) * shiftTheta p c Γ s ≤
      shiftRadiusRatio c Γ s g i (shiftBlock g) := by
  let b := shiftBlock g
  let e := fun j => shiftRadiusRatio c Γ s g j b
  let β := shiftHeight c Γ s g
  let E := shiftEnergy c Γ s
  let α := a * δ / 2
  have hα : 0 < α := by dsimp [α]; positivity
  have hsum : ∑ j ∈ Finset.range i, β (j + b) ^ 2 =
      shiftPrefixEnergy c Γ s g (i + b) - shiftPrefixEnergy c Γ s g b := by
    rw [← Nat.Ico_zero_eq_range i, Finset.sum_Ico_add' (fun j => β j ^ 2) 0 i b]
    simp only [zero_add, Finset.sum_Ico_eq_sub _ (Nat.le_add_left b i)]
    rfl
  have hdef := radius_deficit_le_exp (e := e) (β := β) (i := i) (b := b) hinit.le
    (fun j hj => hUpper j (by omega)) (fun j hj => hstep j (by omega))
  rw [hsum] at hdef
  have hbnd : 1 - e i ≤ Real.exp (-(α * E)) := by
    refine hdef.trans (Real.exp_le_exp.mpr ?_)
    have hh := mul_le_mul_of_nonneg_left hB ha.le
    dsimp [α, E] at *
    linarith
  have hx : 0 < α * E := mul_pos hα hE
  have hden : 0 < 1 + α * E := by linarith
  have hden₀ : 0 < 1 + α * p.E₀ := by nlinarith
  have hexp : Real.exp (-(α * E)) ≤ (1 + α * E)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hden (by linarith [Real.add_one_le_exp (α * E)])
  have he' : α * E / (1 + α * E) ≤ e i := by
    have h := hbnd.trans hexp
    have heq : α * E / (1 + α * E) = 1 - (1 + α * E)⁻¹ := by field_simp; ring
    rw [heq]
    linarith
  have hscale : (α * p.E₀ / (1 + α * p.E₀)) * shiftTheta p c Γ s =
      α * E / (1 + α * p.E₀) := by
    change (α * p.E₀ / (1 + α * p.E₀)) * (E / p.E₀) = _
    have hpos : 0 < p.E₀ := by linarith
    field_simp
  change (α * p.E₀ / (1 + α * p.E₀)) * shiftTheta p c Γ s ≤ e i
  rw [hscale]
  exact (div_le_div_of_nonneg_left hx.le hden
    (add_le_add_right (mul_le_mul_of_nonneg_left hEE hα.le) 1)).trans he'

end UniformReduction

open Specs.YeChenExp.CShiftData Specs.YeChenExp.CShiftCompare Specs.YeChenExp.CSpacing
  Specs.YeChenExp.CEnergyDef Specs.YeChenExp.CInclusionLoss Specs.YeChenExp.CTruncDef
  Specs.YeChenExp.CClosePairs Specs.YeChenExp.CFarPairs Specs.YeChenExp.CFirstRow
  Specs.YeChenExp.CMoments Specs.YeChenExp.Geometry
open private green_height_retained from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
open private chain_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz

set_option maxHeartbeats 2500000 in
theorem comparison_inclusion_loss_family : comparison_inclusion_loss_family_type := by
  classical
  intro ε δ D hε hδ hD
  obtain ⟨jc, hjc, hc⟩ := comparison_close_pairs_family ε δ D hε hδ hD
  obtain ⟨jf, hjf, hf⟩ := comparison_far_pairs_family ε δ D hε hδ hD
  obtain ⟨jm, hjm, hm⟩ := comparison_moments_family ε δ D hε hδ hD
  obtain ⟨jh, hjh, hh⟩ := green_height_retained (show (0 : ℝ) < 1 by norm_num)
  let j₀ := min (min jc jf) (min jm jh)
  have hj₀ : 0 < j₀ := lt_min (lt_min hjc hjf) (lt_min hjm hjh)
  refine ⟨j₀, hj₀, ?_⟩
  intro E₀ η M hE₀ hη hM
  obtain ⟨c₀, _, Cc, _, _, hCc, hc⟩ := hc E₀ η M hE₀ hη hM
  obtain ⟨Cf, hCf, hf⟩ := hf E₀ hE₀
  obtain ⟨_, _, hm⟩ := hm E₀ hE₀
  obtain ⟨gain, _, hgain, _, hgainStep⟩ := shift_compare_family
  let a := gain * δ / 2 * E₀ / (1 + gain * δ / 2 * E₀)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨_, _, hr⟩ := first_row a ha
  obtain ⟨Cr, hCr, hr⟩ := hr M hM
  obtain ⟨κc, hκc, hmultiplicity⟩ := commonDomain_multiplicity a ha
  obtain ⟨Cm, hCm, hcount⟩ := hmultiplicity M hM
  obtain ⟨ρ, _, Ct, hρ, _, hCt, hmarked⟩ := chainTruncation_marked_bound 1 zero_lt_one
  obtain ⟨Cd, hCd, hdirection⟩ := inclusion_directional_integral
  let κ := min κc ρ
  have hκ : 0 < κ := lt_min hκc hρ
  let C₀ := max (Real.exp 1) c₀
  have hC₀ : Real.exp 1 ≤ C₀ := le_max_left _ _
  have hC₀p : 0 < C₀ := (Real.exp_pos _).trans_le hC₀
  let C₂ := Cc * C₀ ^ 2 + 2 * Cf * Cr * (C₀ ^ 3 + C₀)
  let Cg := Ct * Cm * (κ ^ 2)⁻¹
  let Cα := max 1 Cd
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hCg : 0 < Cg := by dsimp [Cg]; positivity
  have hCα : 0 < Cα := zero_lt_one.trans_le (le_max_left _ _)
  let C := 1 + C₂ + Cg + Cm + 2 * Cα +
    2 * (Cg * C₀ * Cα + Real.sqrt (2 * Cα) * Real.sqrt C₂)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C₀, a, κ, C, hC₀, ha, hκ, hC, ?_⟩
  intro l p cs Γs S hS hpE hpη hpM hpj hpC
  have hjc' : p.j₀ ≤ jc := hpj.trans (min_le_left _ _ |>.trans (min_le_left _ _))
  have hjf' : p.j₀ ≤ jf := hpj.trans (min_le_left _ _ |>.trans (min_le_right _ _))
  have hjm' : p.j₀ ≤ jm := hpj.trans (min_le_right _ _ |>.trans (min_le_left _ _))
  have hjh' : p.j₀ ≤ jh := hpj.trans (min_le_right _ _ |>.trans (min_le_right _ _))
  have hsmall := comparison_eventually_small hS
    (ε := min (δ / 2) (η * δ / (1 + η))) (lt_min (by positivity) (by positivity)) hD
  obtain ⟨_, _, hgain'⟩ := hgainStep 1 zero_lt_one
  filter_upwards [hc l p cs Γs S hS hpE hpη hpM hjc' (hpC ▸ le_max_right _ _),
    hf l p cs Γs S hS hpE hjf',
    hm l p cs Γs S hS hpE hjm', hsmall, hgain' l p cs Γs S hS 1 zero_lt_one] with n hnC hnF hnM hs hG
  dsimp only
  let c := cs n
  let Γ := Γs n
  let s := S n
  let E := shiftEnergy c Γ s
  let σ := shiftSigma c Γ s
  let θ := shiftTheta p c Γ s
  let L := shiftLog p c Γ s
  let Ω := momentChain c Γ s
  let J := chainEndTime Ω
  let Dₛ := D * σ ^ (1 / 2 : ℝ)
  obtain ⟨he, hdef, hpacking, hJsmall, hE, hEE, hσ₀⟩ := hS.2.2.2.2.2.2.1 n
  have hθ : 0 < θ := div_pos hE (by linarith)
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith : 0 < p.E₀)).mpr hEE
  have hLbound : 1 ≤ L ∧ L ≤ C₀ * θ⁻¹ := by
    change 1 ≤ Real.log (p.C₀ / θ) ∧ Real.log (p.C₀ / θ) ≤ C₀ * θ⁻¹
    rw [hpC]
    exact inverse_scale_log_bound hθ hθ1 hC₀
  have hL : 0 ≤ L := zero_le_one.trans hLbound.1
  have hθinv : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hθ1
  have hmax : 1 ≤ shiftMax p c Γ s := by
    have hA : 0 < p.A := zero_lt_one.trans_le hS.2.2.2.2.2.1
    have hpos : 0 < p.A * θ ^ (-3 : ℤ) * L :=
      mul_pos (mul_pos hA (zpow_pos hθ _)) (zero_lt_one.trans_le hLbound.1)
    exact Nat.pos_of_ne_zero (fun hz => by
      have ht := Nat.le_ceil (p.A * θ ^ (-3 : ℤ) * L)
      change Nat.ceil (p.A * θ ^ (-3 : ℤ) * L) = 0 at hz
      rw [hz, Nat.cast_zero] at ht
      exact hpos.not_ge ht)
  have hΩ := inclusion_momentChain_finite he hdef
  have hJ : J = shiftRadiusDrop c Γ s := momentChain_endTime c Γ s he.2.2.2.1
  have hDs : 0 < Dₛ := mul_pos hD (Real.rpow_pos_of_pos hσ₀ _)
  have hDsE : Dₛ ≤ δ * E / 2 := by
    have hb := hs.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hE.le)
    linarith
  have hDsη : (1 + η) * Dₛ ≤ η * (δ * E) := by
    have hb := hs.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hE.le)
    have hh' : Dₛ ≤ (η * (δ * E)) / (1 + η) := by
      change Dₛ ≤ (η * δ / (1 + η)) * E at hb
      convert hb using 1
      ring
    simpa [mul_comm] using (le_div_iff₀ (show 0 < 1 + η by linarith)).mp hh'
  intro g χ hret hg hcov hχ hI hlast hblock hwide
  let b := shiftBlock g
  let i₁ := shiftMiddleFirst c Γ s g
  let i₂ := shiftMiddleLast c Γ s g
  let P := shiftPrefixEnergy c Γ s g
  let I := shiftMiddle c Γ s g
  change i₂ + 2 * b ≤ g.N at hlast
  change (∀ i, i₁ - b ≤ i → i ≤ i₂ + b → δ * E ≤ P i ∧ δ * E ≤ P (g.N + 1) - P i) at hwide
  have hfirstI : i₁ ∈ I := by
    change Specs.YeChenExp.CShiftData.shiftMiddleFirst c Γ s g ∈ I
    rw [Specs.YeChenExp.CShiftData.shiftMiddleFirst, dite_eq_left hI]
    exact I.min'_mem hI
  have hbetween (i : ℕ) (hi : i ∈ I) : i₁ ≤ i ∧ i ≤ i₂ := by
    change Specs.YeChenExp.CShiftData.shiftMiddleFirst c Γ s g ≤ i ∧
      i ≤ Specs.YeChenExp.CShiftData.shiftMiddleLast c Γ s g
    rw [Specs.YeChenExp.CShiftData.shiftMiddleFirst, Specs.YeChenExp.CShiftData.shiftMiddleLast,
      dite_eq_left hI, dite_eq_left hI]
    exact ⟨I.min'_le i hi, I.le_max' i hi⟩
  have hb₁ : b ≤ i₁ := by
    by_contra! h
    have hz := (hwide 0 (Nat.sub_eq_zero_of_le h.le ▸ le_rfl) (Nat.zero_le _)).1
    have hz' : P 0 = 0 := by simp [P, Specs.YeChenExp.CShiftData.shiftPrefixEnergy]
    change δ * E ≤ P 0 at hz
    rw [hz'] at hz
    exact (mul_pos hδ hE).not_ge hz
  have hv (i : ℕ) (hi : i + b ≤ g.N) :
      (shiftGreenAtZero c Γ s g i b).toReal ≤ 1 :=
    inclusion_outer_height he hdef hΩ hg jh hh (hJsmall.trans hjh') hs.1 i hi
  have hratioWide (i : ℕ) (hil : i₁ - b ≤ i) (hir : i ≤ i₂) :
      a * θ ≤ shiftRadiusRatio c Γ s g i b := by
    have hiN : i + b ≤ g.N := by omega
    have hP : δ * E ≤ P (i + b) := (hwide (i + b) (by omega) (by omega)).1
    have hbN : 0 + b ≤ g.N := by omega
    have hPb := hblock 0 hbN
    change P (0 + b) - P 0 ≤ Dₛ at hPb
    simp [P, Specs.YeChenExp.CShiftData.shiftPrefixEnergy] at hPb
    have hB : δ * E / 2 ≤ P (i + b) - P b := by
      change P b ≤ Dₛ at hPb
      linarith
    have hsG (j : ℕ) (hj : j + b ≤ g.N) :=
      hG g hg hcov 1 le_rfl hmax j (by simpa [Specs.YeChenExp.CShiftData.shiftOffset] using hj)
    have hin : 0 < shiftRadiusRatio c Γ s g 0 b := by
      simpa [Specs.YeChenExp.CShiftData.shiftOffset] using (hsG 0 (by omega)).2.1
    have hu (j : ℕ) (hj : j + b ≤ g.N) : shiftRadiusRatio c Γ s g j b ≤ 1 := by
      simpa [Specs.YeChenExp.CShiftData.shiftOffset] using (hsG j hj).2.2.1
    have hstep (j : ℕ) (hj : j + b < g.N) := (hsG j hj.le).2.2.2.2.2.2
    have h := inclusion_shift_radius_lower hgain hδ hE hS.1 hEE hin hu
      (fun j hj => by
        have hh' := hstep j hj
        simp only [Specs.YeChenExp.CShiftData.shiftOffset, one_mul] at hh'
        exact hh' hj (hv j hj.le)) hiN hB
    simpa [a, hpE] using h
  have hratio (i : ℕ) (hi : i ∈ I) : a * θ ≤ shiftRadiusRatio c Γ s g i b :=
    hratioWide i ((Nat.sub_le _ _).trans (hbetween i hi).1) (hbetween i hi).2
  have hi₁N : i₁ + b ≤ g.N := by have := (hbetween i₁ hfirstI).2; omega
  have hrowLag : (shiftLag g (i₁ + b) : ℝ) ≤ (1 + p.η) * shiftLag g i₁ := by
    rw [hpη]
    exact inclusion_short_lag_window hDs hη hg hblock hDsη hi₁N
      (hwide i₁ (by omega) (by have := (hbetween i₁ hfirstI).2; omega)).1
      (by omega) (by omega)
  have hrow := (hr p c Γ s g hpM hS.2.1 hS.2.2.2.2.1 hθ hθ1 he hpacking hg hI
    hb₁ hi₁N hrowLag (fun i hi hi' => hratioWide i hi (hi'.trans (hbetween i₁ hfirstI).2))).2
  obtain ⟨U₀, ν₀, hU₀, hν₀, _⟩ := exists_chainVariation Ω hΩ
  let loss := ∑ i ∈ I, ((shiftGreenAtZero c Γ s g i b).toReal ^ 2 -
    shiftHeight c Γ s g (i + b) ^ 2)
  suffices hmain : ∀ (U : ℝ → Set ℂ) (ν : ChainDrivingKernel),
      let ω := chainDrivingMeasure J ν
      let f := fun q : ℝ × Specs.YeChenExp.Base.T => momentSum c Γ s g U q.1 q.2
      let α := fun q : ℝ × Specs.YeChenExp.Base.T => chainDirectionalLoss U s.rStar q.1 q.2
      IsChainInterpolation Ω U → HasChainVariation U J ν →
      (Integrable (fun q => f q ^ 2) ω ∧
        (∫ q, f q ^ 2 ∂ω) ≤ C * θ⁻¹ ^ 3 ∧
        (∫ q, α q ∂ω) ≤ min J (C * (chainInitialRadius Ω / s.rStar)) ∧
        min J (C * (chainInitialRadius Ω / s.rStar)) ≤ C * σ ∧
        ω {q | 1 / 2 < α q} ≤ ENNReal.ofReal (C * σ) ∧
        (∀ K ∈ Icc 0 J,
          let H := inclusionActive c Γ s g K
          (∀ i ∈ H, ∀ j ∈ H, i ≤ j → shiftLag g (j + b) < shiftLag g (i + b) + g.T) ∧
          (∀ i ∈ H,
            let ρ := Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + b))
            shiftPiece c Γ s g (i + b) ⊆ U K ∧ U K ⊆ shiftPiece c Γ s g i ∧
            a * θ * conformalRadius (U K) (shiftPoint c s g i) ≤ ρ ∧
            ρ ≤ conformalRadius (U K) (shiftPoint c s g i)) ∧
          (∀ y : ℂ, (↑(H.filter (fun i => y ∈ hyperbolicBall (U K) (shiftPoint c s g i)
            (ENNReal.ofReal (κ * θ)))).card : ℝ) ≤ C * L) ∧
          ∀ ξ : Specs.YeChenExp.Base.T, α (K, ξ) ≤ 1 / 2 →
            f (K, ξ) ≤ C * θ⁻¹ ^ 2 * L * α (K, ξ))) ∧
      loss ≤ C * θ⁻¹ ^ 3 * Real.sqrt σ by
    exact ⟨⟨U₀, ν₀, hU₀, hν₀⟩, fun U ν hU hν => (hmain U ν hU hν).1, (hmain U₀ ν₀ hU₀ hν₀).2⟩
  intro U ν ω f α hU hν
  let A := fun i (q : ℝ × Specs.YeChenExp.Base.T) => momentTerm c Γ s g U i q.1 q.2
  obtain ⟨hA, _, hfInt, hidentity, _, _⟩ := hnM g χ hret hg hcov hχ hI hlast hblock hwide U ν hU hν
  obtain ⟨hzero, hclose⟩ := (hnC g χ hret hg hcov hχ hI hlast hblock hwide).2 U ν hU hν
  have hfar (k : ℕ) (hk : 1 ≤ k) (hkb : k < b) :=
    (hnF g χ hret hg hcov hχ hI hlast hblock hwide U ν hU hν k hk hkb).2.2
  obtain ⟨hfsq, hsecond⟩ := comparison_second_moment ω A L (Cc * θ⁻¹ * L ^ 2) Cf
    (fun i hi => ⟨(hA i hi).1, (hA i hi).2.1, (hA i hi).2.2.2⟩) hzero hclose hfar hCf.le
  have hsq : (∫ q, f q ^ 2 ∂ω) ≤ C₂ * θ⁻¹ ^ 3 := by
    have hb := hsecond.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ 2 * Cf)) _)
    have hscale : Cc * θ⁻¹ * L ^ 2 + 2 * Cf * (Cr * (L ^ 3 + θ⁻¹ ^ 2 * L))
        ≤ C₂ * θ⁻¹ ^ 3 := by
      calc
        _ ≤ Cc * θ⁻¹ * (C₀ * θ⁻¹) ^ 2 +
          2 * Cf * (Cr * ((C₀ * θ⁻¹) ^ 3 + θ⁻¹ ^ 2 * (C₀ * θ⁻¹))) := by
          gcongr <;> exact hLbound.2
        _ = _ := by dsimp [C₂]; ring
    exact hb.trans hscale
  have hfinalbase : 0 ≤ Cg * C₀ * Cα + Real.sqrt (2 * Cα) * Real.sqrt C₂ := by positivity
  have hC₂C : C₂ ≤ C := by dsimp [C]; linarith
  have hCgC : Cg ≤ C := by dsimp [C]; linarith
  have hCmC : Cm ≤ C := by dsimp [C]; linarith
  have hCαC : 2 * Cα ≤ C := by dsimp [C]; linarith
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hCdα : Cd ≤ Cα := le_max_right _ _
  have hCα1 : 1 ≤ Cα := le_max_left _ _
  let R := chainInitialRadius Ω / s.rStar
  have hR : 0 ≤ R := (div_pos (conformalRadius_pos (chain_riemann (hΩ.2 0))) he.2.2.2.2.2.1).le
  have hσmin : min J R ≤ σ := by
    have hnonneg : 0 ≤ intervalMaxHeight c Γ s.x s.q s.m s.lo s.hi := by
      obtain ⟨⟨t, _, ht⟩, _⟩ :=
        intervalMaxHeight_spec c Γ s.x s.q s.m s.lo s.hi he.2.2.2.1
      rw [ht]
      exact ENNReal.toReal_nonneg
    change min J R ≤ intervalMaxHeight c Γ s.x s.q s.m s.lo s.hi +
      min (shiftRadiusDrop c Γ s) R
    rw [← hJ]
    linarith
  have hmin (d : ℝ) (hd : 1 ≤ d) : min J (d * R) ≤ d * σ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hσmin (zero_le_one.trans hd))
    rcases le_total J R with hh | hh
    · rw [min_eq_left hh]
      have hJn : 0 ≤ J := by
        have hx := inclusion_chainTime_mono hΩ (Fin.zero_le _ : 0 ≤ Fin.last (s.hi - s.lo))
        change Real.log (chainInitialRadius Ω / chainInitialRadius Ω) ≤ J at hx
        simpa using hx
      exact (min_le_left _ _).trans (by nlinarith [mul_nonneg hJn (sub_nonneg.mpr hd)])
    · rw [min_eq_right hh]
      exact min_le_right _ _
  obtain ⟨⟨α₀, hαM, hαeq⟩, hαInt, hαnonneg, hαIntBound, hαBad⟩ :=
    hdirection hΩ hU hν he.2.2.2.2.2.1
  have hα1 : (∫ q, α q ∂ω) ≤ Cα * σ :=
    hαIntBound.trans ((min_le_min_left _ (mul_le_mul_of_nonneg_right hCdα hR)).trans (hmin Cα hCα1))
  have hα2 : ω {q | 1 / 2 < α q} ≤ ENNReal.ofReal (2 * Cα * σ) :=
    hαBad.trans (ENNReal.ofReal_le_ofReal (by
      have hh := (min_le_min_left J (mul_le_mul_of_nonneg_right hCdα hR)).trans (hmin Cα hCα1)
      linarith))
  have hpoint (K : ℝ) (hK : K ∈ Icc 0 J) :
      let H := inclusionActive c Γ s g K
      (∀ i ∈ H, ∀ j ∈ H, i ≤ j → shiftLag g (j + b) < shiftLag g (i + b) + g.T) ∧
      (∀ i ∈ H,
        let ρ := Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (i + b))
        shiftPiece c Γ s g (i + b) ⊆ U K ∧ U K ⊆ shiftPiece c Γ s g i ∧
        a * θ * conformalRadius (U K) (shiftPoint c s g i) ≤ ρ ∧
        ρ ≤ conformalRadius (U K) (shiftPoint c s g i)) ∧
      (∀ y : ℂ, (↑(H.filter (fun i => y ∈ hyperbolicBall (U K) (shiftPoint c s g i)
        (ENNReal.ofReal (κ * θ)))).card : ℝ) ≤ Cm * L) ∧
      ∀ ξ : Specs.YeChenExp.Base.T, α (K, ξ) ≤ 1 / 2 →
        f (K, ξ) ≤ Cg * θ⁻¹ ^ 2 * L * α (K, ξ) := by
    dsimp only
    let H := inclusionActive c Γ s g K
    let z := shiftPoint c s g
    obtain ⟨hspan, hsub⟩ := inclusion_active_geometry hΩ hg hU hlast hK
    have hu := (hU.2.1 K hK).1
    have hmarks (i) (hi : i ∈ H) := by
      have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
      obtain ⟨hj, hb, ha'⟩ := hsub i hi
      exact inclusion_active_radius_height he hg hu hj hb ha' (by positivity) (hratio i hiI) (hv i hj)
    have hpacking' : ShortIntervalMultiplicityBound c Γ s.x s.q s.m s.lo s.hi p.η M := by
      simpa [hpM] using hpacking
    have hlag (i) (hi : i ∈ H) (j) (hj : j ∈ H) (hij : i ≤ j) :
        (shiftLag g (j + b) : ℝ) ≤ (1 + p.η) * (shiftLag g (i + b) : ℝ) := by
      have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
      obtain ⟨hil, hir⟩ := hbetween i hiI
      have hbT : b * g.d = g.T := Nat.div_mul_cancel hg.2.2.2.1
      have hgap : (j + b) - (i + b) ≤ b := by
        by_contra! hn
        have hle : i + b + b ≤ j + b := by omega
        have hm' := Nat.mul_le_mul_right g.d hle
        rw [Nat.add_mul, hbT] at hm'
        have hx := hspan i hi j hj hij
        change g.t₀ + (j + b) * g.d < g.t₀ + (i + b) * g.d + g.T at hx
        omega
      rw [hpη]
      exact inclusion_short_lag_window hDs hη hg hblock hDsη (by omega)
        (hwide (i + b) (by omega) (by omega)).1 (by omega) hgap
    have hmult := inclusion_active_multiplicity he hg
      (fun lo hi hlo hab hhi hshort B hB hmark =>
        hcount c Γ s.x s.q s.m s.lo s.hi lo hi p.η θ κ p.C₀ (U K) B
          (hpη ▸ hη) hpacking' hlo hab hhi hshort hB hu.1 hu.2.1 hu.2.2.1
          hθ hθ1 hκ (min_le_left _ _) (hpC ▸ hC₀) hmark)
      hlag (fun i hi => ⟨(hsub i hi).1, (hmarks i hi).2.2.1, (hmarks i hi).1, (hmarks i hi).2.1⟩)
      (mul_nonneg hCm.le hL)
    refine ⟨hspan, fun i hi => ⟨(hsub i hi).2.1, (hsub i hi).2.2, (hmarks i hi).1, (hmarks i hi).2.1⟩,
      hmult, ?_⟩
    intro ξ hgood
    have hterm := inclusion_good_direction (U := U) (K := K) (ρ := κ * θ)
      (fun m z hz hN =>
        (hmarked hΩ hU s.rStar he.2.2.2.2.2.1 K hK ξ hgood m z hz (κ * θ)
          (mul_pos hκ hθ) ((mul_le_of_le_one_right hκ.le hθ1).trans (min_le_right _ _))
          (Cm * L) hN).2)
      H z (fun i hi => (hmarks i hi).2.2) hmult
    have hκθ : Ct * (Cm * L) * ((κ * θ) ^ 2)⁻¹ = Cg * θ⁻¹ ^ 2 * L := by
      dsimp [Cg]
      field_simp
    rw [hκθ] at hterm
    change momentSum c Γ s g U K ξ ≤ _
    rw [inclusion_moment_sum_active]
    exact hterm
  have hαae : ∀ᵐ q ∂ω, q.1 ∈ Icc 0 J := by
    let : ProbabilityTheory.IsMarkovKernel ν := hν.1
    exact Measure.ae_compProd_of_ae_fst ν measurableSet_Icc (ae_restrict_mem measurableSet_Icc)
  have hαp (K : ℝ) (hK : K ∈ Icc 0 J) (ξ : Specs.YeChenExp.Base.T) : 0 ≤ α (K, ξ) := by
    obtain ⟨_, _, _, htr⟩ := chainDirectionalTruncation
    exact ((htr hΩ hU hν s.rStar he.2.2.2.2.2.1).1 K hK).2.2 ξ |>.1
  have hCb : Cd ≤ C := hCdα.trans (by linarith)
  refine ⟨⟨hfsq, hsq.trans (mul_le_mul_of_nonneg_right hC₂C (by positivity)),
    hαIntBound.trans (min_le_min_left _ (mul_le_mul_of_nonneg_right hCb hR)), hmin C hC1,
    hα2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCαC hσ₀.le)), ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨hspan, hsub, hmu, hgood⟩ := hpoint K hK
    exact ⟨hspan, hsub, fun y => (hmu y).trans (mul_le_mul_of_nonneg_right hCmC hL),
      fun ξ hξ => (hgood ξ hξ).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgC (sq_nonneg _)) hL)
          (hαp K hK ξ))⟩
  · let B := {q | 1 / 2 < α₀ q}
    have hB : MeasurableSet B := measurableSet_lt measurable_const hαM
    have hBμ : ω B ≤ ENNReal.ofReal (2 * Cα * σ) := by
      have hsets : B =ᵐ[ω] {q | 1 / 2 < α q} := hαeq.mono fun q hq => by
        change α₀ q = α q at hq
        change (1 / 2 < α₀ q) = (1 / 2 < α q)
        rw [hq]
      exact (measure_congr hsets).le.trans hα2
    have hf₀ : ∀ᵐ q ∂ω, 0 ≤ f q := Eventually.of_forall fun q =>
      Finset.sum_nonneg fun i hi => (hA i hi).2.1 q
    let : IsFiniteMeasure ω := (chainDrivingMeasure_integrals J ν hν.1).1
    have hgood := integral_le_of_weight_and_exception ω f α B (Cg * θ⁻¹ ^ 2 * L)
      hB hfInt hfsq hαInt hf₀ hαnonneg (by positivity) (by
        filter_upwards [hαae, hαeq] with q hq hqe hqB
        change α₀ q = α q at hqe
        exact (hpoint q.1 hq).2.2.2 q.2 (le_of_not_gt fun hh => hqB (by
          change 1 / 2 < α₀ q
          rwa [hqe])))
    have hbad : (ω B).toReal ≤ 2 * Cα * σ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBμ
      simpa [ENNReal.toReal_ofReal (show 0 ≤ 2 * Cα * σ by positivity)] using h
    have hσ1 : σ ≤ 1 := hs.1.le.trans (by norm_num)
    have hsqrtσ : σ ≤ Real.sqrt σ :=
      Real.le_sqrt_of_sq_le (by
        rw [pow_two]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hσ1 (show 0 ≤ σ from hσ₀.le))
    have hsqrtθ : Real.sqrt (θ⁻¹ ^ 3) ≤ θ⁻¹ ^ 3 := by
      have ht : 1 ≤ θ⁻¹ ^ 3 := one_le_pow₀ hθinv
      have ht₀ : 0 ≤ θ⁻¹ ^ 3 := zero_le_one.trans ht
      refine Real.sqrt_le_iff.2 ⟨ht₀, ?_⟩
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht ht₀
    have hgood' : (∫ q, f q ∂ω) ≤
        (Cg * C₀ * Cα + Real.sqrt (2 * Cα) * Real.sqrt C₂) * θ⁻¹ ^ 3 * Real.sqrt σ := by
      calc
        _ ≤ Cg * θ⁻¹ ^ 2 * L * (Cα * σ) +
          Real.sqrt (2 * Cα * σ) * Real.sqrt (C₂ * θ⁻¹ ^ 3) := by
          exact hgood.trans (add_le_add
            (mul_le_mul_of_nonneg_left hα1 (by positivity))
            (mul_le_mul (Real.sqrt_le_sqrt hbad) (Real.sqrt_le_sqrt hsq)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        _ ≤ _ := by
          rw [Real.sqrt_mul (show 0 ≤ 2 * Cα by positivity), Real.sqrt_mul hC₂.le]
          calc
            _ ≤ Cg * θ⁻¹ ^ 2 * (C₀ * θ⁻¹) * (Cα * Real.sqrt σ) +
              (Real.sqrt (2 * Cα) * Real.sqrt σ) * (Real.sqrt C₂ * θ⁻¹ ^ 3) := by
              gcongr
              exact hLbound.2
            _ = _ := by ring
    change 2 * (∫ q, f q ∂ω) = loss at hidentity
    rw [← hidentity]
    have hx : 2 * (Cg * C₀ * Cα + Real.sqrt (2 * Cα) * Real.sqrt C₂) ≤ C := by
      dsimp [C]
      linarith
    calc
      _ ≤ 2 * ((Cg * C₀ * Cα + Real.sqrt (2 * Cα) * Real.sqrt C₂) * θ⁻¹ ^ 3 * Real.sqrt σ) :=
        mul_le_mul_of_nonneg_left hgood' (by norm_num)
      _ = (2 * (Cg * C₀ * Cα + Real.sqrt (2 * Cα) * Real.sqrt C₂)) *
          (θ⁻¹ ^ 3 * Real.sqrt σ) := by ring
      _ ≤ C * (θ⁻¹ ^ 3 * Real.sqrt σ) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by ring

/-- The fixed-pair comparison is the constant-family specialization. -/
theorem comparison_inclusion_loss : comparison_inclusion_loss_type := by
  intro ε δ D E₀ η M hε hδ hD hE₀ hη hM
  obtain ⟨j₀, hj₀, h⟩ := comparison_inclusion_loss_family ε δ D hε hδ hD
  obtain ⟨C₀, a, κ, C, hC₀, ha, hκ, hC, h⟩ := h E₀ η M hE₀ hη hM
  refine ⟨j₀, C₀, a, κ, C, hj₀, hC₀, ha, hκ, hC, ?_⟩
  intro l p c Γ S hS
  exact h l p (fun _ => c) (fun _ => Γ) S hS

end YeChenExp
