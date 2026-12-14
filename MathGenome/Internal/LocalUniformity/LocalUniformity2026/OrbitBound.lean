import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OrbitBound
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SignPatterns
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Entropy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loglaw
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SignMaximum
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SignPatterns
import Mathlib.Topology.UniformSpace.HeineCantor

open scoped BigOperators

namespace LocalUniformity.OrbitBound
open Finset LoglawSpec OrbitBoundSpec SignMaximumSpec

noncomputable section

private theorem liouville_sign {n : ℕ} (hn : 0 < n) :
    liouville n = 1 ∨ liouville n = -1 := by
  have h := neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n)
  rw [liouville, ArithmeticFunction.liouville_apply hn.ne']
  rcases h with h | h
  · left
    exact_mod_cast h
  · right
    exact_mod_cast h

private theorem sign_norm (b : Bool) : ‖(sign b : ℂ)‖ = 1 := by
  cases b <;> simp [sign]

private theorem norm_average_le {J : ℕ} (hJ : 0 < J) (a : Fin J → ℂ) (B : ℝ)
    (ha : ∀ j, ‖a j‖ ≤ B) : ‖(∑ j, a j) / (J : ℂ)‖ ≤ B := by
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hJ : (0 : ℝ) < J)]
  calc
    ‖∑ j, a j‖ ≤ ∑ j, ‖a j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin J, B := sum_le_sum (fun j _ => ha j)
    _ = B * (J : ℝ) := by simp [mul_comm]

private def orbitVector {Y : Type*} (T : Y → Y) (F : Y → ℂ) (w : ArithmeticSequence)
    {q J : ℕ} (z : Y) (r : Fin q) (j : Fin J) : ℂ :=
  w ((r.val + 1) + (j.val + 1)) * F ((T^[j.val + 1]) z)

private def signedAverage {J : ℕ} (σ : Fin J → Bool) (v : Fin J → ℂ) : ℂ :=
  (∑ j, (sign (σ j) : ℂ) * v j) / (J : ℂ)

private theorem orbitVector_norm {Y : Type*} (T : Y → Y) {F : Y → ℂ} {w : ArithmeticSequence}
    (hF : ∀ y, ‖F y‖ ≤ 1) (hw : OneBounded w)
    {q J : ℕ} (z : Y) (r : Fin q) (j : Fin J) : ‖orbitVector T F w z r j‖ ≤ 1 := by
  rw [orbitVector, norm_mul]
  exact (mul_le_mul_of_nonneg_right (hw _ (by omega)) (norm_nonneg _)).trans
    (by simpa using hF _)

private theorem orbitAverage_norm {Y : Type*} (T : Y → Y) {F : Y → ℂ} {w : ArithmeticSequence}
    (hF : ∀ y, ‖F y‖ ≤ 1) (hw : OneBounded w) {q J : ℕ} (hJ : 0 < J)
    (σ : Fin J → Bool) (z : Y) (r : Fin q) :
    ‖signedAverage σ (orbitVector T F w z r)‖ ≤ 1 := by
  refine norm_average_le hJ _ 1 (fun j => ?_)
  rw [norm_mul, sign_norm, one_mul]
  exact orbitVector_norm T hF hw z r j

private theorem signOrbitMaximum_le {Y : Type*} [Nonempty Y] {T : Y → Y} {F : Y → ℂ}
    {w : ArithmeticSequence} {q J : ℕ} (hq : 0 < q) (σ : Fin J → Bool) {B : ℝ}
    (h : ∀ z (r : Fin q), ‖signedAverage σ (orbitVector T F w z r)‖ ≤ B) :
    signOrbitMaximum T F w q J σ ≤ B := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact ciSup_le (fun z => ciSup_le (h z))

private theorem le_signOrbitMaximum {Y : Type*} {T : Y → Y} {F : Y → ℂ}
    {w : ArithmeticSequence} {q J : ℕ} (hF : ∀ y, ‖F y‖ ≤ 1) (hw : OneBounded w)
    (hJ : 0 < J) (σ : Fin J → Bool) (z : Y) (r : Fin q) :
    ‖signedAverage σ (orbitVector T F w z r)‖ ≤ signOrbitMaximum T F w q J σ := by
  have inner (z' : Y) : BddAbove (Set.range
      (fun r' : Fin q => ‖signedAverage σ (orbitVector T F w z' r')‖)) :=
    ⟨1, by rintro _ ⟨r', rfl⟩; exact orbitAverage_norm T hF hw hJ σ z' r'⟩
  have : Nonempty (Fin q) := ⟨r⟩
  have outer : BddAbove (Set.range
      (fun z' : Y => ⨆ r' : Fin q, ‖signedAverage σ (orbitVector T F w z' r')‖)) :=
    ⟨1, by rintro _ ⟨z', rfl⟩; exact ciSup_le (orbitAverage_norm T hF hw hJ σ z')⟩
  exact (le_ciSup (inner z) r).trans (le_ciSup outer z)

private theorem signedAverage_sub_bound {J : ℕ} (hJ : 0 < J) (σ : Fin J → Bool)
    (v v' : Fin J → ℂ) {η : ℝ} (h : ∀ j, ‖v j - v' j‖ ≤ η) :
    ‖signedAverage σ v - signedAverage σ v'‖ ≤ η := by
  simp only [signedAverage, div_sub_div_same, ← sum_sub_distrib, ← mul_sub]
  exact norm_average_le hJ _ η (fun j => by rw [norm_mul, sign_norm, one_mul]; exact h j)

theorem orbitCoverBound : orbitCoverBoundStatement := by
  classical
  intro Y _ _ _ T _ _ F hFc hF w hw q hq _ η hη
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hFc) η hη
  refine ⟨δ, hδ, fun J hJ => ?_⟩
  obtain ⟨s, hs, hmin⟩ := exists_min_orbitBallCover T δ hδ (J + 1)
  have hcentre (z : Y) : ∃ c ∈ s, z ∈ orbitBall T (J + 1) δ c := by
    simpa only [Set.mem_iUnion, exists_prop] using hs (Set.mem_univ z)
  let V : Finset (Fin J → ℂ) := (s ×ˢ (univ : Finset (Fin q))).image
    (fun p => orbitVector T F w p.1 p.2)
  have hmem (c : Y) (hc : c ∈ s) (r : Fin q) : orbitVector T F w c r ∈ V := by
    exact mem_image.mpr ⟨(c, r), mem_product.mpr ⟨hc, mem_univ r⟩, rfl⟩
  have hV : V.Nonempty := by
    obtain ⟨c, hc, _⟩ := hcentre (Classical.choice ‹Nonempty Y›)
    exact ⟨orbitVector T F w c (⟨0, hq⟩ : Fin q),
      hmem c hc ⟨0, hq⟩⟩
  have hVnorm : ∀ v ∈ V, ∀ j, ‖v j‖ ≤ 1 := by
    intro v hv j
    obtain ⟨⟨c, r⟩, _, rfl⟩ := mem_image.mp hv
    exact orbitVector_norm T hF hw c r j
  have hcard : V.card ≤ q * s.card := by
    exact card_image_le.trans (by simp [Nat.mul_comm])
  let M (σ : Fin J → Bool) := V.sup' hV (fun v => ‖signedAverage σ v‖)
  have hpsi (σ : Fin J → Bool) : signOrbitMaximum T F w q J σ ≤ η + M σ := by
    refine signOrbitMaximum_le hq σ fun z r => ?_
    obtain ⟨c, hc, hz⟩ := hcentre z
    have hclose (j : Fin J) : ‖orbitVector T F w z r j - orbitVector T F w c r j‖ ≤ η := by
      have hj := (mem_orbitBall T (J + 1) hδ c z).mp hz (j.val + 1) (by omega)
      have hd := hmod hj
      rw [dist_eq_norm] at hd
      rw [orbitVector, orbitVector, ← mul_sub, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hw _ (by omega)) (norm_nonneg _)).trans
        (by simpa using hd.le)
    have happrox := signedAverage_sub_bound hJ σ _ _ hclose
    have hcM : ‖signedAverage σ (orbitVector T F w c r)‖ ≤ M σ :=
      le_sup' (f := fun v => ‖signedAverage σ v‖) (hmem c hc r)
    calc
      _ ≤ ‖signedAverage σ (orbitVector T F w z r) -
        signedAverage σ (orbitVector T F w c r)‖ +
          ‖signedAverage σ (orbitVector T F w c r)‖ := norm_le_norm_sub_add _ _
      _ ≤ η + M σ := add_le_add happrox hcM
  have hmean : signOrbitMean T F w q J ≤ η + finiteAverage univ M := by
    unfold signOrbitMean finiteAverage
    exact (expect_le_expect (fun σ _ => hpsi σ)).trans_eq
      (by rw [expect_add_distrib, expect_const univ_nonempty])
  have hN : (orbitBallCoverNumber T δ (J + 1)).toNat = s.card := by rw [← hmin]; simp
  have hcardR : (V.card : ℝ) ≤ (q : ℝ) * (s.card : ℝ) := by exact_mod_cast hcard
  have hlog : Real.log (4 * (V.card : ℝ)) ≤ Real.log (4 * (q : ℝ) * (s.card : ℝ)) := by
    apply Real.log_le_log
    · have : 0 < V.card := card_pos.mpr hV
      positivity
    · linarith
  have hJR : 0 < (J : ℝ) := by exact_mod_cast hJ
  rw [hN]
  refine hmean.trans (add_le_add le_rfl ((signMaximum J hJ V hV hVnorm).trans ?_))
  gcongr

private def harmonicWeight (X ω : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ / LoglawSpec.harmonicMass X ω

private theorem expectation_eq_sum (X ω : ℝ) (u : ArithmeticSequence) :
    harmonicExpectation X ω u =
      ∑ n ∈ logWindow X ω, (harmonicWeight X ω n : ℂ) * u n := by
  simp only [harmonicExpectation, Finset.sum_div, harmonicWeight, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  apply sum_congr rfl
  intro n _
  ring

private theorem norm_expectation_le {X ω : ℝ} (h : LogAdmissible X ω)
    (u : ArithmeticSequence) (g : ℕ → ℝ) (hg : ∀ n ∈ logWindow X ω, ‖u n‖ ≤ g n) :
    ‖harmonicExpectation X ω u‖ ≤ ∑ n ∈ logWindow X ω, harmonicWeight X ω n * g n := by
  rw [expectation_eq_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun n hn => ?_
  have hnonneg : 0 ≤ harmonicWeight X ω n := (Loglaw.probability X ω h).2.1 n hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_left (hg n hn) hnonneg

private theorem window_pos {X ω : ℝ} {n : ℕ} (h : n ∈ logWindow X ω) : 0 < n := by
  have hn := (mem_Icc.mp h).1
  omega

private def signWord (J n : ℕ) (j : Fin J) : Bool :=
  decide (liouville (n + (j.val + 1)) = 1)

private theorem signWord_value (J n : ℕ) (j : Fin J) :
    (sign (signWord J n j) : ℂ) = liouville (n + (j.val + 1)) := by
  rcases liouville_sign (n := n + (j.val + 1)) (by omega) with h | h <;>
    norm_num [signWord, sign, h]

private theorem sign_cast_injective : Function.Injective (fun b => (sign b : ℂ)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [sign] <;> norm_num at h

private theorem signWord_eq_iff {J n : ℕ} (σ : Fin J → Bool) :
    signWord J n = σ ↔ ∀ j, liouville (n + (j.val + 1)) = (sign (σ j) : ℂ) := by
  simp only [← signWord_value]
  exact ⟨fun h j => by rw [h], fun h => funext fun j => sign_cast_injective (h j)⟩

private theorem signWeight_eq_expectation (X ω : ℝ) (J : ℕ) (σ : Fin J → Bool) :
    ((∑ n ∈ logWindow X ω, if signWord J n = σ then harmonicWeight X ω n else 0 : ℝ) : ℂ) =
      harmonicExpectation X ω
        (fun n => if ∀ j, liouville (n + (j.val + 1)) = (sign (σ j) : ℂ) then 1 else 0) := by
  classical
  rw [expectation_eq_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro n _
  by_cases h : signWord J n = σ
  · simp [h, (signWord_eq_iff σ).mp h]
  · simp [h, (signWord_eq_iff σ).not.mp h]

private theorem signWord_mean_bound (hpatterns : SignPatternsSpec.signPatternsStatement)
    {J : ℕ} (hJ : 0 < J) (ψ : (Fin J → Bool) → ℝ) (hψ : ∀ σ, ‖ψ σ‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Ω : ℝ, ∀ X ω : ℝ, LogAdmissible X ω → Ω ≤ ω →
      (∑ n ∈ logWindow X ω, harmonicWeight X ω n * ψ (signWord J n)) ≤
        finiteAverage univ ψ + ε := by
  classical
  have hc : 0 < (2 : ℝ) ^ J := by positivity
  have hsmall : 0 < ε / (2 : ℝ) ^ J := div_pos hε hc
  have hcond (σ : Fin J → Bool) :=
    hpatterns J hJ (fun j => (sign (σ j) : ℂ))
      (fun j => by cases σ j <;> simp [sign]) _ hsmall
  choose cutoff hcutoff using hcond
  refine ⟨univ.sup' univ_nonempty cutoff, fun X ω ha hω => ?_⟩
  let p (σ : Fin J → Bool) := ∑ n ∈ logWindow X ω,
    if signWord J n = σ then harmonicWeight X ω n else 0
  let m : ℝ := ((2 : ℝ) ^ J)⁻¹
  have hp (σ : Fin J → Bool) : ‖p σ - m‖ ≤ ε / (2 : ℝ) ^ J := by
    have h := hcutoff σ (X, ω) ha
      ((le_sup' cutoff (mem_univ σ)).trans hω)
    rw [abs_of_nonneg (norm_nonneg _)] at h
    rw [← Complex.norm_real, Complex.ofReal_sub, signWeight_eq_expectation]
    simpa [m] using h.le
  have hexpand :
      (∑ n ∈ logWindow X ω, harmonicWeight X ω n * ψ (signWord J n)) =
        ∑ σ, p σ * ψ σ := by
    simp only [p, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    simpa only [ite_mul, zero_mul, mem_univ, ite_true] using
      (sum_ite_eq univ (signWord J n) (fun σ => harmonicWeight X ω n * ψ σ)).symm
  have hmean : finiteAverage univ ψ = ∑ σ, m * ψ σ := by
    rw [finiteAverage, expect_eq_sum_div_card, ← mul_sum, div_eq_inv_mul]
    simp [m, Fintype.card_fin]
  rw [hexpand, hmean]
  have htotal : (∑ σ, (p σ - m) * ψ σ) ≤ ε := calc
    _ ≤ ∑ σ, ‖(p σ - m) * ψ σ‖ :=
      sum_le_sum fun σ _ => Real.le_norm_self _
    _ ≤ ∑ _σ : Fin J → Bool, ε / (2 : ℝ) ^ J := by
      refine sum_le_sum (fun σ _ => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hψ σ) (norm_nonneg _)).trans
        (by simpa using hp σ)
    _ = ε := by
      simp [Fintype.card_fin]
      field_simp
  simp_rw [sub_mul] at htotal
  rw [sum_sub_distrib] at htotal
  linarith

private theorem periodic_mul_add {w : ArithmeticSequence} {q : ℕ}
    (hperiod : ∀ n, 0 < n → w (n + q) = w n) {b : ℕ} (hb : 0 < b) (k : ℕ) :
    w (b + q * k) = w b := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hperiod _ (by omega), ih]

private theorem norm_shifted_orbit_average_le {Y : Type*} (T : Y → Y) {F : Y → ℂ}
    {w : ArithmeticSequence} (hF : ∀ y, ‖F y‖ ≤ 1) (hw : OneBounded w)
    {q J : ℕ} (hq : 0 < q) (hperiod : ∀ n, 0 < n → w (n + q) = w n) (hJ : 0 < J)
    (y : Y) (n : ℕ) (hn : 0 < n) :
    ‖(∑ j : Fin J, orbitSequence T F w y (n + (j.val + 1))) / (J : ℂ)‖ ≤
      signOrbitMaximum T F w q J (signWord J n) := by
  let r : Fin q := ⟨(n - 1) % q, Nat.mod_lt _ hq⟩
  have hr : n = (r.val + 1) + q * ((n - 1) / q) := by
    have h := Nat.mod_add_div (n - 1) q
    dsimp [r]
    omega
  have hweight (j : Fin J) : w (n + (j.val + 1)) = w ((r.val + 1) + (j.val + 1)) := by
    rw [hr]
    convert periodic_mul_add hperiod (b := (r.val + 1) + (j.val + 1)) (by omega)
      ((n - 1) / q) using 2; omega
  convert le_signOrbitMaximum hF hw hJ (signWord J n) ((T^[n]) y) r (T := T) using 2
  unfold signedAverage
  congr 1
  refine sum_congr rfl (fun j _ => ?_)
  rw [orbitVector, signWord_value, orbitSequence, hweight, Nat.add_comm n,
    Function.iterate_add_apply]
  ring

private theorem orbitSequence_oneBounded {Y : Type*} (T : Y → Y) {F : Y → ℂ}
    {w : ArithmeticSequence} (hF : ∀ y, ‖F y‖ ≤ 1) (hw : OneBounded w) (y : Y) :
    OneBounded (orbitSequence T F w y) := by
  intro n hn
  have hliouville : ‖liouville n‖ = 1 := by
    rcases liouville_sign hn with h | h <;> simp [h]
  rw [orbitSequence, norm_mul, norm_mul, hliouville, mul_one]
  exact (mul_le_mul_of_nonneg_right (hw n hn) (norm_nonneg _)).trans (by simpa using hF _)

private theorem shift_average_bound {J : ℕ} (hJ : 0 < J) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ω : ℝ, ∀ X ω : ℝ, LogAdmissible X ω → Ω ≤ ω → ∀ u, OneBounded u →
      ‖harmonicExpectation X ω u -
        harmonicExpectation X ω (fun n => (∑ j : Fin J, u (n + (j.val + 1))) / (J : ℂ))‖
        ≤ ε := by
  have hshift (j : Fin J) := Loglaw.shift (j.val + 1)
  choose C hC hbound using hshift
  obtain ⟨K, _, hK⟩ := Loglaw.massEstimate
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  let B := univ.sup' (Finset.univ_nonempty : (univ : Finset (Fin J)).Nonempty) C
  refine ⟨Real.exp (K + B / ε), fun X ω ha hω u hu => ?_⟩
  have hmass := (Loglaw.probability X ω ha).1
  have hlog := (Real.le_log_iff_exp_le (by linarith [ha.1] : 0 < ω)).2 hω
  have hlarge : B / ε ≤ LoglawSpec.harmonicMass X ω := by
    linarith [(abs_le.mp (hK X ω ha)).1]
  have hshiftε (j : Fin J) :
      ‖harmonicExpectation X ω u - harmonicExpectation X ω (fun n => u (n + (j.val + 1)))‖ ≤ ε := by
    rw [norm_sub_rev]
    refine (hbound j X ω u ha hu).trans ((div_le_iff₀ hmass).2 ?_)
    exact (le_sup' C (mem_univ j)).trans (by
      have := (div_le_iff₀ hε).1 hlarge
      simpa [mul_comm] using this)
  have heq :
      harmonicExpectation X ω u -
          harmonicExpectation X ω (fun n => (∑ j : Fin J, u (n + (j.val + 1))) / (J : ℂ)) =
        (∑ j : Fin J, (harmonicExpectation X ω u -
          harmonicExpectation X ω (fun n => u (n + (j.val + 1))))) / (J : ℂ) := by
    simp only [expectation_eq_sum, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
    rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast hJ.ne' : (J : ℂ) ≠ 0)]
    congr 1
    simp only [← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  rw [heq]
  exact norm_average_le hJ _ ε hshiftε

theorem orbitLimsup : orbitLimsupStatement := by
  intro Y _ _ _ T _ _ F _ hF w hw q hq hperiod J hJ ε hε
  have hhalf : 0 < ε / 2 := by positivity
  let ψ := signOrbitMaximum T F w q J
  have hψ (σ : Fin J → Bool) : ‖ψ σ‖ ≤ 1 := by
    have hlo : 0 ≤ ψ σ := (norm_nonneg _).trans
      (le_signOrbitMaximum hF hw hJ σ (Classical.choice ‹Nonempty Y›) ⟨0, hq⟩ (T := T))
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]
    exact signOrbitMaximum_le hq σ (orbitAverage_norm T hF hw hJ σ)
  obtain ⟨Ω₁, h₁⟩ := shift_average_bound hJ (ε / 2) hhalf
  obtain ⟨Ω₂, h₂⟩ := signWord_mean_bound SignPatterns.signPatterns hJ ψ hψ (ε / 2) hhalf
  refine ⟨max Ω₁ Ω₂, fun X ω ha hω => ciSup_le fun y => ?_⟩
  let u := orbitSequence T F w y
  let v : ArithmeticSequence := fun n => (∑ j : Fin J, u (n + (j.val + 1))) / (J : ℂ)
  have hs := h₁ X ω ha ((le_max_left _ _).trans hω) u (orbitSequence_oneBounded T hF hw y)
  have hm := h₂ X ω ha ((le_max_right _ _).trans hω)
  have hv := norm_expectation_le ha v (fun n => ψ (signWord J n))
    (fun n hn => norm_shifted_orbit_average_le T hF hw hq hperiod hJ y n (window_pos hn))
  change ‖harmonicExpectation X ω u‖ ≤ finiteAverage univ ψ + ε
  calc
    _ ≤ ‖harmonicExpectation X ω u - harmonicExpectation X ω v‖ +
          ‖harmonicExpectation X ω v‖ := norm_le_norm_sub_add _ _
    _ ≤ ε / 2 + (finiteAverage univ ψ + ε / 2) := add_le_add hs (hv.trans hm)
    _ = _ := by ring

end
end LocalUniformity.OrbitBound
