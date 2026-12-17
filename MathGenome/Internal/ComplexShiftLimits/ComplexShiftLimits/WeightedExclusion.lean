import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WeightedExclusion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedInverse
import Mathlib.NumberTheory.MulChar.Duality

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits

open Companion.ArrayDataSpec Companion.AnalyticDataSpec WeightedExclusionSpec

noncomputable section

abbrev characterPhase := @WeightedExclusionSpec.characterPhase

private theorem prefix_norm_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Ioc 0 M, a n‖ ≤ (M : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 M, ‖a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc 0 M, (1 : ℝ) := Finset.sum_le_sum fun n _ => ha n
    _ = _ := by simp

/-- Approximation by a fixed mesh of step functions forces a large prefix sum. -/
private theorem large_prefix (W : ℝ → ℂ) (hW : ContinuousOn W (Set.Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ (N : ℕ), 0 < N → ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 1) →
      δ ≤ ‖(∑ n ∈ Finset.Ioc 0 N, W ((n : ℝ) / N) * a n) / (N : ℂ)‖ →
      ∃ M ≤ N, ε * (N : ℝ) ≤ ‖∑ n ∈ Finset.Ioc 0 M, a n‖ := by
  obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hW) (δ / 4) (by positivity)
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) 1).Nonempty from ⟨0, by simp⟩) hW.norm
  let B := ‖W x‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 (1 / η))
  have hqR : 0 < (q : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hq.le)
  have hmesh : 1 / (q : ℝ) < η := by
    have hh := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hq)
    exact (div_lt_iff₀ hqR).mpr (by simpa [mul_comm] using hh)
  let ε := δ / (8 * B * q)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro N hN a ha hlarge
  by_contra! hsmall
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  let u (i : ℕ) : ℝ := (i : ℝ) / q
  let b (i : ℕ) : ℕ := ⌊u i * (N : ℝ)⌋₊
  have hu0 (i : ℕ) : 0 ≤ u i := by dsimp [u]; positivity
  have hu1 {i : ℕ} (hi : i ≤ q) : u i ≤ 1 := by
    apply (div_le_iff₀ hqR).mpr
    simpa using (Nat.cast_le.mpr hi : (i : ℝ) ≤ q)
  have hb : Monotone b := fun i j hij =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hqR.le) hNR.le)
  have hb0 : b 0 = 0 := by simp [b, u]
  have hbq : b q = N := by simp [b, u, hqR.ne']
  let g (n : ℕ) := W ((n : ℝ) / N) * a n
  have hsplit (r : ℕ) :
      (∑ i ∈ Finset.range r, ∑ n ∈ Finset.Ioc (b i) (b (i + 1)), g n) =
        ∑ n ∈ Finset.Ioc 0 (b r), g n := by
    induction r with
    | zero => simp [hb0]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (hb (Nat.le_succ r))]
  have hblock (i : ℕ) (hi : i ∈ Finset.range q) :
      ‖∑ n ∈ Finset.Ioc (b i) (b (i + 1)), g n‖ ≤
        B * (2 * (ε * N)) + (δ / 4) * ((b (i + 1) - b i : ℕ) : ℝ) := by
    have hiq : i + 1 ≤ q := Finset.mem_range.mp hi
    have hbi := hb (Nat.le_succ i)
    have hbiq := hb hiq
    rw [hbq] at hbiq
    let I := Finset.Ioc (b i) (b (i + 1))
    have herr (n : ℕ) (hn : n ∈ I) :
        ‖(W ((n : ℝ) / N) - W (u i)) * a n‖ ≤ δ / 4 := by
      obtain ⟨hnl, hnr⟩ := Finset.mem_Ioc.mp hn
      have hlo := (Nat.floor_lt (mul_nonneg (hu0 i) hNR.le)).mp hnl
      have hhi := (Nat.le_floor_iff (mul_nonneg (hu0 (i + 1)) hNR.le)).mp hnr
      have hlow : u i < (n : ℝ) / N := (lt_div_iff₀ hNR).mpr hlo
      have hhigh : (n : ℝ) / N ≤ u (i + 1) := (div_le_iff₀ hNR).mpr hhi
      have hstep : u (i + 1) - u i = 1 / (q : ℝ) := by
        simp only [u, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
      have hc := hclose ((n : ℝ) / N)
        (show (n : ℝ) / N ∈ Set.Icc 0 1 from ⟨(hu0 i).trans hlow.le, hhigh.trans (hu1 hiq)⟩)
        (u i) (show u i ∈ Set.Icc 0 1 from ⟨hu0 i, hu1 (Nat.le_of_succ_le hiq)⟩)
        (show dist ((n : ℝ) / N) (u i) < η by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow.le)]
          exact (sub_le_sub_right hhigh _).trans_lt (hstep ▸ hmesh))
      rw [dist_eq_norm] at hc
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)).trans (by simpa using hc.le)
    have hpartial :
        ‖∑ n ∈ I, a n‖ ≤ 2 * (ε * (N : ℝ)) := by
      have heq : (∑ n ∈ I, a n) =
          (∑ n ∈ Finset.Ioc 0 (b (i + 1)), a n) - ∑ n ∈ Finset.Ioc 0 (b i), a n := by
        have hh := Finset.sum_Ioc_consecutive a (Nat.zero_le (b i)) hbi
        change _ + (∑ n ∈ I, a n) = _ at hh
        rw [← hh, add_sub_cancel_left]
      rw [heq]
      exact (norm_sub_le _ _).trans (by
        linarith [hsmall _ hbiq, hsmall _ (hbi.trans hbiq)])
    have heq : (∑ n ∈ I, g n) = W (u i) * (∑ n ∈ I, a n) +
        ∑ n ∈ I, (W ((n : ℝ) / N) - W (u i)) * a n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      dsimp [g]
      ring
    change ‖∑ n ∈ I, g n‖ ≤ _
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      have hWi : ‖W (u i)‖ ≤ B :=
        (hmax (show u i ∈ Set.Icc 0 1 from ⟨hu0 i, hu1 (Nat.le_of_succ_le hiq)⟩)).trans
          (by dsimp [B]; linarith)
      exact mul_le_mul hWi hpartial (norm_nonneg _) hB.le
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum herr).trans ?_)
      simp [I, mul_comm]
  have hlength (r : ℕ) :
      (∑ i ∈ Finset.range r, ((b (i + 1) - b i : ℕ) : ℝ)) = b r := by
    induction r with
    | zero => simp [hb0]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_sub (hb (Nat.le_succ r))]
      ring
  rw [norm_div, Complex.norm_natCast, le_div_iff₀ hNR] at hlarge
  have htotal : ‖∑ n ∈ Finset.Ioc 0 N, g n‖ ≤ δ * N / 2 := by
    rw [← hbq, ← hsplit, hbq]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hblock).trans ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hlength, hbq]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [ε]
    field_simp [hB.ne', hqR.ne']
    ring_nf
    norm_num
  change δ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Ioc 0 N, g n‖ at hlarge
  linarith [mul_pos hδ hNR]

private theorem delta_extend {M N : ℕ} (hMN : M ≤ N) (hM : 0 < M)
    (f g : ShiftSpec.Phase) :
    ShiftSpec.delta N f g ≤ ShiftSpec.delta M f g + 4 * ((N : ℝ) / M) := by
  classical
  let P (L : ℕ) := (Finset.Icc 1 L).filter Nat.Prime
  have hP : P M ⊆ P N := fun p hp => by
    obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2.trans hMN⟩, hp'⟩
  let D (p : ℕ) : ℝ := ‖(f p : ℂ) - (g p : ℂ)‖ ^ 2 / (p : ℝ)
  change ∑ p ∈ P N, D p ≤ (∑ p ∈ P M, D p) + 4 * ((N : ℝ) / M)
  rw [← Finset.sum_sdiff hP]
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hprimeCost (p : ℕ) : D p ≤ 4 / (p : ℝ) := by
    have hnorm : ‖(f p : ℂ) - (g p : ℂ)‖ ≤ 2 := by
      have hh := norm_sub_le (f p : ℂ) (g p : ℂ)
      norm_num [Circle.norm_coe] at hh
      exact hh
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact div_le_div_of_nonneg_right (by norm_num at hsq ⊢; exact hsq) (Nat.cast_nonneg p)
  have hpoint (p : ℕ) (hp : p ∈ P N \ P M) : 4 / (p : ℝ) ≤ 4 / (M : ℝ) := by
    obtain ⟨hpN, hpM⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpN, hprime⟩ := Finset.mem_filter.mp hpN
    have hmp : (M : ℝ) ≤ p := Nat.cast_le.mpr (le_of_lt (lt_of_not_ge fun h =>
      hpM (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpN).1, h⟩, hprime⟩)))
    exact div_le_div_of_nonneg_left (by norm_num) hMR hmp
  have hcard : (P N \ P M).card ≤ N := by
    exact (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.filter_subset _ _))).trans_eq
      (by simp)
  have hbound : (∑ p ∈ P N \ P M, D p) ≤ 4 * ((N : ℝ) / M) := by
    refine (Finset.sum_le_sum (fun p _ => hprimeCost p)).trans
      ((Finset.sum_le_sum hpoint).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (N : ℝ) * (4 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = _ := by ring
  linarith

private def BoundedCharacter (B : ℕ) :=
  {χ : ResidueSpec.ModelCharacter // (χ.level : ℕ) ≤ B}

private instance boundedCharacter_finite (B : ℕ) : Finite (BoundedCharacter B) := by
  let L := {q : ℕ+ // (q : ℕ) ≤ B}
  have : Finite L := Finite.of_injective
    (fun q => (⟨(q.1 : ℕ), Nat.lt_succ_of_le q.2⟩ : Fin (B + 1)))
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg Fin.val he)))
  let Data (q : L) := DirichletCharacter ℂ (q.1 : ℕ)
  have (q : L) : Finite (Data q) := by
    let : NeZero (q.1 : ℕ) := ⟨q.1.property.ne'⟩
    unfold Data DirichletCharacter
    infer_instance
  let encode (χ : BoundedCharacter B) : Σ q : L, Data q :=
    ⟨⟨χ.1.level, χ.2⟩, χ.1.character⟩
  apply Finite.of_injective encode
  rintro ⟨⟨q, χ, hχ⟩, hq⟩ ⟨⟨r, ψ, hψ⟩, hr⟩ he
  have hqr : q = r := congrArg (fun p : Σ q : L, Data q => p.1.1) he
  subst r
  have hchar : χ = ψ := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  subst ψ
  rfl

theorem weightedCharacterApproximation :
    WeightedExclusionSpec.weightedCharacterApproximationStatement := by
  classical
  intro s k d N f h v ψ W _ hh hW hsurv
  by_cases hk : 1 ≤ k
  · obtain ⟨δ, hδ, hsurv⟩ := hsurv
    obtain ⟨ε, hε, hprefix⟩ := large_prefix W hW hδ
    let F (j : Fin k) := WeightedExclusionSpec.characterPhase f (v j)
    let a (n : ℕ) := weightAt ψ (n : ℤ) *
      ∏ j, ((F j).circleExtend ((n : ℤ) + h j) : ℂ)
    have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
      have hweight : ‖weightAt ψ (n : ℤ)‖ ≤ 1 := by
        unfold weightAt
        exact (ψ _).property
      simpa [a, norm_mul, norm_prod, Circle.norm_coe] using hweight
    have hI (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
      ext i
      simp [Nat.succ_le_iff]
    obtain ⟨A, hA, hinv⟩ := mixedInverse k h d ε hk hh hε
    obtain ⟨B, hB⟩ := exists_nat_ge A
    let C := A + 4 / ε
    have hC : 0 < C := add_pos_of_pos_of_nonneg hA (by positivity)
    let Good (m : ℕ) (χ : Fin k → BoundedCharacter B) (t : Fin k → ℝ) :=
      ∀ j, |t j| ≤ C * ((N m : ℕ) : ℝ) ^ (max 2 k) ∧
        ShiftSpec.delta (N m : ℕ) (F j) (twistPhase (χ j).1 (t j)) ≤ C
    have hgood : ∃ᶠ m in atTop, ∃ χ : Fin k → BoundedCharacter B, ∃ t, Good m χ t := by
      refine hsurv.mono ?_
      intro m hm
      let n := (N m : ℕ)
      have hn : 0 < n := (N m).property
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hm' : δ ≤ ‖(∑ i ∈ Finset.Ioc 0 n, W ((i : ℝ) / n) * a i) / (n : ℂ)‖ := by
        rw [← hI]
        exact hm
      obtain ⟨M, hMn, hlarge⟩ := hprefix n hn a ha hm'
      have hlo := hlarge.trans (prefix_norm_le a ha M)
      have hMR : 0 < (M : ℝ) := (mul_pos hε hnR).trans_le hlo
      have hM : 0 < M := by exact_mod_cast hMR
      let L : ℕ+ := ⟨M, hM⟩
      have hLM : ε ≤ ‖MixedInverseSpec.mixedCorrelation L ψ h F‖ := by
        change ε ≤ ‖(∑ i ∈ Finset.Icc 1 M, a i) / (M : ℂ)‖
        rw [hI, norm_div, Complex.norm_natCast, le_div_iff₀ hMR]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMn) hε.le).trans hlarge
      choose ξ τ hξ hτ hdist using hinv L ψ F hLM
      have hξ' (j : Fin k) : ((ξ j).level : ℕ) ≤ B := by
        have he := (ξ j).primitive
        change (ξ j).character.conductor = (ξ j).level.val at he
        exact Nat.cast_le.mp (by simpa only [he] using (hξ j).trans hB)
      refine ⟨fun j => ⟨ξ j, hξ' j⟩, τ, fun j => ⟨?_, ?_⟩⟩
      · exact (hτ j).trans (mul_le_mul
          (le_add_of_nonneg_right (by positivity))
          (pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.cast_le.mpr hMn) _)
          (by positivity) hC.le)
      · have hratio : (n : ℝ) / M ≤ 1 / ε := by
          apply (div_le_iff₀ hMR).mpr
          rw [one_div, inv_mul_eq_div]
          exact (le_div_iff₀ hε).mpr (by simpa [mul_comm] using hlo)
        calc
          _ ≤ ShiftSpec.delta M (F j) (twistPhase (ξ j) (τ j)) + 4 * ((n : ℝ) / M) :=
            delta_extend hMn hM _ _
          _ ≤ A + 4 * (1 / ε) :=
            add_le_add (hdist j) (mul_le_mul_of_nonneg_left hratio (by norm_num))
          _ = C := by dsimp [C]; ring
    -- Extract the whole character tuple at once so every site uses the same subsequence.
    obtain ⟨χ, hχ⟩ := frequently_exists.mp hgood
    obtain ⟨σ, hσ, ht⟩ := extraction_of_frequently_atTop hχ
    choose t ht using ht
    exact ⟨σ, fun j => (χ j).1, t, C, hσ, hC, ht⟩
  · have hk0 : k = 0 := by omega
    subst k
    exact ⟨id, Fin.elim0, fun _ => Fin.elim0, 1, strictMono_id, by norm_num,
      fun _ j => j.elim0⟩

end

end ComplexShiftLimits
