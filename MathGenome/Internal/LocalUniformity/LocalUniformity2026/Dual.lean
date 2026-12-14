import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Corner
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CompletionAverage

open scoped BigOperators

namespace LocalUniformity.Dual

noncomputable section

universe u v

private def reflectVertex (s : ℕ) :
    {w : CubeVertex s // w ≠ ∅} ≃ CornerSpec.KnownVertex s where
  toFun w := ⟨w.valᶜ, by simpa using w.property⟩
  invFun w := ⟨w.valᶜ, by simpa using w.property⟩
  left_inv w := Subtype.ext (compl_compl w.val)
  right_inv w := Subtype.ext (compl_compl w.val)

private theorem gowers_nonneg (s : ℕ) (I : ShortInterval) (b : IntegerSequence)
    (hs : 0 < s) : 0 ≤ CubeSpec.intervalGowers s I b :=
  Real.rpow_nonneg (Box.intervalCube_nonneg (j := s) I b hs).2 _

private theorem card_div_length_le_two (I : ShortInterval) (h : 2 ≤ I.length) :
    (I.integers.card : ℝ) / I.length ≤ 2 := by
  have hfloor := Int.floor_mono (show I.v ≤ I.v + I.length by linarith)
  have he := Int.card_Ioc_of_le _ _ hfloor
  have hcard : (I.integers.card : ℝ) = (⌊I.v + I.length⌋ : ℝ) - (⌊I.v⌋ : ℝ) := by
    exact_mod_cast he
  rw [div_le_iff₀ (by linarith), hcard]
  linarith [Int.floor_le (I.v + I.length), Int.lt_floor_add_one I.v]

private theorem estimate_of_tensors (s T : ℕ) (B : IntegerSequence) (ζ : ℝ)
    (f : Fin T → CubeVertex s → ℤ → ℂ) (hs : 2 ≤ s) (hζ : 0 ≤ ζ)
    (hf : ∀ t w, w ≠ ∅ → ∀ n, ‖f t w n‖ ≤ 1)
    (ha : ∀ (n : ℤ) (h : Fin s → ℤ),
      ‖B n - ∑ t, ∏ w ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅,
        f t w (CubeSpec.position n h w)‖ ≤ ζ)
    {Q : ℝ} (hQ : 2 * (T : ℝ) * CompletionAverageSpec.bound s ≤ Q) :
    DualSpec.RealLengthEstimate s ζ Q B ∧ DualSpec.IntegerCountEstimate s ζ Q B := by
  have happrox (I : ShortInterval) (b : IntegerSequence) (hL : 0 < I.length) :=
    CompletionAverage.approximation s I b B T f ζ hs hL hζ
      (fun t w hw n _ => hf t w hw n) (fun n _ uv => ha n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ)))
  have hbound : 0 ≤ CompletionAverageSpec.bound s := by unfold CompletionAverageSpec.bound; positivity
  constructor
  · intro I b hI
    refine (happrox I b (by linarith)).trans (add_le_add_right ?_ _)
    have hnorm := gowers_nonneg s I b (by omega)
    calc
      _ ≤ (T : ℝ) * (2 * CompletionAverageSpec.bound s * CubeSpec.intervalGowers s I b) := by
        gcongr
        exact card_div_length_le_two I hI
      _ = (2 * (T : ℝ) * CompletionAverageSpec.bound s) * CubeSpec.intervalGowers s I b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ hnorm
  · intro I b hI
    obtain ⟨n, hn⟩ := hI
    have hL : 0 < I.length := by
      by_contra! h
      have hfloors := Int.floor_mono (show I.v + I.length ≤ I.v by linarith)
      have hmem := Finset.mem_Ioc.mp hn
      exact (not_lt_of_ge (hmem.2.trans hfloors)) hmem.1
    have hcard : (0 : ℝ) < I.integers.card := by exact_mod_cast (Finset.card_pos.mpr (show I.integers.Nonempty from ⟨n, hn⟩))
    have he (a : IntegerSequence) : ‖I.average a‖ =
        ((I.integers.card : ℝ) / I.length) * ‖finiteAverage I.integers a‖ := by
      simp only [ShortInterval.average, Complex.ofReal_one, one_mul, finiteAverage,
        Finset.expect_eq_sum_div_card, norm_div, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg hL.le]
      field_simp
    have hreal (a : ℤ → ℝ) :
        (∑ n ∈ I.integers, a n) / I.length =
          ((I.integers.card : ℝ) / I.length) * finiteAverage I.integers a := by
      simp only [finiteAverage, Finset.expect_eq_sum_div_card]
      field_simp
    have h := happrox I b hL
    rw [he, hreal] at h
    have hscale : 0 < (I.integers.card : ℝ) / I.length := div_pos hcard hL
    apply (mul_le_mul_iff_right₀ hscale).mp
    refine h.trans ?_
    rw [mul_add]
    have hc : (T : ℝ) * CompletionAverageSpec.bound s ≤ Q := by
      refine le_trans ?_ hQ
      have : 0 ≤ (T : ℝ) * CompletionAverageSpec.bound s := mul_nonneg (Nat.cast_nonneg _) hbound
      linarith
    have hh := mul_le_mul_of_nonneg_right hc (gowers_nonneg s I b (by omega))
    calc
      _ = ((I.integers.card : ℝ) / I.length) *
          (ζ * finiteAverage I.integers (fun n => ‖b n‖) +
            (T : ℝ) * CompletionAverageSpec.bound s * CubeSpec.intervalGowers s I b) := by ring
      _ ≤ _ := by rw [mul_add]; gcongr

private theorem orbit_tensors {N : NilpotentLieGroup.{u,v}} {j s T : ℕ}
    {X : FilteredNilmanifold N j} (F : X.Quotient → ℂ) (p : X.AdaptedPolynomial)
    (ζ : ℝ) (c : Fin T → ℂ) (φ : Fin T → CornerSpec.KnownVertex s → X.Quotient → ℂ)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hφ : ∀ i w x, ‖φ i w x‖ ≤ 1)
    (ha : ∀ g, CornerSpec.IsGroupCube X g →
      ‖F (QuotientGroup.mk (g Finset.univ)) -
        ∑ i, c i * ∏ w, φ i w (CornerSpec.knownCorners g w)‖ ≤ ζ)
    (hs : 2 ≤ s) (hζ : 0 ≤ ζ) {Q : ℝ}
    (hQ : 2 * (T : ℝ) * CompletionAverageSpec.bound s ≤ Q) :
    DualSpec.RealLengthEstimate s ζ Q (ControlledSpec.orbit F p) ∧
    DualSpec.IntegerCountEstimate s ζ Q (ControlledSpec.orbit F p) := by
  classical
  let q (n : ℤ) : X.Quotient := QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval X p (n : ℝ))
  let f (t : Fin T) (w : CubeVertex s) (n : ℤ) : ℂ :=
    if hw : w ≠ ∅ then (if w = Finset.univ then c t else 1) *
      φ t (reflectVertex s ⟨w, hw⟩) (q n) else 1
  apply estimate_of_tensors s T _ ζ f hs hζ _ _ hQ
  · intro t w hw n
    simp only [f, dite_eq_left hw, norm_mul]
    have hcoef : ‖(if w = Finset.univ then c t else 1)‖ ≤ 1 := by
      split_ifs
      · exact hc t
      · simp
    exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans
      (by simpa only [one_mul] using hφ t (reflectVertex s ⟨w, hw⟩) (q n))
  · intro n h
    let g (w : CubeVertex s) : N.G :=
      FilteredNilmanifold.AdaptedPolynomial.eval X p ((n : ℝ) + ∑ i ∈ (Finset.univ \ w), (h i : ℝ))
    obtain ⟨C, hC, _, hp, hr⟩ := Corner.algebra N j s X
    have hg : CornerSpec.IsGroupCube X g :=
      (hC g).mp (hr _ (hp p (n : ℝ) (fun i => (h i : ℝ))))
    have htop : (QuotientGroup.mk (g Finset.univ) : X.Quotient) = q n := by simp [g, q]
    have hprod (t : Fin T) :
        (∏ w ∈ (Finset.univ : Finset (CubeVertex s)).erase ∅,
          f t w (CubeSpec.position n h w)) =
          c t * ∏ w, φ t w (CornerSpec.knownCorners g w) := by
      rw [Finset.prod_subtype (p := fun w : CubeVertex s => w ≠ ∅)
        (Finset.univ.erase ∅) (fun w => by simp)]
      have hf' (w : {w : CubeVertex s // w ≠ ∅}) :
          f t w (CubeSpec.position n h w) =
            (if w.val = Finset.univ then c t else 1) *
              φ t (reflectVertex s w) (q (CubeSpec.position n h w)) := by
        simp only [f, dite_eq_left w.property]
      simp_rw [hf']
      rw [Finset.prod_mul_distrib]
      have hcoef : (∏ w : {w : CubeVertex s // w ≠ ∅},
          if w.val = Finset.univ then c t else 1) = c t := by
        have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
        let top : {w : CubeVertex s // w ≠ ∅} := ⟨Finset.univ, Finset.univ_nonempty.ne_empty⟩
        rw [Finset.prod_eq_single top]
        · simp [top]
        · intro w _ hw
          exact ite_eq_right (fun he => hw (Subtype.ext he))
        · simp
      rw [hcoef]
      congr 1
      apply Fintype.prod_equiv (reflectVertex s) _ _
      intro w
      congr 1
      simp [q, g, CornerSpec.knownCorners, reflectVertex, CubeSpec.position,
        ← Finset.compl_eq_univ_sdiff, Int.cast_sum]
    simpa only [hprod, htop, show ControlledSpec.orbit F p n = F (q n) from rfl] using ha g hg

open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem lipschitz_of_norm_le {N : NilpotentLieGroup.{u,v}} {j d : ℕ}
    {X : FilteredNilmanifold N j} (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hLip : B.LipschitzObservable F) (hunit : ∀ x, ‖F x‖ ≤ 1)
    {M : ℝ} (hM : B.lipschitzNorm F ≤ M) (x y : X.Quotient) :
    ‖F x - F y‖ ≤ M * B.quotientDistance x y := by
  let S := {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y}
  have hb : BddAbove (Set.range fun z => ‖F z‖) := ⟨1, Set.forall_mem_range.mpr hunit⟩
  have hn : 0 ≤ ⨆ z, ‖F z‖ := (norm_nonneg _).trans (le_ciSup hb x)
  have hInf : sInf S ≤ M := by
    change (⨆ z, ‖F z‖) + sInf S ≤ M at hM
    linarith
  have hdist := quotientDistance_nonneg B x y
  rcases hdist.eq_or_lt with he | hp
  · obtain ⟨C, _, hC⟩ := hLip
    simpa [← he] using hC x y
  · apply (div_le_iff₀ hp).mp
    refine (le_csInf (show S.Nonempty from hLip) ?_).trans hInf
    exact fun C hC => (div_le_iff₀ hp).mpr (hC.2 x y)

private theorem coefficient_growth (s c : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (d m : ℕ) (D M ζ : ℝ), (d : ℝ) ≤ D → 1 ≤ m → 1 ≤ M →
        0 < ζ → ζ < 1 → (m : ℝ) ≤ 2 * (M / ζ) →
        2 * (RationalOpsSpec.iteratedBudget d m c : ℝ) * CompletionAverageSpec.bound s ≤
          Real.exp ((1 + D + Real.log (2 * M / ζ)) ^ C) := by
  let p := 3 * c + 1
  let b := 2 * CompletionAverageSpec.bound s
  have hb : 0 < b := by dsimp [b, CompletionAverageSpec.bound]; positivity
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt
    (max 0 (Real.log b) + (2 : ℝ) ^ p) (show 1 < 1 + Real.log 2 by linarith)
  refine ⟨L + p, by dsimp [p]; omega, ?_⟩
  intro d m D M ζ hd hm hM hζ hζ' hsize
  let r := Real.log (2 * M / ζ)
  let x := 1 + D + r
  have h2 : 2 ≤ 2 * M / ζ := by
    apply (le_div_iff₀ hζ).mpr
    linarith
  have hr : Real.log 2 ≤ r := Real.log_le_log (by norm_num) h2
  have hx : 1 + Real.log 2 ≤ x := by
    have hd0 : 0 ≤ D := (Nat.cast_nonneg d).trans hd
    dsimp [x]
    linarith
  have hx₁ : 1 ≤ x := by linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : Real.log (2 * (m : ℝ)) ≤ r + Real.log 2 := by
    have hle : 2 * (m : ℝ) ≤ (2 * M / ζ) * 2 := by
      rw [mul_div_assoc]
      linarith
    exact (Real.log_le_log (by positivity) hle).trans_eq (Real.log_mul (by positivity) (by norm_num))
  let y := (d : ℝ) + 2 + Real.log (2 * (m : ℝ))
  have hy : y ≤ 2 * x := by dsimp [y, x]; linarith
  have hy₀ : 0 ≤ y := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
    dsimp [y]
    positivity
  have hpow : y ^ p ≤ (2 : ℝ) ^ p * x ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hy₀ hy _
  have hfac : max 0 (Real.log b) + (2 : ℝ) ^ p ≤ x ^ L :=
    hL.le.trans (pow_le_pow_left₀ (by linarith) hx _)
  have hone : 1 ≤ x ^ p := one_le_pow₀ hx₁
  have hadd : Real.log b + y ^ p ≤ x ^ (L + p) := by
    rw [pow_add x L p]
    calc
      _ ≤ max 0 (Real.log b) * x ^ p + (2 : ℝ) ^ p * x ^ p :=
        add_le_add ((le_max_right _ _).trans
          (le_mul_of_one_le_right (le_max_left _ _) hone)) hpow
      _ = (max 0 (Real.log b) + (2 : ℝ) ^ p) * x ^ p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfac (by positivity)
  have hbudget := (RationalOps.iteratedGrowth d m c d hm le_rfl).2
  calc
    _ = b * (RationalOpsSpec.iteratedBudget d m c : ℝ) := by dsimp [b]; ring
    _ ≤ b * Real.exp (y ^ p) := mul_le_mul_of_nonneg_left hbudget hb.le
    _ = Real.exp (Real.log b + y ^ p) := by rw [Real.exp_add, Real.exp_log hb]
    _ ≤ _ := Real.exp_le_exp.mpr hadd

theorem quantitative : DualSpec.quantitativeStatement.{u,v} := by
  intro d₀
  let s := max 2 (d₀ + 1)
  have hs : 2 ≤ s := le_max_left _ _
  have hd₀ : d₀ < s := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  classical
  have h (j : Fin (d₀ + 1)) := Corner.tensor.{u,v} j s (j.isLt.trans_le (le_max_right _ _))
  choose exponent hcorner using h
  let c := ∑ j, exponent j
  obtain ⟨C, hC, hgrowth⟩ := coefficient_growth s c
  refine ⟨C, hC, fun D M ζ _hD hM hζ hζ' => ?_⟩
  let Q := Real.exp ((1 + D + Real.log (2 * M / ζ)) ^ C)
  refine ⟨Q, Real.exp_pos _, le_rfl, fun a ha => ?_⟩
  obtain ⟨N, j, hj, X, d, B, F, hd, hheight, hnorm, hLip, hunit, p, rfl⟩ := ha
  have hr : 1 ≤ M / ζ := (le_div_iff₀ hζ).mpr (by linarith)
  let m := ⌈M / ζ⌉₊
  have hm : M / ζ ≤ (m : ℝ) := Nat.le_ceil _
  have hm₁ : 1 ≤ m := by exact_mod_cast hr.trans hm
  have hm₂ : (m : ℝ) ≤ 2 * (M / ζ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M / ζ by linarith)
    dsimp [m]
    linarith
  have hM' : M ≤ (m : ℝ) := ((le_div_iff₀ hζ).mpr (by nlinarith)).trans hm
  have hinv : ζ⁻¹ ≤ (m : ℝ) := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right hM hζ.le).trans hm
  have hrat : ChartSpec.RationalBasis B.basis m := by
    intro i k l
    obtain ⟨q, hq, hq'⟩ := hheight i k l
    exact ⟨q, hq, hq'.trans hM'⟩
  let i : Fin (d₀ + 1) := ⟨j, by omega⟩
  have he : exponent i ≤ c :=
    Finset.single_le_sum (f := exponent) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨T, a, φ, hT, ha, hφ, happ⟩ :=
    hcorner i N X d m B F ζ hm₁ hrat hunit
      (lipschitz_of_norm_le B F hLip hunit (hnorm.trans hM')) hζ hζ' hinv
  have hbudget := budget_mono (d := d) (M := m) le_rfl le_rfl he hm₁
  apply orbit_tensors F p ζ a φ ha hφ happ hs hζ.le
  refine le_trans ?_ (hgrowth d m D M ζ hd hm₁ hM hζ hζ' hm₂)
  have hT' : (T : ℝ) ≤ (RationalOpsSpec.iteratedBudget d m c : ℝ) := by
    exact_mod_cast hT.trans hbudget
  have hb : 0 ≤ CompletionAverageSpec.bound s := by unfold CompletionAverageSpec.bound; positivity
  gcongr

theorem parameter : DualSpec.parameterStatement.{u,v} := by
  intro d₀ K
  obtain ⟨C, _hC, hquant⟩ := quantitative.{u,v} d₀
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((5 : ℝ) ^ C) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨L + K * C + 1, by omega, ?_⟩
  intro A ζ B hA hζ hζ' hprec htest
  have hA₁ : 1 ≤ A := by linarith
  have hAK : 1 ≤ A ^ K := one_le_pow₀ hA₁
  have hM : 1 ≤ Real.exp (A ^ K) := Real.one_le_exp_iff.mpr (by linarith)
  obtain ⟨Q, _, hQ, h⟩ := hquant (A ^ K) (Real.exp (A ^ K)) ζ (by linarith) hM hζ hζ'
  have hlog : Real.log ζ⁻¹ ≤ A ^ K := by
    simpa using Real.log_le_log (inv_pos.mpr hζ) hprec
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hx : 1 + A ^ K + Real.log (2 * Real.exp (A ^ K) / ζ) ≤ 5 * A ^ K := by
    rw [div_eq_mul_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    linarith
  have hx₀ : 0 ≤ 1 + A ^ K + Real.log (2 * Real.exp (A ^ K) / ζ) := by
    have hratio : 1 ≤ 2 * Real.exp (A ^ K) / ζ := (le_div_iff₀ hζ).mpr (by linarith)
    have := Real.log_nonneg hratio
    linarith
  have hpow : (1 + A ^ K + Real.log (2 * Real.exp (A ^ K) / ζ)) ^ C ≤ A ^ (L + K * C + 1) := by
    calc
      _ ≤ (5 * A ^ K) ^ C := pow_le_pow_left₀ hx₀ hx _
      _ = (5 : ℝ) ^ C * A ^ (K * C) := by rw [mul_pow, pow_mul]
      _ ≤ A ^ L * A ^ (K * C) := by
        exact mul_le_mul_of_nonneg_right (hL.le.trans (pow_le_pow_left₀ (by norm_num) hA _))
          (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hA₁ (by omega)
  have hQ' := hQ.trans (Real.exp_le_exp.mpr hpow)
  obtain ⟨hreal, hint⟩ := h B htest
  exact ⟨fun I b hI => (hreal I b hI).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hQ' (gowers_nonneg _ _ _ (by omega))) _),
    fun I b hI => (hint I b hI).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hQ' (gowers_nonneg _ _ _ (by omega))) _)⟩

end

end LocalUniformity.Dual
