import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpCentral
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpTests
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.SpCentral

open SpecdefSpec SpTestsSpec SpCentralSpec FiniteModelsSpec InvPolySpec InvVerticalSpec

universe u v

noncomputable section

private theorem normalized_mem {I : ShortInterval} (hI : 0 < I.length)
    {n : ℤ} (hn : n ∈ I.integers) :
    ((n : ℝ) - I.v) / I.length ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
  have hn' : I.v < (n : ℝ) ∧ (n : ℝ) ≤ I.v + I.length :=
    ⟨Int.floor_lt.mp hlo, Int.le_floor.mp hhi⟩
  exact ⟨div_nonneg (sub_nonneg.mpr hn'.1.le) hI.le,
    (div_le_iff₀ hI).mpr (by linarith [hn'.2])⟩

private theorem norm_zeroExtend_le {ρ : ArithmeticSequence} (hρ : OneBounded ρ)
    (n : ℤ) : ‖zeroExtend ρ n‖ ≤ 1 := by
  by_cases hn : 0 < n
  · simpa [zeroExtend, hn] using hρ n.toNat (by omega)
  · simp [zeroExtend, hn]

theorem retainMode : retainModeStatement.{u,v} := by
  classical
  intro Q N l M I W ρ b v p F m G hI hQ hW hρ hb hv hbias herr
  let x (n : ℤ) : M.Quotient :=
    QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval M p (n : ℝ))
  let w := intervalWeight W
  have hw (n : ℤ) : 0 ≤ w n := by
    by_cases hn : 0 < n <;> simp [w, intervalWeight, hn, hW]
  have hmass : (∑ n ∈ I.integers, w n) / I.length ≤ 2 := by
    have h := hbias.1
    change (I.average (fun _ => 1) w).re ≤ 2 at h
    simpa [ShortInterval.average, ← Complex.ofReal_sum, ← Complex.ofReal_div] using h
  let a (n : ℤ) := b (((n : ℝ) - I.v) / I.length) * v n
  let z (n : ℤ) : ℂ := (w n : ℂ) * zeroExtend ρ n * conjugate (a n)
  let corr (K : M.Quotient → ℂ) : ℂ :=
    (∑ n ∈ I.integers, z n * conjugate (K (x n))) / (I.length : ℂ)
  have hc (K : M.Quotient → ℂ) : corr K =
      I.average (fun n => zeroExtend ρ n * conjugate (replaceObservable I b v p K n)) w := by
    unfold corr ShortInterval.average
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [z, a, conjugate, replaceObservable, terminalAtomValue, AtomSpec.nilsequence,
      star_mul, x, FilteredNilmanifold.AdaptedPolynomial.eval]
    ring
  have hz (n : ℤ) (hn : n ∈ I.integers) : ‖z n‖ ≤ w n := by
    have ha : ‖a n‖ ≤ 1 := by
      rw [show a n = _ * _ from rfl, norm_mul]
      exact mul_le_one₀ (hb.1 _ (normalized_mem hI hn)) (norm_nonneg _) (hv n)
    calc
      ‖z n‖ = w n * ‖zeroExtend ρ n‖ * ‖a n‖ := by
        simp [z, conjugate, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
      _ ≤ w n * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_zeroExtend_le hρ n) (hw n)) ha
          (norm_nonneg _) (mul_nonneg (hw n) zero_le_one)
      _ = w n := by simp
  have hdiff : corr (fun y => F y - ∑ j, G j y) = corr F - ∑ j, corr (G j) := by
    simp only [corr, conjugate, star_sub, star_sum, mul_sub, Finset.sum_sub_distrib,
      sub_div, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm (s := I.integers)]
  have herror : ‖corr (fun y => F y - ∑ j, G j y)‖ ≤ (2 * Q)⁻¹ := by
    rw [show (2 * Q)⁻¹ = 2 * (4 * Q)⁻¹ by field_simp <;> norm_num]
    calc
      _ ≤ (∑ n ∈ I.integers, w n * (4 * Q)⁻¹) / I.length := by
        simp only [corr, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI]
        apply div_le_div_of_nonneg_right _ hI.le
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [norm_mul]
        simp only [conjugate, norm_star]
        exact mul_le_mul (hz n hn) (herr _) (norm_nonneg _) (hw n)
      _ = ((∑ n ∈ I.integers, w n) / I.length) * (4 * Q)⁻¹ := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)
  have hsum : (2 * Q)⁻¹ ≤ ∑ j, ‖corr (G j)‖ := by
    have hF : Q⁻¹ ≤ ‖corr F‖ := by rw [hc]; exact hbias.2
    have htriangle : ‖corr F‖ ≤ ‖corr F - ∑ j, corr (G j)‖ + ‖∑ j, corr (G j)‖ :=
      norm_le_norm_sub_add _ _
    rw [hdiff] at herror
    have hidentity : Q⁻¹ = (2 * Q)⁻¹ + (2 * Q)⁻¹ := by field_simp <;> norm_num
    rw [hidentity] at hF
    linarith [norm_sum_le Finset.univ (fun j => corr (G j))]
  have hpos : 0 < (2 * Q)⁻¹ := by positivity
  have hm : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    subst m
    exact hpos.not_ge (by simpa using hsum)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hex : ∃ j, (2 * Q * m)⁻¹ ≤ ‖corr (G j)‖ := by
    by_contra! h
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
      Finset.univ_nonempty (fun j _ => h j)
    have hmul : (m : ℝ) * (2 * Q * m)⁻¹ = (2 * Q)⁻¹ := by field_simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmul] at hlt
    exact hlt.not_ge hsum
  obtain ⟨j, hj⟩ := hex
  rw [hc] at hj
  exact ⟨j, hbias.1, hj⟩

open MeasureTheory PositiveApproximationSpec AN06.Fourier.TorusSpec
open scoped NNReal Matrix

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open private series_eq_bot_of_finrank from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpTests
open private height_abs height_mono
  height_int rate_le
  chart_local_bound logCoords_period_bound
  torusAction torusAction_zero
  torusAction_orbit_bound modeFrequency
  modeFrequency_apply modeFrequency_integral
  component component_equivariant
  component_bounds frequencyBox_card
  frequencyBox_entry_bound mode_zero
  central_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem power_ge_dimension {U : ℝ} (hU : 2 ≤ U) (r : ℕ) :
    (r : ℝ) ≤ U ^ r :=
  (show (r : ℝ) ≤ (2 : ℝ) ^ r by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le).trans
    (pow_le_pow_left₀ (by norm_num) hU _)

private theorem class_le_dimension {N : NilpotentLieGroup.{u,v}} {l r : ℕ}
    {M : FilteredNilmanifold N l} (B : AdaptedIntegralBasis M r) :
    N.lowerCentral (r + 1) = ⊥ := by
  simpa [NilpotentLieGroup.lowerCentral] using series_eq_bot_of_finrank N r
    (by rw [Module.finrank_eq_card_basis B.basis, Fintype.card_fin])

private theorem observableBounds_of_observable {l r : ℕ} {A : Model.{u,v} l r}
    {Q : ℝ} {F : A.space.Quotient → ℂ} (hF : Observable A Q F) :
    ObservableBounds A.basis 1 (Q + 1) F := by
  refine ⟨hF.1, ?_⟩
  let S := {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * A.basis.quotientDistance x y}
  obtain ⟨c, hc⟩ : S.Nonempty := hF.2.1
  have hsup : 0 ≤ ⨆ x, ‖F x‖ := le_trans (norm_nonneg (F (QuotientGroup.mk 1)))
    (le_ciSup (show BddAbove (Set.range fun x => ‖F x‖) from ⟨1, by rintro _ ⟨x, rfl⟩; exact hF.1 x⟩)
      (QuotientGroup.mk 1))
  have hn : (⨆ x, ‖F x‖) + sInf S ≤ Q := hF.2.2
  have hlt : sInf S < Q + 1 := by linarith
  obtain ⟨L, hL, hLQ⟩ := exists_lt_of_csInf_lt ⟨c, hc⟩ hlt
  exact fun x y => (hL.2 x y).trans
    (mul_le_mul_of_nonneg_right hLQ.le (quotientDistance_nonneg A.basis x y))

private theorem observable_of_observableBounds {l r : ℕ} {A : Model.{u,v} l r}
    {L Q : ℝ} {F : A.space.Quotient → ℂ} (hL : 0 ≤ L) (hLQ : 1 + L ≤ Q)
    (hF : ObservableBounds A.basis 1 L F) : Observable A Q F := by
  refine ⟨hF.1, ⟨L, hL, hF.2⟩, ?_⟩
  have hsup : (⨆ x, ‖F x‖) ≤ 1 := ciSup_le hF.1
  have hinf : sInf {C : ℝ | 0 ≤ C ∧ ∀ x y,
      ‖F x - F y‖ ≤ C * A.basis.quotientDistance x y} ≤ L :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨hL, hF.2⟩
  exact (add_le_add hsup hinf).trans hLQ

private theorem uniform_cutoff {U K L : ℝ} (hU : 2 ≤ U)
    (hK : 0 < K) (hL : 0 ≤ L) {e j V R : ℕ}
    (hR : 2 * (j + e + V + 1) ≤ R)
    (hj : 8 * K ≤ (2 : ℝ) ^ j) (hL' : L ≤ U ^ V) :
    K * (e : ℝ) * L * rate ⌈U ^ R⌉₊ ≤ (2 * U)⁻¹ := by
  let n := ⌈U ^ R⌉₊
  have hU0 : 0 < U := by linarith
  have hn : U ^ (2 * (j + e + V + 1)) ≤ (n : ℝ) + 1 :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ U) hR).trans
      ((Nat.le_ceil _).trans (by linarith))
  have hs : U ^ (j + e + V + 1) ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm _ 2]
    exact hn
  have hnum : 8 * K * (e : ℝ) * L * U ≤ U ^ (j + e + V + 1) := by
    rw [pow_add, pow_one, pow_add, pow_add]
    gcongr
    · exact hj.trans (pow_le_pow_left₀ (by norm_num) hU _)
    · exact power_ge_dimension hU e
  have hden : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  calc
    _ ≤ K * (e : ℝ) * L * (4 / Real.sqrt ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (rate_le n) (by positivity)
    _ ≤ _ := by
      rw [show (2 * U)⁻¹ = 1 / (2 * U) by rw [one_div]]
      apply (le_div_iff₀ (show 0 < 2 * U by positivity)).2
      rw [show K * (e : ℝ) * L * (4 / Real.sqrt ((n : ℝ) + 1)) * (2 * U) =
          (8 * K * (e : ℝ) * L * U) / Real.sqrt ((n : ℝ) + 1) by ring]
      exact (div_le_one hden).2 (hnum.trans hs)

set_option maxHeartbeats 900000 in
theorem centralApproximation : centralApproximationStatement.{u,v} := by
  classical
  intro r l C₀
  obtain ⟨dc, tc, hchart⟩ := Chart.coordinateChanges.{u,v} r l
  obtain ⟨g, hg⟩ := (Grids.budget.2.1 r tc)
  obtain ⟨K, hK, hFejer⟩ := PositiveApproximation.approximation
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 8 * K ≤ (2 : ℝ) ^ j :=
    ((Filter.tendsto_atTop.1
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))) (8 * K)).exists
  let aM := r + C₀ + 1
  let V := (aM + 2) * g + (r + C₀) + 1
  let R := 2 * (j + r + V + 1)
  let C := (R + 2) * r + R + 2
  refine ⟨C, ?_⟩
  intro Q N M B e a F hr hQ hB hT ha hab hF
  let U := 2 * Q
  have hU : 4 ≤ U := by dsimp [U]; linarith
  have hU2 : 2 ≤ U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hs := class_le_dimension B
  have he : e ≤ r := by
    simpa only [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis B.basis,
      Fintype.card_fin] using Submodule.finrank_le (Center N)
  have hK₁ : (e : ℝ) * U ^ C₀ ≤ U ^ (r + C₀) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right
      ((show (e : ℝ) ≤ r by exact_mod_cast he).trans (power_ge_dimension hU2 r)) (by positivity)
  let m₀ := ⌈U ^ aM⌉₊
  have hm₀ : 1 ≤ m₀ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hm₀le : (m₀ : ℝ) ≤ U ^ (aM + 1) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ U ^ aM by positivity)
    rw [pow_succ]
    nlinarith [one_le_pow₀ hU1 (n := aM)]
  have hqM : Q ≤ (m₀ : ℝ) := by
    refine (show Q ≤ U by dsimp [U]; linarith).trans ?_
    have hh : U ^ 1 ≤ U ^ aM := pow_le_pow_right₀ hU1 (by dsimp [aM]; omega)
    exact (by simpa only [pow_one] using hh.trans (Nat.le_ceil (U ^ aM)))
  have hB' : ChartSpec.RationalBasis B.basis m₀ :=
    fun i j k => height_mono (hB i j k) hqM
  let K₀ := (RationalOpsSpec.iteratedBudget r m₀ tc : ℝ)
  let K₁ := (e : ℝ) * U ^ C₀
  have hK₀ : K₀ ≤ U ^ ((aM + 2) * g) := by
    have hb : K₀ ≤ (2 * (m₀ : ℝ)) ^ g := by
      change (RationalOpsSpec.iteratedBudget r m₀ tc : ℝ) ≤ _
      exact_mod_cast hg m₀ hm₀
    rw [pow_mul]
    apply hb.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left hm₀le (show 0 ≤ (2 : ℝ) by norm_num)).trans
      (by rw [mul_comm (2 : ℝ)]; gcongr)
  have hgeo (x : Fin e → ℝ) (hx : ‖x‖ ≤ 1) :
      ‖B.orderedChart (N.exp (a.equivFun.symm x : Center N))‖ ≤ K₀ * K₁ * ‖x‖ := by
    have hh := logCoords_period_bound B a (show 0 ≤ U ^ C₀ by positivity)
      (fun i j => height_abs (hab i j)) x
    have hh' : ‖ChartSpec.logCoords B.basis (N.exp (a.equivFun.symm x : Center N))‖ ≤
        (m₀ : ℝ) := by
      refine hh.trans ((mul_le_of_le_one_right (by positivity) hx).trans
        (hK₁.trans ?_))
      exact (pow_le_pow_right₀ hU1 (Nat.le_succ _)).trans (Nat.le_ceil _)
    exact (chart_local_bound B hchart hs hm₀ hB' _ hh').trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity))
  have hFB : ObservableBounds B 1 (Q + 1) F := observableBounds_of_observable hF
  let L : ℝ≥0 := ⟨(Q + 1) * (K₀ * K₁), by positivity⟩
  have hL : (L : ℝ) ≤ U ^ V := by
    change (Q + 1) * (K₀ * K₁) ≤ U ^ (((aM + 2) * g + (r + C₀)) + 1)
    rw [mul_comm (Q + 1), pow_add, pow_add, pow_one]
    gcongr
    exact show Q + 1 ≤ U by dsimp [U]; linarith
  have hLip (x : M.Quotient) : LipschitzWith L (fun t => F (torusAction a t x)) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro t u
    rw [dist_eq_norm, dist_eq_norm]
    exact torusAction_orbit_bound a hs hT.1 ha B (by positivity) hgeo (by positivity) hFB x t u
  let n := ⌈U ^ R⌉₊
  let J := frequencyBox e n
  let f : Fin J.card ≃ ↥J := (Finset.equivFin J).symm
  have hn : 2 * (n : ℝ) + 1 ≤ U ^ (R + 2) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ U ^ R by positivity)
    rw [pow_add, pow_two]
    nlinarith [one_le_pow₀ hU1 (n := R),
      mul_nonneg (show 0 ≤ U * U - 16 by nlinarith) (show 0 ≤ U ^ R by positivity)]
  have hCR : R + 2 ≤ C := by dsimp [C]; omega
  have hcount : (J.card : ℝ) ≤ U ^ C := by
    change ((frequencyBox e n).card : ℝ) ≤ _
    rw [frequencyBox_card]
    push_cast
    refine (pow_le_pow_left₀ (by positivity) hn e).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hU1 (by dsimp [C]; exact
      (Nat.mul_le_mul_left (R + 2) he).trans (by omega))
  refine ⟨J.card, fun i => modeFrequency a (f i), fun i => component a F n (f i),
    hcount, ?_, ?_⟩
  · intro x
    let orbit : UnitTorus e → ℂ := fun t => F (torusAction a t x)
    have hint : Integrable orbit (haar 1 e) :=
      (hLip x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpoly := PositiveApproximation.polynomial e n orbit hint (0 : UnitTorus e)
    simp only [mode_zero, mul_one] at hpoly
    have hsum : (∑ i, component a F n (f i) x) = mean e n orbit 0 := by
      rw [hpoly]
      change (∑ i : Fin J.card, component a F n (f i) x) = ∑ i ∈ J, component a F n i x
      exact (Equiv.sum_comp f (fun i : ↥J => component a F n i x)).trans
        (Finset.sum_coe_sort J (fun i => component a F n i x))
    have hzero : orbit 0 = F x := by
      change F (torusAction a 0 x) = F x
      rw [torusAction_zero a hs hT.1 ha]
    rw [hsum, norm_sub_rev, ← hzero]
    refine (hFejer e n orbit L (hLip x) 0).trans ?_
    have hmono : 2 * (j + e + V + 1) ≤ R := by dsimp [R]; omega
    have hcut := uniform_cutoff hU2 hK L.coe_nonneg hmono hj hL
    have hscale : 2 * U = 4 * Q := by dsimp [U]; ring
    rwa [hscale] at hcut
  · intro i
    refine ⟨⟨hT.1, modeFrequency_integral a ha _, component_equivariant a F hs hT.1 ha _ _⟩,
      ?_, ?_⟩
    · intro j'
      rw [modeFrequency_apply]
      simp only [Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ j')]
      apply height_int _ (one_le_pow₀ hU1)
      exact (frequencyBox_entry_bound (f i).property j').trans
        ((show (n : ℝ) ≤ 2 * (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]).trans
          (hn.trans (pow_le_pow_right₀ hU1 hCR)))
    · apply observable_of_observableBounds (show 0 ≤ Q + 1 by positivity)
      · refine (show 1 + (Q + 1) ≤ U by dsimp [U]; linarith).trans ?_
        simpa using (pow_le_pow_right₀ hU1 (show 1 ≤ C by dsimp [C]; omega))
      · exact component_bounds a F B hFB hs hT.1 (fun x => (hLip x).continuous) _ _

open private leftInverse_of_columns select_columns one_le_inverseBound projection_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
open private inverseBound_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- A rational nullspace basis spans the real nullspace after scalar extension. -/
private theorem realKernelBasis {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (H : ℕ) (hH : 1 ≤ H) (hA : RationalOpsSpec.MatrixBounded H A) :
    ∃ (e : ℕ) (K : Matrix κ (Fin e) ℚ),
      LinearIndependent ℝ (K.map (Rat.castHom ℝ)).col ∧
      LinearMap.range (K.map (Rat.castHom ℝ)).mulVecLin =
        LinearMap.ker (A.map (Rat.castHom ℝ)).mulVecLin ∧
      RationalOpsSpec.MatrixBounded (RationalOpsSpec.projectionBound (Fintype.card ι)
        H (RationalOpsSpec.inverseBound (Fintype.card κ) H)) K := by
  classical
  obtain ⟨S, hS, hAS, _⟩ := RationalOps.section A H hH hA
  let P : Matrix κ κ ℚ := 1 - S * A
  have hP := projection_bound S A (one_le_inverseBound (Fintype.card κ) hH) hH hS hA
  obtain ⟨e, j, _, hj, hjrange⟩ := select_columns P
  let K := P.submatrix id j
  have hKr : LinearMap.range K.mulVecLin = LinearMap.range P.mulVecLin := hjrange
  have hKb : RationalOpsSpec.MatrixBounded (RationalOpsSpec.projectionBound (Fintype.card ι)
      H (RationalOpsSpec.inverseBound (Fintype.card κ) H)) K := by
    intro i a
    simpa [K, P, RationalOpsSpec.projectionBound, mul_comm H] using hP i (j a)
  have hKbb : 1 ≤ RationalOpsSpec.projectionBound (Fintype.card ι)
      H (RationalOpsSpec.inverseBound (Fintype.card κ) H) := by
    have hInv := one_le_inverseBound (Fintype.card κ) hH
    unfold RationalOpsSpec.projectionBound RationalOpsSpec.sumBound
    have h0 : 0 < H := by omega
    have h1 : 0 < RationalOpsSpec.inverseBound (Fintype.card κ) H := by omega
    have h2 : 0 < max 1 (Fintype.card ι) := by omega
    exact Nat.mul_pos (by decide) (Nat.mul_pos h2 (by positivity))
  have hj' : LinearIndependent ℚ K.col := hj
  obtain ⟨W, hW, _⟩ := leftInverse_of_columns K hKbb hKb hj'
  let φ := Rat.castHom ℝ
  let A' := A.map φ
  let S' := S.map φ
  let K' := K.map φ
  let P' := P.map φ
  have map_one (δ : Type) [DecidableEq δ] :
      (1 : Matrix δ δ ℚ).map φ = (1 : Matrix δ δ ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, φ]
  have hWP : W.map φ * K' = 1 := by
    rw [← Matrix.map_mul, hW, map_one]
  have hKI : Function.Injective K'.mulVecLin := by
    intro x y h
    have h' := congrArg (fun z => W.map φ *ᵥ z) h
    change W.map φ *ᵥ (K' *ᵥ x) = W.map φ *ᵥ (K' *ᵥ y) at h'
    simpa only [Matrix.mulVec_mulVec, hWP, Matrix.one_mulVec] using h'
  have hPQ : P' = 1 - S' * A' := by
    change (1 - S * A).map φ = _
    rw [Matrix.map_sub, Matrix.map_mul, map_one]
    exact map_sub φ
  have hSA' : A' * S' * A' = A' := by rw [← Matrix.map_mul, ← Matrix.map_mul, hAS]
  have hAP' : A' * P' = 0 := by
    rw [hPQ, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hSA', sub_self]
  have hK' : K' = P'.submatrix id j := rfl
  have hAK' : A' * K' = 0 := by
    ext i a
    change (A' * P') i (j a) = _
    rw [hAP']
    rfl
  have hPcol (a : κ) : ∃ v : Fin e → ℚ, K *ᵥ v = P.col a := by
    have ha : P.col a ∈ LinearMap.range P.mulVecLin :=
      ⟨Pi.single a 1, Matrix.mulVec_single_one ..⟩
    rw [← hKr] at ha
    exact ha
  choose R hR using hPcol
  let RR : Matrix (Fin e) κ ℚ := fun i j => R j i
  have hRR : K * RR = P := by
    ext i a
    exact congrFun (hR a) i
  have hRR' : K' * RR.map φ = P' := by rw [← Matrix.map_mul, hRR]
  refine ⟨e, K, ?_, ?_, hKb⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hzero : K'.mulVecLin c = 0 := by
      ext k
      simpa [K', φ, Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using congrFun hc k
    rw [← map_zero K'.mulVecLin] at hzero
    exact congrFun (hKI hzero) i
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      change A' *ᵥ (K' *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, hAK', Matrix.zero_mulVec]
    · intro hx
      change A' *ᵥ x = 0 at hx
      refine ⟨RR.map φ *ᵥ x, ?_⟩
      change K' *ᵥ (RR.map φ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hRR', hPQ, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, sub_zero]

private theorem kernelHeight {a b H : ℕ} (hH : 1 ≤ H) :
    RationalOpsSpec.projectionBound a H (RationalOpsSpec.inverseBound b H) ≤
      RationalOpsSpec.iteratedBudget (max a b) H 2 := by
  let d := max a b
  let B := RationalOpsSpec.iteratedBudget d H 0
  let B' := RationalOpsSpec.iteratedBudget d H 1
  have hHB : H ≤ B := GridsInducedCoordinates.inputHeight_le_budget hH
  have hI : RationalOpsSpec.inverseBound b H ≤ B' :=
    (inverseBound_mono hHB).trans ((RationalOps.iteratedGrowth d H 0 b hH
      (le_max_right _ _)).1.2.2.2.2.1)
  have hH' : H ≤ B' :=
    hHB.trans ((RationalOps.iteratedGrowth d H 0 b hH (le_max_right _ _)).1.1)
  exact (show RationalOpsSpec.projectionBound a H (RationalOpsSpec.inverseBound b H) ≤
      RationalOpsSpec.projectionBound a B' B' by
    unfold RationalOpsSpec.projectionBound RationalOpsSpec.sumBound
    gcongr).trans ((RationalOps.iteratedGrowth d H 1 a hH (le_max_left _ _)).1.2.2.2.2.2.1)


private theorem center_bracket {N : NilpotentLieGroup.{u,v}} (z : Center N) (x : N.Algebra) :
    ⁅(z : N.Algebra), x⁆ = 0 := by
  rw [← lie_skew (z : N.Algebra) x,
    (LieModule.mem_maxTrivSubmodule ℝ N.Algebra N.Algebra (z : N.Algebra)).1 z.property x,
    neg_zero]

private theorem centerBasis {N : NilpotentLieGroup.{u,v}} {l r H : ℕ}
    {M : FilteredNilmanifold N l} (B : AdaptedIntegralBasis M r)
    (hr : 0 < r) (hH : 1 ≤ H) (hB : ChartSpec.RationalBasis B.basis H) :
    ∃ e : ℕ, ∃ a : Module.Basis (Fin e) ℝ (Center N),
      0 < e ∧ e ≤ r ∧ ∀ i j, RationalEntryHeightAtMost
        (B.basis.repr (a i : N.Algebra) j)
        (RationalOpsSpec.iteratedBudget (max (r * r) r) H 2 : ℕ) := by
  classical
  choose c hc hch using hB
  let A : Matrix (Fin r × Fin r) (Fin r) ℚ := fun ik j => c ik.1 j ik.2
  obtain ⟨e, K, hKI, hKer, hKb⟩ := realKernelBasis A H hH
    (fun i j => by exact_mod_cast hch i.1 j i.2)
  let f := (A.map (Rat.castHom ℝ)).mulVecLin
  have hmem (z : N.Algebra) : z ∈ Center N ↔ B.basis.equivFun z ∈ f.ker := by
    have hmat (i k : Fin r) : f (B.basis.equivFun z) (i,k) =
        B.basis.repr ⁅B.basis i, z⁆ k := by
      change (∑ j, ((c i j k : ℚ) : ℝ) * B.basis.repr z j) = _
      simp_rw [hc, mul_comm]
      conv_rhs => rw [← B.basis.sum_repr z]
      simp only [lie_sum, lie_smul, map_sum, map_smul, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul]
    constructor
    · intro hz
      apply LinearMap.mem_ker.mpr
      ext ⟨i,k⟩
      rw [hmat, (LieModule.mem_maxTrivSubmodule ℝ N.Algebra N.Algebra z).1 hz (B.basis i)]
      simp
    · intro hz
      apply (LieModule.mem_maxTrivSubmodule ℝ N.Algebra N.Algebra z).2
      have h (i : Fin r) : ⁅B.basis i, z⁆ = 0 := by
        apply B.basis.equivFun.injective
        funext k
        have hzero := congrFun (LinearMap.mem_ker.mp hz) (i,k)
        change f (B.basis.equivFun z) (i,k) = 0 at hzero
        rw [hmat] at hzero
        exact hzero.trans (by simp)
      intro x
      rw [← B.basis.sum_repr x, sum_lie]
      simp [smul_lie, h]
  have hMap : (Center N).map B.basis.equivFun.toLinearMap = f.ker := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem z).1 hz
    · intro hx
      refine ⟨B.basis.equivFun.symm x, (hmem _).2 ?_, B.basis.equivFun.apply_symm_apply x⟩
      rwa [B.basis.equivFun.apply_symm_apply]
  let E : Center N ≃ₗ[ℝ] f.ker :=
    (B.basis.equivFun.submoduleMap (Center N)).trans (LinearEquiv.ofEq _ _ hMap)
  have hspan : Submodule.span ℝ (Set.range (K.map (Rat.castHom ℝ)).col) = f.ker :=
    (Matrix.range_mulVecLin _).symm.trans hKer
  let a := (Module.Basis.span hKI).map ((LinearEquiv.ofEq _ _ hspan).trans E.symm)
  have hrank : Module.finrank ℝ (Center N) = e := by
    rw [Module.finrank_eq_card_basis a, Fintype.card_fin]
  have hdim : Module.finrank ℝ N.Algebra = r := by
    rw [Module.finrank_eq_card_basis B.basis, Fintype.card_fin]
  haveI : Nontrivial N.Algebra := Module.finrank_pos_iff.mp (hdim ▸ hr)
  haveI := ExpDerivative.nilpotentAlgebra N
  haveI : Nontrivial (Center N) := LieAlgebra.non_trivial_center_of_isNilpotent
  refine ⟨e, a, hrank ▸ Module.finrank_pos, ?_, ?_⟩
  · simpa only [hrank, hdim] using Submodule.finrank_le (Center N)
  · intro i j
    refine ⟨K j i, ?_, ?_⟩
    · have hx : (E (a i) : Fin r → ℝ) = (K.map (Rat.castHom ℝ)).col i := by
        simp only [a, Module.Basis.map_apply, LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
      exact (congrFun hx j).symm
    · have h := (hKb j i).trans (kernelHeight hH)
      change (RationalOpsSpec.height (K j i) : ℝ) ≤ _
      exact_mod_cast (by simpa [Fintype.card_prod] using h :
        RationalOpsSpec.height (K j i) ≤ RationalOpsSpec.iteratedBudget (max (r * r) r) H 2)

private theorem height_sum_products {e H : ℕ} {x y : Fin e → ℝ}
    (hH : 1 ≤ H) (hx : ∀ i, RationalEntryHeightAtMost (x i) H)
    (hy : ∀ i, RationalEntryHeightAtMost (y i) H) :
    RationalEntryHeightAtMost (∑ i, x i * y i) (RationalOpsSpec.sumBound e (H * H) : ℕ) := by
  choose x' hx' hxh using hx
  choose y' hy' hyh using hy
  refine ⟨∑ i, x' i * y' i, by simp [hx', hy'], ?_⟩
  have hprod (i : Fin e) : RationalOpsSpec.height (x' i * y' i) ≤ H * H :=
    (RationalOps.arithmetic _ _).1.trans
      (Nat.mul_le_mul (by exact_mod_cast hxh i) (by exact_mod_cast hyh i))
  have hsum := (RationalOps.sumProduct _ _ (Nat.mul_pos hH hH) hprod).1
  change (RationalOpsSpec.height (∑ i, x' i * y' i) : ℝ) ≤ _
  exact_mod_cast (by simpa only [Fintype.card_fin] using hsum :
    RationalOpsSpec.height (∑ i, x' i * y' i) ≤ RationalOpsSpec.sumBound e (H * H))

private theorem ceil_power_le {U : ℝ} (hU : 2 ≤ U) (C : ℕ) :
    (⌈U ^ C⌉₊ : ℝ) ≤ U ^ (C + 1) := by
  have h0 : 0 ≤ U := by linarith
  have h1 : 1 ≤ U := by linarith
  have h := Nat.ceil_lt_add_one (pow_nonneg h0 C)
  rw [pow_succ]
  nlinarith [one_le_pow₀ h1 (n := C), mul_nonneg (show 0 ≤ U - 2 by linarith) (pow_nonneg h0 C)]

private theorem fixedBudget_le_power (d C E : ℕ) :
    ∃ b : ℕ, ∀ (U : ℝ) (H : ℕ), 2 ≤ U → 1 ≤ H → (H : ℝ) ≤ U ^ E →
      (RationalOpsSpec.iteratedBudget d H C : ℝ) ≤ U ^ b := by
  obtain ⟨c, hc⟩ := Grids.budget.2.1 d C
  refine ⟨(E + 1) * c, ?_⟩
  intro U H hU hH hb
  have h : (RationalOpsSpec.iteratedBudget d H C : ℝ) ≤ (2 * (H : ℝ)) ^ c := by
    exact_mod_cast hc H hH
  refine h.trans ?_
  rw [pow_mul, pow_succ]
  apply pow_le_pow_left₀ (by positivity)
  calc
    2 * (H : ℝ) ≤ U * U ^ E :=
      mul_le_mul hU hb (Nat.cast_nonneg _) (by linarith)
    _ = U ^ E * U := mul_comm .. 

open private orderedExponential_eq_exp_sum from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

set_option maxHeartbeats 750000 in
theorem centerCoordinates : centerCoordinatesStatement.{u,v} := by
  classical
  intro r l
  obtain ⟨c₁, hc₁⟩ := fixedBudget_le_power (max (r * r) r) 2 1
  let c₂ := max 1 c₁
  obtain ⟨t, ht⟩ := Grids.subgroupGrids.{u,v} r l
  obtain ⟨c₃, hc₃⟩ := fixedBudget_le_power r t (c₂ + 1)
  let c₄ := max c₂ c₃
  let c₅ := c₄ + 1
  let C := r + 2 * (r + 2 * c₅ * r) * r
  refine ⟨C, ?_⟩
  intro Q N M B hr hQ hB
  let U := 2 * Q
  have hU : 2 ≤ U := by dsimp [U]; linarith
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  let H := ⌈Q⌉₊
  have hH : 1 ≤ H := Nat.one_le_ceil_iff.mpr (by linarith)
  have hHU : (H : ℝ) ≤ U ^ 1 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Q by linarith)
    simp only [pow_one]
    dsimp [U]
    linarith
  obtain ⟨e, a, he, her, hcoords⟩ := centerBasis B hr hH
    (fun i j k => height_mono (hB i j k) (Nat.le_ceil _))
  have hac (i : Fin e) (j : Fin r) :
      RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (U ^ c₂) :=
    height_mono (hcoords i j) ((hc₁ U H hU hH hHU).trans (pow_le_pow_right₀ hU1 (le_max_right _ _)))
  let H' := ⌈U ^ c₂⌉₊
  have hH' : 1 ≤ H' := Nat.one_le_ceil_iff.mpr (by positivity)
  have hqH' : Q ≤ (H' : ℝ) :=
    (show Q ≤ U ^ 1 by simp [U]; linarith).trans
      ((pow_le_pow_right₀ hU1 (le_max_left _ _)).trans (Nat.le_ceil _))
  let S := (LieAlgebra.center ℝ N.Algebra).toLieSubalgebra
  obtain ⟨V, hV, hlat, _, _, P, Y, f, L, b, _, _, hP, hExp, hmap, _, hchange, hCtrl⟩ :=
    ht N r H' M B S e a (class_le_dimension B) hH'
      (fun i j k => height_mono (hB i j k) hqH')
      (fun i j => height_mono (hac i j) (Nat.le_ceil _))
  obtain ⟨E, hBE, _⟩ := hCtrl.2.2.2
  let abar : Module.Basis (Fin e) ℝ (Center N) := b.map L.toLinearEquiv
  let p : Module.Basis (Fin e) ℝ (Center N) := E.basis.map L.toLinearEquiv
  refine ⟨e, p, he, her, ⟨center_bracket, V, hlat, ?_⟩, ?_, ?_⟩
  · ext x
    rw [hV]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ =>
      ((Bch.diffeomorphism N).1.injective hxy) ▸ hy⟩
  · have hab : ∀ x y : P.Algebra, ⁅x, y⁆ = 0 := by
      intro x y
      apply L.injective
      change L ⁅x, y⁆ = L 0
      rw [LieEquiv.map_lie, map_zero]
      apply Subtype.ext
      exact center_bracket (L x) (L y)
    intro z
    let zS : S := ⟨z, z.property⟩
    have ht : (f (P.exp (L.symm zS)) : N.G) = N.exp (z : N.Algebra) := by
      rw [hExp, L.apply_symm_apply]
    rw [← ht, ← Subgroup.mem_subgroupOf, ← hmap, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    change P.exp (L.symm zS) ∈ (Y.lattice : Set P.G) ↔ _
    rw [← E.integral]
    constructor
    · rintro ⟨w, hw⟩ i
      change orderedExponential E.basis (fun j => (w j : ℝ)) = _ at hw
      rw [orderedExponential_eq_exp_sum P hP hab] at hw
      have hx := (Bch.diffeomorphism P).1.injective hw
      refine ⟨w i, ?_⟩
      change E.basis.repr (L.symm zS) i = _
      rw [← hx]
      exact congrFun (E.basis.equivFun.apply_symm_apply _) _
    · intro hw
      have hw' (i : Fin e) : ∃ z' : ℤ, E.basis.repr (L.symm zS) i = (z' : ℝ) := hw i
      choose w hw using hw'
      refine ⟨w, ?_⟩
      change orderedExponential E.basis (fun j => (w j : ℝ)) = _
      rw [orderedExponential_eq_exp_sum P hP hab]
      congr 1
      apply E.basis.equivFun.injective
      funext i
      exact (congrFun (E.basis.equivFun.apply_symm_apply _) i).trans (hw i).symm
  · have hHsmall := hc₃ U H' hU hH' (ceil_power_le hU c₂)
    let H'' := ⌈U ^ c₄⌉₊
    have hH'' : 1 ≤ H'' := Nat.one_le_ceil_iff.mpr (by positivity)
    have hH''le : (H'' : ℝ) ≤ U ^ c₅ := ceil_power_le hU c₄
    have hlarge : (GridsSpec.budget r H' t : ℝ) ≤ (H'' : ℝ) :=
      hHsmall.trans ((pow_le_pow_right₀ hU1 (le_max_right _ _)).trans (Nat.le_ceil _))
    have hb (i j : Fin e) : RationalEntryHeightAtMost (a.repr (abar i) j) (H'' : ℝ) :=
      height_mono (hchange.1 i j) hlarge
    have hp (i j : Fin e) : RationalEntryHeightAtMost (abar.repr (p i) j) (H'' : ℝ) := by
      apply height_mono _ hlarge
      change RationalEntryHeightAtMost (b.repr (L.symm (L (E.basis i))) j) _
      rw [L.symm_apply_apply]
      exact hBE.1 i j
    have hsumBound (E₀ : ℕ) (T : ℕ) (hT : (T : ℝ) ≤ U ^ E₀) :
        (RationalOpsSpec.sumBound e (T * T) : ℝ) ≤ U ^ (r + 2 * E₀ * r) := by
      have he0 : (max 1 e : ℕ) ≤ r := max_le (by omega) her
      have heU : (max 1 e : ℕ) ≤ U ^ r := (by exact_mod_cast he0 : ((max 1 e : ℕ) : ℝ) ≤ r).trans
        (power_ge_dimension hU r)
      unfold RationalOpsSpec.sumBound
      push_cast
      rw [pow_add, pow_mul]
      have hh : (T : ℝ) * T ≤ U ^ (2 * E₀) := by rw [mul_comm 2 E₀, pow_mul, pow_two]; gcongr
      exact mul_le_mul (by exact_mod_cast heU : max (1 : ℝ) (e : ℝ) ≤ U ^ r) ((pow_le_pow_left₀ (by positivity) hh _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hU1) her)) (by positivity) (by positivity)
    let H₁ := RationalOpsSpec.sumBound e (H'' * H'')
    have hH₁ : 1 ≤ H₁ := by
      unfold H₁ RationalOpsSpec.sumBound
      have hm : 0 < max 1 e := by omega
      exact Nat.mul_pos hm (by positivity)
    have hmid (i j : Fin e) : RationalEntryHeightAtMost (a.repr (p i) j) H₁ := by
      have heq : a.repr (p i) j = ∑ l, abar.repr (p i) l * a.repr (abar l) j := by
        simpa only [mul_comm] using (a.sum_repr_mul_repr abar (p i) j).symm
      rw [heq]
      exact height_sum_products hH'' (hp i) (fun l => hb l j)
    have hH''₁ : H'' ≤ H₁ := by
      unfold H₁ RationalOpsSpec.sumBound
      have h1 : H'' ≤ H'' * H'' := by nlinarith
      have h2 : H'' * H'' ≤ (H'' * H'') ^ e := by
        simpa using (Nat.pow_le_pow_right (by omega : 0 < H'' * H'') (show 1 ≤ e by omega))
      exact h1.trans (h2.trans (Nat.le_mul_of_pos_left _ (by omega)))
    intro i j
    have heq : B.basis.repr (p i : N.Algebra) j =
        ∑ l, a.repr (p i) l * B.basis.repr (a l : N.Algebra) j := by
      let φ := B.basis.coord j ∘ₗ (Center N).subtype
      have hz := congrArg φ (a.sum_repr (p i))
      change φ (∑ l, a.repr (p i) l • a l) = φ (p i) at hz
      simp only [map_sum, map_smul, smul_eq_mul] at hz
      exact hz.symm
    rw [heq]
    have hcols (i : Fin e) : RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) H₁ :=
      height_mono (hac i j) ((pow_le_pow_right₀ hU1 (le_max_left _ _)).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast hH''₁)))
    apply height_mono (height_sum_products hH₁ (hmid i) hcols)
    have hM := hsumBound _ H'' hH''le
    refine (hsumBound _ H₁ hM).trans ?_
    apply pow_le_pow_right₀ hU1
    rfl


/-- Descend an equivariant observable along the quotient by its connected kernel. -/
private theorem descend_function {N P : NilpotentLieGroup.{u,v}} {k l s : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (π : N.G →* P.G) (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra)
    (hπ : Function.Surjective π) (hL : ∀ z, π (N.exp z) = P.exp (L z))
    (hlat : Y.lattice = M.lattice.map π) (hs : N.lowerCentral (s + 1) = ⊥)
    {η : Center N →ₗ[ℝ] ℝ} {F : M.Quotient → ℂ} (hF : HasVerticalFrequency M η F)
    (hker : L.toLinearMap.ker = η.ker.map (Center N).subtype) :
    ∃ F' : Y.Quotient → ℂ, ∀ x, F' (QuotientGroup.mk (π x)) = F (QuotientGroup.mk x) := by
  classical
  let proj : N.G → Y.Quotient := fun x => QuotientGroup.mk (π x)
  have hsurj : Function.Surjective proj := QuotientGroup.mk_surjective.comp hπ
  have hconstant (x y : N.G) (he : proj x = proj y) :
      F (QuotientGroup.mk x) = F (QuotientGroup.mk y) := by
    have h : π (x⁻¹ * y) ∈ M.lattice.map π := by
      rw [map_mul, map_inv, ← hlat]
      exact QuotientGroup.eq.mp he
    obtain ⟨γ, hγ, hγeq⟩ := h
    let d := (x⁻¹ * y) * γ⁻¹
    have hd : π d = 1 := by simp [d, ← hγeq]
    obtain ⟨z, hz⟩ := (Bch.diffeomorphism N).2.1.surjective d
    have hz0 : L.toLinearMap z = 0 := by
      apply (Bch.diffeomorphism P).1.injective
      change P.exp (L z) = P.exp 0
      rw [← hL, hz, hd, (ExpDerivative.exponential P).1.1]
    have hzmem : z ∈ η.ker.map (Center N).subtype :=
      hker ▸ LinearMap.mem_ker.mpr hz0
    obtain ⟨z', hz', hz'eq⟩ := hzmem
    change (z' : N.Algebra) = z at hz'eq
    have hy : y = N.exp z * x * γ := by
      rw [← hz'eq, (central_exp N hs (hF.1 z') x).eq, hz'eq, hz]
      simp [d, mul_assoc]
    have hqx : (QuotientGroup.mk (x * γ) : M.Quotient) = QuotientGroup.mk x := by
      apply QuotientGroup.eq.mpr
      simpa [mul_assoc] using M.lattice.inv_mem hγ
    rw [hy, mul_assoc]
    change F (QuotientGroup.mk x) = F (N.exp z • QuotientGroup.mk (x * γ))
    rw [hqx, ← hz'eq, hF.2.2 z', LinearMap.mem_ker.mp hz']
    simp [additivePhase]
  exact ⟨fun y => F (QuotientGroup.mk (hsurj y).choose), fun x =>
    hconstant _ x ((hsurj (proj x)).choose_spec)⟩

open private chainDistance_mul_le chainDistance_le_stepCost chainDistance_self
  chainDistance_comm quotientDistance_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem norm_section_exp {N P : NilpotentLieGroup.{u,v}} {k l d e : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e)
    (J : P.Algebra →ₗ[ℝ] N.Algebra) {K : ℝ}
    (hK : 0 ≤ K)
    (hJ : ∀ i j, |B.basis.repr (J (E.basis i)) j| ≤ K)
    (hStep : ∀ x : N.G, ‖ChartSpec.logCoords B.basis x‖ ≤ 1 →
      B.stepCost 1 x ≤ K * ‖ChartSpec.logCoords B.basis x‖) :
    ∀ i : Fin e, ∀ t : ℝ, B.chainDistance 1 (N.exp (t • J (E.basis i))) ≤ K ^ 2 * |t| := by
  intro i t
  let z := J (E.basis i)
  let H := max 1 K
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| * H)
  have hn₀ : 0 < (n : ℝ) := (mul_nonneg (abs_nonneg _) hH.le).trans_lt hn
  let u := t / (n : ℝ)
  let g := N.exp (u • z)
  have hu : |u| * H ≤ 1 := by
    dsimp [u]
    rw [abs_div, abs_of_pos hn₀, div_mul_eq_mul_div]
    exact (div_le_one hn₀).2 hn.le
  have hg : ‖ChartSpec.logCoords B.basis g‖ ≤ |u| * K := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    change |B.basis.repr (N.log (N.exp (u • z))) j| ≤ _
    rw [(Bch.diffeomorphism N).1, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hJ i j) (abs_nonneg _)
  have hone : ‖ChartSpec.logCoords B.basis g‖ ≤ 1 := hg.trans
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)).trans hu)
  have hsmall : B.chainDistance 1 g ≤ K ^ 2 * |u| :=
    (chainDistance_le_stepCost B 1 g).trans ((hStep _ hone).trans (by
      calc
        _ ≤ K * (|u| * K) := mul_le_mul_of_nonneg_left hg hK
        _ = _ := by ring))
  have hpow (m : ℕ) : N.exp (((m : ℝ) * u) • z) = g ^ m := by
    induction m with
    | zero => simp [(ExpDerivative.exponential N).1.1]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, (ExpDerivative.oneParameter N z).2, ih, pow_succ]
  have hdist (m : ℕ) : B.chainDistance 1 (g ^ m) ≤ (m : ℝ) * (K ^ 2 * |u|) := by
    induction m with
    | zero => simp [chainDistance_self]
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (chainDistance_mul_le B ..).trans (add_le_add ih hsmall)
  have htt : (n : ℝ) * u = t := by dsimp [u]; field_simp
  have hgn : N.exp (t • z) = g ^ n := by rw [← htt, hpow]
  change B.chainDistance 1 (N.exp (t • z)) ≤ _
  rw [hgn]
  calc
    _ ≤ (n : ℝ) * (K ^ 2 * |u|) := hdist n
    _ = K ^ 2 * |t| := by dsimp [u]; rw [abs_div, abs_of_pos hn₀]; field_simp

/-- A section of the logarithmic projection controls distances through lifts
of each ordered exponential factor. -/
private theorem quotient_distance_lifts {N P : NilpotentLieGroup.{u,v}} {k l d e : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e)
    (π : N.G →* P.G) (J : P.Algebra →ₗ[ℝ] N.Algebra)
    (hπ : Function.Surjective π)
    (hJ : ∀ z, π (N.exp (J z)) = P.exp z)
    {K : ℝ} (hK : 0 ≤ K)
    (hrad : ∀ i : Fin e, ∀ t : ℝ,
      B.chainDistance 1 (N.exp (t • J (E.basis i))) ≤ K * |t|)
    {F : M.Quotient → ℂ} {F' : Y.Quotient → ℂ}
    (hF' : ∀ x, F' (QuotientGroup.mk (π x)) = F (QuotientGroup.mk x))
    {L : ℝ} (hL : 0 ≤ L) (hF : ObservableBounds B 1 L F) :
    ObservableBounds E 1 (L * ((e : ℝ) * K)) F' := by
  have hright := (ChainMetric.groupMetric N k d M B).1
  have hstep (x y : P.G) :
      ‖F' (QuotientGroup.mk x) - F' (QuotientGroup.mk y)‖ ≤
        L * ((e : ℝ) * K) * E.stepCost x y := by
    have hone (x y : P.G) :
        ‖F' (QuotientGroup.mk x) - F' (QuotientGroup.mk y)‖ ≤
          L * ((e : ℝ) * K) * ‖E.orderedChart (x * y⁻¹)‖ := by
      let w := E.orderedChart (x * y⁻¹)
      let z (i : Fin e) := N.exp (w i • J (E.basis i))
      let g := ((List.finRange e).map z).prod
      have hg : π g = x * y⁻¹ := by
        have h : π g = orderedExponential E.basis w := by
          simp only [g, z, map_list_prod, List.map_map, orderedExponential]
          apply congrArg List.prod
          rw [List.ofFn_eq_map]
          apply List.map_congr_left
          intro i _
          change π (N.exp (w i • J (E.basis i))) = _
          rw [← map_smul J, hJ]
        exact h.trans (E.orderedChart.symm_apply_apply _)
      have hprod (S : List (Fin e)) :
          B.chainDistance 1 (S.map z).prod ≤ (S.length : ℝ) * (K * ‖w‖) := by
        induction S with
        | nil => simp [chainDistance_self]
        | cons i S ih =>
          simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, List.map_cons, List.prod_cons]
          exact (chainDistance_mul_le B ..).trans (by
            rw [add_comm]
            exact add_le_add ih ((hrad i (w i)).trans
              (mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm w i) hK)))
      have hgn : B.chainDistance 1 g ≤ (e : ℝ) * (K * ‖w‖) := by
        simpa [g] using hprod (List.finRange e)
      obtain ⟨y₀, hy⟩ := hπ y
      have hx : π (g * y₀) = x := by rw [map_mul, hg, hy]; simp
      calc
        _ = ‖F (QuotientGroup.mk (g * y₀)) - F (QuotientGroup.mk y₀)‖ := by
          rw [← hF' (g * y₀), ← hF' y₀, hx, hy]
        _ ≤ L * B.quotientDistance (QuotientGroup.mk (g * y₀)) (QuotientGroup.mk y₀) := hF.2 _ _
        _ ≤ L * B.chainDistance (g * y₀) (1 * y₀) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (quotientDistance_le B ..) hL
        _ = L * B.chainDistance 1 g := by
          rw [hright, chainDistance_comm]
        _ ≤ L * ((e : ℝ) * K) * ‖w‖ := by
          rw [mul_assoc L, mul_assoc (e : ℝ)]
          exact mul_le_mul_of_nonneg_left hgn hL
    rw [AdaptedIntegralBasis.stepCost, mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (hone x y) (by rw [norm_sub_rev]; exact hone y x)
  have hgroup (x y : P.G) :
      ‖F' (QuotientGroup.mk x) - F' (QuotientGroup.mk y)‖ ≤
        L * ((e : ℝ) * K) * E.chainDistance x y := by
    let H := L * ((e : ℝ) * K)
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hchain (vs : List P.G) (x y : P.G) :
        ‖F' (QuotientGroup.mk x) - F' (QuotientGroup.mk y)‖ ≤ H * E.chainCost x vs y := by
      induction vs generalizing x with
      | nil => exact hstep x y
      | cons z vs ih =>
        exact (norm_sub_le_norm_sub_add_norm_sub _ (F' (QuotientGroup.mk z)) _).trans
          (by simpa only [AdaptedIntegralBasis.chainCost, mul_add] using
            add_le_add (hstep x z) (ih z))
    by_cases hzero : H = 0
    · change _ ≤ H * _
      rw [hzero, zero_mul]
      simpa only [hzero, zero_mul] using hchain [] x y
    · have hpos := lt_of_le_of_ne hH (Ne.symm hzero)
      change _ ≤ H * E.chainDistance x y
      rw [mul_comm, ← div_le_iff₀ hpos]
      exact le_ciInf fun vs => (div_le_iff₀ hpos).2 (by simpa only [mul_comm] using hchain vs x y)
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := (QuotientGroup.mk_surjective.comp hπ) y
    change ‖F' (QuotientGroup.mk (π x))‖ ≤ 1
    rw [hF']
    exact hF.1 (QuotientGroup.mk x)
  · intro a b
    let H := L * ((e : ℝ) * K)
    have hH : 0 ≤ H := by dsimp [H]; positivity
    by_cases hz : H = 0
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      change _ ≤ H * _
      rw [hz, zero_mul]
      have hxy := hgroup x y
      change _ ≤ H * _ at hxy
      simpa only [hz, zero_mul] using hxy
    · have hp := lt_of_le_of_ne hH (Ne.symm hz)
      change ‖F' a - F' b‖ ≤ H * E.quotientDistance a b
      rw [mul_comm, ← div_le_iff₀ hp]
      apply le_csInf
      · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a
        obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective b
        exact ⟨E.chainDistance x y, x, y, hx, hy, rfl⟩
      · rintro _ ⟨x, y, rfl, rfl, rfl⟩
        exact (div_le_iff₀ hp).2 (mul_comm H _ ▸ hgroup x y)


open private budget_dim_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpTests

private def frequencyKernel {N : NilpotentLieGroup.{u,v}} (η : Center N →ₗ[ℝ] ℝ) :
    LieIdeal ℝ N.Algebra where
  toSubmodule := η.ker.map (Center N).subtype
  lie_mem := by
    rintro x _ ⟨z, _, rfl⟩
    have hz : ⁅x, (z : N.Algebra)⁆ = 0 := by rw [← lie_skew x, center_bracket, neg_zero]
    change ⁅x, (z : N.Algebra)⁆ ∈ η.ker.map (Center N).subtype
    rw [hz]
    exact Submodule.zero_mem _

private theorem frequencyKernelBasis {N : NilpotentLieGroup.{u,v}} {l r e H : ℕ}
    {M : FilteredNilmanifold N l} (B : AdaptedIntegralBasis M r)
    (a : Module.Basis (Fin e) ℝ (Center N)) (η : Center N →ₗ[ℝ] ℝ)
    (hr : 0 < r) (he : 0 < e) (her : e ≤ r) (hH : 1 ≤ H)
    (ha : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) H)
    (hη : FrequencyHeight a H η) (hpos : η = 0 ∨ 2 ≤ e) :
    ∃ t : ℕ, ∃ b : Module.Basis (Fin t) ℝ (frequencyKernel η),
      0 < t ∧
      ∀ i j, RationalEntryHeightAtMost (B.basis.repr (b i : N.Algebra) j)
        (RationalOpsSpec.iteratedBudget r (RationalOpsSpec.iteratedBudget r H 2) 1 : ℕ) := by
  classical
  choose q hq hqb using hη
  let A : Matrix (Fin 1) (Fin e) ℚ := fun _ j => q j
  obtain ⟨t, K, hKI, hk, hKb⟩ := realKernelBasis A H hH
    (fun i j => by exact_mod_cast hqb j)
  let f := (A.map (Rat.castHom ℝ)).mulVecLin
  have hmem (z : Center N) : z ∈ η.ker ↔ a.equivFun z ∈ f.ker := by
    have hs : f (a.equivFun z) 0 = η z := by
      change (∑ j, (q j : ℝ) * a.repr z j) = η z
      calc
        _ = ∑ j, a.repr z j * η (a j) := Finset.sum_congr rfl (fun j _ => by rw [hq j, mul_comm])
        _ = η z := by
          have h := congrArg η (a.sum_repr z)
          simpa only [map_sum, map_smul, smul_eq_mul] using h
    refine ⟨fun hz => LinearMap.mem_ker.mpr (funext fun i => ?_), fun hz => ?_⟩
    · have hi : i = 0 := Subsingleton.elim _ _
      rw [hi, hs, LinearMap.mem_ker.mp hz]
      rfl
    · exact LinearMap.mem_ker.mpr (hs.symm.trans (congrFun (LinearMap.mem_ker.mp hz) 0))
  have hMap : η.ker.map a.equivFun.toLinearMap = f.ker := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem z).1 hz
    · intro hx
      refine ⟨a.equivFun.symm x, (hmem _).2 ?_, a.equivFun.apply_symm_apply x⟩
      rwa [a.equivFun.apply_symm_apply]
  let E : η.ker ≃ₗ[ℝ] f.ker :=
    (a.equivFun.submoduleMap η.ker).trans (LinearEquiv.ofEq _ _ hMap)
  let T : η.ker ≃ₗ[ℝ] (frequencyKernel η).toSubmodule :=
    (Center N).equivSubtypeMap η.ker
  have hspan : Submodule.span ℝ (Set.range (K.map (Rat.castHom ℝ)).col) = f.ker :=
    (Matrix.range_mulVecLin _).symm.trans hk
  let b₀ := (Module.Basis.span hKI).map ((LinearEquiv.ofEq _ _ hspan).trans E.symm)
  let b := b₀.map T
  have hdim : Module.finrank ℝ (Center N) = e := by
    rw [Module.finrank_eq_card_basis a, Fintype.card_fin]
  have hrank : Module.finrank ℝ η.ker = t := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  have hkerdim : 0 < Module.finrank ℝ η.ker := by
    rcases hpos with h | h
    · subst η
      rw [LinearMap.ker_zero, finrank_top, hdim]
      exact he
    · have hle := (Submodule.finrank_le η.range : Module.finrank ℝ η.range ≤ Module.finrank ℝ ℝ)
      have hadd := η.finrank_range_add_finrank_ker
      rw [Module.finrank_self] at hle
      omega
  refine ⟨t, b, hrank ▸ hkerdim, ?_⟩
  let H' := RationalOpsSpec.iteratedBudget r H 2
  have hHH' : H ≤ H' := GridsInducedCoordinates.inputHeight_le_budget hH
  have hH' : 1 ≤ H' := hH.trans hHH'
  intro i j
  have hb (p : Fin e) : RationalEntryHeightAtMost (a.repr (b₀ i : Center N) p) H' := by
    refine ⟨K p i, ?_, ?_⟩
    · have hx : (E (b₀ i) : Fin e → ℝ) = (K.map (Rat.castHom ℝ)).col i := by
        simp only [b₀, Module.Basis.map_apply, LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
      exact (congrFun hx p).symm
    · have hm : max 1 e ≤ r := max_le (by omega) her
      have hb := (hKb p i).trans (by simpa only [Fintype.card_fin] using
        (kernelHeight (a := 1) (b := e) hH).trans (budget_dim_mono hm hH))
      change (RationalOpsSpec.height (K p i) : ℝ) ≤ _
      exact_mod_cast hb
  have heq : B.basis.repr (b i : N.Algebra) j =
      ∑ p, a.repr (b₀ i : Center N) p * B.basis.repr (a p : N.Algebra) j := by
    let φ := B.basis.coord j ∘ₗ (Center N).subtype
    change φ (b₀ i : Center N) = _
    have hz := congrArg φ (a.sum_repr (b₀ i : Center N))
    simp only [map_sum, map_smul, smul_eq_mul] at hz
    exact hz.symm
  rw [heq]
  apply height_mono (height_sum_products hH' hb (fun p => height_mono (ha p j) (by exact_mod_cast hHH')))
  have hle := (RationalOps.iteratedGrowth r H' 0 e hH' her).1.2.2.2.2.2.1
  have hsum : RationalOpsSpec.sumBound e (H' * H') ≤
      RationalOpsSpec.iteratedBudget r H' 1 := by
    apply le_trans _ hle
    unfold RationalOpsSpec.projectionBound
    have hH'' : H' ≤ RationalOpsSpec.iteratedBudget r H' 0 :=
      GridsInducedCoordinates.inputHeight_le_budget hH'
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    unfold RationalOpsSpec.sumBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hH'' hH'') _)
  exact_mod_cast hsum

private theorem pointDescent {P : NilpotentLieGroup.{u,v}} {l D k : ℕ}
    (X : FilteredNilmanifold P l) (B : AdaptedIntegralBasis X 0) (F : X.Quotient → ℂ)
    {H : ℝ} (hF : Observable ⟨P, X, B⟩ H F) :
    ∃ (Y : FilteredNilmanifold P (0 * filtrationStretch D k 0))
        (E : AdaptedIntegralBasis Y 0) (p : Y.AdaptedPolynomial) (F' : Y.Quotient → ℂ),
      Y.lattice = X.lattice ∧
      (∀ i, Y.layer i = characteristicLayer P D k 0 i) ∧
      E.structureConstantsHeightAtMost H ∧ Observable ⟨P,Y,E⟩ H F' ∧
      (∀ x : P.G, F' (QuotientGroup.mk x) = F (QuotientGroup.mk x)) ∧
      ∀ t, FilteredNilmanifold.AdaptedPolynomial.eval Y p t = (1 : P.G) := by
  haveI : Subsingleton P.G := B.orderedChart.injective.subsingleton
  have hl (i : ℕ) : X.layer i = ⊥ := by
    ext x
    rw [show x = 1 from Subsingleton.elim _ _]
    simp
  let Y : FilteredNilmanifold P (0 * filtrationStretch D k 0) :=
    { lattice := X.lattice
      isLattice := X.isLattice
      layer := X.layer
      layer_zero := X.layer_zero
      layer_one := X.layer_one
      decreasing := X.decreasing
      trivial := fun i _ => hl i
      commutator_le := X.commutator_le
      closed := X.closed
      connected := X.connected
      rational := X.rational }
  let E : AdaptedIntegralBasis Y 0 :=
    { basis := B.basis
      ideal_tail := B.ideal_tail
      adapted_tail := B.adapted_tail
      bijective := B.bijective
      integral := B.integral }
  let p : Y.AdaptedPolynomial := ⟨fun _ => 0, fun i => by
    change P.exp 0 ∈ Y.layer i
    rw [(ExpDerivative.exponential P).1.1]
    exact (Y.layer i).one_mem⟩
  have hobs : Observable ⟨P, Y, E⟩ H F := by
    have hconst (x y : Y.Quotient) : x = y := by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      rw [Subsingleton.elim a b]
    have hb : ObservableBounds E 1 0 F := ⟨hF.1, fun x y => by rw [hconst x y]; simp⟩
    refine ⟨hF.1, ⟨0, le_rfl, hb.2⟩, ?_⟩
    have hInf :
        0 ≤ sInf {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y} :=
      le_csInf (hF.2.1 : B.LipschitzObservable F) (fun _ h => h.1)
    have hsup : (⨆ x, ‖F x‖) ≤ H := (le_add_of_nonneg_right hInf).trans hF.2.2
    have hzero : sInf {C : ℝ | 0 ≤ C ∧
        ∀ x y, ‖F x - F y‖ ≤ C * E.quotientDistance x y} ≤ 0 :=
      csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, hb.2⟩
    exact (add_le_add hsup hzero).trans_eq (add_zero H)
  refine ⟨Y, E, p, F, rfl, ?_, fun i => Fin.elim0 i, hobs, fun _ => rfl,
    fun _ => Subsingleton.elim _ _⟩
  intro i
  ext x
  rw [show x = 1 from Subsingleton.elim _ _]
  simp


set_option maxHeartbeats 1200000 in
theorem descent : descentStatement.{u,v} := by
  classical
  intro D k r C₀
  let l := r * filtrationStretch D k r
  let c₀ := max 1 C₀
  obtain ⟨c₁, hc₁⟩ := fixedBudget_le_power r 2 (c₀ + 1)
  obtain ⟨c₂, hc₂⟩ := fixedBudget_le_power r 1 c₁
  obtain ⟨g, hg⟩ := Grids.quotientGrids.{u,v} r l
  obtain ⟨s, hs⟩ := ChainMetric.singleStep.{u,v} r l
  obtain ⟨c₃, hc₃⟩ := fixedBudget_le_power r g c₂
  obtain ⟨c₄, hc₄⟩ := fixedBudget_le_power r s c₂
  obtain ⟨c₅, hc₅⟩ := SpTests.reducedTests.{u,v} D k
  let c := max (r + 2 * c₃) c₄
  let d := max c₃ (2 + r + 2 * c)
  refine ⟨max d ((d + 1) * c₅), ?_⟩
  intro Q N M B p e a η F hk hr hrD hQ he _ hB ha hη hv hF hbranch
  let U := 2 * Q
  have hU : 2 ≤ U := by dsimp [U]; linarith
  have hU₁ : 1 ≤ U := by linarith
  have hU₀ : 0 ≤ U := by linarith
  let H := ⌈U ^ c₀⌉₊
  have hH : 1 ≤ H := Nat.one_le_ceil_iff.mpr (by positivity)
  have hHQ : Q ≤ (H : ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    exact (show Q ≤ U ^ 1 by simp [U]; linarith).trans
      (pow_le_pow_right₀ hU₁ (le_max_left _ _))
  have hHη : U ^ C₀ ≤ (H : ℝ) :=
    (pow_le_pow_right₀ hU₁ (le_max_right _ _)).trans (Nat.le_ceil _)
  have her : e ≤ r := by
    have h := Submodule.finrank_le (Center N)
    simpa only [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis B.basis,
      Fintype.card_fin] using h
  let V₀ := RationalOpsSpec.iteratedBudget r H 2
  let V := RationalOpsSpec.iteratedBudget r V₀ 1
  have hHV₀ : H ≤ V₀ := GridsInducedCoordinates.inputHeight_le_budget hH
  have hV₀ : 1 ≤ V₀ := hH.trans hHV₀
  have hV₀V : V₀ ≤ V := GridsInducedCoordinates.inputHeight_le_budget hV₀
  have hV : 1 ≤ V := hV₀.trans hV₀V
  have hVU := hc₂ U V₀ hU hV₀ (hc₁ U H hU hH (ceil_power_le hU c₀))
  have hBV : ChartSpec.RationalBasis B.basis V := fun i j a =>
    height_mono (hB i j a) (hHQ.trans (by exact_mod_cast hHV₀.trans hV₀V))
  obtain ⟨t, b, ht, hb⟩ := frequencyKernelBasis B a η hr he her hH
    (fun i j => height_mono (ha i j) hHη) (fun i => height_mono (hη i) hHη) hbranch
  obtain ⟨S, hSn, _, _, _, P, X, f, L, J, r', b', hr', _, _, _, hker, hJL, hexp,
      _, hlat, _, _, hJ, hctrl⟩ :=
    hg N r V M B (frequencyKernel η) t b (class_le_dimension B) hV hBV hb
  let π : N.G →* P.G := f.symm.toMonoidHom.comp (QuotientGroup.mk' S)
  have hπ : Function.Surjective π := f.symm.surjective.comp QuotientGroup.mk_surjective
  have hπexp (z : N.Algebra) : π (N.exp z) = P.exp (L z) := by
    apply f.injective
    change f (f.symm (QuotientGroup.mk (N.exp z))) = _
    rw [f.apply_symm_apply, hexp]
    rfl
  have hlatπ : X.lattice = M.lattice.map π := by
    change X.lattice = M.lattice.map (f.symm.toMonoidHom.comp (QuotientGroup.mk' S))
    rw [← Subgroup.map_map, ← hlat, Subgroup.map_map]
    simp
  have hr'lt : r' < r := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    have htop : L.toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr hJL.surjective
    have hpos : 0 < Module.finrank ℝ L.toLinearMap.ker := by
      let z := b ⟨0, ht⟩
      have hz : (z : N.Algebra) ∈ L.toLinearMap.ker := hker.symm ▸ z.property
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      refine ⟨⟨z, hz⟩, fun hzero => (b.ne_zero ⟨0, ht⟩) ?_⟩
      exact Subtype.ext (congrArg (fun x : L.toLinearMap.ker => (x : N.Algebra)) hzero)
    rw [htop, finrank_top, Module.finrank_eq_card_basis B.basis,
      Module.finrank_eq_card_basis b', Fintype.card_fin, Fintype.card_fin] at h
    omega
  obtain ⟨E, hb'E, hE⟩ := hctrl.2.2.2
  obtain ⟨G, hG⟩ := descend_function π L hπ hπexp hlatπ (class_le_dimension B) hv hker
  let K := U ^ c
  let R := U ^ d
  have hK : 0 ≤ K := pow_nonneg hU₀ _
  have hR : 1 ≤ R := one_le_pow₀ hU₁
  have hgU := hc₃ U V hU hV hVU
  have hsU := hc₄ U V hU hV hVU
  have hentries (i : Fin r') (j : Fin r) :
      |B.basis.repr (J (E.basis i)) j| ≤ K := by
    let T := (GridsSpec.budget r V g : ℝ)
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have heq : B.basis.repr (J (E.basis i)) j =
        ∑ p, b'.repr (E.basis i) p * B.basis.repr (J (b' p)) j := by
      let φ := B.basis.coord j ∘ₗ J
      have hz := congrArg φ (b'.sum_repr (E.basis i))
      simp only [map_sum, map_smul, smul_eq_mul] at hz
      exact hz.symm
    rw [heq]
    calc
      _ ≤ ∑ p : Fin r', |b'.repr (E.basis i) p * B.basis.repr (J (b' p)) j| :=
        Finset.abs_sum_le_sum_abs .. 
      _ ≤ ∑ _ : Fin r', T * T := by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul]
        exact mul_le_mul (height_abs (hb'E.1 i p)) (height_abs (hJ p j)) (abs_nonneg _) hT
      _ = (r' : ℝ) * (T * T) := by simp
      _ ≤ U ^ (r + 2 * c₃) := by
        rw [pow_add, mul_comm 2 c₃, pow_mul, pow_two]
        gcongr
        exact (show (r' : ℝ) ≤ r by exact_mod_cast hr').trans (power_ge_dimension hU r)
      _ ≤ K := pow_le_pow_right₀ hU₁ (le_max_left _ _)
  have hstep : ∀ x : N.G, ‖ChartSpec.logCoords B.basis x‖ ≤ 1 →
      B.stepCost 1 x ≤ K * ‖ChartSpec.logCoords B.basis x‖ := fun x hx =>
    (hs N r V M B (class_le_dimension B) hV hBV x hx).trans
      (mul_le_mul_of_nonneg_right (hsU.trans (pow_le_pow_right₀ hU₁ (le_max_right _ _)))
        (norm_nonneg _))
  have hGbound := quotient_distance_lifts B E π J hπ
    (fun z => by rw [hπexp, hJL z]) (pow_nonneg hK 2)
    (norm_section_exp B E J hK hentries hstep) hG
    (show 0 ≤ Q + 1 by linarith) (observableBounds_of_observable hF)
  have hGr : Observable ⟨P, X, E⟩ R G := by
    apply observable_of_observableBounds (by positivity) _ hGbound
    let P₀ := U ^ (1 + r + 2 * c)
    have hmul : (Q + 1) * ((r' : ℝ) * K ^ 2) ≤ P₀ := by
      dsimp [P₀, K]
      rw [show 1 + r + 2 * c = 1 + (r + c * 2) by omega, pow_add, pow_add,
        pow_mul, pow_one]
      gcongr
      · dsimp [U]; linarith
      · exact (show (r' : ℝ) ≤ r by exact_mod_cast hr').trans (power_ge_dimension hU r)
    have hP₀ : 1 ≤ P₀ := one_le_pow₀ hU₁
    calc
      _ ≤ U * P₀ := by
        have hprod := mul_nonneg (show 0 ≤ U - 2 by linarith) (show 0 ≤ P₀ by positivity)
        nlinarith
      _ = U ^ (2 + r + 2 * c) := by
        dsimp [P₀]
        rw [show 2 + r + 2 * c = (1 + r + 2 * c) + 1 by omega, pow_succ, mul_comm]
      _ ≤ R := pow_le_pow_right₀ hU₁ (le_max_right _ _)
  have hEr : E.structureConstantsHeightAtMost R := fun i j a =>
    height_mono (hE i j a) (hgU.trans (pow_le_pow_right₀ hU₁ (le_max_left _ _)))
  let Hout := U ^ max d ((d + 1) * c₅)
  have hRout : R ≤ Hout := pow_le_pow_right₀ hU₁ (le_max_left _ _)
  by_cases hr'0 : r' = 0
  · subst r'
    obtain ⟨Y, A, p', F', hY, hc, hA, hF', hval, hp'⟩ :=
      pointDescent (D := D) (k := k) X E G hGr
    haveI : Subsingleton P.G := E.orderedChart.injective.subsingleton
    refine ⟨0, hr, P, Y, A, π, L, p', F', hπ, hπexp, hker, hY.trans hlatπ, hc,
      fun i j a => height_mono (hA i j a) hRout,
      ⟨hF'.1, hF'.2.1, hF'.2.2.trans hRout⟩, fun x => (hval _).trans (hG x), ?_⟩
    intro x
    exact Subsingleton.elim _ _
  · obtain ⟨Y, A, F', hY, hc, hA, hLip, hnorm, hunit, hval, hac⟩ :=
      hc₅ r r' hk (Nat.pos_of_ne_zero hr'0) hr'lt hrD R hR P X E G hEr
        hGr.2.1 hGr.2.2 hGr.1
    obtain ⟨p', hp'⟩ := (hac (fun i => L (p.coefficient i))).1
    have hsmall : (2 * R) ^ c₅ ≤ Hout := by
      apply le_trans _ (pow_le_pow_right₀ hU₁ (le_max_right _ _))
      rw [pow_mul, pow_succ, mul_comm (U ^ d)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hU (by positivity)) _
    refine ⟨r', hr'lt, P, Y, A, π, L, p', F', hπ, hπexp, hker, hY.trans hlatπ, hc,
      fun i j a => height_mono (hA i j a) hsmall,
      ⟨hunit, hLip, hnorm.trans hsmall⟩, fun x => (hval _).trans (hG x), ?_⟩
    intro x
    change p'.eval x = _
    rw [congrFun hp' x]
    change P.exp _ = π (N.exp _)
    rw [hπexp]
    congr 1
    simp only [map_sum, map_smul]

private theorem tightenBias {I : ShortInterval} {W : ℕ → ℝ} {ρ : ArithmeticSequence}
    {A : IntegerSequence} {P Q : ℝ} (hP : 0 < P) (hPQ : P ≤ Q)
    (h : HasTerminalBias P I W ρ A) : HasTerminalBias Q I W ρ A :=
  ⟨h.1, (inv_anti₀ hP hPQ).trans h.2⟩

private theorem observable_mono {l r : ℕ} {A : Model.{u,v} l r}
    {F : A.space.Quotient → ℂ} {Q H : ℝ} (h : Observable A Q F) (hQ : Q ≤ H) :
    Observable A H F := ⟨h.1, h.2.1, h.2.2.trans hQ⟩

private theorem selectFiber {ι β : Type} [Fintype β] [DecidableEq β] (S : Finset ι) (label : ι → β)
    {H : ℝ} (hH : 0 < H) (hc : (Fintype.card β : ℝ) ≤ H) (hS : S.Nonempty) :
    ∃ j : β, (S.card : ℝ) / H ≤ ((S.filter fun i => label i = j).card : ℝ) := by
  classical
  have hne : Nonempty β := ⟨label hS.choose⟩
  have hmul : Fintype.card β • ((S.card : ℝ) / H) ≤ ∑ _ ∈ S, (1 : ℝ) := by
    simp only [nsmul_eq_mul, Finset.sum_const, mul_one]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)
  obtain ⟨j, _, hj⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := label) (s := S) (t := Finset.univ) (w := fun _ => (1 : ℝ))
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by simpa only [Finset.card_univ] using hmul)
  exact ⟨j, by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hj⟩

open private realizes_of_identification complexity_transport from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpTests

/-- Rechoose a common model after descent without changing the selected sequences. -/
private theorem commonReduced.{a,b} (D k r : ℕ) :
    ∃ C : ℕ, ∀ (Q : ℝ) (m : ℕ) (S : Finset (Fin m)) (f : Fin m → IntegerSequence),
      2 ≤ Q → 0 < r → S.Nonempty →
      (∀ i ∈ S, ∃ T : TestModel.{a,b} D k,
        (match T with | .point => True | .positive s _ => s < r) ∧ Realizes Q T (f i)) →
      ∃ J ⊆ S, ∃ T : TestModel.{a,b} D k,
        (S.card : ℝ) / (max 1 r * (2 * Q) ^ C) ≤ (J.card : ℝ) ∧
        (match T with | .point => True | .positive s _ => s < r) ∧
        ∀ i ∈ J, Realizes Q T (f i) := by
  classical
  choose c hc using fun s : Fin (r + 1) =>
    FiniteModels.modelCountFixedDimension.{a,b} (s.val * filtrationStretch D k s.val) s.val
  let C := Finset.univ.sup c
  refine ⟨C, ?_⟩
  intro Q m S f hQ hr hS hT
  choose T hdim hreal using hT
  let dim : TestModel.{a,b} D k → ℕ
    | .point => 0
    | .positive s _ => s
  let label (i : Fin m) : Fin r :=
    if hi : i ∈ S then
      ⟨dim (T i hi), by
        have hh := hdim i hi
        cases he : T i hi with
        | point => exact hr
        | positive s A => rw [he] at hh; exact hh⟩
    else ⟨0, hr⟩
  obtain ⟨s, hs⟩ := selectFiber S label (show 0 < (r : ℝ) by exact_mod_cast hr)
    (by simp) hS
  let S' := S.filter fun i => label i = s
  have hS' : S'.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (div_pos (by exact_mod_cast hS.card_pos : 0 < (S.card : ℝ))
      (by exact_mod_cast hr : 0 < (r : ℝ))).trans_le hs
  have h' (i) (hi : i ∈ S') : ∃ T' : TestModel.{a,b} D k,
      dim T' = s.val ∧ Realizes Q T' (f i) := by
    obtain ⟨hiS, he⟩ := Finset.mem_filter.mp hi
    refine ⟨T i hiS, ?_, hreal i hiS⟩
    simpa only [label, dite_eq_left hiS] using congrArg Fin.val he
  have hCbase : 1 ≤ 2 * Q := by linarith
  have hpow : 1 ≤ (2 * Q) ^ C := one_le_pow₀ hCbase
  have hmax : max 1 r = r := max_eq_right (by omega)
  by_cases sz : s.val = 0
  · refine ⟨S', Finset.filter_subset _ _, .point, ?_, trivial, ?_⟩
    · rw [hmax]
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (by exact_mod_cast hr) (le_mul_of_one_le_right (Nat.cast_nonneg _) hpow)) hs
    · intro i hi
      obtain ⟨T', ht, hT'⟩ := h' i hi
      cases T' with
      | point => exact hT'
      | positive a B => exact False.elim (hT'.1.ne' (ht.trans sz))
  · let j : Fin (r + 1) := ⟨s.val, by omega⟩
    obtain ⟨n, models, hrep, hn⟩ := hc j Q hQ
    have hrow (i) (hi : i ∈ S') : ∃ a : Fin n, ∃ h : (models a).1 = s.val,
        Realizes Q (.positive s.val (h ▸ (models a).2)) (f i) := by
      obtain ⟨T', hd, hT'⟩ := h' i hi
      cases T' with
      | point => exact False.elim (sz hd.symm)
      | positive s' M =>
        change s' = s.val at hd
        obtain ⟨hD, hS, hchar, hheight, p, F, hF, heval⟩ := hT'
        let M' : Model.{a,b} (s.val * filtrationStretch D k s.val) s.val := hd ▸ M
        have hh : Realizes Q (.positive s.val M') (f i) := by
          cases hd
          exact ⟨hD, hS, hchar, hheight, p, F, hF, heval⟩
        have hM' := (FiniteModels.complexityFloor M' (by linarith : 0 ≤ Q)).2 hh.2.2.2.1
        obtain ⟨a, ha, hsame⟩ := hrep.2 s.val le_rfl M' hM'
        obtain ⟨eqv⟩ := FiniteModels.identification _ _ hsame
        refine ⟨a, ha, realizes_of_identification eqv ?_ hh⟩
        exact (FiniteModels.complexityFloor _ (by linarith : 0 ≤ Q)).1
          (complexity_transport (models a) ha ((hrep.1 a).2))
    let a₀ := (hrow hS'.choose hS'.choose_spec).choose
    let code (i : Fin m) : Fin n :=
      if hi : i ∈ S' then (hrow i hi).choose else a₀
    have hbound : (n : ℝ) ≤ (2 * Q) ^ C :=
      hn.trans (pow_le_pow_right₀ hCbase (Finset.le_sup (Finset.mem_univ j)))
    obtain ⟨a, ha⟩ := selectFiber S' code (show 0 < (2 * Q) ^ C by positivity) (by simpa only [Fintype.card_fin] using hbound) hS'
    let J := S'.filter fun i => code i = a
    have hJ : J.Nonempty := by
      apply Finset.card_pos.mp
      exact_mod_cast (div_pos (by exact_mod_cast hS'.card_pos : 0 < (S'.card : ℝ))
        (by positivity : 0 < (2 * Q) ^ C)).trans_le ha
    have hrows (i : Fin m) (hi : i ∈ J) : ∃ h : (models a).1 = s.val,
        Realizes Q (.positive s.val (h ▸ (models a).2)) (f i) := by
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
      rw [← he, show code i = (hrow i hi).choose from dite_eq_left hi]
      exact (hrow i hi).choose_spec
    obtain ⟨h₀, _⟩ := hrows hJ.choose hJ.choose_spec
    let A : Model.{a,b} (s.val * filtrationStretch D k s.val) s.val :=
      Eq.ndrec (motive := Model.{a,b} (s.val * filtrationStretch D k s.val)) (models a).2 h₀
    refine ⟨J, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
      .positive s.val A, ?_, s.isLt, ?_⟩
    · rw [hmax, ← div_div]
      exact (div_le_div_of_nonneg_right hs (by positivity)).trans ha
    · intro i hi
      obtain ⟨he, hreal⟩ := hrows i hi
      have hh : he = h₀ := Subsingleton.elim _ _
      rw [hh] at hreal
      exact hreal

private theorem realizes_mono {D k : ℕ} {T : TestModel.{u,v} D k}
    {P Q : ℝ} {f : IntegerSequence} (hPQ : P ≤ Q) (h : Realizes P T f) :
    Realizes Q T f := by
  cases T with
  | point =>
    obtain ⟨c, hc, hP, hf⟩ := h
    exact ⟨c, hc, hP.trans hPQ, hf⟩
  | positive r A =>
    obtain ⟨hr, hrD, hc, hB, p, F, hF, hf⟩ := h
    exact ⟨hr, hrD, hc, fun i j a => height_mono (hB i j a) hPQ,
      p, F, observable_mono hF hPQ, hf⟩

set_option maxHeartbeats 950000 in
theorem centralReduction : centralReductionStatement.{u,v} := by
  classical
  intro D k r
  let l := r * filtrationStretch D k r
  obtain ⟨c₀, hc₀⟩ := centerCoordinates.{u,v} r l
  obtain ⟨c₁, hc₁⟩ := centralApproximation.{u,v} r l c₀
  obtain ⟨c₂, hc₂⟩ := descent.{u,v} D k r 1
  obtain ⟨c₃, hc₃⟩ := commonReduced.{u,v} D k r
  let a₀ := max c₀ (c₁ + 1)
  let a₁ := (a₀ + 1) * (c₂ + 1)
  let a₂ := 1 + r + (a₁ + 1) * c₃
  refine ⟨max a₁ a₂, ?_⟩
  intro Q m q A I W ρ b v p F hk hr hrD hQ hm _ _ hW hρ hchar hB hrows
  let U := 2 * Q
  let R := U ^ a₀
  let Z := (2 * R) ^ (c₂ + 1)
  let H := U ^ max a₁ a₂
  have hU : 2 ≤ U := by dsimp [U]; linarith
  have hU₁ : 1 ≤ U := by linarith
  have hU₀ : 0 < U := by linarith
  have hR : 2 ≤ R := hU.trans (by simpa [R] using
    (pow_le_pow_right₀ hU₁ (show 1 ≤ a₀ by dsimp [a₀]; omega)))
  have hQR : Q ≤ R := (show Q ≤ U by dsimp [U]; linarith).trans
    (by simpa [R] using
      (pow_le_pow_right₀ hU₁ (show 1 ≤ a₀ by dsimp [a₀]; omega)))
  have hRZ : R ≤ Z := (show R ≤ 2 * R by linarith).trans (by
    simpa [Z] using (pow_le_pow_right₀ (show 1 ≤ 2 * R by linarith)
      (show 1 ≤ c₂ + 1 by omega)))
  have hZ2 : 2 ≤ Z := hR.trans hRZ
  have hZbound : Z ≤ U ^ a₁ := by
    dsimp [Z, a₁, R]
    rw [pow_mul, pow_succ' U a₀]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hU (by positivity)) _
  have hZH : Z ≤ H := hZbound.trans (pow_le_pow_right₀ hU₁ (le_max_left _ _))
  have hRH : R ≤ H := hRZ.trans hZH
  have hsize : 2 * ((max 1 r : ℕ) : ℝ) * (2 * Z) ^ c₃ ≤ H := by
    have h2Z : 2 * Z ≤ U ^ (a₁ + 1) := by
      rw [pow_succ, mul_comm (U ^ a₁)]
      exact mul_le_mul hU hZbound (by positivity) (by positivity)
    have hrU : ((max 1 r : ℕ) : ℝ) ≤ U ^ r := by
      rw [max_eq_right (show 1 ≤ r by omega)]
      exact power_ge_dimension hU r
    calc
      _ ≤ U * U ^ r * (U ^ (a₁ + 1)) ^ c₃ := by gcongr
      _ = U ^ a₂ := by simp [a₂, pow_add, pow_mul, mul_assoc]
      _ ≤ H := pow_le_pow_right₀ hU₁ (le_max_right _ _)
  have hH2 : 2 ≤ H := by
    apply le_trans _ hsize
    have hz : 1 ≤ (2 * Z) ^ c₃ := one_le_pow₀ (by linarith)
    have hra : 1 ≤ ((max 1 r : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 r
    nlinarith [mul_le_mul hra hz (by positivity) (by positivity)]
  obtain ⟨e, a, he, _, hcentral, hperiod, hac⟩ := hc₀ Q A.group A.space A.basis hr hQ hB
  have hselected (i : Fin m) : ∃ (η : Center A.group →ₗ[ℝ] ℝ)
      (G : A.space.Quotient → ℂ), HasVerticalFrequency A.space η G ∧
      FrequencyHeight a R η ∧ Observable A R G ∧
      HasTerminalBias R (I i) W ρ (replaceObservable (I i) (b i) (v i) (p i) G) := by
    obtain ⟨hI, hb, hv, _, hF, hBias⟩ := hrows i
    obtain ⟨n, η, G, hn, herr, hG⟩ := hc₁ Q A.group A.space A.basis e a (F i)
      hr hQ hB hcentral hperiod hac hF
    obtain ⟨j, hj⟩ := retainMode Q A.group l A.space (I i) W ρ (b i) (v i)
      (p i) (F i) n G hI hQ hW hρ hb hv hBias herr
    have hPow : U ^ c₁ ≤ R := pow_le_pow_right₀ hU₁ (by dsimp [a₀]; omega)
    have hBiasPow : 2 * Q * n ≤ R := by
      change U * (n : ℝ) ≤ R
      refine (mul_le_mul_of_nonneg_left hn hU₀.le).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hU₁ (le_max_right _ _)
    obtain ⟨hfreq, hght, hobs⟩ := hG j
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Fin.pos j)
    exact ⟨η j, G j, hfreq, fun i => height_mono (hght i) hPow, observable_mono hobs hPow,
      tightenBias (by positivity) hBiasPow hj⟩
  choose η G hfreq hheight hobs hbias using hselected
  let label (i : Fin m) : Bool := if η i = 0 ∨ 2 ≤ e then true else false
  obtain ⟨j, hj⟩ := selectFiber (Finset.univ : Finset (Fin m)) label
    (show (0 : ℝ) < 2 by norm_num) (by simp) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let S : Finset (Fin m) := Finset.univ.filter fun i => label i = j
  have hS : (m : ℝ) / 2 ≤ (S.card : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hj
  have hSnonempty : S.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (div_pos (by exact_mod_cast hm : 0 < (m : ℝ)) (by norm_num : (0 : ℝ) < 2)).trans_le hS)
  cases j with
  | false =>
    have hpositive (i) (hi : i ∈ S) : η i ≠ 0 ∧ ¬ 2 ≤ e := by
      have hj := (Finset.mem_filter.mp hi).2
      simpa [label] using hj
    have he1 : e = 1 := by have h := (hpositive _ hSnonempty.choose_spec).2; omega
    subst e
    refine ⟨S, (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hH2).trans hS,
      Or.inr ⟨a, hperiod, ?_⟩⟩
    intro i hi
    exact ⟨η i, G i, (hpositive i hi).1, hfreq i,
      fun j => height_mono (hheight i j) hRH, observable_mono (hobs i) hRH,
      tightenBias (by linarith) hRH (hbias i)⟩
  | true =>
    have hs (i) (hi : i ∈ S) : η i = 0 ∨ 2 ≤ e := by
      have hj := (Finset.mem_filter.mp hi).2
      by_contra hn
      simp [label, hn] at hj
    let f (i : Fin m) := AtomSpec.nilsequence (G i) (p i)
    have hreal (i) (hi : i ∈ S) : ∃ T : TestModel.{u,v} D k,
        (match T with | .point => True | .positive r' _ => r' < r) ∧
        Realizes Z T (f i) := by
      have hR2 : R ≤ (2 * R) ^ (1 : ℕ) := by rw [pow_one]; linarith
      obtain ⟨r', hlt, P, Y, E, π, _, p', F', _, _, _, _, hchar', hE, hF', hvals, hp'⟩ :=
        hc₂ R A.group A.space A.basis (p i) e a (η i) (G i) hk hr hrD hR he hchar
          (fun i j t => height_mono (hB i j t) hQR)
          (fun i j => height_mono (hac i j) ((pow_le_pow_right₀ hU₁ (le_max_left _ _)).trans hR2))
          (fun j => height_mono (hheight i j) hR2) (hfreq i) (hobs i) (hs i hi)
      have hEq : f i = AtomSpec.nilsequence F' p' := by
        funext n
        change G i (QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval A.space (p i) (n : ℝ))) =
          F' (QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval Y p' (n : ℝ)))
        rw [hp', hvals]
      have hpow : (2 * R) ^ c₂ ≤ Z := pow_le_pow_right₀ (by linarith) (by omega)
      by_cases hzero : r' = 0
      · subst r'
        refine ⟨.point, trivial, F' (QuotientGroup.mk 1), hF'.1 _, (hF'.1 _).trans (by linarith),
          fun n => ?_⟩
        rw [hEq]
        exact SpTests.zeroDimension P _ Y ⟨E⟩ (fun n => FilteredNilmanifold.AdaptedPolynomial.eval Y p' (n : ℝ)) F' n
      · exact ⟨.positive r' ⟨P,Y,E⟩, hlt, Nat.pos_of_ne_zero hzero, hlt.le.trans hrD, hchar',
          fun i j a => height_mono (hE i j a) hpow, p', F', observable_mono hF' hpow, hEq⟩
    obtain ⟨J, hJS, T, hJ, hdim, hT⟩ := hc₃ Z m S f hZ2 hr hSnonempty hreal
    have hJsize : (m : ℝ) / H ≤ (J.card : ℝ) := by
      have hden : 0 < ((max 1 r : ℕ) : ℝ) * (2 * Z) ^ c₃ := by
        apply mul_pos _ (by positivity)
        exact_mod_cast (show 0 < max 1 r by omega)
      calc
        _ ≤ (m : ℝ) / (2 * (((max 1 r : ℕ) : ℝ) * (2 * Z) ^ c₃)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (by simpa only [mul_assoc] using hsize)
        _ = ((m : ℝ) / 2) / (((max 1 r : ℕ) : ℝ) * (2 * Z) ^ c₃) := by rw [div_div]
        _ ≤ _ := (div_le_div_of_nonneg_right hS hden.le).trans hJ
    refine ⟨J, hJsize, Or.inl ⟨T, hdim, e, a, he, hperiod, ?_⟩⟩
    intro i hi
    exact ⟨f i, η i, G i, hs i (hJS hi), hfreq i, fun j => height_mono (hheight i j) hRH,
      observable_mono (hobs i) hRH, rfl, realizes_mono hZH (hT i hi),
      tightenBias (by linarith) hRH (hbias i)⟩

end

end LocalUniformity.SpCentral
