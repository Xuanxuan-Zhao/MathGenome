import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ClippedScale
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoverDilates
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

open ClippedScaleSpec
open private ae_prefix_mem prefix_real_lt_iff from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart
open private prefix_tight_of_eventually finite_family_tight from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoverDilates

private theorem clip_tail_bounds (M : ℕ) (hM : 0 < M) (X : ℕ → ℂ)
    {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    let μ : Measure ℕ := uniformPrefix M hM
    μ.real {n | 1 / a < ‖X n‖} ≤ prefixAverage M (fun n => scaleClip (a * ‖X n‖)) ∧
      prefixAverage M (fun n => scaleClip (a * ‖X n‖)) ≤
        a * R + μ.real {n | R < ‖X n‖} := by
  let μ : Measure ℕ := uniformPrefix M hM
  let Y (n : ℕ) := scaleClip (a * ‖X n‖)
  have hY (n : ℕ) : 0 ≤ Y n ∧ Y n ≤ 1 :=
    ⟨le_min zero_le_one (mul_nonneg ha.le (norm_nonneg _)), min_le_left _ _⟩
  have hi : Integrable Y μ := Integrable.of_bound
    ((Measurable.of_discrete : Measurable Y).aestronglyMeasurable) 1 <|
      Eventually.of_forall fun n => by simpa [Real.norm_of_nonneg (hY n).1] using (hY n).2
  let I (r : ℝ) := {n : ℕ | r < ‖X n‖}.indicator (fun _ => (1 : ℝ))
  have hI (r : ℝ) : Integrable (I r) μ :=
    (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  have hIm (r : ℝ) : ∫ n, I r n ∂μ = μ.real {n | r < ‖X n‖} := by
    simp [I, integral_indicator_const]
  change μ.real _ ≤ prefixAverage M Y ∧ prefixAverage M Y ≤ _
  rw [prefixAverage_eq_integral M hM Y, ← hIm (1 / a), ← hIm R]
  refine ⟨integral_mono (hI _) hi (fun n => ?_), ?_⟩
  · by_cases hn : 1 / a < ‖X n‖
    · have hp := (div_lt_iff₀ ha).mp hn
      rw [mul_comm] at hp
      have hn' : n ∈ {n : ℕ | 1 / a < ‖X n‖} := hn
      dsimp only [I]
      rw [Set.indicator_of_mem hn']
      exact le_min le_rfl hp.le
    · have hn' : n ∉ {n : ℕ | 1 / a < ‖X n‖} := hn
      dsimp only [I]
      rw [Set.indicator_of_notMem hn']
      exact (hY n).1
  · have hconst : Integrable (fun _ : ℕ => a * R) μ := integrable_const _
    calc
      ∫ n, Y n ∂μ ≤ ∫ n, (a * R + I R n) ∂μ := by
        apply integral_mono hi (hconst.add (hI R))
        intro n
        change Y n ≤ a * R + I R n
        by_cases hn : R < ‖X n‖
        · have hn' : n ∈ {n : ℕ | R < ‖X n‖} := hn
          dsimp only [I]
          rw [Set.indicator_of_mem hn']
          exact (hY n).2.trans (le_add_of_nonneg_left (mul_nonneg ha.le hR))
        · have hn' : n ∉ {n : ℕ | R < ‖X n‖} := hn
          dsimp only [I]
          rw [Set.indicator_of_notMem hn', add_zero]
          exact (min_le_right 1 (a * ‖X n‖)).trans
            (mul_le_mul_of_nonneg_left (le_of_not_gt hn) ha.le)
      _ = a * R + ∫ n, I R n ∂μ := by rw [integral_add hconst (hI R)]; simp [μ]

section

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
variable {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
variable (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
variable (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] ℂ)

omit [FiniteDimensional ℂ A] in
private theorem scaledMean_eq (r : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : Fin B.count) (k : Fin m) :
    scaleMean B e G (N r) ((a : ℂ) • L r) i k =
      prefixAverage (N r) (fun n => scaleClip (a * ‖scaleComponent B e G (L r) i k n‖)) := by
  unfold scaleMean ScaleDataSpec.scaleMean
  congr 1
  funext n
  congr 1
  change ‖(a : ℂ) * scaleComponent B e G (L r) i k n‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]

omit [FiniteDimensional ℂ A] in
private theorem component_tight_iff_clipped_limit :
    (∀ i k, IsTight N hN (fun r => scaleComponent B e G (L r) i k)) ↔
    Tendsto (fun a : ℝ => limsup (fun r => clippedScale B e G (N r) ((a : ℂ) • L r)) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  let D (a : ℝ) (r : ℕ) := clippedScale B e G (N r) ((a : ℂ) • L r)
  have hlo (a : ℝ) (r : ℕ) : 0 ≤ D a r := clippedScale_nonneg B e G _ _
  have hhi (a : ℝ) (r : ℕ) : D a r ≤ 1 := by
    apply (clippedScale_le_iff B e G _ _ _).mpr
    refine ⟨zero_le_one, fun i k => ?_⟩
    unfold scaleMean ScaleDataSpec.scaleMean CoreSpec.prefixAverage
    apply (div_le_iff₀ (by exact_mod_cast hN.1 r)).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _n ∈ Icc 1 (N r), (1 : ℝ) := sum_le_sum fun _ _ => min_le_left _ _
      _ = N r := by simp
  have hbdd (a : ℝ) : IsBoundedUnder (· ≤ ·) atTop (D a) :=
    isBoundedUnder_of ⟨1, hhi a⟩
  have hcob (a : ℝ) : IsCoboundedUnder (· ≤ ·) atTop (D a) := by
    refine ⟨0, fun b hb => ?_⟩
    obtain ⟨r, hr⟩ := (show ∀ᶠ r in atTop, D a r ≤ b from hb).exists
    exact (hlo a r).trans hr
  have hlim_nonneg (a : ℝ) : 0 ≤ limsup (D a) atTop := by
    apply le_limsup_of_le (hbdd a)
    intro b hb
    obtain ⟨r, hr⟩ := hb.exists
    exact (hlo a r).trans hr
  change _ ↔ Tendsto (fun a => limsup (D a) atTop) _ _
  constructor
  · intro h
    apply tendsto_order.2
    refine ⟨fun b hb => Eventually.of_forall fun a => hb.trans_le (hlim_nonneg a), ?_⟩
    intro ε hε
    let X (p : Fin B.count × Fin m) (r : ℕ) := scaleComponent B e G (L r) p.1 p.2
    obtain ⟨K, hK⟩ := finite_family_tight hN univ X (fun p _ => h p.1 p.2) (ε / 2) (by positivity)
    let R := max K 1
    have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / (2 * R) by positivity)] with a ha
    change 0 < a ∧ a < ε / (2 * R) at ha
    have haR : a * R < ε / 2 := by
      have := (lt_div_iff₀ (show 0 < 2 * R by positivity)).mp ha.2
      linarith
    apply lt_of_le_of_lt (limsup_le_of_le (hcob a) (a := a * R + ε / 2) ?_) (by linarith)
    apply Eventually.of_forall
    intro r
    apply (clippedScale_le_iff B e G _ _ _).mpr
    refine ⟨add_nonneg (mul_nonneg ha.1.le hR.le) (by positivity), fun i k => ?_⟩
    have ht : (uniformPrefix (N r) (hN.1 r) : Measure ℕ).real
        {n | R < ‖X (i, k) r n‖} < ε / 2 := by
      apply (prefix_real_lt_iff (N r) (hN.1 r) _ (by positivity)).mpr
      refine (measure_mono ?_).trans_lt (hK r)
      intro n hn
      exact ⟨(i, k), mem_univ _, (le_max_left K 1).trans_lt hn⟩
    rw [scaledMean_eq B e G N L r a ha.1.le]
    exact (clip_tail_bounds (N r) (hN.1 r) (X (i,k) r) ha.1 hR.le).2.trans
      (add_le_add_right ht.le _)
  · intro h i k ε hε
    have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    obtain ⟨a, ha, haε⟩ := (hp.and ((tendsto_order.1 h).2 ε hε)).exists
    have hd := eventually_lt_of_limsup_lt haε (hbdd a)
    apply prefix_tight_of_eventually N
      (fun r => uniformPrefix (N r) (hN.1 r)) (fun r => scaleComponent B e G (L r) i k)
      hε (K := 1 / a) (fun r => ae_prefix_mem (N r) (hN.1 r))
    filter_upwards [hd] with r hr
    apply (prefix_real_lt_iff (N r) (hN.1 r) _ hε.le).mp
    calc
      _ ≤ prefixAverage (N r) (fun n => scaleClip (a * ‖scaleComponent B e G (L r) i k n‖)) :=
        (clip_tail_bounds (N r) (hN.1 r) _ ha le_rfl).1
      _ = scaleMean B e G (N r) ((a : ℂ) • L r) i k := (scaledMean_eq B e G N L r a ha.le i k).symm
      _ ≤ D a r := scaleMean_le_clippedScale B e G _ _ i k
      _ < ε := hr

private theorem observation_tight_iff_components (hV : IsMultiplicative V)
    (hQ : IsStablePrimeSet V Q) (hW : W.toSubmodule = primeAvoidingSpan V Q)
    (he : (∑ k, e k) = 1)
    (hG : ∀ n : ℕ, 0 < n → (G n : A) = primeReducedMap V Q n) :
    IsTight N hN (fun r => observe V (L r)) ↔
      ∀ i k, IsTight N hN (fun r => scaleComponent B e G (L r) i k) := by
  classical
  constructor
  · intro h i k ε hε
    obtain ⟨K, hK⟩ := recoverDilates_originalPrefix V hV Q hQ W hW N hN L h
      (B.label i) (B.label_pos i) (B.label_supported i) (e k) ε hε
    refine ⟨K, fun r => (measure_mono_ae ?_).trans_lt (hK r)⟩
    filter_upwards [ae_prefix_mem (N r) (hN.1 r)] with n hn
    change (K < ‖L r (V (B.label i) * (e k : A) * (G n : A))‖) → _
    rw [hG n hn.1]
    exact id
  · intro h ε hε
    let X (p : Fin B.count × Fin m) (r : ℕ) := scaleComponent B e G (L r) p.1 p.2
    obtain ⟨K, hK⟩ := finite_family_tight hN univ X (fun p _ => h p.1 p.2)
      (ε / 2) (by positivity)
    obtain ⟨R, hR⟩ := prime_part_tight N hN Q hQ.1 (ε / 2) (by positivity)
    let S := (Icc 1 ⌊R⌋₊).filter (fun s => SupportedOnPrimes s Q)
    have hex (s : S) : ∃ c : Fin B.count → ℂ, (∑ i, c i • V (B.label i)) = V s := by
      apply (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp
      change V (s : ℕ) ∈ Submodule.span ℂ (Set.range (V ∘ B.label))
      rw [B.span_eq]
      exact Submodule.subset_span ⟨s, (mem_Icc.mp (mem_filter.mp s.2).1).1,
        (mem_filter.mp s.2).2, rfl⟩
    choose c hc using hex
    let T := ∑ s : S, ∑ i : Fin B.count, ∑ _k : Fin m, ‖c s i‖ * max K 0
    refine ⟨T, fun r => ?_⟩
    let μ : Measure ℕ := uniformPrefix (N r) (hN.1 r)
    let E₁ : Set ℕ := {n | R < ‖(primePart Q n : ℝ)‖}
    let E₂ : Set ℕ := {n | ∃ p ∈ (univ : Finset (Fin B.count × Fin m)), K < ‖X p r n‖}
    have hsub : {n | T < ‖observe V (L r) n‖} ≤ᵐ[μ] E₁ ∪ E₂ := by
      filter_upwards [ae_prefix_mem (N r) (hN.1 r)] with n hn
      intro hbad
      by_contra hb
      have hpart : (primePart Q n : ℝ) ≤ R := by
        have h₁ : ¬ n ∈ E₁ := fun h₁ => hb (Or.inl h₁)
        simpa [E₁, Real.norm_of_nonneg (Nat.cast_nonneg _), not_lt] using h₁
      have hcomp (i : Fin B.count) (k : Fin m) : ‖X (i,k) r n‖ ≤ K :=
        le_of_not_gt fun hbad' => hb (Or.inr ⟨(i,k), mem_univ _, hbad'⟩)
      obtain ⟨hs, hv, hsQ, _, hcop, hprod⟩ := primeParts_spec Q n hQ.1 hn.1
      let s : S := ⟨primePart Q n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hs, Nat.le_floor hpart⟩, hsQ⟩⟩
      have heA : (∑ k, (e k : A)) = 1 := by
        change (∑ k, W.val (e k)) = 1
        rw [← map_sum, he, map_one]
      have hnV : V n = V (s : ℕ) * (G n : A) := by
        rw [hG n hn.1]
        change V n = V (primePart Q n) * V (primeFreePart Q n)
        rw [← hV.2 _ _ hs hv hcop, hprod]
      have hsum : observe V (L r) n = ∑ i, ∑ k, c s i • X (i,k) r n := by
        change L r (V n) = _
        rw [hnV, ← hc s, Finset.sum_mul, map_sum]
        apply sum_congr rfl
        intro i _
        rw [smul_mul_assoc, map_smul]
        rw [← mul_one (V (B.label i)), ← heA, Finset.mul_sum, Finset.sum_mul, map_sum]
        simp [X, scaleComponent, ScaleDataSpec.scaleComponent, Finset.mul_sum]
      have hle : ‖observe V (L r) n‖ ≤ T := calc
        _ ≤ ∑ i, ∑ k, ‖c s i • X (i,k) r n‖ := by
          rw [hsum]
          exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ i, ∑ _k : Fin m, ‖c s i‖ * max K 0 := by
          refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ((hcomp i k).trans (le_max_left _ _)) (norm_nonneg _)
        _ ≤ T := by
          unfold T
          exact single_le_sum (f := fun u : S => ∑ i : Fin B.count, ∑ _k : Fin m,
            ‖c u i‖ * max K 0)
            (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ s)
      exact hbad.not_ge hle
    calc
      _ ≤ μ (E₁ ∪ E₂) := measure_mono_ae hsub
      _ ≤ μ E₁ + μ E₂ := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add (hR r) (hK r)
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end

theorem clippedScaleCriterion : clippedScaleCriterionStatement := by
  intro A _ _ _ V hV Q hQ W hW B m e he G hG N hN L
  exact (observation_tight_iff_components B e G N hN L hV hQ hW he hG).trans
    (component_tight_iff_clipped_limit B e G N hN L)

end ArithmeticShiftLaws
