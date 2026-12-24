import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnTimes
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Calculus.MeanValue

open Filter Set
open scoped Function Topology

namespace YeChenExp

universe u
variable {ι : Type u} {l : Filter ι} {I : Set ℝ} {f : ℂ → ℂ}
  {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}

private def vertical (d : ℝ) (z : ℂ) : ℂ := z + (d : ℂ) * Complex.I

private theorem vertical_mem {z : ℂ} (hz : z ∈ returnStrip I) (d : ℝ) :
    vertical d z ∈ returnStrip I := by
  change (vertical d z).re ∈ I
  simpa [vertical, Complex.add_re, Complex.mul_re] using (show z.re ∈ I from hz)

private theorem rectangle_compact (x₀ x₁ y₀ y₁ : ℝ) :
    IsCompact (returnRectangle x₀ x₁ y₀ y₁) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

private theorem rectangle_convex (x₀ x₁ y₀ y₁ : ℝ) :
    Convex ℝ (returnRectangle x₀ x₁ y₀ y₁) :=
  (convex_Icc x₀ x₁).linear_preimage Complex.reCLM.toLinearMap |>.inter
    ((convex_Icc y₀ y₁).linear_preimage Complex.imCLM.toLinearMap)

private theorem compact_in_rectangle (hI : IsOpen I) (hord : OrdConnected I)
    {A : Set ℂ} (hA : IsCompact A) (hs : A ⊆ returnStrip I) :
    ∃ x₀ x₁ y₀ y₁ : ℝ, let R := returnRectangle x₀ x₁ y₀ y₁
      R ⊆ returnStrip I ∧ A ⊆ interior R := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, 0, 0, 0, ?_, empty_subset _⟩
    intro z hz
    have h : 1 ≤ z.re ∧ z.re ≤ 0 := hz.1
    linarith
  have hr := hA.image Complex.continuous_re
  obtain ⟨r₀, h₀, hlo⟩ := hr.exists_isLeast (hne.image _)
  obtain ⟨r₁, h₁, hhi⟩ := hr.exists_isGreatest (hne.image _)
  have hm : Complex.re '' A ⊆ I := by
    rintro _ ⟨z, hz, rfl⟩
    exact hs hz
  obtain ⟨x₀, v, _, h₀n, h₀s⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds (hm h₀))
  obtain ⟨w, x₁, _, h₁n, h₁s⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds (hm h₁))
  have hx₀ : x₀ < r₀ := by exact (show r₀ ∈ Ioo x₀ v by rwa [← interior_Icc, mem_interior_iff_mem_nhds]).1
  have hx₁ : r₁ < x₁ := by exact (show r₁ ∈ Ioo w x₁ by rwa [← interior_Icc, mem_interior_iff_mem_nhds]).2
  have hi := hA.image Complex.continuous_im
  obtain ⟨y₀, hy₀⟩ := hi.bddBelow
  obtain ⟨y₁, hy₁⟩ := hi.bddAbove
  refine ⟨x₀, x₁, y₀ - 1, y₁ + 1, ?_, ?_⟩
  · exact fun _ hz => hord.out (h₀s (by
      have hh : r₀ ∈ Icc x₀ v := mem_of_mem_nhds h₀n
      exact ⟨le_rfl, hx₀.le.trans hh.2⟩)) (h₁s (by
      have hh : r₁ ∈ Icc w x₁ := mem_of_mem_nhds h₁n
      exact ⟨hh.1.trans hx₁.le, le_rfl⟩)) hz.1
  · let V := Complex.re ⁻¹' Ioo x₀ x₁ ∩ Complex.im ⁻¹' Ioo (y₀ - 1) (y₁ + 1)
    have hV : IsOpen V :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_Ioo.preimage Complex.continuous_im)
    apply Subset.trans _ (interior_maximal (s := returnRectangle x₀ x₁ (y₀ - 1) (y₁ + 1)) (t := V) (fun _ hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩,
      ⟨hz.2.1.le, hz.2.2.le⟩⟩) hV)
    intro z hz
    have hzre := mem_image_of_mem Complex.re hz
    have hzim := mem_image_of_mem Complex.im hz
    exact ⟨⟨hx₀.trans_le (hlo hzre), (hhi hzre).trans_lt hx₁⟩,
      ⟨(sub_lt_self _ one_pos).trans_le (hy₀ hzim), (hy₁ hzim).trans_lt (lt_add_one _)⟩⟩

/-- Formulate convergence using bounded representatives of the lifted points. -/
private def HasReturn (l : Filter ι) (I : Set ℝ) (f : ℂ → ℂ)
    (chart : ι → ℂ → ℂ) (t : ι → ℕ) (d : ℝ) : Prop :=
  ∀ ⦃A : Set ℂ⦄, IsCompact A → A ⊆ returnStrip I →
    ∃ B : Set ℂ, IsCompact B ∧ B ⊆ returnStrip I ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z ∈ A, ∃ w ∈ B,
        chart i w = (f^[t i]) (chart i z) ∧ ‖w - vertical d z‖ < ε

private theorem hasReturn_of_converges {t : ι → ℕ} {d : ℝ}
    (h : ReturnConverges l (returnStrip I) f chart t d) : HasReturn l I f chart t d := by
  intro A hA hs
  obtain ⟨x₀, x₁, y₀, y₁, hR, _, _, hdom, hlim⟩ := h hA hs
  refine ⟨returnRectangle x₀ x₁ y₀ y₁, rectangle_compact .., hR, ?_⟩
  intro ε hε
  filter_upwards [hdom, Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with i hi hu z hz
  obtain ⟨hw, heq⟩ := returnMap_spec (hi hz)
  exact ⟨_, interior_subset hw, heq, by simpa only [vertical, ← dist_eq_norm] using (dist_comm _ _).trans_lt (hu z hz)⟩

private theorem HasReturn.converges {t : ι → ℕ} {d : ℝ}
    (h : HasReturn l I f chart t d) (hI : IsOpen I) (hord : OrdConnected I)
    (hc : ReturnChartFamily l (returnStrip I) chart) :
    ReturnConverges l (returnStrip I) f chart t d := by
  intro A hA hs
  obtain ⟨B, hB, hBs, hret⟩ := h hA hs
  have hD : IsCompact (A ∪ B ∪ vertical d '' A) :=
    (hA.union hB).union (hA.image (continuous_id.add continuous_const))
  have hsD : A ∪ B ∪ vertical d '' A ⊆ returnStrip I :=
    union_subset (union_subset hs hBs) (by rintro _ ⟨z, hz, rfl⟩; exact vertical_mem (hs hz) d)
  obtain ⟨x₀, x₁, y₀, y₁, hR, hDsub⟩ := compact_in_rectangle hI hord hD hsD
  refine ⟨x₀, x₁, y₀, y₁, hR, ?_, ?_, ?_, ?_⟩
  · exact fun _ hz => hDsub (Or.inl (Or.inl hz))
  · exact fun z hz => hDsub (Or.inr (mem_image_of_mem _ hz))
  · filter_upwards [hret 1 one_pos] with i hi z hz
    obtain ⟨w, hw, heq, _⟩ := hi z hz
    exact ⟨hDsub (Or.inl (Or.inl hz)), w, hDsub (Or.inl (Or.inr hw)), heq⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hc _ _ _ _ hR, hret ε hε] with i ⟨V, hRV, hV⟩ hi z hz
    obtain ⟨w, hw, heq, herr⟩ := hi z hz
    have he := returnMap_eq_of_eq (hV.2.mono (interior_subset.trans hRV))
      (hDsub (Or.inl (Or.inr hw))) heq
    change dist (vertical d z) (returnMap f (chart i) (interior (returnRectangle x₀ x₁ y₀ y₁)) (t i) z) < ε
    rw [he, dist_comm, dist_eq_norm]
    exact herr

private theorem HasReturn.add {s t : ι → ℕ} {d e : ℝ}
    (hs : HasReturn l I f chart s d) (ht : HasReturn l I f chart t e) :
    HasReturn l I f chart (fun i => s i + t i) (d + e) := by
  intro A hA hAs
  obtain ⟨B, hB, hBs, h₁⟩ := ht hA hAs
  obtain ⟨D, hD, hDs, h₂⟩ := hs hB hBs
  refine ⟨D, hD, hDs, fun ε hε => ?_⟩
  filter_upwards [h₁ (ε/2) (by positivity), h₂ (ε/2) (by positivity)] with i hB' hD' z hz
  obtain ⟨w, hw, hwEq, hwErr⟩ := hB' z hz
  obtain ⟨v, hv, hvEq, hvErr⟩ := hD' w hw
  refine ⟨v, hv, by rw [Function.iterate_add_apply, ← hwEq, hvEq], ?_⟩
  have hEq : v - vertical (d + e) z =
      (v - vertical d w) + (w - vertical e z) := by
    simp only [vertical, Complex.ofReal_add]
    ring
  rw [hEq]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem HasReturn.mul {t : ι → ℕ} {d : ℝ}
    (h : HasReturn l I f chart t d) (K : ℕ) :
    HasReturn l I f chart (fun i => K * t i) ((K : ℝ) * d) := by
  induction K with
  | zero =>
    intro A hA hAs
    refine ⟨A, hA, hAs, fun ε hε => Eventually.of_forall fun i z hz => ⟨z, hz, ?_, ?_⟩⟩
    · simp
    · simpa [vertical] using hε
  | succ K ih =>
    simpa only [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul] using ih.add h

theorem returnMultiple_converges :
    Specs.YeChenExp.CReturnTimes.returnMultiple_converges_type := by
  intro ι U f I chart p q a b hI hord hc hp hq K
  exact (((hasReturn_of_converges hp).add (hasReturn_of_converges hq)).mul K).converges
    hI hord hc

private theorem returnGCD_eq (s t : ℕ) : returnGCD s t = s.gcd t := by
  change s.gcd (s + t) = _
  rw [Nat.add_comm, Nat.gcd_add_self_right]

private theorem return_arithmetic {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    let g := returnGCD s t
    let m := s / g
    let k := t / g
    0 < g ∧ 0 < m ∧ 0 < k ∧ m * g = s ∧ k * g = t ∧
      returnSliceCount s t = m + k ∧ m.Coprime k := by
  dsimp
  rw [returnGCD_eq]
  let g := s.gcd t
  change 0 < g ∧ 0 < s / g ∧ 0 < t / g ∧ s / g * g = s ∧ t / g * g = t ∧
    returnSliceCount s t = s / g + t / g ∧ (s / g).Coprime (t / g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hs
  have hds : g ∣ s := Nat.gcd_dvd_left s t
  have hdt : g ∣ t := Nat.gcd_dvd_right s t
  have hms := Nat.div_mul_cancel hds
  have hmt := Nat.div_mul_cancel hdt
  refine ⟨hg, Nat.div_pos (Nat.le_of_dvd hs hds) hg, Nat.div_pos (Nat.le_of_dvd ht hdt) hg,
    hms, hmt, ?_, Nat.coprime_div_gcd_div_gcd hg⟩
  change (s + t) / returnGCD s t = _
  rw [returnGCD_eq, show s + t = (s / g + t / g) * g by rw [Nat.add_mul, hms, hmt]]
  exact Nat.mul_div_cancel _ hg

private theorem returns_distinct {s t : ι → ℕ} {d e : ℝ} (U : Ultrafilter ι)
    (hne : d ≠ e) (hI : IsOpen I) (hneI : I.Nonempty) (hord : OrdConnected I)
    (hc : ReturnChartFamily U.toFilter (returnStrip I) chart)
    (hs : HasReturn U.toFilter I f chart s d) (ht : HasReturn U.toFilter I f chart t e) :
    ∀ᶠ i in U.toFilter, s i ≠ t i := by
  obtain ⟨x, hx⟩ := hneI
  let z : ℂ := x
  have hz : z ∈ returnStrip I := by change (x : ℂ).re ∈ I; simpa
  obtain ⟨B, hB, hBs, hBret⟩ := hs (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)
  obtain ⟨D, hD, hDs, hDret⟩ := ht (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)
  obtain ⟨x₀, x₁, y₀, y₁, hR, hRD⟩ :=
    compact_in_rectangle hI hord (hB.union hD) (union_subset hBs hDs)
  let δ := ‖vertical d z - vertical e z‖
  have hδ : 0 < δ := by
    apply norm_pos_iff.mpr
    intro h
    have hh := congrArg Complex.im (sub_eq_zero.mp h)
    simp [vertical, Complex.add_im, Complex.mul_im] at hh
    exact hne hh
  filter_upwards [hc _ _ _ _ hR, hBret (δ/2) (by positivity), hDret (δ/2) (by positivity)]
    with i ⟨V, hV, hChart⟩ hi hj heq
  obtain ⟨w, hw, hwEq, hwErr⟩ := hi z (mem_singleton z)
  obtain ⟨v, hv, hvEq, hvErr⟩ := hj z (mem_singleton z)
  have hwv := hChart.2 (hV (interior_subset (hRD (Or.inl hw))))
    (hV (interior_subset (hRD (Or.inr hv)))) (by rw [hwEq, hvEq, heq])
  have hh := norm_add_le (vertical d z - w) (w - vertical e z)
  rw [sub_add_sub_cancel, norm_sub_rev (vertical d z) w, hwv] at hh
  dsimp [δ] at hwErr hvErr
  rw [hwv] at hwErr
  linarith

theorem returnSliceCount_tendsto :
    Specs.YeChenExp.CReturnTimes.returnSliceCount_tendsto_type := by
  intro ι U f I chart p q a b hI hneI hord ha hb hpos hc hp hq
  apply tendsto_atTop.2
  intro N
  have hdiff : ∀ᶠ i in U.toFilter, ∀ m k : Fin N, 0 < m.val → 0 < k.val →
      k.val * p i ≠ m.val * q i := by
    apply eventually_all.mpr
    intro m
    apply eventually_all.mpr
    intro k
    by_cases hm : 0 < m.val
    · by_cases hk : 0 < k.val
      · have hne : (k.val : ℝ) * a ≠ (m.val : ℝ) * (-b) := by
          have hka : 0 < (k.val : ℝ) * a := mul_pos (by exact_mod_cast hk) ha
          have hmb : (m.val : ℝ) * (-b) < 0 := mul_neg_of_pos_of_neg
            (by exact_mod_cast hm) (neg_neg_of_pos hb)
          exact ne_of_gt (hmb.trans hka)
        filter_upwards [returns_distinct U hne hI hneI hord hc
          ((hasReturn_of_converges hp).mul k.val) ((hasReturn_of_converges hq).mul m.val)]
          with i hi _ _
        exact hi
      · exact Eventually.of_forall fun _ _ h => (hk h).elim
    · exact Eventually.of_forall fun _ h => (hm h).elim
  filter_upwards [hpos, hdiff] with i ⟨hpi, hqi⟩ hi
  by_contra! hN
  change returnSliceCount (p i) (q i) < N at hN
  let g := returnGCD (p i) (q i)
  let m := p i / g
  let k := q i / g
  obtain ⟨_, hm, hk, hpEq, hqEq, hL, _⟩ := return_arithmetic hpi hqi
  change 0 < m at hm
  change 0 < k at hk
  change m * g = p i at hpEq
  change k * g = q i at hqEq
  change returnSliceCount (p i) (q i) = m + k at hL
  exact hi ⟨m, by omega⟩ ⟨k, by omega⟩ hm hk (show k * p i = m * q i by rw [← hpEq, ← hqEq]; ac_rfl)

theorem returnHeight_bounds :
    Specs.YeChenExp.CReturnTimes.returnHeight_bounds_type := by
  intro ι U p q a b ha hb
  apply Eventually.of_forall
  intro i
  let g := returnGCD (p i) (q i)
  have hds : g ∣ p i := Nat.gcd_dvd_left _ _
  have hdt : g ∣ q i := by
    dsimp [g]
    rw [returnGCD_eq]
    exact Nat.gcd_dvd_right _ _
  have hd : g ∣ p i + q i := dvd_add hds hdt
  have hL : returnSliceCount (p i) (q i) * g = p i + q i := Nat.div_mul_cancel hd
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg _
  change _ ≤ ((q i : ℝ) * a + (p i : ℝ) * b) / (g : ℝ) ∧
    ((q i : ℝ) * a + (p i : ℝ) * b) / (g : ℝ) ≤ _
  rcases hg.eq_or_lt with he | hg
  · have hz : g = 0 := by exact_mod_cast he.symm
    have hL0 : returnSliceCount (p i) (q i) = 0 := by
      change (p i + q i) / g = 0
      simp [hz]
    simp [hz, hL0]
  have hLc : (returnSliceCount (p i) (q i) : ℝ) * (g : ℝ) = (p i : ℝ) + (q i : ℝ) := by
    exact_mod_cast hL
  constructor
  · apply (le_div_iff₀ hg).2
    rw [mul_assoc, hLc, mul_add]
    linarith [mul_le_mul_of_nonneg_right (min_le_left a b) (Nat.cast_nonneg (α := ℝ) (q i)),
      mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg (α := ℝ) (p i)),
      mul_comm (q i : ℝ) a, mul_comm (p i : ℝ) b]
  · apply (div_le_iff₀ hg).2
    rw [mul_assoc, hLc, mul_add]
    linarith [mul_le_mul_of_nonneg_right (le_max_left a b) (Nat.cast_nonneg (α := ℝ) (q i)),
      mul_le_mul_of_nonneg_right (le_max_right a b) (Nat.cast_nonneg (α := ℝ) (p i)),
      mul_comm (q i : ℝ) a, mul_comm (p i : ℝ) b]

theorem returnHeight_tendsto :
    Specs.YeChenExp.CReturnTimes.returnHeight_tendsto_type := by
  intro ι U p q a b ha hb hL
  have hCast : Tendsto (fun i => (returnSliceCount (p i) (q i) : ℝ)) U.toFilter atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  exact tendsto_atTop_mono' _ ((returnHeight_bounds U p q a b ha hb).mono fun _ h => h.1)
    (hCast.const_mul_atTop (lt_min ha hb))

theorem returnCoefficients_unique :
    Specs.YeChenExp.CReturnTimes.returnCoefficients_unique_type := by
  intro ι U p q hpos hL B
  filter_upwards [hpos, tendsto_atTop.1 hL (2 * B + 1)] with i ⟨hpi, hqi⟩ hi u v m k m' k' hB hB' he he'
  let g := returnGCD (p i) (q i)
  let s := p i / g
  let t := q i / g
  obtain ⟨hg, hs, ht, hpEq, hqEq, hst, hcop⟩ := return_arithmetic hpi hqi
  change 0 < s at hs
  change 0 < t at ht
  change s * g = p i at hpEq
  change t * g = q i at hqEq
  change returnSliceCount (p i) (q i) = s + t at hst
  change s.Coprime t at hcop
  change 2 * B + 1 ≤ returnSliceCount (p i) (q i) at hi
  have hEq : (m - m') * (p i : ℤ) = (k' - k) * (q i : ℤ) := by
    rw [sub_mul, sub_mul]
    linarith
  have hNat : (m - m').natAbs * s = (k' - k).natAbs * t := by
    have h := congrArg Int.natAbs hEq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [← hpEq, ← hqEq, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_right hg h
  by_cases hm : m = m'
  · have hz : (k' - k).natAbs = 0 := by simpa [hm, ht.ne'] using hNat.symm
    exact ⟨hm, (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)).symm⟩
  · have hp0 : 0 < (m - m').natAbs :=
      Nat.pos_of_ne_zero (fun hh => hm (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hh)))
    have hq0 : 0 < (k' - k).natAbs := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hNat
      exact (Nat.ne_of_gt (Nat.mul_pos hp0 hs)) hNat
    have htd : t ∣ (m - m').natAbs :=
      hcop.symm.dvd_of_dvd_mul_right (hNat ▸ dvd_mul_left t _)
    have hsd : s ∣ (k' - k).natAbs :=
      hcop.dvd_of_dvd_mul_right (hNat.symm ▸ dvd_mul_left s _)
    have hsle := Nat.le_of_dvd hq0 hsd
    have htle := Nat.le_of_dvd hp0 htd
    have hab := Int.natAbs_sub_le m m'
    have hab' := Int.natAbs_sub_le k' k
    omega

private theorem return_injective_on_rectangle {t : ι → ℕ} {d : ℝ}
    (hf : Differentiable ℂ f) (hI : IsOpen I) (hord : OrdConnected I)
    (hc : ReturnChartFamily l (returnStrip I) chart)
    (ht : ReturnConverges l (returnStrip I) f chart t d)
    {x₀ x₁ y₀ y₁ : ℝ} (hA : returnRectangle x₀ x₁ y₀ y₁ ⊆ returnStrip I) :
    ∃ X₀ X₁ Y₀ Y₁ : ℝ, let R := returnRectangle X₀ X₁ Y₀ Y₁
      R ⊆ returnStrip I ∧ returnRectangle x₀ x₁ y₀ y₁ ⊆ interior R ∧
      ∀ᶠ i in l, (returnRectangle x₀ x₁ y₀ y₁ ⊆ returnMapDomain f (chart i) (interior R) (t i)) ∧
        InjOn (returnMap f (chart i) (interior R) (t i)) (returnRectangle x₀ x₁ y₀ y₁) ∧
        InjOn (fun Z => (f^[t i]) (chart i Z)) (returnRectangle x₀ x₁ y₀ y₁) := by
  let A := returnRectangle x₀ x₁ y₀ y₁
  rcases A.eq_empty_or_nonempty with hempty | hne
  · refine ⟨x₀, x₁, y₀, y₁, hA, ?_, ?_⟩
    · change A ⊆ _
      simp [hempty]
    · change ∀ᶠ i in l, A ⊆ _ ∧ InjOn _ A ∧ InjOn _ A
      simp [hempty]
  have hAc : IsCompact A := rectangle_compact ..
  obtain ⟨x, x', y, y', hD, hAD⟩ := compact_in_rectangle hI hord hAc hA
  let D := returnRectangle x x' y y'
  obtain ⟨X₀, X₁, Y₀, Y₁, hR, hDR, _, hdom, hlim⟩ := ht (rectangle_compact x x' y y') hD
  let R := returnRectangle X₀ X₁ Y₀ Y₁
  let M := fun i => returnMap f (chart i) (interior R) (t i)
  have hRD : D12Complex.IsDomain (interior R) := by
    exact ⟨hne.mono (hAD.trans (interior_subset.trans hDR)), isOpen_interior,
      ((rectangle_convex X₀ X₁ Y₀ Y₁).interior).isPreconnected⟩
  have hHol : ∀ᶠ i in l, D12Complex.HolomorphicOn (interior D) (M i) := by
    filter_upwards [hc _ _ _ _ hR, hdom] with i ⟨V, hV, hChart⟩ hdomi
    have hRV : interior R ⊆ V := interior_subset.trans hV
    have hChartR : D12Complex.HolomorphicOn (interior R) (chart i) :=
      ⟨isOpen_interior, fun z hz => hChart.1.2 z (hRV hz)⟩
    obtain ⟨g, hg, _⟩ :=
      D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse
        (interior R) (chart i) hRD hChartR (hChart.2.mono hRV)
    refine ⟨isOpen_interior, fun z hz => ?_⟩
    have hEq : M i =ᶠ[𝓝 z] (fun w => g ((f^[t i]) (chart i w))) := by
      filter_upwards [isOpen_interior.mem_nhds hz] with w hw
      obtain ⟨hMw, heq⟩ := returnMap_spec (hdomi (interior_subset hw))
      change M i w ∈ interior R at hMw
      change chart i (M i w) = _ at heq
      rw [← heq]
      exact (hg.2.2.2.2.1 hMw).symm
    obtain ⟨hMz, heq⟩ := returnMap_spec (hdomi (interior_subset hz))
    have himage : (f^[t i]) (chart i z) ∈ chart i '' interior R := ⟨_, hMz, heq⟩
    exact ((hg.2.1.2 _ himage).comp z
      (((hf.iterate _).differentiableAt).comp z
        (hChartR.2 z (hDR (interior_subset hz))))).congr_of_eventuallyEq hEq

  have hOne (z : ℂ) : HasDerivAt (vertical d) 1 z := (hasDerivAt_id z).add_const _
  have hconv : HolomorphicConvergesOn l (fun _ => interior D) (interior D) M (vertical d) :=
    ⟨⟨isOpen_interior, fun z _ => (hOne z).differentiableAt⟩, hHol,
      fun {_} _ hsub => ⟨Eventually.of_forall fun _ => hsub, hlim.mono (hsub.trans interior_subset)⟩⟩
  have hder := (iteratedDeriv_compactConvergesOn l _ _ M (vertical d) hconv 1) hAc hAD
  have hclose := Metric.tendstoUniformlyOn_iff.mp hder.2 (1/2 : ℝ) (by norm_num)
  refine ⟨X₀, X₁, Y₀, Y₁, hR, hAD.trans (interior_subset.trans hDR), ?_⟩
  filter_upwards [hclose, hHol, hc _ _ _ _ hR, hdom] with i hi hHi ⟨V, hV, hChart⟩ hdomi
  have hMi : InjOn (M i) A := by
    intro z hz w hw heq
    let F : ℂ → ℂ := fun z => M i z - z
    have hF (v : ℂ) (hv : v ∈ A) : HasDerivAt F (deriv (M i) v - 1) v :=
      ((hHi.2 v (hAD hv)).hasDerivAt).sub (hasDerivAt_id v)
    have hbound (v : ℂ) (hv : v ∈ A) : ‖deriv (M i) v - 1‖ ≤ (1/2 : ℝ) := by
      have hh := hi v hv
      simp only [iteratedDeriv_one, (hOne v).deriv] at hh
      have hj : ‖deriv (M i) v - 1‖ < (1/2 : ℝ) := by
        simpa only [dist_eq_norm, norm_sub_rev] using hh
      exact hj.le
    have hLip := (rectangle_convex x₀ x₁ y₀ y₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hF v hv).hasDerivWithinAt) hbound hz hw
    have hEq' : F w - F z = z - w := by dsimp [F]; rw [heq]; ring
    rw [hEq', norm_sub_rev z w] at hLip
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [norm_sub_rev]
    linarith [norm_nonneg (w - z)]
  refine ⟨hAD.trans (interior_subset.trans hdomi), hMi, fun z hz w hw heq => hMi hz hw ?_⟩
  obtain ⟨hzM, hzEq⟩ := returnMap_spec (hdomi (interior_subset (hAD hz)))
  obtain ⟨hwM, hwEq⟩ := returnMap_spec (hdomi (interior_subset (hAD hw)))
  exact hChart.2 (hV (interior_subset hzM)) (hV (interior_subset hwM)) (hzEq.trans (heq.trans hwEq.symm))

theorem returnMultiple_injOn :
    Specs.YeChenExp.CReturnTimes.returnMultiple_injOn_type := by
  intro ι U f I chart p q a b hf hI hord hc hp hq K x₀ x₁ y₀ y₁ hA
  obtain ⟨X₀, X₁, Y₀, Y₁, hR, hAR, hi⟩ := return_injective_on_rectangle hf hI hord hc
    (returnMultiple_converges U f I chart p q a b hI hord hc hp hq K) hA
  exact ⟨X₀, X₁, Y₀, Y₁, hR, hAR, hi.mono fun _ h => ⟨h.1, h.2.1⟩⟩

theorem returnIterates_univalent :
    Specs.YeChenExp.CReturnTimes.returnIterates_univalent_type := by
  intro ι U f I chart p q a b hf hI hord hc hp hq C _ x₀ x₁ y₀ y₁ hA
  obtain ⟨K, hK⟩ := exists_nat_ge C
  obtain ⟨x, x', y, y', hR, hAR⟩ := compact_in_rectangle hI hord (rectangle_compact ..) hA
  obtain ⟨_, _, _, _, _, _, hM⟩ := return_injective_on_rectangle hf hI hord hc
    (returnMultiple_converges U f I chart p q a b hI hord hc hp hq K) hR
  filter_upwards [hc _ _ _ _ hR, hM] with i ⟨V, hV, hChart⟩ hi
  refine ⟨_, hAR, fun u hu => ⟨⟨isOpen_interior, fun z hz => ?_⟩, ?_⟩⟩
  · exact ((hf.iterate u).differentiableAt).comp z (hChart.1.2 z (hV (interior_subset hz)))
  · intro z hz w hw heq
    have hu' : u ≤ K * returnTime (p i) (q i) := by
      exact_mod_cast hu.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
    apply hi.2.2 (interior_subset hz) (interior_subset hw)
    change (f^[K * returnTime (p i) (q i)]) (chart i z) =
      (f^[K * returnTime (p i) (q i)]) (chart i w)
    change (f^[u]) (chart i z) = (f^[u]) (chart i w) at heq
    rw [← Nat.sub_add_cancel hu', Function.iterate_add_apply, Function.iterate_add_apply, heq]

theorem returnOverlap_extended :
    Specs.YeChenExp.CReturnTimes.returnOverlap_extended_type := by
  classical
  intro ι U f I chart p q a b hI hord hpos hc hp hq hOverlap C _ A hA hAs
  obtain ⟨K, hK⟩ := exists_nat_ge C
  let T := fun i => returnTime (p i) (q i)
  have hReturn (j : Fin (K + 1)) := ((hasReturn_of_converges hp).add
    (hasReturn_of_converges hq)).mul j.val hA hAs
  choose D hD hDs hLift using hReturn
  let F := ⋃ j, D j
  have hFs : F ⊆ returnStrip I := iUnion_subset hDs
  obtain ⟨B, hB⟩ := hOverlap (isCompact_iUnion hD) hFs
  refine ⟨B + 4 * K, fun ε hε => ?_⟩
  have hε' : 0 < ε / 3 := by positivity
  have hLifts := (eventually_all.mpr fun j => hLift j (ε / 3) hε')
  filter_upwards [hpos, hLifts, hB (ε / 3) hε'] with i ⟨hpi, hqi⟩ hi hBi u v z w hu hv hz hw he
  have hTi : 0 < T i := by dsimp [T, returnTime, Specs.YeChenExp.CReturnDef.returnTime]; omega
  have hquot (s : ℕ) (hs : (s : ℝ) ≤ C * (T i : ℝ)) : s / T i ≤ K := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact_mod_cast hs.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  let c : Fin (K + 1) := ⟨u / T i, Nat.lt_succ_of_le (hquot u hu)⟩
  let d : Fin (K + 1) := ⟨v / T i, Nat.lt_succ_of_le (hquot v hv)⟩
  let u₀ := u % T i
  let v₀ := v % T i
  have hu' : u₀ + c.val * T i = u := by simpa [c, u₀, Nat.mul_comm] using Nat.mod_add_div u (T i)
  have hv' : v₀ + d.val * T i = v := by simpa [d, v₀, Nat.mul_comm] using Nat.mod_add_div v (T i)
  obtain ⟨z', hz', hzEq, hzErr⟩ := hi c z hz
  obtain ⟨w', hw', hwEq, hwErr⟩ := hi d w hw
  change chart i z' = (f^[c.val * T i]) (chart i z) at hzEq
  change chart i w' = (f^[d.val * T i]) (chart i w) at hwEq
  obtain ⟨m, k, hmk, htime, herr⟩ := hBi u₀ v₀ z' w' (Nat.mod_lt _ hTi)
    (Nat.mod_lt _ hTi) (mem_iUnion_of_mem c hz') (mem_iUnion_of_mem d hw')
    (by rw [hzEq, hwEq, ← Function.iterate_add_apply, ← Function.iterate_add_apply, hu', hv']; exact he)
  let j : ℤ := (d.val : ℤ) - (c.val : ℤ)
  have hj : j.natAbs ≤ 2 * K := by
    have hh := Int.natAbs_sub_le (d.val : ℤ) (c.val : ℤ)
    simp only [Int.natAbs_natCast] at hh
    have hd := d.isLt
    have hc' := c.isLt
    dsimp [j]
    omega
  refine ⟨m + j, k + j, ?_, ?_, ?_⟩
  · have hm := Int.natAbs_add_le m j
    have hk := Int.natAbs_add_le k j
    omega
  · have huZ : (u₀ : ℤ) + (c.val : ℤ) * (T i : ℤ) = u := by exact_mod_cast hu'
    have hvZ : (v₀ : ℤ) + (d.val : ℤ) * (T i : ℤ) = v := by exact_mod_cast hv'
    rw [← hvZ, ← huZ]
    change (v₀ : ℤ) - (u₀ : ℤ) = _ at htime
    have hTi' : (T i : ℤ) = (p i : ℤ) + (q i : ℤ) := Nat.cast_add _ _
    rw [hTi']
    dsimp [j]
    linear_combination htime
  · change ‖z' - vertical ((c.val : ℝ) * (a + -b)) z‖ < ε / 3 at hzErr
    change ‖w' - vertical ((d.val : ℝ) * (a + -b)) w‖ < ε / 3 at hwErr
    have hE :
        z - w - ((((m + j : ℤ) : ℝ) * a - (((k + j : ℤ) : ℝ) * b) : ℝ) : ℂ) * Complex.I =
        (vertical ((c.val : ℝ) * (a + -b)) z - z') +
        (z' - w' - (((m : ℝ) * a - (k : ℝ) * b : ℝ) : ℂ) * Complex.I) +
        (w' - vertical ((d.val : ℝ) * (a + -b)) w) := by
      simp only [vertical, j, Int.cast_add, Int.cast_sub, Int.cast_natCast,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    rw [hE]
    have h₁ := norm_add_le (vertical ((c.val : ℝ) * (a + -b)) z - z')
      (z' - w' - (((m : ℝ) * a - (k : ℝ) * b : ℝ) : ℂ) * Complex.I)
    rw [norm_sub_rev _ z'] at h₁
    exact (norm_add_le _ _).trans_lt (by linarith)

end YeChenExp
