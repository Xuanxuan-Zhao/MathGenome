import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.BasisBest
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.DyadicSampling
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D03_GEOMETRIC_HARDY
open scoped ENNReal NNReal Asymptotics Topology
open Filter Finset
namespace JointExpansions.AN13
noncomputable section
universe u v w

variable {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
  [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
  {b : HilbertBasis ι 𝕂 H} {f : H} {c : ℕ → ℝ}

private lemma errNN (b : HilbertBasis ι 𝕂 H) (f : H) (n : ℕ) :
    0 ≤ termError b n f := Metric.infDist_nonneg

private lemma splitTail (hc : IsCoeffRearrangement b f c) (n k : ℕ) :
    termError b n f ^ 2 = (∑ i ∈ range k, c (i + (n+1)) ^ 2) +
      termError b (n+k) f ^ 2 := by
  have h := (basisBest b f c hc n).1
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add k,
    ← (basisBest b f c hc (n+k)).1.tsum_eq]
  congr 1
  apply tsum_congr
  intro i
  rw [show i+k+(n+1) = i+(n+k+1) by omega]

private lemma dyadStep (hc : IsCoeffRearrangement b f c) (j : ℕ) :
    let n := 2 ^ j
    ((2 : ℝ≥0∞)^j) ^ (1/2 : ℝ) * ENNReal.ofReal (c (2^(j+1))) ≤
      ENNReal.ofReal (termError b n f) ∧
    ENNReal.ofReal (termError b n f) ≤
      ((2 : ℝ≥0∞)^j) ^ (1/2 : ℝ) * ENNReal.ofReal (c n) +
        ENNReal.ofReal (termError b (2^(j+1)) f) := by
  intro n
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have he : 2^(j+1) = n+n := by rw [pow_succ, mul_two]
  have hr : ((2 : ℝ≥0∞)^j) ^ (1/2 : ℝ) = ENNReal.ofReal (Real.sqrt n) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    simp [n]
  rw [he, hr, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (hc.2.1 _)) (errNN ..)]
  have hs (x : ℝ) : (Real.sqrt n * x)^2 = ∑ _i ∈ range n, x^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sum_const, card_range, nsmul_eq_mul]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (hc.2.1 _)) (errNN ..)).mp
    rw [hs, splitTail hc n n]
    refine le_add_of_le_of_nonneg (sum_le_sum ?_) (sq_nonneg _)
    intro i hi
    have := mem_range.mp hi
    exact pow_le_pow_left₀ (hc.2.1 _) (hc.2.2.1 (by change 1 ≤ _; omega)
      (by change 1 ≤ _; omega) (by omega)) _
  · apply ENNReal.ofReal_le_ofReal
    have hp := mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (hc.2.1 n)
    have ht := errNN b f (n+n)
    apply (sq_le_sq₀ (errNN ..) (add_nonneg hp ht)).mp
    rw [splitTail hc n n, add_sq, hs]
    apply add_le_add_left
    refine le_add_of_le_of_nonneg (sum_le_sum ?_) (by positivity)
    intro i _
    exact pow_le_pow_left₀ (hc.2.1 _) (hc.2.2.1 hn (by change 1 ≤ _; omega) (by omega)) _

private lemma firstStep (hc : IsCoeffRearrangement b f c) :
    ENNReal.ofReal (c 1) ≤ ENNReal.ofReal ‖f‖ ∧
    ENNReal.ofReal ‖f‖ ≤ ENNReal.ofReal (c 1) + ENNReal.ofReal (termError b 1 f) := by
  have hz : termError b 0 f = ‖f‖ := by
    obtain ⟨e,he⟩ := hc.2.2.2
    obtain ⟨s,hs,_,h⟩ := (basisBest b f c hc 0).2.2 e he
    rw [termError, ← h.2, card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
    simp
  have h := splitTail hc 0 1
  simp [hz] at h
  have h1 := hc.2.1 1
  have ht := errNN b f 1
  rw [← ENNReal.ofReal_add h1 ht]
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> nlinarith [norm_nonneg f]

private def sampled (s : ℝ) (a : ℕ → ℝ) (j : ℕ) :=
  ((2 : ℝ≥0∞)^j)^s * ENNReal.ofReal (a (2^j))

private lemma forward (hc : IsCoeffRearrangement b f c) (α : ℝ) (j : ℕ) :
    sampled α (fun n => termError b n f) j ≤
      ∑' l : ℕ, ((2 : ℝ≥0∞)^(-α))^l * sampled (1/2+α) c (j+l) := by
  let t (k : ℕ) := ENNReal.ofReal (termError b (2^(j+k)) f)
  let a (k : ℕ) := sampled (1/2) c (j+k)
  have lim : Tendsto t atTop (𝓝 0) := by
    have hn : Tendsto (fun k : ℕ => 2^(j+k)+1 : ℕ → ℕ) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_add_right (2^(j+k)) 1) (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide) |>.comp
        (tendsto_atTop_mono (fun k => Nat.le_add_left k j) tendsto_id))
    have h := ENNReal.tendsto_ofReal (((tendsto_sum_nat_add (fun m => c m ^ 2)).comp hn).sqrt)
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h
    refine h.congr (fun k => ?_)
    dsimp [t]
    rw [(basisBest b f c hc (2^(j+k))).2.1]
  have bound (k : ℕ) : t 0 ≤ (∑ l ∈ range k, a l) + t k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_assoc]
      exact ih.trans (add_le_add le_rfl (dyadStep hc (j+k)).2)
  have h : t 0 ≤ ∑' l, a l := by
    have hl := tendsto_const_nhds (x := ∑' l, a l) |>.add lim
    rw [add_zero] at hl
    exact ge_of_tendsto hl (Eventually.of_forall fun k =>
      (bound k).trans (add_le_add (ENNReal.sum_le_tsum (f := a) _) le_rfl))
  refine (mul_le_mul_right h (((2 : ℝ≥0∞)^j)^α)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  unfold a sampled
  simp only [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul_natCast,
    ← mul_assoc, ← ENNReal.rpow_add _ _ (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (by finiteness)]
  push_cast
  exact le_of_eq (by ring_nf)

private lemma backward (hc : IsCoeffRearrangement b f c) {α : ℝ} (ha : 0 < α) (j : ℕ) :
    sampled (1/2+α) c (j+1) ≤ (2 : ℝ≥0∞)^(1/2+α) *
      sampled α (fun n => termError b n f) j := by
  unfold sampled
  rw [pow_succ' (2 : ℝ≥0∞), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    mul_assoc, ENNReal.rpow_add (1/2) α (x := (2 : ℝ≥0∞)^j) (by positivity) (by finiteness),
    mul_comm (((2 : ℝ≥0∞)^j)^(1/2 : ℝ)), mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (dyadStep hc j).1 _) _

private lemma ellMono (q : ScaleExponent) {a b : ℕ → ℝ≥0∞} (h : ∀ i, a i ≤ b i) :
    ellQ q a ≤ ellQ q b := by
  simp only [ellQ, ScaleDataSpec.ellQ]
  split
  · exact iSup_mono h
  · exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun i =>
      ENNReal.rpow_le_rpow (h i) ENNReal.toReal_nonneg) (by positivity)

private lemma ellTerm (q : ScaleExponent) (a : ℕ → ℝ≥0∞) (i : ℕ) :
    a i ≤ ellQ q a := by
  by_cases h : q.val = ⊤
  · rw [ellQ_of_top h]
    exact le_iSup a i
  have hp := ENNReal.toReal_pos q.property.ne' h
  simp only [ellQ, ScaleDataSpec.ellQ, h, ↓reduceIte]
  exact (ENNReal.le_rpow_inv_iff hp).mpr (ENNReal.le_tsum (f := fun j => a j ^ q.val.toReal) i)

private lemma ellShift (q : ScaleExponent) (a b : ℕ → ℝ≥0∞) (K M : ℝ≥0∞)
    (h0 : a 0 ≤ M) (hs : ∀ j, a (j+1) ≤ K * b j) (hb : K * ellQ q b ≤ M) :
    ellQ q a ≤ (2 : ℝ≥0∞)^(q.val.toReal⁻¹) * M := by
  by_cases h : q.val = ⊤
  · simp only [ellQ_of_top h, h, ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]
    apply iSup_le
    rintro (_|j)
    · exact h0
    exact (hs j).trans ((mul_le_mul_right (ellTerm q b j) K).trans hb)
  have hp := ENNReal.toReal_pos q.property.ne' h
  simp only [ellQ, ScaleDataSpec.ellQ, h, ↓reduceIte] at hb ⊢
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  rw [ENNReal.rpow_inv_rpow hp.ne', ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.rpow_inv_rpow hp.ne', two_mul, tsum_eq_zero_add' ENNReal.summable]
  apply add_le_add (ENNReal.rpow_le_rpow h0 hp.le)
  refine le_trans ?_ (ENNReal.rpow_le_rpow hb hp.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne',
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow (hs j) hp.le

private def weighted (s : ℝ) (q : ScaleExponent) (a : ℕ → ℝ) :=
  weightedEllQ q (fun n => (n.val : ℝ≥0∞)^s * ENNReal.ofReal (a n.val))

private lemma sampleBounds (s : ℝ) (hs : 0 < s) (q : ScaleExponent) :
    ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧ ∀ a : ℕ → ℝ, AntitoneOn a (Set.Ici 1) →
      weighted s q a ≤ A * ellQ q (sampled s a) ∧
      ellQ q (sampled s a) ≤ B * weighted s q a := by
  obtain ⟨A,B,hA,hB,h⟩ := dyadicSampling s hs q
  refine ⟨A,B,hA,hB,fun a ha => ?_⟩
  have hd : Antitone (fun n : ℕ+ => ENNReal.ofReal (a n.val)) :=
    fun m n hmn => ENNReal.ofReal_le_ofReal (ha m.pos n.pos hmn)
  simpa [weighted,sampled] using! h ⟨_,hd⟩

theorem basisLorentz :
  ∀ α : ℝ, 0 < α → ∀ q : ScaleExponent, ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ), IsCoeffRearrangement b f c →
    let E := ENNReal.ofReal ‖f‖ + weightedEllQ q (fun n =>
      (n.val : ℝ≥0∞) ^ α * ENNReal.ofReal (termError b n.val f))
    let B := weightedEllQ q (fun n =>
      (n.val : ℝ≥0∞) ^ (1/2 + α) * ENNReal.ofReal (c n.val))
    E ≤ C * B ∧ B ≤ D * E := by
  intro α ha q
  have hs : 0 < 1/2 + α := by positivity
  obtain ⟨A,B,hA,hB,hE⟩ := sampleBounds α ha q
  obtain ⟨C,D,hC,hD,hF⟩ := sampleBounds _ hs q
  obtain ⟨L,hL,hHardy⟩ := geometricHardy ((2 : ℝ≥0∞)^(-α))
    (ENNReal.rpow_pos (by norm_num) (by finiteness))
    (ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)) q
  let K := (2 : ℝ≥0∞)^(1/2+α)
  let R := (2 : ℝ≥0∞)^(q.val.toReal⁻¹)
  have kf : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le (by finiteness)
  have rf : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)
  have rp : 0 < R.toNNReal := ENNReal.toNNReal_pos
    (ENNReal.rpow_pos (by norm_num) (by finiteness)).ne' rf
  refine ⟨(1+L+A*L)*D,C*R.toNNReal*(1+K.toNNReal*B),by positivity,by positivity,?_⟩
  intro ι 𝕂 H _ _ _ _ _ b f c hc
  let e := fun n => termError b n f
  let x := sampled α e
  let y := sampled (1/2+α) c
  have he : AntitoneOn e (Set.Ici 1) := by
    intro n _ m _ hnm
    apply Metric.infDist_le_infDist_of_subset _ ⟨_,zero_mem_termSet b n⟩
    rintro g ⟨s,hs,hg⟩
    exact ⟨s,hs.trans hnm,hg⟩
  obtain ⟨ea,eb⟩ := hE e he
  obtain ⟨fc,fd⟩ := hF c hc.2.2.1
  have hx : ellQ q x ≤ L * ellQ q y :=
    (ellMono q (forward hc α)).trans (hHardy y).2
  have x0 : ENNReal.ofReal (e 1) ≤ ellQ q x := by
    simpa [x,sampled] using ellTerm q x 0
  have y0 : ENNReal.ofReal (c 1) ≤ ellQ q y := by
    simpa [y,sampled] using ellTerm q y 0
  let N := ENNReal.ofReal ‖f‖
  let W := weighted α q e
  change N + W ≤ _ * weighted (1/2+α) q c ∧ weighted (1/2+α) q c ≤ _ * (N + W)
  simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal kf,
    ENNReal.coe_toNNReal rf]
  constructor
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right fd _)
    rw [add_mul, add_mul, one_mul, mul_assoc]
    exact add_le_add ((firstStep hc).2.trans (add_le_add y0 (x0.trans hx)))
      (ea.trans (mul_le_mul_right hx _))
  · refine fc.trans ?_
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_right
    apply ellShift q y x K
    · rw [add_mul, one_mul]
      have h0 : y 0 ≤ N := by simpa [y,sampled,N] using (firstStep hc).1
      exact le_add_right (le_add_right h0)
    · exact backward hc ha
    · rw [add_mul, mul_assoc K]
      exact le_add_left (mul_le_mul_right (eb.trans (mul_le_mul_right le_add_self _)) _)

private lemma weakRate (α : ℝ) (ha : 0 < α) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) :
    e =O[atTop] (fun n => (n : ℝ)^(-α)) ↔
      (⨆ n : ℕ+, (n.val : ℝ≥0∞)^α * ENNReal.ofReal (e n.val)) < ⊤ := by
  let a (n : ℕ) := e n * (n : ℝ)^α
  have nn (n : ℕ) : 0 ≤ a n := mul_nonneg (he n) (by positivity)
  have eq (n : ℕ+) : (n.val : ℝ≥0∞)^α * ENNReal.ofReal (e n.val) =
      ENNReal.ofReal (a n.val) := by
    rw [mul_comm, show a n.val = _ from rfl, ENNReal.ofReal_mul (he _),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) ha.le]
    simp
  have iff' (n : ℕ) (hn : 0 < n) (C : ℝ) :
      ‖e n‖ ≤ C * ‖(n : ℝ)^(-α)‖ ↔ a n ≤ C := by
    rw [Real.norm_of_nonneg (he n), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simp only [eq, Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 hC
    refine lt_of_le_of_lt (b := ENNReal.ofReal (max C (∑ i ∈ range N, a i)))
      (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top
    by_cases h : N ≤ n.val
    · exact le_max_of_le_left ((iff' _ n.pos C).mp (hN _ h))
    · exact le_max_of_le_right (single_le_sum (fun i _ => nn i)
        (mem_range.mpr (lt_of_not_ge h)))
  · intro h
    let M := ⨆ n : ℕ+, ENNReal.ofReal (a n.val)
    refine ⟨M.toReal, eventually_atTop.2 ⟨1,fun n hn => (iff' n hn _).mpr ?_⟩⟩
    have hle : ENNReal.ofReal (a n) ≤ M :=
      le_iSup (fun m : ℕ+ => ENNReal.ofReal (a m.val)) ⟨n,hn⟩
    simpa only [ENNReal.toReal_ofReal (nn n)] using ENNReal.toReal_mono h.ne hle

theorem basisLorentzWeak :
  ∀ α : ℝ, 0 < α →
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ), IsCoeffRearrangement b f c →
    ((fun n : ℕ => termError b n f) =O[Filter.atTop] (fun n => (n : ℝ) ^ (-α)) ↔
      (⨆ n : ℕ+, (n.val : ℝ≥0∞) ^ (1/2 + α) * ENNReal.ofReal (c n.val)) < ⊤) := by
  intro α ha ι 𝕂 H _ _ _ _ _ b f c hc
  obtain ⟨C,D,_,_,h⟩ := basisLorentz α ha ⟨⊤,by simp⟩
  have hh := h b f c hc
  simp only [weightedEllQ_of_top (q := ⟨⊤,by simp⟩) rfl] at hh
  rw [weakRate α ha _ (errNN b f)]
  constructor
  · intro he
    exact lt_of_le_of_lt hh.2 (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,he⟩))
  · intro hb
    exact lt_of_le_of_lt (le_add_self.trans hh.1) (ENNReal.mul_lt_top ENNReal.coe_lt_top hb)

end
end JointExpansions.AN13
