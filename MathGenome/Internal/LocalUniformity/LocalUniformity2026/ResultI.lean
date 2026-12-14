import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ResultI
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Controlled
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GowersInverse

namespace LocalUniformity.ResultI

open InvSizeSpec

private theorem mem_translated_interval (N : ℕ) (r n : ℤ) :
    n ∈ (ShortInterval.mk (r : ℝ) (N : ℝ)).integers ↔ r < n ∧ n ≤ r + N := by
  simp only [ShortInterval.integers, Finset.mem_Ioc, Int.floor_intCast]
  rw [add_comm (r : ℝ), Int.floor_add_intCast, Int.floor_natCast]
  rw [add_comm (N : ℤ) r]

private theorem mem_translated_cube {s N : ℕ} {r x : ℤ} {h : Fin s → ℤ} :
    (x, h) ∈ CubeSpec.intervalCubes s ⟨(r : ℝ), (N : ℝ)⟩ ↔
      ∀ ω : CubeVertex s,
        CubeSpec.position x h ω ∈ (ShortInterval.mk (r : ℝ) (N : ℝ)).integers := by
  classical
  unfold CubeSpec.intervalCubes
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  have hx : x ∈ (ShortInterval.mk (r : ℝ) (N : ℝ)).integers := by
    simpa [CubeSpec.position] using hv ∅
  refine Finset.mem_product.mpr ⟨hx, Fintype.mem_piFinset.mpr fun i => ?_⟩
  have hy : x + h i ∈ (ShortInterval.mk (r : ℝ) (N : ℝ)).integers := by
    simpa [CubeSpec.position] using hv {i}
  rw [mem_translated_interval] at hx hy
  simp only [Finset.mem_Icc, Int.floor_intCast]
  rw [add_comm (r : ℝ), Int.floor_add_intCast, Int.floor_natCast]
  omega

private theorem gowers_translate (s N : ℕ) (r : ℤ) (b : IntegerSequence) :
    CubeSpec.intervalGowers s ⟨0, (N : ℝ)⟩ (fun n => b (n + r)) =
      CubeSpec.intervalGowers s ⟨(r : ℝ), (N : ℝ)⟩ b := by
  have hmean :
      CubeSpec.intervalCubeMean (j := s) ⟨(0 : ℤ), (N : ℝ)⟩ (fun _ n => b (n + r)) =
        CubeSpec.intervalCubeMean (j := s) ⟨(r : ℝ), (N : ℝ)⟩ (fun _ => b) := by
    let e : (ℤ × (Fin s → ℤ)) ≃ (ℤ × (Fin s → ℤ)) :=
      ⟨fun c => (c.1 + r, c.2), fun c => (c.1 - r, c.2),
        fun c => by simp, fun c => by simp⟩
    have hpos (c : ℤ × (Fin s → ℤ)) (ω : CubeVertex s) :
        CubeSpec.position c.1 c.2 ω + r = CubeSpec.position (e c).1 (e c).2 ω := by
      simp [e, CubeSpec.position, add_right_comm]
    unfold CubeSpec.intervalCubeMean finiteAverage
    apply Finset.expect_equiv e
    · rintro ⟨x, h⟩
      change (x, h) ∈ _ ↔ (x + r, h) ∈ _
      simp only [mem_translated_cube, mem_translated_interval, CubeSpec.position]
      constructor <;> intro hv ω <;> have := hv ω <;> omega
    · intro c _
      simp only [CubeSpec.cornerProduct, hpos]
  simpa only [Int.cast_zero, CubeSpec.intervalGowers, hmean] using
    congrArg (fun z : ℂ => z.re ^ ((2 ^ s : ℝ)⁻¹)) hmean

private theorem average_translate (N : ℕ) (r : ℤ) (f : IntegerSequence) :
    finiteAverage (initialSegment N) (fun n => f ((n : ℤ) + r)) =
      finiteAverage (ShortInterval.mk (r : ℝ) (N : ℝ)).integers f := by
  unfold finiteAverage
  refine Finset.expect_nbij' (fun n : ℕ => (n : ℤ) + r) (fun n : ℤ => (n - r).toNat)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    rw [initialSegment, Finset.mem_Icc] at hn
    rw [mem_translated_interval]
    omega
  · intro n hn
    rw [mem_translated_interval] at hn
    rw [initialSegment, Finset.mem_Icc]
    omega
  · intro n _
    simp
  · intro n hn
    rw [mem_translated_interval] at hn
    omega

private theorem inverseParameter_ge_two {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1 / 2) :
    2 ≤ inverseParameter δ := by
  have h : 1 ≤ 1 / δ := (le_div_iff₀ hδ).2 (by linarith)
  unfold inverseParameter
  linarith [Real.log_nonneg h]

private theorem joint_log_bound {k C : ℕ} {A : ℝ} {a : IntegerSequence} (hA : 2 ≤ A)
    (ha : ControlledSpec.HasTestBounds.{0,0} k (power A C) (Q A C) (Q A C) a) :
    ControlledSpec.IsInverseTestAt.{0,0} k A ((C + 2 : ℕ) : ℝ) a := by
  obtain ⟨G, j, hj, X, d, B, F, hd, hM, hL, hLip, hunit, hp⟩ := ha
  have hLip_nonneg : 0 ≤ B.lipschitzNorm F := by
    unfold AdaptedIntegralBasis.lipschitzNorm
    apply add_nonneg
    · exact (norm_nonneg (F (QuotientGroup.mk 1))).trans
        (le_ciSup ⟨1, Set.forall_mem_range.mpr hunit⟩ _)
    · exact le_csInf hLip (fun _ h => h.1)
  have hpow : 1 ≤ power A C := one_le_pow₀ (by linarith)
  have hQ : 1 ≤ Q A C := by
    unfold Q
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hlarge : 3 + power A C ≤ power A (C + 2) := by
    unfold power at *
    rw [pow_add]
    have hsquare : 4 ≤ A ^ 2 := by nlinarith
    calc
      3 + A ^ C ≤ A ^ C * 4 := by linarith
      _ ≤ A ^ C * A ^ 2 := mul_le_mul_of_nonneg_left hsquare (by linarith)
  refine ⟨G, j, hj, X, d, B, F, Q A C, by positivity, ?_, hM, ?_, hLip, hunit, hp⟩
  · rw [Real.rpow_natCast]
    exact hd.trans (by unfold power at *; linarith)
  · rw [Real.rpow_natCast]
    apply (Real.log_le_iff_le_exp (by linarith)).2
    calc
      2 + Q A C + B.lipschitzNorm F ≤ 4 * Q A C := by linarith
      _ ≤ Real.exp 3 * Q A C :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (3 : ℝ)]) (by positivity)
      _ = Real.exp (3 + power A C) := by rw [Real.exp_add, Q]
      _ ≤ Real.exp (A ^ (C + 2)) := Real.exp_le_exp.mpr hlarge

/-- Result I follows from the interval inverse theorem with an exponent increase
for the joint logarithmic bound, and affine translation of the adapted orbit. -/
theorem inverse_conditional
    (inverse : GowersInverseSpec.inverseStatement) : ResultISpec.inverseStatement := by
  intro s hs
  obtain ⟨C, hC⟩ := inverse s hs
  refine ⟨C + 2, fun δ hδ hhalf N r hN b hb hU => ?_⟩
  let A := inverseParameter δ
  have hA : 2 ≤ A := inverseParameter_ge_two hδ hhalf
  have hpow : power A C ≤ power A (C + 2) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hlen : LongEnough A C N := ⟨hN.1, hpow.trans hN.2⟩
  let f : IntegerSequence := fun n => b (n + r)
  have hf : InvRankDataSpec.OneBoundedOnSegment N f := by
    intro n hn
    rw [initialSegment, Finset.mem_Icc] at hn
    apply hb
    rw [mem_translated_interval]
    omega
  have hUf : δ ≤ CubeSpec.intervalGowers s ⟨0, (N : ℝ)⟩ f :=
    (gowers_translate s N r b).symm ▸ hU
  obtain ⟨B, hd, hM, hLip, hL, hunit, hcorr⟩ := hC δ hδ hhalf N hlen f hf hUf
  have hB : ControlledSpec.HasTestBounds.{0,0} (s - 1) (power A C) (Q A C) (Q A C) B.eval :=
    ⟨B.group, s - 1, le_rfl, B.manifold, B.dimension, B.basis, B.observable,
      hd, hM, hL, hLip, hunit, B.trajectory, rfl⟩
  let a := ControlledSpec.translate (-r) B.eval
  refine ⟨a, joint_log_bound hA (Controlled.test_translate _ _ _ _ _ _ hB), ?_⟩
  have havg :
      finiteAverage (initialSegment N) (fun n => f n * conjugate (B.eval n)) =
        finiteAverage (ShortInterval.mk (r : ℝ) (N : ℝ)).integers
          (fun n => b n * conjugate (a n)) := by
    simpa [a, f, ControlledSpec.translate] using
      average_translate N r (fun n => b n * conjugate (a n))
  rw [← havg]
  exact (Real.exp_le_exp.mpr (neg_le_neg hpow)).trans hcorr

/-- One exponent in the scale parameter covers all moving thresholds in the
stated range. -/
theorem movingThreshold_conditional
    (inverse : GowersInverseSpec.inverseStatement) : ResultISpec.movingThresholdStatement := by
  intro s hs p
  obtain ⟨D, hD⟩ := inverse_conditional inverse s hs
  refine ⟨(p + 2) * D, fun t ht δ hδ hhalf N r hN b hb hU => ?_⟩
  have hpos : 0 < δ := (Real.exp_pos _).trans_le hδ
  let A := inverseParameter δ
  have hA : 2 ≤ A := inverseParameter_ge_two hpos hhalf
  have hlog : Real.log (1 / δ) ≤ t ^ p := by
    rw [one_div, Real.log_inv]
    have h := Real.log_le_log (Real.exp_pos _) hδ
    rw [Real.log_exp] at h
    linarith
  have hsize : A ≤ t ^ (p + 2) := by
    have hp : 1 ≤ t ^ p := one_le_pow₀ (by linarith)
    calc
      A ≤ 2 + t ^ p := by
        unfold A inverseParameter
        linarith
      _ ≤ t ^ p * 4 := by linarith
      _ ≤ t ^ p * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = t ^ (p + 2) := (pow_add t p 2).symm
  have hpow : power A D ≤ power t ((p + 2) * D) := by
    unfold power
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hsize _
  obtain ⟨a, ha, hc⟩ := hD δ hpos hhalf N r ⟨hN.1, hpow.trans hN.2⟩ b hb hU
  obtain ⟨G, j, hj, X, d, B, F, M, hM, hd, hheight, hLip, htest⟩ := ha
  refine ⟨a, ⟨G, j, hj, X, d, B, F, M, hM, ?_, hheight, ?_, htest⟩,
    (Real.exp_le_exp.mpr (neg_le_neg hpow)).trans hc⟩
  · rw [Real.rpow_natCast] at hd ⊢
    exact hd.trans hpow
  · rw [Real.rpow_natCast] at hLip ⊢
    exact hLip.trans hpow

/-- Result I on an integer translate of the initial segment. -/
theorem inverse : ResultISpec.inverseStatement :=
  inverse_conditional GowersInverse.inverse

/-- The quantitative inverse bound at a moving threshold. -/
theorem movingThreshold : ResultISpec.movingThresholdStatement :=
  movingThreshold_conditional GowersInverse.inverse

/-- The integer samples of a real interval form a translated initial segment.
The length bound uses their cardinality, and both averages use these samples. -/
theorem inverse_on_interval
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ I : ShortInterval,
      LongEnough (inverseParameter δ) C I.integers.card →
      ∀ b : IntegerSequence, (∀ n ∈ I.integers, ‖b n‖ ≤ 1) →
        δ ≤ CubeSpec.intervalGowers s I b →
        ∃ a : IntegerSequence,
          ControlledSpec.IsInverseTestAt.{0,0} (s - 1) (inverseParameter δ) (C : ℝ) a ∧
          Real.exp (-power (inverseParameter δ) C) ≤
            ‖finiteAverage I.integers (fun n => b n * conjugate (a n))‖ := by
  obtain ⟨C, hC⟩ := inverse s hs
  refine ⟨C, fun δ hδ hh I hN b hb hU => ?_⟩
  let J : ShortInterval := ⟨(⌊I.v⌋ : ℤ), I.integers.card⟩
  have hleft : ⌊J.v⌋ = ⌊I.v⌋ := Int.floor_intCast _
  have hright : ⌊J.v + J.length⌋ = ⌊I.v + I.length⌋ := by
    change ⌊(⌊I.v⌋ : ℝ) + (I.integers.card : ℝ)⌋ = _
    rw [add_comm, Int.floor_add_intCast, Int.floor_natCast]
    have hcount : I.integers.card = (⌊I.v + I.length⌋ - ⌊I.v⌋).toNat := Int.card_Ioc _ _
    have hpos := hN.1
    omega
  have hi : J.integers = I.integers := by
    simp only [ShortInterval.integers, hleft, hright]
  have hcube : CubeSpec.intervalCubes s J = CubeSpec.intervalCubes s I := by
    simp only [CubeSpec.intervalCubes, hi, hleft, hright]
  have hg : CubeSpec.intervalGowers s J b = CubeSpec.intervalGowers s I b := by
    simp only [CubeSpec.intervalGowers, CubeSpec.intervalCubeMean, hcube]
  exact hi ▸ hC δ hδ hh I.integers.card ⌊I.v⌋ hN b (hi.symm ▸ hb) (hg.symm ▸ hU)

end LocalUniformity.ResultI
