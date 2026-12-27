import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_SUMMING
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_MULTIPLIERS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_JAMES

noncomputable section
open Filter Topology ExpandedFA.P1 C01SequenceSpaces Schur DualBasisBasicity.Spec
namespace JointAnalysis.AN08.Bases
namespace Summing
variable {𝕜 : Type*} [RCLike 𝕜]
private abbrev s (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : SequenceC0 𝕜 :=
  c0PartialSums (n+1)

private def diff (u : ℕ → 𝕜) (i : ℕ) := u i - u (i+1)
private abbrev partialSum (a : ℕ → 𝕜) := C15Basis.Spec.orderedPartialSum (s 𝕜) a

private theorem telescoping (u : ℕ → 𝕜) (N j : ℕ) :
    (partialSum (diff u) N).val j = if j < N then u j - u N else 0 := by
  induction N with
  | zero => simp [partialSum, C15Basis.Spec.orderedPartialSum]
  | succ n ih =>
    have he : partialSum (diff u) (n+1) = partialSum (diff u) n + diff u n • s 𝕜 n :=
      Finset.sum_range_succ _ _
    rw [he]
    change (partialSum (diff u) n).val j + diff u n * (s 𝕜 n).val j = _
    rw [ih, s, c0PartialSums_apply, diff]
    split_ifs with h k
    · simp
    · omega
    · have : j = n := by omega
      simp [this]
    · simp

private theorem expansion (x : SequenceC0 𝕜) :
    Tendsto (partialSum (diff x.val)) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp x.property (ε/2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  change ‖(partialSum (diff x.val) n).val - x.val‖ < ε
  apply lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity : 0 ≤ ε/2) ?_)
    (half_lt_self hε)
  intro j
  rw [lp.coeFn_sub, Pi.sub_apply, telescoping]
  split
  · simpa [sub_right_comm, dist_eq_norm] using (hN n hn).le
  · simpa [dist_eq_norm] using (hN j (by omega)).le

private theorem coeff {x : SequenceC0 𝕜} {a : ℕ → 𝕜}
    (ha : Tendsto (partialSum a) atTop (𝓝 x)) (i : ℕ) :
    a i = diff x.val i := by
  let L : SequenceC0 𝕜 →L[𝕜] 𝕜 := c0Evaluation i - c0Evaluation (i+1)
  have hL (j : ℕ) : L (s 𝕜 j) = if j = i then 1 else 0 := by
    change (s 𝕜 j).val i - (s 𝕜 j).val (i+1) = _
    simp only [s, c0PartialSums_apply]
    split_ifs <;> first | omega | simp
  have ht : Tendsto (fun n => L (partialSum a n)) atTop (𝓝 (a i)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    change a i = L.toLinearMap (∑ j ∈ Finset.range n, a j • s 𝕜 j)
    rw [map_sum]
    simp [map_smul, hL, hn]
  exact tendsto_nhds_unique ht (L.continuous.continuousAt.tendsto.comp ha)

private theorem basis (𝕜 : Type*) [RCLike 𝕜] :
    C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) (s 𝕜) := by
  constructor
  · intro i hi
    have : (s 𝕜 i).val 0 = 0 := by rw [hi]; rfl
    simp [s] at this
  · intro x
    exact ⟨diff x.val, expansion x, fun _ ha => funext (coeff ha)⟩

private def alt (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : 𝕜 := (-1)^n

private theorem alt_norm (i : ℕ) : ‖alt 𝕜 i‖ = 1 := by simp [alt, norm_pow]

private theorem alt_diff (i : ℕ) : diff (alt 𝕜) i = alt 𝕜 i + alt 𝕜 i := by
  simp [diff, alt, pow_succ]

private theorem bounded (n : ℕ) : ‖partialSum (diff (alt 𝕜)) n‖ ≤ 2 := by
  change ‖(partialSum (diff (alt 𝕜)) n).val‖ ≤ 2
  apply lp.norm_le_of_forall_le (by norm_num)
  intro j
  rw [telescoping]
  split
  · exact (norm_sub_le _ _).trans (by rw [alt_norm, alt_norm]; norm_num)
  · simp

private theorem notBC (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsBoundedlyComplete (𝕜 := 𝕜) (s 𝕜) := by
  intro h
  obtain ⟨x,hx⟩ := h (diff (alt 𝕜)) ⟨2, by rintro _ ⟨n,rfl⟩; exact bounded n⟩
  have ht : Tendsto (fun i => diff x.val i) atTop (𝓝 0) := by
    have hu : Tendsto (fun i => x.val i) atTop (𝓝 0) := x.property
    simpa only [diff, Function.comp_apply, sub_zero] using hu.sub (hu.comp (tendsto_add_atTop_nat 1))
  obtain ⟨i,hi⟩ := (ht.norm.eventually (gt_mem_nhds (by simp : ‖(0 : 𝕜)‖ < 1))).exists
  change ‖diff x.val i‖ < 1 at hi
  rw [← coeff hx i, alt_diff, ← two_smul 𝕜, norm_smul, alt_norm] at hi
  norm_num at hi

private theorem conditional (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Spec.IsUnconditionalBasisValue (𝕜 := 𝕜) (s 𝕜) := by
  intro hu
  have h := basis 𝕜
  have hm := multipliers h
  obtain ⟨C,hC,hT⟩ := hm.2.1.mp (hm.1.mp hu)
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨T,ht,he⟩ := hT (Finset.range n) (alt 𝕜) (fun i _ => (alt_norm i).le)
  let x := partialSum (diff (alt 𝕜)) n
  have hc (i : ℕ) (hi : i ∈ Finset.range n) :
      C15Basis.rawCoordinates h x i = diff (alt 𝕜) i := by
    rw [coeff (C15Basis.rawCoordinates_tendsto h x) i]
    have hi' := Finset.mem_range.mp hi
    unfold diff x
    rw [telescoping, telescoping, ite_eq_left hi']
    split
    · abel
    · have : i+1 = n := by omega
      simp [this]
  have hv : (T x).val 0 = (n : 𝕜) * 2 := by
    rw [he, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
    trans ∑ _i ∈ Finset.range n, (2 : 𝕜)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hc i hi, alt_diff]
      change alt 𝕜 i * ((alt 𝕜 i + alt 𝕜 i) * (s 𝕜 i).val 0) = 2
      have hs : alt 𝕜 i * alt 𝕜 i = 1 := by
        rw [alt, ← mul_pow]; simp
      simp [s, mul_add, hs, one_add_one_eq_two]
    · simp
  have hl : ‖(T x).val 0‖ ≤ C * 2 :=
    (lp.norm_apply_le_norm (by simp) (T x).val 0).trans
      ((T.le_opNorm x).trans (mul_le_mul ht (bounded n) (norm_nonneg _) hC))
  rw [hv, norm_mul, RCLike.norm_natCast] at hl
  norm_num at hl
  linarith

private theorem notShrinking (b : SchauderBasis 𝕜 (SequenceC0 𝕜)) (hb : b.basis = s 𝕜) :
    ¬ IsShrinking b := by
  intro hs
  have ht := (jamesForBasis b).2.2.1.mp hs (c0Evaluation 0)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  let y : tailSpace b n := ⟨s 𝕜 n, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨n, Nat.le_refl n, congrFun hb n⟩)⟩
  have hy : ‖y‖ ≤ 1 := by
    change ‖(s 𝕜 n).val‖ ≤ 1
    apply lp.norm_le_of_forall_le zero_le_one
    intro i
    rw [s, c0PartialSums_apply]
    split <;> simp
  let L := (c0Evaluation (𝕜 := 𝕜) 0).comp (tailSpace b n).subtypeL
  have he : L y = 1 := by
    change (s 𝕜 n).val 0 = 1
    simp [s]
  have hle := (L.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  rw [he, norm_one] at hle
  exact (not_lt_of_ge hle) hn

end Summing

theorem summing : Spec.summingType := by
  intro 𝕜 _
  exact ⟨Summing.basis 𝕜, Summing.conditional 𝕜, Summing.notBC 𝕜, Summing.notShrinking⟩

end JointAnalysis.AN08.Bases
