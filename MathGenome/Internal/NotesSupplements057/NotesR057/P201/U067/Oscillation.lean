import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U067.Oscillation

open Filter Real Topology

namespace NotesR057.P201.U067

/-- R057-P2-01-067. Rationalize the difference of the two radii. -/
private theorem rayGap {n : ℕ} (u : _root_.P201.Space n) (hu : ‖u‖ = 1) :
    Tendsto (fun k : ℕ => dist (√((k : ℝ) * (2 * π)) • u)
      (√((k : ℝ) * (2 * π) + π) • u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => √((k : ℝ) * (2 * π))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * π))
  have hs : Tendsto (fun k : ℕ => √((k : ℝ) * (2 * π) + π) +
      √((k : ℝ) * (2 * π))) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_left (sqrt_nonneg _)) ht
  apply ((tendsto_const_nhds (x := π)).div_atTop hs).congr'
  apply Eventually.of_forall
  intro k
  dsimp only
  set a := (k : ℝ) * (2 * π)
  have ha : 0 ≤ a := by unfold a; positivity
  rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt (le_add_of_nonneg_right pi_pos.le))),
    div_eq_iff (by positivity), mul_comm, ← sq_sub_sq, sq_sqrt (by positivity), sq_sqrt ha,
    add_sub_cancel_left]

/-- R057-P2-01-067. The bounded continuous heat datum fails uniform continuity. -/
theorem oscillation : oscillationSpec := by
  intro n hn
  have hnorm : ∀ x : _root_.P201.Space n, ‖phase x‖ = 1 :=
    fun _ => Complex.norm_exp_ofReal_mul_I _
  refine ⟨?_, hnorm, ⟨1, fun x => (hnorm x).le⟩, ?_⟩
  · unfold phase
    fun_prop
  let u : _root_.P201.Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hu : ‖u‖ = 1 := EuclideanSpace.orthonormal_single.1 _
  let x := fun k : ℕ => √((k : ℝ) * (2 * π)) • u
  let y := fun k : ℕ => √((k : ℝ) * (2 * π) + π) • u
  have heval (a : ℝ) (ha : 0 ≤ a) :
      phase (√a • u) = Complex.exp (a * Complex.I) := by
    rw [phase, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, sq_sqrt ha]
  have hval (k : ℕ) : phase (x k) = 1 ∧ phase (y k) = -1 := by
    have h : Complex.exp (↑((k : ℝ) * (2 * π)) * Complex.I) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_mul,
        Complex.ofReal_ofNat, mul_assoc, Complex.exp_nat_mul_two_pi_mul_I]
    unfold x y
    rw [heval _ (by positivity), heval _ (by positivity), Complex.ofReal_add,
      add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I, one_mul]
    exact ⟨rfl, rfl⟩
  have ht : Tendsto (fun k => dist (x k) (y k)) atTop (𝓝 0) := rayGap u hu
  refine ⟨?_, u, hu, ht, hval⟩
  intro hc
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hc 1 one_pos
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  have bad := h (a := x k) (b := y k) hk
  rw [(hval k).1, (hval k).2, dist_eq_norm, sub_neg_eq_add, one_add_one_eq_two] at bad
  norm_num at bad

end NotesR057.P201.U067
