import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.ContactVariation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Bodies
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Pointwise RealInnerProductSpace Topology
open Filter Matrix
namespace JointAnalysis.AN08.John

theorem bipolar {n : ℕ} [NeZero n] {K : Set (Space n)} (h : IsSymmetricBody K) :
    K = polar (polar K) := by
  refine Set.Subset.antisymm (fun x hx v hv => ?_) ?_
  · rw [real_inner_comm]
    exact hv x hx
  intro x hx
  by_contra hn
  obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point h.2.1 h.1.isClosed hn
  have bound (y) (hy : y ∈ K) : |f y| < r := by
    have hneg : -y ∈ K := by
      rw [h.2.2.2]
      simpa using hy
    have h' := hf (-y) hneg
    rw [map_neg] at h'
    exact abs_lt.mpr ⟨by linarith, hf y hy⟩
  obtain ⟨y, hy⟩ := h.2.2.1
  have rp := (abs_nonneg _).trans_lt (bound y (interior_subset hy))
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
  have ev (z : Space n) : ⟪r⁻¹ • v, z⟫ = r⁻¹ * f z := by
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have hv : r⁻¹ • v ∈ polar K := by
    intro z hz
    rw [ev, abs_mul, abs_of_pos (inv_pos.mpr rp), inv_mul_le_iff₀ rp, mul_one]
    exact (bound z hz).le
  have bad := hx _ hv
  rw [real_inner_comm, ev] at bad
  have := (inv_mul_le_iff₀ rp).mp (le_trans (le_abs_self _) bad)
  linarith

variable {n : ℕ} [NeZero n] {K : Set (Space n)}

private lemma mem_ball_iff {x : Space n} : x ∈ ball n ↔ ‖x‖ ≤ 1 := by
  exact Metric.mem_closedBall.trans (by rw [dist_zero_right])

private lemma polar_norm (hb : ball n ⊆ K) (v : Space n) (hv : v ∈ polar K) :
    ‖v‖ ≤ 1 := by
  by_contra! hn
  have hp : 0 < ‖v‖ := by linarith
  have hy : ‖v‖⁻¹ • v ∈ ball n := by
    rw [mem_ball_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have h := hv _ (hb hy)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, abs_of_pos hp] at h
  exact hn.not_ge h

private lemma compact_polar (hb : ball n ⊆ K) : IsCompact (polar K) := by
  apply (isCompact_closedBall (0 : Space n) 1).of_isClosed_subset _ (fun v hv =>
    mem_ball_iff.mpr (polar_norm hb v hv))
  change IsClosed {v : Space n | ∀ x ∈ K, |⟪v, x⟫| ≤ 1}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const).abs continuous_const

omit [NeZero n] in
private lemma det_growth (H : Matrix (Fin n) (Fin n) ℝ) (ht : 0 < H.trace) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < (1 + t • H).det := by
  let p := (det (1 + (Polynomial.X : Polynomial ℝ) • H.map Polynomial.C)).divX.divX
  have hc : Continuous (fun t : ℝ => H.trace + p.eval t * t) :=
    continuous_const.add (p.continuous.mul continuous_id)
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < H.trace + p.eval t * t :=
    continuousAt_const.eventually_lt hc.continuousAt (by simpa using ht)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h hp
  change 0 < t at hp
  rw [det_one_add_smul]
  change 1 < 1 + H.trace * t + p.eval t * t ^ 2
  linarith [mul_pos h hp]

private lemma uniform_bound (hb : ball n ⊆ K) (L : Space n →ₗ[ℝ] Space n)
    (hneg : ∀ u ∈ polar K ∩ frontier (ball n), ⟪u, L u⟫ < 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ polar K, 0 < t → ‖v‖ ≤ 1 → ‖v + t • L v‖ ≤ 1 := by
  apply (compact_polar hb).eventually_forall_of_forall_eventually
  intro u hu
  have hc : Continuous (fun z : ℝ × Space n => L z.2) :=
    L.continuous_of_finiteDimensional.comp continuous_snd
  rcases (polar_norm hb u hu).lt_or_eq with h | h
  · have hn : Continuous (fun z : ℝ × Space n => ‖z.2 + z.1 • L z.2‖) :=
      (continuous_snd.add (continuous_fst.smul hc)).norm
    have he : ∀ᶠ z : ℝ × Space n in 𝓝 (0, u), ‖z.2 + z.1 • L z.2‖ < 1 :=
      hn.continuousAt.eventually_lt continuousAt_const (by simpa using h)
    exact he.mono fun _ hz _ _ => hz.le
  have hf : u ∈ frontier (ball n) := by
    change u ∈ frontier (Metric.closedBall (0 : Space n) 1)
    rw [frontier_closedBall _ one_ne_zero]
    simpa using h
  have hd : Continuous (fun z : ℝ × Space n => 2 * ⟪z.2, L z.2⟫ + z.1 * ‖L z.2‖ ^ 2) :=
    (continuous_const.mul (continuous_snd.inner hc)).add (continuous_fst.mul (hc.norm.pow 2))
  have he : ∀ᶠ z : ℝ × Space n in 𝓝 (0, u), 2 * ⟪z.2, L z.2⟫ + z.1 * ‖L z.2‖ ^ 2 < 0 :=
    hd.continuousAt.eventually_lt continuousAt_const (by
      simp only [zero_mul, add_zero]
      linarith [hneg u ⟨hu, hf⟩])
  filter_upwards [he] with z hz
  intro ht hv
  have hs : ‖z.2 + z.1 • L z.2‖ ^ 2 ≤ 1 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [mul_neg_of_pos_of_neg ht hz, norm_nonneg z.2]
  nlinarith

theorem contactVariation (hk : IsSymmetricBody K) (hb : ball n ⊆ K)
    (H : Matrix (Fin n) (Fin n) ℝ) (hs : H.IsSymm) (ht : 0 < H.trace)
    (hneg : ∀ u ∈ polar K ∩ frontier (ball n), ⟪u, H.toEuclideanLin u⟫ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 + t • H).toEuclideanLin '' ball n ⊆ K ∧ 1 < (1 + t • H).det := by
  have hL := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hs)
  have he := uniform_bound hb H.toEuclideanLin hneg
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, det_growth H ht,
    self_mem_nhdsWithin] with t hn hd hp
  refine ⟨?_, hd⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [bipolar hk]
  intro v hv
  have ho : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rw [map_add, map_smul, ho, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, real_inner_comm, inner_add_right, real_inner_smul_right, ← hL v x,
    ← real_inner_smul_left, ← inner_add_left]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (hn v hv hp (polar_norm hb v hv)) (norm_nonneg x)).trans
      (by rw [one_mul]; exact mem_ball_iff.mp hx))

end JointAnalysis.AN08.John
