import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFirstMixed
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_07
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set
namespace A056.Geometry
open private oneSlot from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSurfaceVariation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma reverse_copy {K L : Set V} (a : ℝ) (ha : 0 < a) (b : V)
    (h : L = (fun x : V => a • x + b) '' K) :
    ∃ c : ℝ, 0 < c ∧ ∃ d : V, K = (fun x : V => c • x + d) '' L := by
  refine ⟨a⁻¹, inv_pos.mpr ha, -(a⁻¹ • b), ?_⟩
  rw [h, image_image]
  simp [smul_add, inv_smul_smul₀ ha.ne']

private lemma power_bound {m : ℕ} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ ((((m+1 : ℕ) : ℝ) - 1) / (m+1 : ℕ)) * y ^ (1 / ((m+1 : ℕ) : ℝ)) ≤ z) :
    let n := ((m+1 : ℕ) : ℝ)
    let B := n ^ (m+1) * y * x ^ m
    B ≤ (n*z) ^ (m+1) ∧ (B = (n*z) ^ (m+1) ↔ x ^ ((n-1)/n) * y ^ (1/n) = z) := by
  let n := ((m+1 : ℕ) : ℝ)
  let t := x ^ ((n-1)/n) * y ^ (1/n)
  have hn : 0 < n := by unfold n; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have eq : (n*t) ^ (m+1) = n ^ (m+1) * y * x ^ m := by
    unfold t
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy,
      div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne',
      show n - 1 = (m : ℝ) by simp [n], Real.rpow_natCast, Real.rpow_one]
    ring
  dsimp only
  rw [← eq, pow_left_inj₀ (mul_nonneg hn.le ht) (mul_nonneg hn.le (ht.trans h))
    (Nat.succ_ne_zero m), mul_right_inj' hn.ne']
  exact ⟨pow_le_pow_left₀ (mul_nonneg hn.le ht) (mul_le_mul_of_nonneg_left h hn.le) _, Iff.rfl⟩

theorem wulff : D01_02Spec.wulff := by
  intro V _ _ _ _ _ m hd hm K W hi hw
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℝ V by omega)
  have h := first_mixed hd (by omega) K W hi 0
  dsimp only at h ⊢
  rw [oneSlot hd] at h
  rw [mixedAreaMeasure_test hd hm]
  have p := power_bound (m := m) measureReal_nonneg measureReal_nonneg h.1
  exact ⟨p.1, p.2.trans (h.2.trans (by
    constructor
    · rintro (⟨a,ha,b,hb⟩ | ⟨x,hx⟩)
      · exact reverse_copy a ha b hb
      · simp [hx, interior_singleton] at hw
    · rintro ⟨a,ha,b,hb⟩
      exact Or.inl (reverse_copy a ha b hb)))⟩

private lemma ball_copy [FiniteDimensional ℝ V] (r : ℝ) (hr : 0 < r) (b : V) :
    (fun x : V => r • x + b) '' (unitBody V : Set V) = Metric.closedBall b r := by
  change _ '' Metric.closedBall (0 : V) 1 = _
  ext x
  simp only [mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hy
  · intro hx
    refine ⟨r⁻¹ • (x-b), ?_, by rw [smul_inv_smul₀ hr.ne', sub_add_cancel]⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_one]
    exact hx

theorem convex_isoperimetric : D01_02Spec.isoperimetric := by
  intro m hm K hi
  let V' := E (m+1)
  have hu : (interior (unitBody V' : Set V')).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  have h := wulff (by simp [V', E]) hm K (unitBody V') hi hu
  dsimp only at h ⊢
  have hs (x : Metric.sphere (0 : V') 1) : bodySupport (unitBody V') x.val = 1 :=
    support_unitBody _ (by simp)
  simp_rw [hs] at h
  rw [integral_const, smul_eq_mul, mul_one] at h
  simp only [Measure.real, surface_boundary hm K hi] at h
  refine ⟨h.1, h.2.trans ?_⟩
  constructor
  · rintro ⟨r,hr,b,hb⟩
    exact ⟨r,hr,b,hb.trans (ball_copy r hr b)⟩
  · rintro ⟨r,hr,b,hb⟩
    exact ⟨r,hr,b,hb.trans (ball_copy r hr b).symm⟩

theorem minkowski_wulff : D01_02Spec.minkowski_wulff :=
  ⟨first_mixed, wulff, convex_isoperimetric⟩

end A056.Geometry
