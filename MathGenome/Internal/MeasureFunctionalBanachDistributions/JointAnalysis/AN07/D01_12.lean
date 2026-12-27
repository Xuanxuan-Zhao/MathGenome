import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_12
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_02
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped BoundedContinuousFunction
namespace JointAnalysis.AN07.D01_12
open D01_12Spec

variable {D : Type*} [TopologicalSpace D]

private theorem separate (B : Set (D →ᵇ ℝ)) (h0 : 0 ∈ B) (hc : Convex ℝ B)
    (hb : ∀ f ∈ B, ∀ ε : ℝ, 0 < ε → (∀ d, f d ≤ -ε) → False) :
    ∃ P : (D →ᵇ ℝ) →L[ℝ] ℝ, (∀ f, (∀ d, 0 ≤ f d) → 0 ≤ P f) ∧
      P 1 = 1 ∧ ∀ f ∈ B, 0 ≤ P f := by
  let A : Set (D →ᵇ ℝ) := {f | ∃ ε : ℝ, 0 < ε ∧ ∀ d, f d ≤ -ε}
  have ha : Convex ℝ A := by
    rintro f ⟨r, hr, hf⟩ g ⟨s, hs, hg⟩ a b ha hb hab
    refine ⟨min r s, lt_min hr hs, fun d => ?_⟩
    change a * f d + b * g d ≤ _
    calc
      _ ≤ a * (-min r s) + b * (-min r s) :=
        add_le_add (mul_le_mul_of_nonneg_left ((hf d).trans (neg_le_neg (min_le_left _ _))) ha)
          (mul_le_mul_of_nonneg_left ((hg d).trans (neg_le_neg (min_le_right _ _))) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have ho : IsOpen A := by
    apply Metric.isOpen_iff.mpr
    rintro f ⟨r, hr, hf⟩
    refine ⟨r/2, half_pos hr, ?_⟩
    intro g hg
    rw [Metric.mem_ball, dist_eq_norm] at hg
    refine ⟨r/2, half_pos hr, fun d => ?_⟩
    have h := ((g - f).norm_coe_le_norm d).trans hg.le
    change ‖g d - f d‖ ≤ _ at h
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).2, hf d]
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro f ⟨r, hr, hf⟩ h
    exact hb f h r hr hf
  obtain ⟨u, t, hu, hv⟩ := geometric_hahn_banach_open ha ho hc hd
  have cmp (f) (hf : f ∈ A) (g) (hg : g ∈ B) : u f < u g :=
    (hu f hf).trans_le (hv g hg)
  have hp : 0 < u 1 := by
    have h := cmp (-1) ⟨1, one_pos, fun _ => le_rfl⟩ 0 h0
    simpa using h
  let P := (u 1)⁻¹ • u
  have h1 : P 1 = 1 := inv_mul_cancel₀ hp.ne'
  have sep (f) (hf : f ∈ A) (g) (hg : g ∈ B) : P f < P g :=
    mul_lt_mul_of_pos_left (cmp f hf g hg) (inv_pos.mpr hp)
  refine ⟨P, ?_, h1, ?_⟩
  · intro f hf
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := sep (-(ε • 1 + f)) ⟨ε, hε, fun d => by
      change -(ε * 1 + f d) ≤ -ε
      linarith [hf d]⟩ 0 h0
    rw [map_neg, map_add, map_smul, h1, smul_eq_mul, map_zero] at h
    linarith
  · intro f hf
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := sep (-(ε • 1)) ⟨ε, hε, fun d => by
      change -(ε * 1) ≤ -ε
      simp⟩ f hf
    rw [map_neg, map_smul, h1, smul_eq_mul] at h
    linarith

private theorem square_bounds (P : (D →ᵇ ℝ) →L[ℝ] ℝ)
    (hp : ∀ f, (∀ d, 0 ≤ f d) → 0 ≤ P f) (h1 : P 1 = 1)
    (f : D →ᵇ ℝ) (r : ℝ) (hr : 0 ≤ r) (hf : ∀ d, 0 ≤ f d ∧ f d ≤ r) :
    P f ≤ Real.sqrt (P (f ^ 2)) ∧ Real.sqrt (P (f ^ 2)) ≤ r := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    have h := hp (f ^ 2 - (2 * P f) • f + (P f ^ 2) • 1) (fun d => by
      change 0 ≤ (f ^ 2) d - 2 * P f * f d + P f ^ 2 * 1
      rw [BoundedContinuousFunction.pow_apply]
      nlinarith [sq_nonneg (f d - P f)])
    rw [map_add, map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul] at h
    nlinarith
  · refine Real.sqrt_le_iff.mpr ⟨hr, ?_⟩
    have h := hp ((r ^ 2) • 1 - f ^ 2) (fun d => by
      change 0 ≤ r ^ 2 * 1 - (f ^ 2) d
      rw [BoundedContinuousFunction.pow_apply, mul_one]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (hf d).1 (hf d).2 _))
    rw [map_sub, map_smul, h1, smul_eq_mul, mul_one] at h
    exact sub_nonneg.mp h

theorem domination : Domination := by
  intro K E F _ _ _ _ _ T C hC h
  let g : E → (Test K E →ᵇ ℝ) := fun x => C • evaluation K x - ‖T x‖ • 1
  have eval (x : E) (d : Test K E) : g x d = C * ‖d.φ x‖ - ‖T x‖ := by
    change C * ‖d.φ x‖ - ‖T x‖ * 1 = _
    rw [mul_one]
  have scale (a : ℝ) (ha : 0 ≤ a) (x : E) :
      g ((a : K) • x) = a • g x := by
    ext d
    rw [eval, BoundedContinuousFunction.smul_apply, eval, smul_eq_mul,
      map_smul, map_smul, norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ha]
    ring
  let B : Set (Test K E →ᵇ ℝ) :=
    {f | ∃ (n : ℕ) (x : Fin n → E), f = ∑ i, g (x i)}
  have h0 : 0 ∈ B := ⟨0, Fin.elim0, by simp⟩
  have hc : Convex ℝ B := by
    rintro _ ⟨n, x, rfl⟩ _ ⟨m, y, rfl⟩ a b ha hb _
    refine ⟨n + m, Fin.append (fun i => (a : K) • x i) (fun i => (b : K) • y i), ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, scale a ha, scale b hb, Finset.smul_sum]
  have hd : ∀ f ∈ B, ∀ ε : ℝ, 0 < ε → (∀ d, f d ≤ -ε) → False := by
    rintro _ ⟨n, x, rfl⟩ ε hε hf
    have ub : (⨆ d : Test K E, ∑ i, ‖d.φ (x i)‖) ≤ ((∑ i, ‖T (x i)‖) - ε) / C := by
      apply ciSup_le
      intro d
      specialize hf d
      rw [BoundedContinuousFunction.sum_apply] at hf
      simp only [eval, Finset.sum_sub_distrib, ← Finset.mul_sum] at hf
      rw [le_div_iff₀ hC, mul_comm]
      linarith
    have hh := (h n x).trans (mul_le_mul_of_nonneg_left ub hC.le)
    rw [mul_div_cancel₀ _ hC.ne'] at hh
    linarith
  obtain ⟨P, hp, h1, hB⟩ := separate B h0 hc hd
  refine ⟨P, hp, h1, fun x => ⟨?_, ?_⟩⟩
  · have hx := hB (g x) ⟨1, fun _ => x, by simp⟩
    unfold g at hx
    rw [map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one] at hx
    exact sub_nonneg.mp hx
  · have hx := square_bounds P hp h1 (evaluation K x) ‖x‖ (norm_nonneg _)
      (fun d => ⟨norm_nonneg (d.φ x), test_le d x⟩)
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hC.le, mul_le_mul_of_nonneg_left hx.2 hC.le⟩

end JointAnalysis.AN07.D01_12
