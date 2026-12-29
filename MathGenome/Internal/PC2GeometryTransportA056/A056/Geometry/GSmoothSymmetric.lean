import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSmoothSymmetric
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Filter Metric Set
open scoped Topology Pointwise ContDiff RealInnerProductSpace
namespace A056.Geometry
variable {n : ℕ}

namespace PowerSupport
variable (s : Finset (E n)) (p : ℕ)

def H (u : E n) : ℝ := (∑ x ∈ s, ⟪x,u⟫ ^ p) ^ (p : ℝ)⁻¹

variable {p}
theorem nonneg (he : Even p) (u : E n) : 0 ≤ H s p u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => he.pow_nonneg _) _

theorem power (he : Even p) (hp : p ≠ 0) (u : E n) :
    H s p u ^ p = ∑ x ∈ s, ⟪x,u⟫ ^ p :=
  Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun _ _ => he.pow_nonneg _) hp

theorem lower (he : Even p) (hp : p ≠ 0) {x : E n} (hx : x ∈ s) (u : E n) :
    |⟪x,u⟫| ≤ H s p u := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (nonneg s he u) hp).mp
  rw [he.pow_abs, power s he hp]
  exact Finset.single_le_sum (f := fun z => ⟪z,u⟫ ^ p) (fun _ _ => he.pow_nonneg _) hx

private theorem young (he : Even p) (hp : p ≠ 0) (a b : ℝ) :
    (p : ℝ) * (a ^ (p-1) * b) ≤ ((p : ℝ)-1) * a ^ p + b ^ p := by
  have h := pow_add_mul_le_add_pow (abs_nonneg a)
    (show 0 ≤ 2 * |a| + (|b| - |a|) by linarith [abs_nonneg a, abs_nonneg b]) p
  rw [add_sub_cancel, mul_sub, mul_assoc (p : ℝ) _ |a|, ← pow_succ,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp), he.pow_abs, he.pow_abs] at h
  have h' := mul_le_mul_of_nonneg_left (le_abs_self (a ^ (p-1) * b))
    (Nat.cast_nonneg (α := ℝ) p)
  rw [abs_mul, abs_pow] at h'
  linarith

theorem dual (he : Even p) (hp : p ≠ 0) (a b : E n → ℝ)
    (ha : ∑ x ∈ s, a x ^ p = 1) (hb : ∑ x ∈ s, b x ^ p = 1) :
    ∑ x ∈ s, a x ^ (p-1) * b x ≤ 1 := by
  have h := Finset.sum_le_sum (s := s) fun x _ => young he hp (a x) (b x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p by positivity)
  linarith

private theorem unit (x : E n) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity)]

private theorem attain (he : Even p) (hp : p ≠ 0)
    (pos : ∀ u : E n, u ≠ 0 → 0 < H s p u) (u : E n) (hu : u ≠ 0) :
    ∃ y : E n, (∀ v, ⟪y,v⟫ ≤ H s p v) ∧ ⟪y,u⟫ = H s p u := by
  let a (v x : E n) := ⟪x,v⟫ / H s p v
  have ha (v : E n) (hv : v ≠ 0) : ∑ x ∈ s, a v x ^ p = 1 := by
    simp only [a, div_pow, ← Finset.sum_div]
    rw [← power s he hp, div_self (pow_ne_zero _ (pos v hv).ne')]
  let y := ∑ x ∈ s, (a u x ^ (p-1)) • x
  have hy (v : E n) : ⟪y,v⟫ / H s p v = ∑ x ∈ s, a u x ^ (p-1) * a v x := by
    simp only [y, sum_inner, real_inner_smul_left, Finset.sum_div, mul_div_assoc, a]
  refine ⟨y, fun v => ?_, ?_⟩
  · by_cases hv : v = 0
    · rw [hv, inner_zero_right]
      exact nonneg s he _
    rw [← div_le_one (pos v hv), hy]
    exact dual s he hp _ _ (ha u hu) (ha v hv)
  · rw [← div_eq_one_iff_eq (pos u hu).ne', hy]
    simp only [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]
    exact ha u hu

theorem realize (he : Even p) (hp : p ≠ 0) (R : ℝ) (hr : 0 ≤ R)
    (hbound : ∀ u : E n, ‖u‖ = 1 → 0 < H s p u ∧ H s p u ≤ R) :
    ∃ L : ConvexBody (E n), -(L : Set (E n)) = L ∧
      ContDiffOn ℝ ∞ (bodySupport L) ({0}ᶜ : Set (E n)) ∧
      ∀ u : E n, ‖u‖ = 1 → bodySupport L u = H s p u := by
  have pos (u : E n) (hu : u ≠ 0) : 0 < H s p u := by
    by_contra! hn
    have hz := le_antisymm hn (nonneg s he u)
    have h := (hbound _ (unit u hu)).1
    have e : ∑ x ∈ s, ⟪x,u⟫ ^ p = 0 := by rw [← power s he hp, hz, zero_pow hp]
    have hh := pow_pos h p
    rw [power s he hp] at hh
    simp only [real_inner_smul_right, mul_pow, ← Finset.mul_sum, e, mul_zero, lt_self_iff_false] at hh
  let C := {x : E n | ∀ u, ⟪x,u⟫ ≤ H s p u}
  have hc : IsClosed C := by
    simp only [C, ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hb : C ⊆ closedBall 0 R := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_cases h : x = 0
    · simpa [h] using hr
    have b := (hx _).trans (hbound _ (unit x h)).2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀
      (norm_ne_zero_iff.mpr h)] at b
    exact b
  have cv : Convex ℝ C := by
    intro x hx y hy a b ha hb' hab u
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx u) ha)
      (mul_le_mul_of_nonneg_left (hy u) hb')).trans (by rw [← add_mul, hab, one_mul])
  let L : ConvexBody (E n) := ⟨C, cv, (isCompact_closedBall _ _).of_isClosed_subset hc hb,
    ⟨0, fun u => by rw [inner_zero_left]; exact nonneg s he u⟩⟩
  have eq (u : E n) (hu : u ≠ 0) : bodySupport L u = H s p u := by
    obtain ⟨x,hx,ex⟩ := (support_max L u).1
    obtain ⟨y,hy,ey⟩ := attain s he hp pos u hu
    exact le_antisymm (ex.ge.trans ((show x ∈ C from hx) u))
      (ey.ge.trans (inner_le_bodySupport (K := L) hy u))
  have neg {x : E n} (hx : x ∈ C) : -x ∈ C := by
    intro u
    simpa only [inner_neg_left, inner_neg_right, H, he.neg_pow] using hx (-u)
  refine ⟨L, ?_, ?_, fun u hu => eq u (by intro h; simp [h] at hu)⟩
  · ext x
    rw [Set.mem_neg]
    exact ⟨fun h => neg_neg x ▸ neg h, neg⟩
  · have heq : EqOn (bodySupport L) (H s p) {0}ᶜ := fun u hu => eq u hu
    apply ContDiffOn.congr _ heq
    unfold H
    apply ContDiffOn.rpow_const_of_ne
    · apply ContDiffOn.sum
      intro i _
      exact (ContDiffOn.inner ℝ contDiffOn_const contDiffOn_id).pow p
    · intro u hu
      rw [← power s he hp]
      exact (pow_pos (pos u hu) p).ne'

theorem upper (he : Even p) (hp : p ≠ 0) (q : ℝ) (hq : 0 ≤ q)
    (hc : (s.card : ℝ) ≤ q ^ p) (u : E n) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ x ∈ s, |⟪x,u⟫| ≤ B) : H s p u ≤ q * B := by
  apply (pow_le_pow_iff_left₀ (nonneg s he u) (mul_nonneg hq hb) hp).mp
  rw [power s he hp, mul_pow]
  calc
    _ ≤ ∑ _x ∈ s, B ^ p := Finset.sum_le_sum fun x hx => by
      rw [← he.pow_abs ⟪x,u⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hb _)

private theorem net (K : ConvexBody (E n)) (hs : -(K : Set (E n)) = K)
    (d : ℝ) (hd : 0 < d) :
    ∃ s : Finset (E n), ∀ u : E n, ‖u‖ = 1 →
      (∃ x ∈ s, bodySupport K u < ⟪x,u⟫) ∧
      ∀ x ∈ s, |⟪x,u⟫| ≤ bodySupport K u + d := by
  classical
  let T := K + d • unitBody (E n)
  have ht (u : E n) (hu : ‖u‖ = 1) : bodySupport T u = bodySupport K u + d := by
    unfold T
    rw [support_add, support_smul _ _ hd.le, support_unitBody u hu, mul_one]
  obtain ⟨t,hsub,hfin,hcov⟩ := T.isCompact.finite_cover_balls hd
  refine ⟨hfin.toFinset, fun u hu => ⟨?_, ?_⟩⟩
  · obtain ⟨y,hy,ey⟩ := (support_max T u).1
    change ⟪y,u⟫ = bodySupport T u at ey
    rw [ht u hu] at ey
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hcov hy)
    refine ⟨x, hfin.mem_toFinset.mpr hx, ?_⟩
    have h := real_inner_le_norm (y-x) u
    rw [inner_sub_left, hu, mul_one, ← dist_eq_norm] at h
    linarith [mem_ball.mp hxy]
  · intro x hx
    have hx' := hsub (hfin.mem_toFinset.mp hx)
    have h₁ := inner_le_bodySupport (K := T) hx' u
    have h₂ := inner_le_bodySupport (K := T) hx' (-u)
    rw [ht u hu] at h₁
    rw [ht (-u) (by simp [hu]), inner_neg_right] at h₂
    obtain ⟨y,hy,ey⟩ := (support_max K (-u)).1
    have hy' : -y ∈ (K : Set (E n)) := Set.mem_neg.mp (hs.symm ▸ hy : y ∈ -(K : Set (E n)))
    have h := inner_le_bodySupport (K := K) hy' u
    change ⟪y,-u⟫ = bodySupport K (-u) at ey
    rw [inner_neg_right] at ey
    rw [inner_neg_left] at h
    exact abs_le.mpr ⟨by linarith, h₁⟩

end PowerSupport
open PowerSupport

theorem smooth_symmetric_approximation {n : ℕ} (_hn : 2 ≤ n)
    (K : ConvexBody (E n)) (hs : -(K : Set (E n)) = K) :
    ∃ L : ℕ → ConvexBody (E n), Tendsto L atTop (𝓝 K) ∧
      ∀ j, -(L j : Set (E n)) = L j ∧
        ContDiffOn ℝ ∞ (bodySupport (L j)) ({0}ᶜ : Set (E n)) := by
  let S := {L : ConvexBody (E n) | -(L : Set (E n)) = L ∧
    ContDiffOn ℝ ∞ (bodySupport L) ({0}ᶜ : Set (E n))}
  suffices K ∈ closure S by
    obtain ⟨L,hL,ht⟩ := mem_closure_iff_seq_limit.mp this
    exact ⟨L,ht,hL⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := ε / 3
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨s,hnet⟩ := PowerSupport.net K hs d hd
  obtain ⟨R,hR,hb⟩ := K.isBounded.exists_pos_norm_le
  let q := 1 + d / (R+d)
  have hq : 1 < q := by unfold q; exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (s.card : ℝ) hq
  let p := m+1+(m+1)
  have he : Even p := ⟨m+1,rfl⟩
  have hp : p ≠ 0 := by unfold p; omega
  have hc : (s.card : ℝ) ≤ q ^ p :=
    hm.le.trans (pow_le_pow_right₀ hq.le (by unfold p; omega))
  have bounds (u : E n) (hu : ‖u‖ = 1) :
      0 ≤ bodySupport K u ∧ bodySupport K u < H s p u ∧
      H s p u ≤ bodySupport K u + 2*d ∧ bodySupport K u ≤ R := by
    obtain ⟨⟨x,hx,hx'⟩,h⟩ := hnet u hu
    obtain ⟨y,hy,ey⟩ := (support_max K u).1
    change ⟪y,u⟫ = bodySupport K u at ey
    have hy' : -y ∈ (K : Set (E n)) := Set.mem_neg.mp (hs.symm ▸ hy : y ∈ -(K : Set (E n)))
    have hneg := inner_le_bodySupport (K := K) hy' u
    rw [inner_neg_left] at hneg
    have hz : 0 ≤ bodySupport K u := by linarith
    have hR' : bodySupport K u ≤ R := by
      have hh := real_inner_le_norm y u
      rw [hu,mul_one,ey] at hh
      exact hh.trans (hb y hy)
    refine ⟨hz, hx'.trans_le ((le_abs_self _).trans (lower s he hp hx u)), ?_, hR'⟩
    apply (upper s he hp q (by linarith) hc u _ (by positivity) h).trans
    unfold q
    rw [add_mul,one_mul]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hR' d)
      (show 0 ≤ d/(R+d) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  obtain ⟨L,hsym,hsm,heq⟩ := realize s he hp (R+2*d) (by positivity) fun u hu => by
    obtain ⟨a,b,c,e⟩ := bounds u hu
    exact ⟨a.trans_lt b,by linarith⟩
  refine ⟨L, ⟨hsym,hsm⟩, lt_of_le_of_lt ?_ (show 2*d < ε by unfold d; linarith)⟩
  apply (dist_le_iff_support K L _ (by positivity)).mpr
  intro u hu
  rw [heq u hu, abs_le]
  obtain ⟨a,b,c,e⟩ := bounds u hu
  constructor <;> linarith

end A056.Geometry
