import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LinkStability
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.ConeSecondVariation
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace ENNReal
namespace A056
open SmoothLink

private def cutoff (a L : ℝ) (η : ℝ → ℝ) (r : ℝ) := r ^ (-a) * η (Real.log r / L)

private lemma logScale (g : ℝ → ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ r in Ioi (0 : ℝ), r⁻¹ * g (Real.log r / L)) = L * ∫ t, g t := by
  rw [show (∫ r in Ioi (0 : ℝ), r⁻¹ * g (Real.log r / L)) =
      ∫ t, g (t / L) from integral_comp_log_Ioi_zero (fun t => g (t / L))]
  simp only [div_eq_mul_inv, Measure.integral_comp_mul_right, inv_inv, abs_of_pos hL, smul_eq_mul]

private lemma cutoffMass (m : ℕ) (η : ℝ → ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ r in Ioi (0 : ℝ), cutoff (((m : ℝ)-2)/2) L η r ^ 2 * r ^ ((m : ℝ)-3)) =
      L * ∫ t, η t ^ 2 := by
  rw [← logScale (fun t => η t ^ 2) hL]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  dsimp [cutoff]
  rw [mul_pow, mul_right_comm, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr,
    show -(((m : ℝ)-2)/2) * (↑(2 : ℕ) : ℝ) + (m-3 : ℝ) = -1 by push_cast; ring,
    Real.rpow_neg_one]

private lemma cutoffEnergy {m : ℕ} (hm : 2 ≤ m) {η : ℝ → ℝ} (he : ContDiff ℝ ∞ η)
    {L : ℝ} (hL : 0 < L) :
    let a := ((m : ℝ)-2)/2
    (∫ r in Ioi (0 : ℝ), deriv (cutoff a L η) r ^ 2 * r ^ (m-1)) =
      L * ∫ t, (-a * η t + deriv η t / L) ^ 2 := by
  intro a
  rw [← logScale (fun t => (-a * η t + deriv η t / L) ^ 2) hL]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  have hd : deriv (cutoff a L η) r =
      r ^ (-a-1) * (-a * η (Real.log r / L) + deriv η (Real.log r / L) / L) := by
    have h := ((hasDerivAt_id' r).rpow_const (p := -a) (Or.inl hr.ne')).mul
      (((he.differentiable (by simp)) _).hasDerivAt.comp r
        ((Real.hasDerivAt_log hr.ne').div_const L))
    rw [show deriv (cutoff a L η) r = _ from h.deriv, Real.rpow_sub_one hr.ne']
    simp only [Function.comp_apply]
    field_simp
  dsimp only
  rw [hd, mul_pow, mul_right_comm, ← Real.rpow_mul_natCast hr.le,
    ← Real.rpow_natCast r (m-1), ← Real.rpow_add hr,
    show (-a-1) * (↑(2 : ℕ) : ℝ) + ↑(m-1 : ℕ) = -1 by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; unfold a; push_cast; ring, Real.rpow_neg_one]

private lemma intSq {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun t => f t ^ 2) := by
  simp only [sq]
  exact (hf.mul hf).integrable_of_hasCompactSupport hc.mul_right

private lemma massPos {η : ℝ → ℝ} (he : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hn : η ≠ 0) : 0 < ∫ t, η t ^ 2 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  exact integral_pos_of_integrable_nonneg_nonzero (he.continuous.pow 2)
    (intSq he.continuous hc)
    (fun t => sq_nonneg _) (pow_ne_zero 2 (show η x ≠ 0 from hx))

private lemma expandedEnergy (a L : ℝ) {η : ℝ → ℝ} (he : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    (∫ t, (-a * η t + deriv η t / L) ^ 2) =
      a ^ 2 * (∫ t, η t ^ 2) + (L ^ 2)⁻¹ * ∫ t, deriv η t ^ 2 := by
  have hd := he.continuous_deriv (by simp)
  have hi := intSq he.continuous hc
  have hj := intSq hd hc.deriv
  have hk : Integrable (fun t => 2 * η t * deriv η t) :=
    ((continuous_const.mul he.continuous).mul hd).integrable_of_hasCompactSupport
      hc.deriv.mul_left
  have hz : (∫ t, 2 * η t * deriv η t) = 0 := by
    apply integral_eq_zero_of_hasDerivAt_of_integrable _ hk hi
    intro t
    simpa using! (((he.differentiable (by simp)) t).hasDerivAt.pow 2)
  calc
    _ = ∫ t, (a ^ 2 * η t ^ 2 + (L ^ 2)⁻¹ * deriv η t ^ 2) -
        a / L * (2 * η t * deriv η t) := by
          congr 1
          funext t
          simp only [div_eq_mul_inv, ← inv_pow]
          ring
    _ = _ := by
      have hab : Integrable (fun t => a ^ 2 * η t ^ 2 + (L ^ 2)⁻¹ * deriv η t ^ 2) :=
        (hi.const_mul _).add (hj.const_mul _)
      rw [integral_sub hab (hk.const_mul _),
        integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,
        integral_const_mul, integral_const_mul, hz, mul_zero, sub_zero]

theorem linkCutoffRatio_conditional : linkCutoffRatioSpec := by
  intro m hm η he hc hn L hL a φ
  unfold φ
  change (∫ r in Ioi (0 : ℝ), deriv (cutoff a L η) r ^ 2 * r ^ (m-1)) /
    (∫ r in Ioi (0 : ℝ), cutoff a L η r ^ 2 * r ^ ((m : ℝ)-3)) = _
  unfold a
  rw [cutoffEnergy hm he hL, cutoffMass m η hL, expandedEnergy _ _ he hc]
  have hp := massPos he hc hn
  field_simp

variable {n m : ℕ}

-- The Riesz representative restricted to a tangent plane. This lets us
-- compare frames without assuming their dependence on the point is smooth.
private def rep (U : Submodule ℝ (E n)) (D : E n →L[ℝ] ℝ) :=
  U.starProjection ((InnerProductSpace.toDual ℝ (E n)).symm D)

private lemma rep_mem (U : Submodule ℝ (E n)) (D : E n →L[ℝ] ℝ) : rep U D ∈ U :=
  (U.orthogonalProjectionOnto _).property

private lemma rep_inner {U : Submodule ℝ (E n)} (D : E n →L[ℝ] ℝ) {v : E n} (hv : v ∈ U) :
    ⟪rep U D, v⟫_ℝ = D v := by
  rw [rep, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hv]
  exact DFunLike.congr_fun ((InnerProductSpace.toDual ℝ (E n)).apply_symm_apply D) v

private lemma rep_unique {U : Submodule ℝ (E n)} {D : E n →L[ℝ] ℝ} {w : E n}
    (hw : w ∈ U) (h : ∀ v ∈ U, ⟪w, v⟫_ℝ = D v) : w = rep U D := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hv := U.sub_mem hw (rep_mem U D)
  rw [inner_sub_left, h _ hv, rep_inner D hv, sub_self]

private lemma frame_mem (T : E n → Submodule ℝ (E n)) (x : E n) (i) :
    frame T x i ∈ T x := (stdOrthonormalBasis ℝ (T x) i).property

private lemma rep_sq (T : E n → Submodule ℝ (E n)) (x : E n) (D : E n →L[ℝ] ℝ) :
    (∑ i, D (frame T x i) ^ 2) = ‖rep (T x) D‖ ^ 2 := by
  let u : T x := ⟨_, rep_mem (T x) D⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((stdOrthonormalBasis ℝ (T x)).sum_sq_inner_left u)
  exact congrArg (· ^ 2) (rep_inner D (frame_mem T x i)).symm

private lemma grad_rep (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ψ : E n → ℝ) (x : E n) :
    gradient S T ψ x = rep (T x) (fderivWithin ℝ ψ S x) := by
  let D := fderivWithin ℝ ψ S x
  let u : T x := ⟨_, rep_mem (T x) D⟩
  have h := congrArg (T x).subtype ((stdOrthonormalBasis ℝ (T x)).sum_repr' u)
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_smul, real_inner_comm]
  change D (frame T x i) • _ = ⟪rep (T x) D, frame T x i⟫_ℝ • frame T x i
  rw [rep_inner D (frame_mem _ _ _)]

private structure Split (U V : Submodule ℝ (E n)) (x : E n) : Prop where
  unit : ‖x‖ = 1
  orth : ∀ v ∈ U, ⟪x,v⟫_ℝ = 0
  mem : ∀ v, v ∈ V ↔ ∃ a : ℝ, ∃ w ∈ U, v = a • x + w

variable {U V : Submodule ℝ (E n)} {x : E n}

private lemma Split.rep_eq (s : Split U V x) (D : E n →L[ℝ] ℝ) :
    rep V D = D x • x + rep U D := by
  symm
  apply rep_unique ((s.mem _).2 ⟨_,_,rep_mem U D,rfl⟩)
  intro v hv
  obtain ⟨a,w,hw,rfl⟩ := (s.mem v).1 hv
  rw [inner_add_right, real_inner_smul_right, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, s.unit, real_inner_comm x (rep U D), s.orth _ (rep_mem U D),
    inner_add_left, real_inner_smul_left, s.orth _ hw, rep_inner _ hw, map_add, map_smul,
    smul_eq_mul]
  ring

private lemma Split.sq (s : Split U V x) (D : E n →L[ℝ] ℝ) :
    ‖rep V D‖ ^ 2 = D x ^ 2 + ‖rep U D‖ ^ 2 := by
  rw [s.rep_eq, norm_add_sq_real, real_inner_smul_left, s.orth _ (rep_mem U D),
    norm_smul, s.unit, Real.norm_eq_abs, mul_one, sq_abs]
  ring

private lemma rep_scale {D G : E n →L[ℝ] ℝ} {b : ℝ}
    (h : ∀ v ∈ U, D v = b * G v) :
    ‖rep U D‖ ^ 2 = b ^ 2 * ‖rep U G‖ ^ 2 := by
  have e : b • rep U G = rep U D := by
    apply rep_unique (U.smul_mem b (rep_mem U G))
    intro v hv
    rw [real_inner_smul_left, rep_inner _ hv, h v hv]
  rw [← e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma splitOfMetric {T P : E n → Submodule ℝ (E n)} {r : ℝ} (hr : 0 < r)
    (hx : ‖x‖ = 1)
    (hp : ∀ v, v ∈ P (r • x) ↔ ∃ (a : ℝ) (w : E n), w ∈ T x ∧ v = a • x + r • w)
    (hg : ∀ (a b : ℝ) (v w : E n), v ∈ T x → w ∈ T x →
      SmoothLink.metric P (r • x) (a • x + r • v) (b • x + r • w) =
        a*b + r^2 * SmoothLink.metric T x v w) :
    Split (T x) (P (r • x)) x := by
  have mem : ∀ v, v ∈ P (r • x) ↔ ∃ a : ℝ, ∃ w ∈ T x, v = a • x + w := by
    intro v
    rw [hp]
    constructor
    · rintro ⟨a,w,hw,rfl⟩
      exact ⟨a,_,(T x).smul_mem r hw,rfl⟩
    · rintro ⟨a,w,hw,rfl⟩
      exact ⟨a,_,(T x).smul_mem r⁻¹ hw,by rw [smul_inv_smul₀ hr.ne']⟩
  refine ⟨hx,?_,mem⟩
  intro v hv
  have h := hg 1 0 0 v (Submodule.zero_mem _) hv
  have h1 := (mem x).2 ⟨1,0,Submodule.zero_mem _,by simp⟩
  have h2 := (hp (r • v)).2 ⟨0,v,hv,by simp⟩
  simp [SmoothLink.metric, project, Submodule.starProjection_eq_self_iff.mpr h1,
    Submodule.starProjection_eq_self_iff.mpr h2, real_inner_smul_right, hr.ne'] at h
  exact h

private def opSq (T : E n → Submodule ℝ (E n)) (x : E n) (D : E n →L[ℝ] E n) :=
  ∑ i, ‖D (frame T x i)‖ ^ 2

private lemma opSq_eq (T : E n → Submodule ℝ (E n)) (x : E n) (D : E n →L[ℝ] E n) :
    opSq T x D = ∑ j, ‖rep (T x)
      ((innerSL ℝ (stdOrthonormalBasis ℝ (E n) j)).comp D)‖ ^ 2 := by
  simp_rw [← rep_sq T x]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    ((stdOrthonormalBasis ℝ (E n)).sum_sq_inner_right _).symm

private def curv (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν : E n → E n) (x : E n) :=
  ∑ i, ‖shape S T ν x (frame T x i)‖ ^ 2

private lemma curv_eq (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν : E n → E n) (x : E n) :
    curv S T ν x = opSq T x (fderivWithin ℝ ν S x) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [shape, project, Submodule.starProjection_eq_self_iff.mpr (frame_mem _ _ _), norm_neg]

variable {S : Set (E (m+1))} {T P : E (m+1) → Submodule ℝ (E (m+1))}
  {ν : E (m+1) → E (m+1)} {z : E (m+1)} {r : ℝ}

private lemma cone_curv (hs : Split (T z) (P (r • z)) z)
    (h0 : coneShape S P ν (r • z) z = 0)
    (hv : ∀ v ∈ T z, coneShape S P ν (r • z) v = r⁻¹ • shape S T ν z v) :
    curv (regularCone S) P ν (r • z) = r⁻¹ ^ 2 * curv S T ν z := by
  have hz := (hs.mem z).2 ⟨1,0,Submodule.zero_mem _,by simp⟩
  simp only [coneShape, shape, project, Submodule.starProjection_eq_self_iff.mpr hz,
    neg_eq_zero] at h0
  rw [curv_eq,curv_eq,opSq_eq,opSq_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs.sq, ContinuousLinearMap.comp_apply, h0, map_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  apply rep_scale
  intro v h
  have hv' := (hs.mem v).2 ⟨0,v,h,by simp⟩
  have e := hv v h
  simp only [coneShape, shape, project, Submodule.starProjection_eq_self_iff.mpr hv',
    Submodule.starProjection_eq_self_iff.mpr h, smul_neg, neg_inj] at e
  rw [ContinuousLinearMap.comp_apply, e, map_smul, smul_eq_mul]
  rfl

private def LocalSmooth (A : Set (E n)) (f : E n → ℝ) :=
  ∀ x ∈ A, ∃ (g : E n → ℝ) (O : Set (E n)),
    O ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ g O ∧ ∀ᶠ y in 𝓝 x, y ∈ A → g y = f y

private lemma LocalSmooth.diff {A : Set (E n)} {f : E n → ℝ}
    (h : LocalSmooth A f) (hx : x ∈ A) : DifferentiableWithinAt ℝ f A x := by
  obtain ⟨g,O,hO,hg,he⟩ := h x hx
  exact ((hg.contDiffAt hO).differentiableAt (by simp)).differentiableWithinAt.congr_of_eventuallyEq
    ((eventually_nhdsWithin_iff.mpr he).mono fun _ h => h.symm) (he.self_of_nhds hx).symm

-- Every tangent vector is a chart velocity. Comparing derivatives after
-- pullback avoids assuming UniqueDiffWithinAt on a submanifold.
private lemma alongChart {A : Set (E n)} {T : E n → Submodule ℝ (E n)} {d : ℕ}
    (ha : Embedded d A T) (hx : x ∈ A) {v : E n} (hv : v ∈ T x) :
    ∃ (p : E d → E n) (a w : E d), p a = x ∧ DifferentiableAt ℝ p a ∧
      (∀ᶠ b in 𝓝 a, p b ∈ A) ∧ fderiv ℝ p a w = v := by
  obtain ⟨D,O,p,hD,_,hO,hi,_,hp,ht⟩ := ha x hx
  obtain ⟨a,ha,rfl⟩ : x ∈ p '' D := by rw [hi]; exact ⟨hx,hO⟩
  rw [← (ht a ha).2] at hv
  obtain ⟨w,rfl⟩ := hv
  refine ⟨p,a,w,rfl,(hp.contDiffAt (hD.mem_nhds ha)).differentiableAt (by simp),?_,rfl⟩
  filter_upwards [hD.mem_nhds ha] with b hb
  exact (show p b ∈ A ∩ O by rw [← hi]; exact ⟨b,hb,rfl⟩).1

private lemma cone_grad {ψ F : E (m+1) → ℝ} {φ : ℝ → ℝ}
    (hl : IsLink S T) (hz : z ∈ S) (hr : 0 < r)
    (hs : Split (T z) (P (r • z)) z) (hψ : LocalSmooth S ψ)
    (hφ : DifferentiableAt ℝ φ r) (hF : LocalSmooth (regularCone S) F)
    (e : ∀ t : ℝ, 0 < t → ∀ y ∈ S, F (t • y) = φ t * ψ y) :
    ‖gradient (regularCone S) P F (r • z)‖ ^ 2 =
      deriv φ r ^ 2 * ψ z ^ 2 + (φ r / r) ^ 2 * ‖gradient S T ψ z‖ ^ 2 := by
  have d := (hF.diff (show r • z ∈ regularCone S from ⟨r,hr,z,hz,rfl⟩)).hasFDerivWithinAt
  have dr : fderivWithin ℝ F (regularCone S) (r • z) z = deriv φ r * ψ z := by
    have hp : HasDerivAt (fun t : ℝ => t • z) z r := by
      simpa using (hasDerivAt_id' r).smul_const z
    apply (d.comp_hasDerivAt r hp ?_).unique
    · apply (hφ.hasDerivAt.mul_const (ψ z)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with t ht using e t ht z hz
    · filter_upwards [Ioi_mem_nhds hr] with t ht using ⟨t,ht,z,hz,rfl⟩
  rw [grad_rep,grad_rep,hs.sq,dr,mul_pow]
  congr 1
  apply rep_scale
  intro v hv
  obtain ⟨p,a,w,rfl,hp,ha,rfl⟩ := alongChart hl.2.2 hz hv
  have h₁ := d.comp_hasFDerivAt a (hp.hasFDerivAt.const_smul r)
    (ha.mono fun b hb => show r • p b ∈ regularCone S from ⟨r,hr,p b,hb,rfl⟩)
  have h₂ := (((hψ.diff hz).hasFDerivWithinAt.comp_hasFDerivAt a hp.hasFDerivAt ha).const_smul (φ r))
  have eq := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq
    (ha.mono fun b hb => e r hr (p b) hb))) w
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
    smul_eq_mul] at eq
  field_simp
  linarith

private def test (φ : ℝ → ℝ) (ψ : E n → ℝ) (y : E n) := φ ‖y‖ * ψ (‖y‖⁻¹ • y)

private lemma unit_link (hl : IsLink S T) (hz : z ∈ S) : ‖z‖ = 1 := by
  simpa [Metric.mem_sphere] using hl.2.1 hz

private lemma test_smooth {ψ : E (m+1) → ℝ} {φ : ℝ → ℝ}
    (hl : IsLink S T) (hψ : LocalSmooth S ψ) (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) :
    LocalSmooth (regularCone S) (test φ ψ) := by
  rintro _ ⟨r,hr,z,hz,rfl⟩
  obtain ⟨g,O,hO,hg,he⟩ := hψ z hz
  let q := fun y : E (m+1) => ‖y‖⁻¹ • y
  have eq : ∀ t : ℝ, 0 < t → ∀ y ∈ S, q (t • y) = y := by
    intro t ht y hy
    simp [q,norm_smul,unit_link hl hy,Real.norm_of_nonneg ht.le,inv_smul_smul₀ ht.ne']
  let A := {y : E (m+1) | 0 < ‖y‖}
  have ha : A ∈ 𝓝 (r • z) := continuous_norm.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (by simp [norm_smul,unit_link hl hz,hr.ne']))
  have dn : ContDiffOn ℝ ∞ (fun y : E (m+1) => ‖y‖) A :=
    contDiffOn_id.norm ℝ fun y hy => norm_pos_iff.mp hy
  have dq : ContDiffOn ℝ ∞ q A :=
    (dn.inv fun y hy => (show 0 < ‖y‖ from hy).ne').smul contDiffOn_id
  have hq := (dq.contDiffAt ha).continuousAt.tendsto
  rw [eq r hr z hz] at hq
  refine ⟨test φ g,A ∩ q ⁻¹' O,inter_mem ha (hq hO),?_,?_⟩
  · exact ((hφ.comp dn (fun _ h => h)).mono inter_subset_left).mul
      (hg.comp (dq.mono inter_subset_left) (fun _ h => h.2))
  · filter_upwards [hq.eventually he] with y hy
    rintro ⟨t,ht,w,hw,rfl⟩
    exact congrArg (φ ‖t • w‖ * ·) (hy (by rw [eq t ht w hw]; exact hw))

private lemma finiteLink (hl : IsLink S T) (hc : IsCompact S) :
    IsFiniteMeasure (linkArea S) := by
  apply isFiniteMeasure_restrict.mpr
  unfold H
  rw [Measure.smul_apply,smul_eq_mul]
  apply ne_of_lt
  apply ENNReal.mul_lt_top
  · unfold c
    split
    · apply ENNReal.div_lt_top
      · unfold A056.ω; exact measure_ball_lt_top.ne
      · positivity
    · exact ENNReal.one_lt_top
  apply hc.measure_lt_top_of_nhdsWithin
  intro y hy
  obtain ⟨D,O,p,hD,hO,hyO,hi,hemb,hp,_⟩ := hl.2.2 y hy
  obtain ⟨a,ha,rfl⟩ : y ∈ p '' D := by rw [hi]; exact ⟨hy,hyO⟩
  obtain ⟨K,U,hU,hK⟩ :=
    ((hp.contDiffAt (hD.mem_nhds ha)).of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨p '' Metric.ball a δ,?_,?_⟩
  · rw [nhdsWithin_restrict S hyO hO, ← hi, ← Set.range_domRestrict,
      ← show D.domRestrict p ⟨a,ha⟩ = p a from rfl, ← hemb.map_nhds_eq]
    exact Filter.mem_map.mpr (Filter.mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds a hδ))
      fun b h => ⟨b.val,h,rfl⟩)
  · apply lt_of_le_of_lt ((hK.mono hb).hausdorffMeasure_image_le (by positivity))
    apply ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
    have h := measure_ball_lt_top (μ := Measure.hausdorffMeasure
      (Module.finrank ℝ (E (m-1)) : ℝ)) (x := a) (r := δ)
    simpa using h


private lemma normal_rep (hp : IsRegularCone S P) (hn : UnitNormal (regularCone S) P ν)
    (hz : z ∈ regularCone S) (D : E (m+1) →L[ℝ] ℝ) :
    rep (P z) D = (InnerProductSpace.toDual ℝ (E (m+1))).symm D - D (ν z) • ν z := by
  obtain ⟨D₀,O,p,_,_,ho,hi,_,_,ht⟩ := hp z hz
  obtain ⟨a,ha,he⟩ : z ∈ p '' D₀ := by rw [hi]; exact ⟨hz,ho⟩
  have hd : Module.finrank ℝ (P z) = m := by
    rw [← he, ← (ht a ha).2]
    exact (LinearMap.finrank_range_of_inj (f := (fderiv ℝ p a).toLinearMap)
      (ht a ha).1).trans (by simp)
  obtain ⟨hu,horth⟩ := hn.2 z hz
  have hne : ν z ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have eq : P z = (Submodule.span ℝ {ν z})ᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact fun v hv => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((Submodule.mem_orthogonal _ _).mp horth v hv)
    · have h := (Submodule.span ℝ {ν z}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hne,finrank_euclideanSpace, Fintype.card_fin] at h
      omega
  have innerD : ∀ v, ⟪(InnerProductSpace.toDual ℝ (E (m+1))).symm D,v⟫_ℝ = D v :=
    fun v => DFunLike.congr_fun ((InnerProductSpace.toDual ℝ (E (m+1))).apply_symm_apply D) v
  symm
  apply rep_unique
  · rw [eq, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, innerD,
      real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    ring
  · intro v hv
    rw [inner_sub_left,innerD,real_inner_smul_left,real_inner_comm v (ν z),
      (Submodule.mem_orthogonal _ _).mp horth v hv,mul_zero,sub_zero]

private lemma smooth_cont {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set (E n)} {f : E n → F} (h : Smooth A f) : ContinuousOn f A := by
  intro y hy
  obtain ⟨g,hg,he⟩ := h y hy
  exact hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hy)

private lemma continuousRep (hp : IsRegularCone S P) (hn : UnitNormal (regularCone S) P ν)
    (hl : LinkNormal S T ν) (hs : ∀ y ∈ S, Split (T y) (P y) y)
    {D : E (m+1) → E (m+1) →L[ℝ] ℝ} (hd : ContinuousAt D z) (hz : z ∈ S) :
    ContinuousWithinAt (fun y => rep (T y) (D y)) S z := by
  have hc := smooth_cont hl.1.1
  have hg : ContinuousAt (fun y => (InnerProductSpace.toDual ℝ (E (m+1))).symm (D y)) z :=
    (InnerProductSpace.toDual ℝ (E (m+1))).symm.continuous.continuousAt.comp hd
  · have hν := hc z hz
    have d := hd.continuousWithinAt (s := S)
    have he : ∀ y ∈ S, rep (T y) (D y) = (InnerProductSpace.toDual ℝ (E (m+1))).symm (D y) - D y (ν y) • ν y - D y y • y := by
      intro y hy
      rw [eq_sub_iff_add_eq, add_comm (rep _ _), ← (hs y hy).rep_eq, normal_rep hp hn ⟨1,one_pos,y,hy,by simp⟩]
    refine ((hg.continuousWithinAt.sub ((d.clm_apply hν).smul hν)).sub
      ((d.clm_apply continuousWithinAt_id).smul continuousWithinAt_id)).congr he (he z hz)

private lemma continuousTangential {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : IsLink S T) (hp : IsRegularCone S P) (hn : UnitNormal (regularCone S) P ν)
    (hl : LinkNormal S T ν) (hs : ∀ y ∈ S, Split (T y) (P y) y)
    {f : E (m+1) → F} (hf : Smooth S f) (l : F →L[ℝ] ℝ) :
    ContinuousOn (fun y => rep (T y) (l.comp (fderivWithin ℝ f S y))) S := by
  intro y hy
  obtain ⟨g,hg,he⟩ := hf y hy
  have hc := continuousRep hp hn hl hs (D := fun x => l.comp (fderiv ℝ g x))
    (continuousAt_const.clm_comp (hg.continuousAt_fderiv (by simp))) hy
  apply hc.congr_of_eventuallyEq_of_mem _ hy
  have he := eventually_nhdsWithin_iff.mp (show ∀ᶠ x in 𝓝[S] y, f x = g x from he)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he.eventually_nhds, (hg.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).eventually
    (by simp)] with x hx hd
  intro hxS
  have dg := (hd.differentiableAt one_ne_zero).hasFDerivAt
  have df := dg.hasFDerivWithinAt.congr_of_eventuallyEq
    (show f =ᶠ[𝓝[S] x] g from eventually_nhdsWithin_iff.mpr hx) (hx.self_of_nhds hxS)
  apply rep_unique (rep_mem _ _)
  intro v hv
  rw [rep_inner _ hv]
  obtain ⟨p,a,w,rfl,hp',ha,rfl⟩ := alongChart hL.2.2 hxS hv
  have eq := (df.differentiableWithinAt.hasFDerivWithinAt.comp_hasFDerivAt a hp'.hasFDerivAt ha).unique
    (df.comp_hasFDerivAt a hp'.hasFDerivAt ha)
  exact congrArg l (DFunLike.congr_fun eq w)


private def radial (m : ℕ) := (volume.restrict (Ioi (0 : ℝ))).withDensity
  (fun r => ENNReal.ofReal (r ^ (m-1)))

private instance (m : ℕ) : SFinite (radial m) := by unfold radial; infer_instance

private lemma radial_ae (m : ℕ) : ∀ᵐ t ∂radial m, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

-- Push the cone measure back by the radial inverse. This only requires
-- measurability of the separated integrand on the product.
private lemma integrateCone (hl : IsLink S T) (hc : IsCompact S)
    (ha : coneArea S = Measure.map (fun p : ℝ × E (m+1) => p.1 • p.2)
      ((radial m).prod (linkArea S)))
    {f : E (m+1) → ℝ} {g : ℝ × E (m+1) → ℝ}
    (hg : Integrable g ((radial m).prod (linkArea S)))
    (he : ∀ t : ℝ, 0 < t → ∀ y ∈ S, f (t • y) = g (t,y)) :
    coneIntegral S f = ∫ p, g p ∂(radial m).prod (linkArea S) := by
  have := finiteLink hl hc
  let q := fun y : E (m+1) => (‖y‖, ‖y‖⁻¹ • y)
  have hq : Measurable q := by unfold q; fun_prop
  have eq : ∀ t : ℝ, 0 < t → ∀ y ∈ S, q (t • y) = (t,y) := by
    intro t ht y hy
    simp [q,norm_smul,unit_link hl hy,Real.norm_of_nonneg ht.le,inv_smul_smul₀ ht.ne']
  have hm : Measure.map q (coneArea S) = (radial m).prod (linkArea S) := by
    rw [ha,Measure.map_map hq (by fun_prop)]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hq.comp (by fun_prop)) measurable_id)).mpr
    filter_upwards [radial_ae m] with t ht
    filter_upwards [show ∀ᵐ y ∂linkArea S, y ∈ S from ae_restrict_mem hc.measurableSet]
      with y hy using eq t ht y hy
  have hreg : MeasurableSet (regularCone S) := by
    have e : regularCone S = q ⁻¹' (Ioi 0 ×ˢ S) := by
      ext y
      constructor
      · rintro ⟨t,ht,w,hw,rfl⟩
        rw [mem_preimage,eq t ht w hw]
        exact ⟨ht,hw⟩
      · rintro ⟨ht,hw⟩
        exact ⟨‖y‖,ht,_,hw,(smul_inv_smul₀ (show 0 < ‖y‖ from ht).ne' y).symm⟩
    rw [e]
    exact hq (measurableSet_Ioi.prod hc.measurableSet)
  have hgm : AEStronglyMeasurable g ((coneArea S).map q) := hm.symm ▸ hg.aestronglyMeasurable
  have hi := integral_map hq.aemeasurable hgm
  rw [hm] at hi
  rw [hi]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ y ∂coneArea S, y ∈ regularCone S from ae_restrict_mem hreg] with y hy
  obtain ⟨t,ht,w,hw,rfl⟩ := hy
  rw [eq t ht w hw,he t ht w hw]

private lemma link_int {f : E (m+1) → ℝ} (hc : IsCompact S) [IsFiniteMeasure (linkArea S)]
    (hf : ContinuousOn f S) : Integrable f (linkArea S) := by
  have h := hf.integrableOn_compact (μ := linkArea S) hc
  unfold IntegrableOn linkArea at *
  rwa [Measure.restrict_restrict hc.measurableSet, inter_self] at h

private lemma radial_int {K : Set ℝ} (hc : IsCompact K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) (h0 : ∀ t : ℝ, 0 < t → t ∉ K → f t = 0) :
    Integrable f (radial m) := by
  have : IsLocallyFiniteMeasure (radial m) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (continuous_id.pow _)
  apply ((hf.integrableOn_compact (μ := radial m) hc).integrable_indicator hc.measurableSet).congr
  filter_upwards [radial_ae m] with t ht
  by_cases h : t ∈ K
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h,h0 t ht h]

private lemma radial_integral (m : ℕ) (f : ℝ → ℝ) :
    (∫ r, f r ∂radial m) = ∫ r in Ioi (0 : ℝ), f r * r ^ (m-1) := by
  unfold radial
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_comm]

private lemma radial_mass (hm : 2 ≤ m) (φ : ℝ → ℝ) :
    (∫ r, (φ r / r) ^ 2 ∂radial m) =
      ∫ r in Ioi (0 : ℝ), φ r ^ 2 * r ^ ((m : ℝ)-3) := by
  rw [radial_integral]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_natCast t (m-1),
    ← Real.rpow_natCast t 2, ← Real.rpow_sub ht, Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  ring_nf

private lemma cutoff_data {η : ℝ → ℝ} (he : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (a : ℝ) {L : ℝ} (hL : 0 < L) :
    ContDiffOn ℝ ∞ (cutoff a L η) (Ioi 0) ∧
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioi 0 ∧
      ∀ t : ℝ, 0 < t → t ∉ K → cutoff a L η t = 0 := by
  constructor
  · exact (contDiffOn_id.rpow_const_of_ne (fun t ht => (show 0 < t from ht).ne')).mul
      (he.comp_contDiffOn ((contDiffOn_id.log fun t ht => (show 0 < t from ht).ne').div_const L))
  · refine ⟨(fun u => Real.exp (u * L)) '' tsupport η,hc.image (by fun_prop),?_,?_⟩
    · rintro _ ⟨u,_,rfl⟩
      exact Real.exp_pos _
    · intro t ht hn
      have h : η (Real.log t / L) = 0 := by
        by_contra hh
        exact hn ⟨_,subset_tsupport η hh,by dsimp only; rw [div_mul_cancel₀ _ hL.ne',Real.exp_log ht]⟩
      rw [cutoff,h,mul_zero]

private lemma radial_tests {φ : ℝ → ℝ} (hd : ContDiffOn ℝ ∞ φ (Ioi 0))
    {K : Set ℝ} (hk : IsCompact K) (hs : K ⊆ Ioi 0)
    (h0 : ∀ t : ℝ, 0 < t → t ∉ K → φ t = 0) :
    Integrable (fun t => deriv φ t ^ 2) (radial m) ∧
    Integrable (fun t => (φ t / t) ^ 2) (radial m) := by
  constructor
  · apply radial_int hk (((hd.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).mono hs).pow 2)
    intro t ht htK
    have he : φ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht,hk.isClosed.isOpen_compl.mem_nhds htK]
        with y hy h using h0 y hy h
    simp [he.deriv_eq]
  · apply radial_int hk (((hd.continuousOn.mono hs).div continuousOn_id
      (fun t ht => (show 0 < t from hs ht).ne')).pow 2)
    intro t ht htK
    simp [h0 t ht htK]

private lemma link_tests (hL : IsLink S T) (hc : IsCompact S)
    (hp : IsRegularCone S P) (hn : UnitNormal (regularCone S) P ν)
    (hl : LinkNormal S T ν) (hs : ∀ y ∈ S, Split (T y) (P y) y)
    {ψ : E (m+1) → ℝ} (hψ : LocalSmooth S ψ) :
    Integrable (fun y => ψ y ^ 2) (linkArea S) ∧
    Integrable (fun y => ‖gradient S T ψ y‖ ^ 2 - curv S T ν y * ψ y ^ 2) (linkArea S) ∧
    Integrable (fun y => ‖gradient S T ψ y‖ ^ 2) (linkArea S) ∧
    Integrable (fun y => curv S T ν y * ψ y ^ 2) (linkArea S) := by
  have := finiteLink hL hc
  have h : Smooth S ψ := by
    intro y hy
    obtain ⟨g,O,ho,hg,he⟩ := hψ y hy
    exact ⟨g,hg.contDiffAt ho,(show g =ᶠ[𝓝[S] y] ψ from eventually_nhdsWithin_iff.mpr he).symm⟩
  have hi := (smooth_cont h).pow 2
  have hj : ContinuousOn (fun y => ‖gradient S T ψ y‖ ^ 2) S := by
    simp_rw [grad_rep]
    exact (continuousTangential hL hp hn hl hs h (ContinuousLinearMap.id ℝ ℝ)).norm.pow 2
  have hk : ContinuousOn (curv S T ν) S := by
    change ContinuousOn (fun y => curv S T ν y) S
    simp_rw [curv_eq,opSq_eq]
    apply continuousOn_finsetSum
    intro j _
    exact (continuousTangential hL hp hn hl hs hl.1.1 _).norm.pow 2
  exact ⟨link_int hc hi,link_int hc (hj.sub (hk.mul hi)),link_int hc hj,link_int hc (hk.mul hi)⟩

private lemma separated (hL : IsLink S T) (hc : IsCompact S)
    (ha : coneArea S = Measure.map (fun p : ℝ × E (m+1) => p.1 • p.2)
      ((radial m).prod (linkArea S)))
    {f : E (m+1) → ℝ} {a b : ℝ → ℝ} {u v : E (m+1) → ℝ}
    (ia : Integrable a (radial m)) (ib : Integrable b (radial m))
    (iu : Integrable u (linkArea S)) (iv : Integrable v (linkArea S))
    (he : ∀ t : ℝ, 0 < t → ∀ y ∈ S, f (t • y) = a t * u y + b t * v y) :
    coneIntegral S f = (∫ r, a r ∂radial m) * linkIntegral S u +
      (∫ r, b r ∂radial m) * linkIntegral S v := by
  have := finiteLink hL hc
  have hi : Integrable (fun p : ℝ × E (m+1) => a p.1 * u p.2 + b p.1 * v p.2)
      ((radial m).prod (linkArea S)) := (ia.mul_prod iu).add (ib.mul_prod iv)
  rw [integrateCone hL hc ha hi he, integral_add (ia.mul_prod iu) (ib.mul_prod iv),
    integral_prod_mul,integral_prod_mul]
  rfl

-- First divide the product inequality by the positive radial mass.
-- Then let the logarithmic cutoff length tend to infinity.
private lemma hardyLimit (hm : 2 ≤ m) (u v w : ℝ)
    (h : ∀ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioi 0) →
      ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 →
      (∀ t : ℝ, 0 < t → t ∉ K → φ t = 0) →
      0 ≤ (∫ r, deriv φ r ^ 2 ∂radial m) * u +
        (∫ r, (φ r / r) ^ 2 ∂radial m) * (v - w)) :
    w ≤ v + (((m : ℝ)-2)/2) ^ 2 * u := by
  let η : ContDiffBump (0 : ℝ) := ⟨1,2,one_pos,one_lt_two⟩
  have he : ContDiff ℝ ∞ (⇑η) := η.contDiff
  have hc := η.hasCompactSupport
  have hn : (⇑η) ≠ 0 := by
    intro e
    have h1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
    rw [e] at h1
    exact zero_ne_one h1
  let a := ((m : ℝ)-2)/2
  let c₀ := (∫ t, deriv (⇑η) t ^ 2) / (∫ t, η t ^ 2)
  have ht : Tendsto (fun L : ℝ => (L ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have ht' : Tendsto (fun L : ℝ => v + (a ^ 2 + (L ^ 2)⁻¹ * c₀) * u) atTop
      (𝓝 (v + a ^ 2 * u)) := by
    simpa using (((ht.mul_const c₀).const_add (a^2)).mul_const u).const_add v
  apply ge_of_tendsto ht'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let φ := cutoff a L η
  obtain ⟨hd,K,hk,hs,h0⟩ := cutoff_data he hc a hL
  have hi := h φ hd K hk hs h0
  have hp : 0 < ∫ r, (φ r / r) ^ 2 ∂radial m := by
    rw [radial_mass hm,show φ = cutoff (((m : ℝ)-2)/2) L η from rfl,cutoffMass m η hL]
    exact mul_pos hL (massPos he hc hn)
  have eq : (∫ r, deriv φ r ^ 2 ∂radial m) / (∫ r, (φ r / r) ^ 2 ∂radial m) =
      a ^ 2 + (L ^ 2)⁻¹ * c₀ := by
    rw [radial_integral,radial_mass hm]
    exact linkCutoffRatio_conditional m hm η he hc hn L hL
  rw [← eq,div_mul_eq_mul_div,add_comm v,← sub_le_iff_le_add,le_div_iff₀ hp]
  linarith only [hi]

theorem linkStability_conditional (variation : coneSecondVariationSpec) : linkStabilitySpec := by
  intro m s C hm h6 hmin hb hn hcone hsm M S
  obtain ⟨T,P,ν,hne,hc,hL,_,hp,hl,hν,_,ha,hgeom,hstable⟩ :=
    variation hm h6 hmin hb hn hcone hsm
  refine ⟨T,ν,hne,hc,hL,hl,fun y hy => (hgeom y hy).1,?_⟩
  intro ψ hψ
  have hs : ∀ y ∈ S, ∀ t : ℝ, 0 < t → Split (T y) (P (t • y)) y := by
    intro y hy t ht
    obtain ⟨_,h₁,h₂,_⟩ := (hgeom y hy).2 t ht
    exact splitOfMetric ht (unit_link hL hy) h₁ h₂
  have hs₁ : ∀ y ∈ S, Split (T y) (P y) y := by
    intro y hy
    simpa using hs y hy 1 one_pos
  obtain ⟨iu,iv,ij,ik⟩ := link_tests hL hc hp hν hl hs₁ (ψ := ψ) hψ
  apply hardyLimit hm
  intro φ hd K hk hsK h0
  have hF := test_smooth hL (ψ := ψ) hψ hd
  have he : ∀ t : ℝ, 0 < t → ∀ y ∈ S, test φ ψ (t • y) = φ t * ψ y := by
    intro t ht y hy
    simp [test,norm_smul,unit_link hL hy,Real.norm_of_nonneg ht.le,inv_smul_smul₀ ht.ne']
  have hK : ∃ B : Set (E (m+1)), IsCompact B ∧ 0 ∉ B ∧
      ∀ x ∈ regularCone S, x ∉ B → test φ ψ x = 0 := by
    refine ⟨(fun p : ℝ × E (m+1) => p.1 • p.2) '' (K ×ˢ S),
      (hk.prod hc).image (by fun_prop),?_,?_⟩
    · rintro ⟨⟨t,y⟩,⟨ht,hy⟩,h⟩
      have ht' : 0 < t := hsK ht
      have h' : ‖t • y‖ = 0 := norm_eq_zero.mpr h
      simp [norm_smul,unit_link hL hy,ht'.ne'] at h'
    · rintro _ ⟨t,ht,y,hy,rfl⟩ h
      rw [he t ht y hy,h0 t ht (fun htK => h ⟨(t,y),⟨htK,hy⟩,rfl⟩),zero_mul]
  have h := hstable (test φ ψ) hK hF
  obtain ⟨ia,ib⟩ := radial_tests (m := m) hd hk hsK h0
  change 0 ≤ coneIntegral S (fun y => ‖gradient (regularCone S) P (test φ ψ) y‖ ^ 2 -
    curv (regularCone S) P ν y * test φ ψ y ^ 2) at h
  rw [separated hL hc ha ia ib iu iv] at h
  · unfold linkIntegral at *
    rw [integral_sub ij ik] at h
    exact h
  · intro t ht y hy
    obtain ⟨_,_,_,hr,hw,_⟩ := (hgeom y hy).2 t ht
    rw [cone_grad hL hy ht (hs y hy t ht) hψ
      ((hd.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)) hF he,
      cone_curv (hs y hy t ht) hr hw,he t ht y hy,div_eq_mul_inv]
    ring

end A056

theorem _root_.«A056».«linkCutoffRatio» : _root_.«A056».«linkCutoffRatioSpec» :=
  @_root_.«A056».«linkCutoffRatio_conditional»
theorem _root_.«A056».«linkStability» : _root_.«A056».«linkStabilitySpec» :=
  @_root_.«A056».«linkStability_conditional» (@_root_.«A056».«coneSecondVariation»)
