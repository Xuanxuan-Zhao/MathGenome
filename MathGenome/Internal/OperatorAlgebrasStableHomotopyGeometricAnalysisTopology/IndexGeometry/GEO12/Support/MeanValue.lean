import MathGenome.Internal.LinearPDE.P201.Elliptic.Caccioppoli
import MathGenome.Internal.LinearPDE.P201.Elliptic.Truncation
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakDirichlet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanValue
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
open Specs.IndexGeometry.GEO12.MeanValue
namespace IndexGeometry.GEO12.Support.MeanValue
variable {d : ℕ}

theorem upper_of_ae {c : E d} {r a : ℝ} {v : E d → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (ball c r), v x ≤ a) : Upper c r v a := by
  refine ⟨h, fun hc x hx => ?_⟩
  have he : (fun y => max (v y) a) =ᵐ[volume.restrict (ball c r)] fun _ => a :=
    h.mono fun y hy => max_eq_right hy
  have e := Measure.eqOn_of_ae_eq he (hc.sup continuousOn_const) continuousOn_const
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) hx
  exact (max_eq_right_iff.mp e)

private theorem absorb_step {C I Q J u b : ℝ}
    (hC : 0 < C) (hi : 0 ≤ I) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hb : 0 < b) (hu : u ≤ C / (b/2)^2 * Real.sqrt J)
    (he : J ≤ Q / (b/2)^4 * I) :
    u ≤ (Q/2 + 128*C^2*I) / b^4 := by
  apply hu.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hj]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  field_simp
  nlinarith [sq_nonneg (Q - 256*C^2*I)]

/-- Interpolation followed by uniform absorption with a shrinking remainder. -/
theorem l1_of_l2 (h : Specs.IndexGeometry.GEO12.MeanValue.l2) :
    Specs.IndexGeometry.GEO12.MeanValue.l1 := by
  intro B hB
  obtain ⟨C,hC,H⟩ := h 2 (.inl rfl) B hB
  refine ⟨4096*C^2, by positivity, ?_⟩
  intro c ρ A ha L hL v hv r R hr hrR hR hi
  have est := H c ρ A ha L hL v hv
  obtain ⟨hn,g,hg,_⟩ := hv
  have hB' : 0 < B := by linarith
  have pos : ∀ᵐ x ∂volume.restrict (ball c 1), 0 ≤ ρ x ∧ 0 ≤ v x ∧ ρ x ≤ B := by
    filter_upwards [ha.2.2, hn] with x hx hy
    exact ⟨le_trans (by positivity) hx.1, hy, hx.2.1⟩
  have sqInt (s : ℝ) (hs : s < 1) :
      IntegrableOn (fun x => ρ x * v x ^ 2) (ball c s) := by
    have sub : ball c s ⊆ ball c 1 := ball_subset_ball hs.le
    apply (hg s hs).1.integrable_sq.bdd_mul (ha.1.mono_measure (Measure.restrict_mono sub le_rfl))
      (c := B)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub pos] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.2
  let I := ∫ x in ball c R, ρ x * v x
  have nn : 0 ≤ᵐ[volume.restrict (ball c R)] (fun x => ρ x * v x) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hR) pos] with x hx
    exact mul_nonneg hx.1 hx.2.1
  have hI : 0 ≤ I := setIntegral_nonneg_of_ae_restrict nn
  let T := (R+r)/2
  let U := (R+T)/2
  have ht : r < T := by unfold T; linarith
  have ht' : T < R := by unfold T; linarith
  have tu : T < U := by unfold U; linarith
  have u1 : U < 1 := by unfold U; linarith
  let M := C / (U-T)^2 * Real.sqrt (∫ x in ball c U, ρ x * v x ^ 2)
  have hm : 0 ≤ M := by unfold M; positivity
  have base : ∀ᵐ x ∂volume.restrict (ball c T), v x ≤ M :=
    (est T U (by linarith) tu u1.le (sqInt U u1)).1
  let Q (n : ℕ) := (1/2:ℝ)^n * M + 256*C^2*I
  have qp (n : ℕ) : 0 ≤ Q n := by unfold Q; positivity
  have iter (n : ℕ) (s : ℝ) (hs : 0 < s) (hst : s < T) :
      ∀ᵐ x ∂volume.restrict (ball c s), v x ≤ Q n / (T-s)^4 := by
    induction n generalizing s with
    | zero =>
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hst.le) base] with x hx
      apply hx.trans
      apply (le_div_iff₀ (by positivity : 0 < (T-s)^4)).2
      have hpow : (T-s)^4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact (mul_le_of_le_one_right hm hpow).trans (by simp [Q]; positivity)
    | succ n ih =>
      let t := (s+T)/2
      have st : s < t := by unfold t; linarith
      have tt : t < T := by unfold t; linarith
      have tr : t < R := tt.trans ht'
      have t1 := tr.trans_le hR
      have sub : ball c t ⊆ ball c R := ball_subset_ball tr.le
      let J := ∫ x in ball c t, ρ x * v x ^ 2
      have pp := ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (x := c) t1.le) pos
      have hj : 0 ≤ J := by
        apply setIntegral_nonneg_of_ae_restrict
        filter_upwards [pp] with x hx
        exact mul_nonneg hx.1 (sq_nonneg _)
      have he : J ≤ Q n / (T-t)^4 * I := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hi nn (Eventually.of_forall sub)) (by have := qp n; positivity))
        rw [← integral_const_mul]
        apply integral_mono_ae (sqInt t t1) ((hi.mono_set sub).const_mul _)
        filter_upwards [pp, ih t (by linarith) tt] with x hx hy
        change ρ x * v x ^ 2 ≤ _ * (ρ x * v x)
        rw [sq, ← mul_assoc, mul_comm _ (v x)]
        exact mul_le_mul_of_nonneg_right hy (mul_nonneg hx.1 hx.2.1)
      filter_upwards [(est s t hs st t1.le (sqInt t t1)).1] with x hx
      rw [show t-s = (T-s)/2 by unfold t; ring] at hx
      rw [show T-t = (T-s)/2 by unfold t; ring] at he
      rw [show Q (n+1) = Q n/2 + 128*C^2*I by unfold Q; rw [pow_succ]; ring]
      exact absorb_step hC hI (qp n) hj (by linarith) hx he
  apply upper_of_ae
  filter_upwards [ae_all_iff.mpr (fun n => iter n r hr ht)] with x hx
  have lim := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const M).add_const
      (256*C^2*I)).div_const ((T-r)^4)
  apply (ge_of_tendsto lim (Eventually.of_forall hx)).trans
  change (0 * M + 256*C^2*I) / (T-r)^4 ≤ 4096*C^2 / (R-r)^4 * I
  rw [show T-r = (R-r)/2 by unfold T; ring]
  exact le_of_eq (by field_simp; ring)

def moment (ρ v : E d → ℝ) (p : ℕ) (x : E d) := ρ x * v x ^ p

/-- The single Sobolev and energy step needed for the iteration. -/
def Doubling (c : E d) (ρ v : E d → ℝ) (K : ℝ) : Prop :=
  ∀ (p : ℕ), 2 ≤ p → Even p → ∀ s t : ℝ, 0 < s → s < t → t ≤ 1 →
    IntegrableOn (moment ρ v p) (ball c t) →
    IntegrableOn (moment ρ v (p*2)) (ball c s) ∧
      (∫ x in ball c s, moment ρ v (p*2) x) ≤
        (K*p/(t-s))^4 * (∫ x in ball c t, moment ρ v p x)^2

private theorem moment_limit {c : E d} {ρ v : E d → ℝ} {r D W b : ℝ}
    (hd : 0 < D) (hw : 0 < W) (hb : 0 < b)
    (hp : ∀ᵐ x ∂volume.restrict (ball c r), b ≤ ρ x ∧ 0 ≤ v x)
    (h : ∀ n : ℕ, ∃ p : ℕ, IntegrableOn (moment ρ v p) (ball c r) ∧
      (D * 4^n)^4 * (∫ x in ball c r, moment ρ v p x) ≤ W^p) :
    ∀ᵐ x ∂volume.restrict (ball c r), v x ≤ W := by
  let μ := volume.restrict (ball c r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let S := {x | W ≤ v x ∧ b ≤ ρ x}
  have aux (n : ℕ) : (D * 4^n)^4 * (b * μ.real S) ≤ 1 := by
    obtain ⟨p,hi,he⟩ := h n
    have hn : 0 ≤ᵐ[μ] moment ρ v p := by
      filter_upwards [hp] with x hx
      exact mul_nonneg (hb.le.trans hx.1) (pow_nonneg hx.2 _)
    have hm : μ.real S ≤ μ.real {x | b * W^p ≤ moment ρ v p x} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      exact mul_le_mul hx.2 (pow_le_pow_left₀ hw.le hx.1 _) (by positivity) (hb.le.trans hx.2)
    apply le_of_mul_le_mul_right _ (pow_pos hw p)
    rw [one_mul]
    calc
      _ = (D*4^n)^4 * (b*W^p * μ.real S) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hm (by positivity)).trans
          (mul_meas_ge_le_integral_of_nonneg hn hi _)) (by positivity)).trans he
  have hz : μ S = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    by_contra hne
    have hpos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have ht := (tendsto_pow_atTop (n := 4) (by decide)).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).const_mul_atTop hd)
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop (1/(b*μ.real S)))).exists
    exact (aux n).not_gt ((div_lt_iff₀ (mul_pos hb hpos)).mp hn)
  have hs : ∀ᵐ x ∂μ, x ∉ S := ae_iff.mpr (by simpa using hz)
  filter_upwards [hs,hp] with x hx hy
  exact le_of_not_gt fun hgt => hx ⟨hgt.le,hy.1⟩

private theorem combine {a I J W : ℝ} {p : ℕ} (ha : 0 < a) (hi : 0 ≤ I)
    (h : a^4 * I ≤ W^p) (hj : J ≤ (a/4)^4 * I^2) :
    (a*4)^4 * J ≤ W^(p*2) := by
  rw [pow_mul]
  calc
    _ ≤ (a*4)^4 * ((a/4)^4 * I^2) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (a^4 * I)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h _

/-- With p = 2·2ⁿ and gap (R-r)/2ⁿ⁺¹ the slack in the moment
bound absorbs the next cost exactly. -/
theorem iterate {c : E d} {ρ v : E d → ℝ} {r R K b : ℝ}
    (hk : 0 < K) (hb : 0 < b) (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hp : ∀ᵐ x ∂volume.restrict (ball c R), b ≤ ρ x ∧ 0 ≤ v x)
    (hi : IntegrableOn (moment ρ v 2) (ball c R)) (h : Doubling c ρ v K) :
    Upper c r v ((16*K)^2 / (R-r)^2 * Real.sqrt (∫ x in ball c R, moment ρ v 2 x)) := by
  let I (s : ℝ) (p : ℕ) := ∫ x in ball c s, moment ρ v p x
  have nn (s : ℝ) (hs : s ≤ R) (p : ℕ) : 0 ≤ᵐ[volume.restrict (ball c s)] moment ρ v p := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hs) hp] with x hx
    exact mul_nonneg (hb.le.trans hx.1) (pow_nonneg hx.2 _)
  have hi0 : 0 ≤ I R 2 := setIntegral_nonneg_of_ae_restrict (nn R le_rfl 2)
  apply upper_of_ae
  rcases hi0.eq_or_lt with hz|hpos
  · have he := (integral_eq_zero_iff_of_nonneg_ae (nn R le_rfl 2) hi).mp hz.symm
    apply ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR.le)
    filter_upwards [he,hp] with x hx hy
    change ρ x * v x ^ 2 = 0 at hx
    have hv := (mul_eq_zero.mp hx).resolve_left (hb.trans_le hy.1).ne'
    rw [sq_eq_zero_iff.mp hv]
    positivity
  let D := 16*K/(R-r)
  let W := D^2 * Real.sqrt (I R 2)
  have hd : 0 < D := by unfold D; positivity
  have hw : 0 < W := by unfold W; positivity
  rw [← div_pow]
  apply moment_limit hd hw hb (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR.le) hp)
  let t (n : ℕ) := r + (R-r)/2^n
  let p (n : ℕ) := 2*2^n
  have tr (n : ℕ) : r < t n := lt_add_of_pos_right _ (by positivity)
  have gap (n : ℕ) : t n - t (n+1) = (R-r)/2^(n+1) := by
    unfold t
    rw [pow_succ]
    field_simp
    ring
  have dec (n : ℕ) : t (n+1) < t n := sub_pos.mp (by rw [gap]; positivity)
  have t0 : t 0 = R := by simp [t]
  have le (n : ℕ) : t n ≤ R := t0 ▸ (antitone_nat_of_succ_le (fun i => (dec i).le) (Nat.zero_le n))
  have bound (n : ℕ) : IntegrableOn (moment ρ v (p n)) (ball c (t n)) ∧
      (D*4^n)^4 * I (t n) (p n) ≤ W^(p n) := by
    induction n with
    | zero =>
      rw [t0, show p 0 = 2 by rfl, pow_zero, mul_one]
      refine ⟨hi, le_of_eq ?_⟩
      unfold W
      rw [mul_pow, Real.sq_sqrt hi0]
      ring
    | succ n ih =>
      have pe : Even (p n) := even_two.mul_right _
      have pl : 2 ≤ p n := Nat.le_mul_of_pos_right _ (by positivity)
      obtain ⟨hint,he⟩ := h (p n) pl pe _ _ (hr.trans (tr (n+1))) (dec n)
        ((le n).trans hR) ih.1
      rw [show p (n+1) = p n * 2 by unfold p; rw [pow_succ, mul_assoc],
        pow_succ (4:ℝ) n, ← mul_assoc]
      refine ⟨hint, combine (by positivity) (setIntegral_nonneg_of_ae_restrict (nn _ (le n) _))
        ih.2 ?_⟩
      have coef : K*(p n : ℝ)/(t n - t (n+1)) = D * 4^n / 4 := by
        rw [gap]
        unfold p D
        push_cast
        rw [pow_succ, show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
        field_simp
        ring
      rw [coef] at he
      exact he
  intro n
  have sub : ball c r ⊆ ball c (t n) := ball_subset_ball (tr n).le
  obtain ⟨hint,he⟩ := bound n
  exact ⟨p n, hint.mono_set sub, (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hint (nn _ (le n) _) (Eventually.of_forall sub))
    (by positivity)).trans he⟩

theorem l2_of_doubling
    (step : ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ B : ℝ, 1 ≤ B → ∃ K : ℝ, 0 < K ∧
      ∀ (c : E d) ρ A, Bounds c B ρ A → ∀ L, L ≤ B → ∀ v, Subsolution c L ρ A v →
        Doubling c ρ v K) : Specs.IndexGeometry.GEO12.MeanValue.l2 := by
  intro d hd B hb
  obtain ⟨K,hk,h⟩ := step d hd B hb
  refine ⟨(16*K)^2, by positivity, ?_⟩
  intro c ρ A ha L hl v hv r R hr hrR hR hi
  have hp : 0 < B := by linarith
  refine iterate hk (inv_pos.mpr hp) hr hrR hR ?_ hi (h c ρ A ha L hl v hv)
  apply ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hR)
  filter_upwards [ha.2.2,hv.1] with x hx hy
  exact ⟨hx.1,hy⟩

private theorem fatou_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ x, ∀ᶠ n in atTop, f n x = g x)
    (h : ∀ n, Integrable (f n) μ ∧ 0 ≤ᵐ[μ] f n ∧ (∫ x, f n x ∂μ) ≤ C) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ C := by
  have ht' : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
    Eventually.of_forall fun x => tendsto_const_nhds.congr' ((ht x).mono fun _ h => h.symm)
  have hm := fun n => (h n).1.aestronglyMeasurable
  have hi : (∫⁻ x, ‖g x‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    have he : (fun x => ‖g x‖ₑ) =ᵐ[μ] fun x => liminf (fun n => ‖f n x‖ₑ) atTop :=
      ht'.mono fun x hx => hx.enorm.liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n => (hm n).aemeasurable.enorm)).trans ?_
    refine liminf_le_of_le (h := ?_)
    intro a ha
    obtain ⟨n,hn⟩ := ha.exists
    apply hn.trans
    rw [← ofReal_integral_norm_eq_lintegral_enorm (h n).1]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (h n).2.2
    filter_upwards [(h n).2.1] with x hx
    exact Real.norm_of_nonneg hx
  have hg : Integrable g μ := ⟨aestronglyMeasurable_of_tendsto_ae _ hm ht',
    hi.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hg, (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [← ofReal_integral_norm_eq_lintegral_enorm hg] at hi
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp hi

/-- Fourth moments with a capped multiplier suffice, without prior local boundedness. -/
def clipped (v : E d → ℝ) (k N : ℕ) (x : E d) := v x * min (v x) (N:ℝ) ^ k

theorem doubling_of_clipped {c : E d} {ρ v : E d → ℝ} {K : ℝ}
    (hρ : ∀ᵐ x ∂volume.restrict (ball c 1), 0 ≤ ρ x)
    (step : ∀ k N : ℕ, ∀ s t : ℝ, 0 < s → s < t → t ≤ 1 →
      let p := (k+1)*2
      IntegrableOn (moment ρ v p) (ball c t) →
      IntegrableOn (moment ρ (clipped v k N) 4) (ball c s) ∧
      (∫ x in ball c s, moment ρ (clipped v k N) 4 x) ≤
        (K*p/(t-s))^4 * (∫ x in ball c t, moment ρ v p x)^2) :
    Doubling c ρ v K := by
  intro p h2 he s t hs hst ht hi
  obtain ⟨m,hm⟩ := he
  obtain _|k := m
  · omega
  have hp : p = (k+1)*2 := by omega
  rw [hp] at hi ⊢
  refine fatou_bound (f := fun N => moment ρ (clipped v k N) 4) (by positivity) ?_ ?_
  · intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (v x))] with n hn
    unfold moment clipped
    rw [min_eq_left hn, ← pow_succ', ← pow_mul, show (k+1)*4 = (k+1)*2*2 by omega]
  · intro n
    obtain ⟨hint,hbound⟩ := step k n s t hs hst ht hi
    refine ⟨hint, ?_, hbound⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (hst.le.trans ht)) hρ] with x hx
    exact mul_nonneg hx (by positivity)

open scoped InnerProductSpace

/-- Pointwise absorption for the gradients of η v min(v,N)^k and
η² v min(v,N)^(2k). Here a = η, y = ∇η, z = v, ξ = ∇v,
w = min(v,N)^k and j is k below the cap and zero above it. -/
theorem clipped_energy (A : E d →L[ℝ] E d) (B p a z w j : ℝ) (ξ y : E d)
    (hb : 0 < B) (ha : ‖A‖ ≤ B) (hell : B⁻¹ * ‖ξ‖^2 ≤ ⟪A ξ, ξ⟫_ℝ)
    (hj : 0 ≤ j) (hp : 2*(1+j) ≤ p) :
    ‖(a*w*(1+j)) • ξ + (z*w) • y‖^2 ≤
      p^2 * ((1+4*B^4) * (‖y‖^2 * (z*w)^2) +
        2*B * ⟪A ξ, (a^2*w^2*(1+2*j)) • ξ + (2*a*z*w^2) • y⟫_ℝ) := by
  have hnorm := (A.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg ξ))
  have cross : |2*a*z*⟪A ξ,y⟫_ℝ| ≤ 2*|a| * |z| * (B*‖ξ‖*‖y‖) := by
    simp only [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) (by positivity)
  have hy := sq_nonneg (|a| * ‖ξ‖ - 2*B^2*|z| * ‖y‖)
  rw [sub_sq] at hy
  simp only [mul_pow, sq_abs] at hy
  have hy' : -(a^2*‖ξ‖^2 + 4*B^4*z^2*‖y‖^2) ≤ 2*B*(2*a*z*⟪A ξ,y⟫_ℝ) := by
    have hc := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans cross) (show 0 ≤ 2*B by positivity)
    linarith
  have ell : ‖ξ‖^2 ≤ B * ((1+2*j) * ⟪A ξ,ξ⟫_ℝ) := by
    rw [← div_eq_inv_mul] at hell
    have hi := (div_le_iff₀ hb).mp hell
    have hn := (div_nonneg (sq_nonneg _) hb.le).trans hell
    nlinarith [mul_nonneg (mul_nonneg hb.le hj) hn]
  have bound : a^2*‖ξ‖^2 ≤ 4*B^4*z^2*‖y‖^2 +
      2*B*(a^2*(1+2*j)*⟪A ξ,ξ⟫_ℝ + 2*a*z*⟪A ξ,y⟫_ℝ) := by
    linarith [mul_le_mul_of_nonneg_left ell (sq_nonneg a)]
  have aux : a^2*w^2*‖ξ‖^2 + (z*w)^2*‖y‖^2 ≤
      (1+4*B^4) * (‖y‖^2 * (z*w)^2) +
        2*B * ⟪A ξ, (a^2*w^2*(1+2*j)) • ξ + (2*a*z*w^2) • y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left bound (sq_nonneg w)]
  apply le_trans _ (mul_le_mul_of_nonneg_left aux (sq_nonneg p))
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have sum := sq_nonneg (|a*w*(1+j)| * ‖ξ‖ - |z*w| * ‖y‖)
  rw [sub_sq] at sum
  rw [add_sq]
  simp only [mul_pow, sq_abs] at sum ⊢
  have h1 : 2*(1+j)^2 ≤ p^2 := by nlinarith [sq_nonneg (1+j)]
  have h2 : 2 ≤ p^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ a^2*w^2*‖ξ‖^2 by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ z^2*w^2*‖y‖^2 by positivity)]

def cost (B D : ℝ) := (1+4*B^4)*D^2*B + 2*B^2

/-- Integration of the clipped energy inequality and the final squaring
in the Sobolev step. Q is the tested flux and F the squared gradient. -/
theorem energy_to_fourth {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F Q m : X → ℝ} {B D δ p S J : ℝ} (hb : 0 < B) (hs : 0 < S)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hi : Integrable m μ) (hn : 0 ≤ᵐ[μ] m)
    (hf : Integrable F μ) (hnf : 0 ≤ᵐ[μ] F) (hq : Integrable Q μ)
    (hpoint : ∀ᵐ x ∂μ, F x ≤ p^2 * ((1+4*B^4) * ((D/δ)^2 * (B*m x)) + 2*B*Q x))
    (hw : (∫ x, Q x ∂μ) ≤ B * ∫ x, m x ∂μ)
    (hsob : J ≤ (S * ∫ x, F x ∂μ)^2) :
    J ≤ (Real.sqrt (S * cost B D)*p/δ)^4 * (∫ x, m x ∂μ)^2 := by
  let I := ∫ x, m x ∂μ
  have hI : 0 ≤ I := integral_nonneg_of_ae hn
  have hc : 0 ≤ cost B D := by unfold cost; positivity
  have he := integral_mono_ae hf
    ((((hi.const_mul B).const_mul ((D/δ)^2)).const_mul (1+4*B^4) |>.add
      (hq.const_mul (2*B))).const_mul (p^2)) hpoint
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_add
    (((hi.const_mul B).const_mul ((D/δ)^2)).const_mul (1+4*B^4)) (hq.const_mul (2*B))] at he
  simp only [integral_const_mul] at he
  have hg : (∫ x, F x ∂μ) ≤ p^2 * (cost B D / δ^2 * I) := by
    apply he.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hδ : B * I ≤ B * I / δ^2 :=
      (le_div_iff₀ (by positivity)).mpr
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd'))
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hw.trans hδ)
      (show 0 ≤ 2*B by positivity))).trans ?_
    unfold cost I
    exact le_of_eq (by ring)
  refine hsob.trans ((pow_le_pow_left₀ (mul_nonneg hs.le (integral_nonneg_of_ae hnf))
    (mul_le_mul_of_nonneg_left hg hs.le) 2).trans ?_)
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, div_pow, mul_pow (Real.sqrt _) p,
    Real.sq_sqrt (mul_nonneg hs.le hc)]
  unfold I
  exact le_of_eq (by ring)

def slope (k N : ℕ) (z : ℝ) : ℝ := if z < N then k else 0

def energy (v η : E d → ℝ) (g : E d → E d) (k N : ℕ) (x : E d) :=
  let w := min (v x) (N : ℝ) ^ k
  ‖(η x*w*(1+slope k N (v x))) • g x + (v x*w) • gradient η x‖^2

def flux (v η : E d → ℝ) (g : E d → E d) (A : E d → E d →L[ℝ] E d)
    (k N : ℕ) (x : E d) :=
  let w := min (v x) (N : ℝ) ^ k
  ⟪A x (g x), (η x^2*w^2*(1+2*slope k N (v x))) • g x +
      (2*η x*v x*w^2) • gradient η x⟫_ℝ

/-- Remaining local analytic step, stated separately from the iteration.
Use a cutoff equal to one on the s-ball and supported inside the t-ball.
The last two bounds are respectively the weak test with η² v min(v,N)^(2k)
and the zero-boundary Sobolev inequality for η v min(v,N)^k. -/
def ClippedTesting : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 4 → ∀ B : ℝ, 1 ≤ B → ∃ D S : ℝ, 0 < D ∧ 0 < S ∧
    ∀ (c : E d) ρ A, Bounds c B ρ A → ∀ L, L ≤ B → ∀ v, Subsolution c L ρ A v →
    ∀ k N : ℕ, ∀ s t : ℝ, 0 < s → s < t → t ≤ 1 →
    let m := moment ρ v ((k+1)*2)
    let out := moment ρ (clipped v k N) 4
    IntegrableOn m (ball c t) → ∃ (η : E d → ℝ) (g : E d → E d),
      (∀ x, ‖gradient η x‖ ≤ D/(t-s)) ∧
      IntegrableOn (energy v η g k N) (ball c t) ∧
      IntegrableOn (flux v η g A k N) (ball c t) ∧
      IntegrableOn out (ball c s) ∧
      (∫ x in ball c t, flux v η g A k N x) ≤ B * (∫ x in ball c t, m x) ∧
      (∫ x in ball c s, out x) ≤ (S * ∫ x in ball c t, energy v η g k N x)^2

theorem l2_of_testing (testing : ClippedTesting) : Specs.IndexGeometry.GEO12.MeanValue.l2 := by
  apply l2_of_doubling
  intro d hd B hb
  have hb' : 0 < B := by linarith
  obtain ⟨D,S,hD,hS,H⟩ := testing d hd B hb
  refine ⟨Real.sqrt (S*cost B D), by unfold cost; positivity, ?_⟩
  intro c ρ A ha L hl v hv
  apply doubling_of_clipped
  · filter_upwards [ha.2.2] with x hx
    exact (inv_pos.mpr hb').le.trans hx.1
  intro k N s t hs hst ht p hi
  obtain ⟨η,g,hη,hf,hq,ho,hw,hsob⟩ := H c ρ A ha L hl v hv k N s t hs hst ht hi
  have sub : ball c t ⊆ ball c 1 := ball_subset_ball ht
  have coeff := ae_restrict_of_ae_restrict_of_subset sub ha.2.2
  have nn := ae_restrict_of_ae_restrict_of_subset sub hv.1
  refine ⟨ho, energy_to_fourth hb' hS (sub_pos.mpr hst) (by linarith) hi ?_ hf
    (Eventually.of_forall fun x => sq_nonneg _) hq ?_ hw hsob⟩
  · filter_upwards [coeff,nn] with x hx hy
    exact mul_nonneg ((inv_pos.mpr hb').le.trans hx.1) (pow_nonneg hy _)
  · filter_upwards [coeff,nn] with x hx hy
    let w := min (v x) (N : ℝ) ^ k
    have hpow : (v x*w)^2 ≤ B * moment ρ v p x := by
      have hw' : 0 ≤ w := pow_nonneg (le_min hy (Nat.cast_nonneg N)) _
      have hw'' : w ≤ v x ^ k :=
        pow_le_pow_left₀ (le_min hy (Nat.cast_nonneg N)) (min_le_left _ _) _
      have hρ : 1 ≤ B * ρ x := by
        rw [mul_comm, ← div_le_iff₀ hb', one_div]
        exact hx.1
      calc
        _ ≤ (v x * v x ^ k)^2 := pow_le_pow_left₀ (mul_nonneg hy hw')
          (mul_le_mul_of_nonneg_left hw'' hy) _
        _ = v x ^ p := by unfold p; rw [← pow_succ', pow_mul]
        _ ≤ (B * ρ x) * v x ^ p := le_mul_of_one_le_left (pow_nonneg hy _) hρ
        _ = _ := mul_assoc _ _ _
    have hj : 0 ≤ slope k N (v x) := by unfold slope; split <;> positivity
    have hp : 2*(1+slope k N (v x)) ≤ (p:ℝ) := by
      unfold p slope
      push_cast
      split <;> linarith [(Nat.cast_nonneg (α := ℝ) k)]
    apply (clipped_energy (A x) B p (η x) (v x) w _ (g x) (gradient η x)
      hb' hx.2.2.1 (hx.2.2.2 _) hj hp).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hη x) 2) hpow (sq_nonneg _) (sq_nonneg _)) (by positivity)) le_rfl) (sq_nonneg _)


open scoped ContDiff NNReal

private theorem transition_lip : ∃ K : ℝ≥0, LipschitzWith K Real.smoothTransition := by
  obtain ⟨K,hK⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (0:ℝ) 1) isCompact_Icc
  refine ⟨K, lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  let P := projIcc (0:ℝ) 1 zero_le_one
  have he : dist (P x : ℝ) (P y : ℝ) ≤ dist x y := by
    change dist (P x) (P y) ≤ dist x y
    simpa using (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul x y
  have := (hK.dist_le_mul _ (P x).property _ (P y).property).trans
    (mul_le_mul_of_nonneg_left he K.coe_nonneg)
  simpa [P] using this

/-- One radial cutoff family for both dimensions. Its support stays strictly
inside the outer open ball, even when the outer radius is one. -/
theorem cutoffs : ∃ D : ℝ, 0 < D ∧ ∀ (c : E d) (s t : ℝ), 0 < s → s < t →
    ∃ η : E d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ ball c t ∧
    (∀ x, η x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ ball c s, η x = 1) ∧
    ∀ x, ‖gradient η x‖ ≤ D/(t-s) := by
  obtain ⟨K,hK⟩ := transition_lip
  refine ⟨2*K+1, by positivity, ?_⟩
  intro c s t hs hst
  let u := (s+t)/2
  have su : s < u := by unfold u; linarith
  have ut : u < t := by unfold u; linarith
  let f (x : E d) := (u - ‖x-c‖)/(u-s)
  let η (x : E d) := Real.smoothTransition (f x)
  have h1 (x) (hx : x ∈ ball c s) : η x = 1 := by
    rw [mem_ball, dist_eq_norm] at hx
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ (sub_pos.mpr su)).mpr (by linarith)
  have hsup : Function.support η ⊆ closedBall c u := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    by_contra! hn
    exact hx (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) (sub_nonneg.mpr su.le)))
  refine ⟨η, ?_, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsup,
    (closure_minimal hsup isClosed_closedBall).trans (closedBall_subset_ball ut),
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h1, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = c
    · subst x
      apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds c hs] with y hy
      exact h1 y hy
    · have hn : ContDiffAt ℝ ∞ (fun y => ‖y-c‖) x :=
        (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
      exact Real.smoothTransition.contDiffAt.comp x ((contDiffAt_const.sub hn).div_const _)
  · have lip : LipschitzWith (⟨(K:ℝ)/(u-s), by positivity⟩ : ℝ≥0) η := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      apply (hK.dist_le_mul (f x) (f y)).trans
      change _ ≤ K.val / (u-s) * dist x y
      rw [Real.dist_eq]
      unfold f
      rw [← sub_div, abs_div, abs_of_pos (sub_pos.mpr su),
        show u - ‖x-c‖ - (u - ‖y-c‖) = ‖y-c‖ - ‖x-c‖ by ring]
      have h := abs_norm_sub_norm_le (y-c) (x-c)
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm y x, dist_comm y x] at h
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h K.coe_nonneg)
        (sub_nonneg.mpr su.le)
    intro x
    unfold gradient
    rw [LinearIsometryEquiv.norm_map]
    apply (norm_fderiv_le_of_lipschitz ℝ lip).trans
    change (K:ℝ)/(u-s) ≤ _
    rw [div_le_div_iff₀ (sub_pos.mpr su) (sub_pos.mpr hst)]
    unfold u
    linarith

open scoped ENNReal

theorem smooth_sobolev (hd : d = 2 ∨ d = 4) :
    ∃ C : ℝ≥0, ∀ (c : E d) (u : E d → ℝ), Test c u →
      eLpNorm u 4 volume ≤ C * eLpNorm (gradient u) 2 volume := by
  obtain ⟨p,hp,hp2,he⟩ : ∃ p : ℝ≥0, 1 ≤ p ∧ p ≤ 2 ∧
      ((4:ℝ≥0):ℝ)⁻¹ = (p:ℝ)⁻¹ - (Module.finrank ℝ (E d):ℝ)⁻¹ := by
    simp only [E, finrank_euclideanSpace_fin]
    rcases hd with rfl|rfl
    · refine ⟨4/3, ?_⟩
      norm_num
      constructor <;> rw [← NNReal.coe_le_coe] <;> norm_num
    · exact ⟨2, by norm_num⟩
  have hdim : 0 < Module.finrank ℝ (E d) := by
    simp only [E, finrank_euclideanSpace_fin]
    omega
  have : Nontrivial (E d) := Module.finrank_pos_iff.mp hdim
  let V := volume (ball (0 : E d) 1)
  let a := 1 / (p:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal
  have ha : 0 ≤ a := by
    unfold a; apply sub_nonneg.mpr; norm_num only [ENNReal.coe_toReal, ENNReal.toReal_ofNat]
    exact one_div_le_one_div_of_le (by exact_mod_cast (show (0:ℝ≥0) < p by positivity))
      (by exact_mod_cast hp2)
  have hv : V^a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha measure_ball_lt_top.ne
  let C := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (E d)) p
  refine ⟨C * (V^a).toNNReal, ?_⟩
  intro c u hu
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq volume
    (hu.1.of_le (by simp) : ContDiff ℝ 1 u) hu.2.1 hp hdim he
  have hf := hu.1.continuous_fderiv (by simp)
  have hg : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp hf
  have heq : eLpNorm (gradient u) 2 volume = eLpNorm (fderiv ℝ u) 2 volume :=
    eLpNorm_congr_norm_ae hg.aestronglyMeasurable hf.aestronglyMeasurable
      (Eventually.of_forall fun x => LinearIsometryEquiv.norm_map _ _)
  have hm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (p:ℝ≥0∞) ≤ 2 by exact_mod_cast hp2)
    (hf.aestronglyMeasurable (μ := volume.restrict (ball c 1)))
  have sub := (support_fderiv_subset ℝ (f := u)).trans hu.2.2
  rw [eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable sub,
    eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable sub,
    Measure.restrict_apply_univ, Measure.addHaar_ball volume c zero_le_one,
    one_pow, ENNReal.ofReal_one, one_mul] at hm
  rw [heq, ENNReal.coe_mul, ENNReal.coe_toNNReal hv, mul_assoc, mul_comm (V^a)]
  norm_num at hs
  exact hs.trans (mul_le_mul_right hm _)
set_option maxHeartbeats 650000 in

/-- The zero boundary L⁴ inequality in the form used with test approximations.
The approximating gradients and values only have to converge in L² on the
open domain. -/
theorem sobolev_limit (hd : d = 2 ∨ d = 4) :
    ∃ C : ℝ≥0, ∀ (c : E d) (U : Set (E d)) (v : E d → ℝ) (g : E d → E d)
      (φ : ℕ → E d → ℝ), (∀ n, Test c (φ n) ∧ tsupport (φ n) ⊆ U) →
      let μ := volume.restrict U
      Tendsto (fun n => eLpNorm (φ n - v) 2 μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (gradient (φ n) - g) 2 μ) atTop (𝓝 0) →
      eLpNorm v 4 μ ≤ C * eLpNorm g 2 μ := by
  obtain ⟨C,hC⟩ := smooth_sobolev hd
  refine ⟨C, ?_⟩
  intro c U v g φ hφ μ hv hg
  have hlim := ENNReal.Tendsto.const_mul (a := (C:ℝ≥0∞))
    (hg.add_const (eLpNorm g 2 μ)) (.inr ENNReal.coe_ne_top)
  rw [zero_add] at hlim
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  refine eLpNorm_le_of_tendstoInMeasure (f := φ) ?_ (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2:ℝ≥0∞) ≠ 0) hv) (fun n => (hφ n).1.1.continuous.aestronglyMeasurable)
  filter_upwards [hlim.eventually (gt_mem_nhds hb)] with n hn
  have hh : Continuous (gradient (φ n)) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      ((hφ n).1.1.continuous_fderiv (by simp))
  have sub : Function.support (gradient (φ n)) ⊆ U := by
    intro x hx
    apply (hφ n).2
    apply support_fderiv_subset ℝ (f := φ n)
    intro he
    apply hx
    change fderiv ℝ (φ n) x = 0 at he
    simp [gradient,he]
  have he := hC c (φ n) (hφ n).1
  rw [← eLpNorm_restrict_eq_of_support_subset hh.aestronglyMeasurable sub] at he
  refine (eLpNorm_mono_measure (φ n) (Measure.restrict_le_self (s := U) (μ := volume))).trans (he.trans ?_)
  apply le_trans _ (le_of_lt hn)
  refine mul_le_mul_right ?_ (C:ℝ≥0∞)
  simpa only [sub_add_cancel] using eLpNorm_add_le
    (f := gradient (φ n) - g) (g := g) (μ := μ) (by norm_num : (1:ℝ≥0∞) ≤ 2)

end IndexGeometry.GEO12.Support.MeanValue
end

noncomputable section
open MeasureTheory Metric Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ENNReal
open Specs.IndexGeometry.GEO12.MeanValue
namespace IndexGeometry.GEO12.Support.MeanValue
open P102.U4 P201.Caccioppoli
open P201Specs (Domain domainMeasure hToW hUnderlying hGradient hFirstDerivative H H10)
variable {d : ℕ}
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem grad_eq (f : E d → ℝ) : gradient f = P201Specs.gradient f := by
  funext x
  apply PiLp.ext
  intro j
  change gradient f x j = fderiv ℝ f x (coordinateVector d j)
  rw [← inner_gradient_left, coordinateVector, EuclideanSpace.inner_basisFun_real]

def Rep (U : Domain d) (v : E d → ℝ) (g : E d → E d) : Prop :=
  ∃ w : Sobolev ℝ U 1 2, sobolevUnderlying w =ᵐ[domainMeasure U] v ∧
    ∀ j : Fin d, firstWeakDerivative w j =ᵐ[domainMeasure U] fun x => g x j

variable {U : Domain d} {v : E d → ℝ} {g : E d → E d}

theorem rep_of_weak {c : E d} (hu : (U : Set (E d)) ⊆ ball c 1)
    (hv : MemLp v 2 (domainMeasure U)) (hg : MemLp g 2 (domainMeasure U))
    (hw : ∀ φ, Test c φ → ∀ ξ : E d, (∫ x in ball c 1, φ x * ⟪g x, ξ⟫_ℝ) =
        -(∫ x in ball c 1, v x * ⟪gradient φ x, ξ⟫_ℝ)) : Rep U v g := by
  let u := hv.toLp v
  let q := fun j => (hg.eval_piLp j).toLp (fun x => g x j)
  have eqn (j : Fin d) : distributionPartial {j} (regularDistribution U u) =
      regularDistribution U (q j) := by
    apply (ACL.weak_iff_test_identity j (domainLp_locallyIntegrable U 2 u)
      (domainLp_locallyIntegrable U 2 (q j))).mpr
    intro φ
    have e := hw φ ⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hu⟩ (coordinateVector d j)
    have eq (f : E d → ℝ) (hf : ∀ x, x ∉ (U : Set (E d)) → f x = 0) :
        (∫ x in ball c 1, f x) = ∫ x in U, f x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hf x (fun h => hx (hu h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero hf]
    rw [eq _ (fun x hx => by rw [image_eq_zero_of_notMem_tsupport
      (fun h => hx (φ.tsupport_subset h)), zero_mul]),
      eq _ (fun x hx => by rw [grad_eq, show P201Specs.gradient φ x = 0 from gradient_zero_on_compl φ hx, inner_zero_left, mul_zero])] at e
    have aux (ψ : TestSpace ℝ U) (z : E d → ℝ) :
        (∫ x, ψ x * z x) = ∫ x in U, ψ x * z x := by
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx (ψ.tsupport_subset h)), zero_mul])).symm
    rw [aux, aux]
    refine Eq.trans ?_ (e.trans ?_)
    · apply integral_congr_ae
      filter_upwards [(hg.eval_piLp j).coeFn_toLp] with x hx
      rw [coordinateVector, EuclideanSpace.inner_basisFun_real]
      exact congrArg (φ x * ·) hx
    · congr 1
      apply integral_congr_ae
      filter_upwards [hv.coeFn_toLp] with x hx
      rw [inner_gradient_left, mul_comm, show u x = v x from hx,
        congrFun (testPartialWord_coe U [j] φ) x]
      rfl
  obtain ⟨w,h,e⟩ := firstOrder_graph U 2 u q eqn
  exact ⟨w, h.symm ▸ hv.coeFn_toLp, fun j => by rw [e]; exact (hg.eval_piLp j).coeFn_toLp⟩


def capD (v : E d → ℝ) (g : E d → E d) (N k : ℕ) (x : E d) :=
  if v x < N then (((k:ℝ)+1)*v x^k) • g x else 0

theorem cap_rep (hv : Rep U v g) (hn : ∀ᵐ x ∂domainMeasure U, 0 ≤ v x)
    (N k : ℕ) : Rep U (fun x => min (v x) (N:ℝ) ^ (k+1)) (capD v g N k) := by
  obtain ⟨w,hw,hd⟩ := hv
  obtain ⟨u,hu,du⟩ := upper_truncation_rule U 2 w N (.inl (Nat.cast_nonneg _))
  have hu' : sobolevUnderlying u =ᵐ[domainMeasure U] fun x => min (v x) (N:ℝ) := by
    filter_upwards [hu,hw] with x hx hy
    rw [hx,hy,min_comm]
  have du' (j : Fin d) : firstWeakDerivative u j =ᵐ[domainMeasure U]
      fun x => if v x < N then g x j else 0 := by
    filter_upwards [du j,hw,hd j] with x hx hy hz
    change firstWeakDerivative u j x = if sobolevUnderlying w x < N then firstWeakDerivative w j x else 0 at hx
    rw [hx,hy,hz]
  induction k with
  | zero =>
    refine ⟨u,by simpa using hu', fun j => ?_⟩
    filter_upwards [du' j] with x hx
    rw [hx]
    unfold capD
    split <;> simp
  | succ k ih =>
    obtain ⟨z,hz,dz⟩ := ih
    have ub : MemLp (sobolevUnderlying u) ⊤ (domainMeasure U) := by
      apply memLp_top_of_bound (Lp.aestronglyMeasurable _) N
      filter_upwards [hu',hn] with x hx hy
      rw [hx,Real.norm_of_nonneg (le_min hy (Nat.cast_nonneg _))]
      exact min_le_right _ _
    have zb : MemLp (sobolevUnderlying z) ⊤ (domainMeasure U) := by
      apply memLp_top_of_bound (Lp.aestronglyMeasurable _) ((N:ℝ)^(k+1))
      filter_upwards [hz,hn] with x hx hy
      have hp := le_min hy (Nat.cast_nonneg (α := ℝ) N)
      rw [hx,Real.norm_of_nonneg (pow_nonneg hp _)]
      exact pow_le_pow_left₀ hp (min_le_right _ _) _
    obtain ⟨q,hq,dq⟩ := product_rule ℝ U 2 z u zb ub
    refine ⟨q,?_,fun j => ?_⟩
    · filter_upwards [hq,hz,hu'] with x hx hy ht
      rw [hx,hy,ht,pow_succ _ (k+1)]
    · filter_upwards [dq j,hz,hu',du' j,dz j] with x hx hy ht hr he
      rw [hx,hy,ht,hr,he]
      unfold capD
      split
      · rename_i h
        rw [min_eq_left h.le]
        simp only [PiLp.smul_apply,smul_eq_mul,Nat.cast_succ]
        ring
      · simp

def clippedD (v : E d → ℝ) (g : E d → E d) (k N : ℕ) (x : E d) :=
  (min (v x) (N:ℝ)^k * (1+slope k N (v x))) • g x

theorem rep_clipped (hv : Rep U v g) (hn : ∀ᵐ x ∂domainMeasure U, 0 ≤ v x)
    (k N : ℕ) : Rep U (clipped v k N) (clippedD v g k N) := by
  obtain ⟨u,hu,du⟩ := cap_rep hv hn N 0
  obtain ⟨z,hz,dz⟩ := cap_rep hv hn N k
  obtain ⟨w,hw,dw⟩ := hv
  let a := (N:ℝ)^k
  refine ⟨z + a • (w-u), ?_, fun j => ?_⟩
  · change ((sobolevUnderlying z + a • (sobolevUnderlying w - sobolevUnderlying u) :
      MeasureTheory.Lp ℝ 2 (domainMeasure U)) : E d → ℝ) =ᵐ[_] _
    filter_upwards [Lp.coeFn_add (sobolevUnderlying z) (a • (sobolevUnderlying w - sobolevUnderlying u)),
      Lp.coeFn_smul a (sobolevUnderlying w - sobolevUnderlying u),
      Lp.coeFn_sub (sobolevUnderlying w) (sobolevUnderlying u),hu,hz,hw] with x h1 h2 h3 h4 h5 h6
    rw [h1,Pi.add_apply,h2,Pi.smul_apply,h3,Pi.sub_apply,h4,h5,h6,smul_eq_mul]
    unfold clipped a
    rcases le_total (v x) (N:ℝ) with h|h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  · change ((firstWeakDerivative z j + a • (firstWeakDerivative w j - firstWeakDerivative u j) :
      MeasureTheory.Lp ℝ 2 (domainMeasure U)) : E d → ℝ) =ᵐ[_] _
    filter_upwards [Lp.coeFn_add (firstWeakDerivative z j) (a • (firstWeakDerivative w j - firstWeakDerivative u j)),
      Lp.coeFn_smul a (firstWeakDerivative w j - firstWeakDerivative u j),
      Lp.coeFn_sub (firstWeakDerivative w j) (firstWeakDerivative u j),du j,dz j,dw j] with x h1 h2 h3 h4 h5 h6
    rw [h1,Pi.add_apply,h2,Pi.smul_apply,h3,Pi.sub_apply,h4,h5,h6]
    unfold capD clippedD slope a
    split
    · rename_i h
      rw [min_eq_left h.le]
      simp only [PiLp.smul_apply,smul_eq_mul,Nat.cast_zero]
      ring
    · rename_i h
      simp [min_eq_right (le_of_not_gt h)]

theorem Rep.hilbert (h : Rep U v g) :
    ∃ w : H ℝ U 1, (hUnderlying U 1 w : E d → ℝ) =ᵐ[domainMeasure U] v ∧
      (hGradient w : E d → E d) =ᵐ[domainMeasure U] g := by
  obtain ⟨z,hz,dz⟩ := h
  obtain ⟨w,rfl⟩ := (hToW ℝ U 1).surjective z
  refine ⟨w,hz,?_⟩
  filter_upwards [hGradient_ae w,ae_all_iff.mpr dz] with x hx hy
  rw [hx]
  exact PiLp.ext (fun j => hy j)

def ZeroRep (U : Domain d) (v : E d → ℝ) (g : E d → E d) : Prop :=
  ∃ w : H10 ℝ U, (hUnderlying U 1 w.val : E d → ℝ) =ᵐ[domainMeasure U] v ∧
    (hGradient w.val : E d → E d) =ᵐ[domainMeasure U] g

def localized (η : E d → ℝ) (v : E d → ℝ) (g : E d → E d) (x : E d) :=
  η x • g x + v x • gradient η x

theorem localize {c : E d} (hu : (U : Set (E d)) ⊆ ball c 1)
    (hv : MemLp v 2 (domainMeasure U)) (hg : MemLp g 2 (domainMeasure U))
    (hw : ∀ φ, Test c φ → ∀ ξ : E d, (∫ x in ball c 1, φ x * ⟪g x, ξ⟫_ℝ) =
        -(∫ x in ball c 1, v x * ⟪gradient φ x, ξ⟫_ℝ))
    (hn : ∀ᵐ x ∂domainMeasure U, 0 ≤ v x)
    (η : TestSpace ℝ U) (k N : ℕ) :
    ZeroRep U (fun x => η x * clipped v k N x)
      (localized η (clipped v k N) (clippedD v g k N)) := by
  have hl : P201Specs.Caccioppoli.IsLocalH1 U (clipped v k N) (clippedD v g k N) := by
    intro V _ hV
    have sub : (V : Set (E d)) ⊆ U := subset_closure.trans hV
    have m : domainMeasure V ≤ domainMeasure U := Measure.restrict_mono sub le_rfl
    exact (rep_clipped (rep_of_weak (U := V) (sub.trans hu)
      (hv.mono_measure m) (hg.mono_measure m) hw) (ae_mono m hn) k N).hilbert
  unfold ZeroRep localized
  rw [grad_eq]
  exact local_test_product U _ _ hl η

open P201.Truncation P201.Dirichlet

private theorem smooth_grad (φ : TestSpace ℝ U) :
    (gradientCLM U (testToH U φ) : E d → E d) =ᵐ[domainMeasure U] gradient φ := by
  rw [gradientCLM_apply,grad_eq]
  apply P201.InteriorTesting.smooth_gradient_ae
  apply Lp.ext
  exact (testToH_underlying U φ).trans (testToDomainLp_ae U 2 φ).symm

private theorem approx_norm {X : Type} [NormedAddCommGroup X]
    {f : ℕ → E d → X} {z : E d → X}
    {u : ℕ → MeasureTheory.Lp X 2 (domainMeasure U)} {w : MeasureTheory.Lp X 2 (domainMeasure U)}
    (ht : Tendsto u atTop (𝓝 w))
    (he : ∀ n, (u n : E d → X) =ᵐ[domainMeasure U] f n)
    (hz : (w : E d → X) =ᵐ[domainMeasure U] z) :
    Tendsto (fun n => eLpNorm (f n - z) 2 (domainMeasure U)) atTop (𝓝 0) := by
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' u w).mp ht).congr'
  exact Eventually.of_forall fun n => eLpNorm_congr_ae ((he n).sub hz)

theorem ZeroRep.approx (h : ZeroRep U v g) (hn : ∀ᵐ x ∂domainMeasure U, 0 ≤ v x) :
    MemLp v 2 (domainMeasure U) ∧ MemLp g 2 (domainMeasure U) ∧
    ∃ φ : ℕ → TestSpace ℝ U, (∀ n x, 0 ≤ φ n x) ∧
      Tendsto (fun n => eLpNorm ((φ n : E d → ℝ) - v) 2 (domainMeasure U)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (gradient (φ n) - g) 2 (domainMeasure U)) atTop (𝓝 0) := by
  obtain ⟨w,hw,dw⟩ := h
  obtain ⟨φ,hφ,ht⟩ := nonnegative_density U w (by
    filter_upwards [hw,hn] with x hx hy
    exact hx.symm ▸ hy)
  refine ⟨MemLp.ae_eq hw (Lp.memLp _), MemLp.ae_eq dw (Lp.memLp _),φ,hφ,?_,?_⟩
  · exact approx_norm ((hUnderlying U 1).continuous.continuousAt.tendsto.comp ht)
      (fun n => testToH_underlying U (φ n)) hw
  · rw [← show gradientCLM U w.val = hGradient w.val from gradientCLM_apply _ _] at dw
    exact approx_norm ((gradientCLM U).continuous.continuousAt.tendsto.comp ht)
      (fun n => smooth_grad (φ n)) dw


private theorem pairing_limit {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : ℕ → E d → X} {z F : E d → X}
    (hf : ∀ n, MemLp (f n) 2 (domainMeasure U)) (hz : MemLp z 2 (domainMeasure U))
    (hF : MemLp F 2 (domainMeasure U))
    (ht : Tendsto (fun n => eLpNorm (f n - z) 2 (domainMeasure U)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in U, ⟪F x, f n x⟫_ℝ) atTop (𝓝 (∫ x in U, ⟪F x,z x⟫_ℝ)) := by
  have eq (y : E d → X) (hy : MemLp y 2 (domainMeasure U)) :
      ⟪hF.toLp F, hy.toLp y⟫_ℝ = ∫ x in U, ⟪F x, y x⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp,hy.coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [← eq _ hz]
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf z hz).mpr ht
  exact ((tendsto_const_nhds (x := hF.toLp F)).inner (𝕜 := ℝ) h).congr'
    (Eventually.of_forall fun n => eq _ (hf n))

theorem weak_test {F : E d → E d} {f : E d → ℝ} {L : ℝ}
    (hF : MemLp F 2 (domainMeasure U)) (hf : MemLp f 2 (domainMeasure U))
    (hw : ∀ φ : TestSpace ℝ U, (∀ x, 0 ≤ φ x) →
      (∫ x in U, ⟪F x,gradient φ x⟫_ℝ) ≤ L * ∫ x in U, f x * φ x)
    (h : ZeroRep U v g) (hn : ∀ᵐ x ∂domainMeasure U, 0 ≤ v x) :
    IntegrableOn (fun x => ⟪F x,g x⟫_ℝ) U ∧ IntegrableOn (fun x => f x * v x) U ∧
      (∫ x in U, ⟪F x,g x⟫_ℝ) ≤ L * ∫ x in U, f x * v x := by
  obtain ⟨hv,hg,φ,hφ,ht,ht'⟩ := h.approx hn
  refine ⟨?_,hf.integrable_mul hv,?_⟩
  · apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hF.toLp F) (hg.toLp g)).congr
    filter_upwards [hF.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
  · have hgrad (n : ℕ) : MemLp (gradient (φ n)) 2 (domainMeasure U) :=
      MemLp.ae_eq (smooth_grad (φ n)) (Lp.memLp _)
    have hval (n : ℕ) : MemLp (φ n) 2 (domainMeasure U) :=
      MemLp.ae_eq (testToH_underlying U (φ n)) (Lp.memLp _)
    have hs := pairing_limit hval hv hf ht
    simp only [Real.inner_apply] at hs
    exact le_of_tendsto_of_tendsto (pairing_limit hgrad hg hF ht') (hs.const_mul L)
      (Eventually.of_forall fun n => hw _ (hφ n))


private theorem norm_pow_int {X : Type} [NormedAddCommGroup X] {μ : Measure (E d)}
    (f : E d → X) (p : ℕ) (hp : p ≠ 0) (hf : MemLp f p μ) :
    (∫ x, ‖f x‖^p ∂μ) = (eLpNorm f p μ).toReal ^ p := by
  have h : 0 ≤ ∫ x, ‖f x‖^p ∂μ := integral_nonneg fun _ => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp) (by finiteness)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_inv_natCast_pow h hp]

theorem sobolev_weighted (hd : d = 2 ∨ d = 4) (B : ℝ) (hb : 0 < B) :
    ∃ S : ℝ, 0 < S ∧ ∀ {U : Domain d} {c : E d}, (U : Set (E d)) ⊆ ball c 1 →
      ∀ (ρ v : E d → ℝ) (g : E d → E d), AEStronglyMeasurable ρ (domainMeasure U) →
      (∀ᵐ x ∂domainMeasure U, 0 ≤ ρ x ∧ ρ x ≤ B) →
      ZeroRep U v g → (∀ᵐ x ∂domainMeasure U, 0 ≤ v x) →
      IntegrableOn (moment ρ v 4) U ∧ IntegrableOn (fun x => ‖g x‖^2) U ∧
        (∫ x in U, moment ρ v 4 x) ≤ (S * ∫ x in U, ‖g x‖^2)^2 := by
  obtain ⟨C,hC⟩ := sobolev_limit hd
  refine ⟨Real.sqrt B * ((C:ℝ)+1)^2,by positivity,?_⟩
  intro U c hu ρ v g hρ hB h hn
  obtain ⟨hv,hg,φ,_,ht,ht'⟩ := h.approx hn
  have he := hC c U v g (fun n => φ n) (fun n =>
    ⟨⟨(φ n).contDiff,(φ n).hasCompactSupport,(φ n).tsupport_subset.trans hu⟩,
      (φ n).tsupport_subset⟩) ht ht'
  have hf : MemLp v 4 (domainMeasure U) :=
    he.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)
  have h4 : MemLp v (↑(4:ℕ)) (domainMeasure U) := by norm_num; exact hf
  have h2 : MemLp g (↑(2:ℕ)) (domainMeasure U) := by norm_num; exact hg
  have hi := h4.integrable_norm_pow (by decide)
  have hi' : IntegrableOn (moment ρ v 4) U := by
    apply (hi.bdd_mul hρ (c := B) (by
      filter_upwards [hB] with x hx
      rw [Real.norm_of_nonneg hx.1]; exact hx.2)).congr
    filter_upwards [hn] with x hx
    simp only [moment,Real.norm_of_nonneg hx]
  refine ⟨hi',h2.integrable_norm_pow (by decide),?_⟩
  have hm : (∫ x in U, moment ρ v 4 x) ≤ B * ∫ x in U, ‖v x‖^4 := by
    rw [← integral_const_mul]
    apply integral_mono_ae hi' (hi.const_mul _)
    filter_upwards [hB,hn] with x hx hy
    simp only [moment,Real.norm_of_nonneg hy]
    exact mul_le_mul_of_nonneg_right hx.2 (by positivity)
  have ht2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.ne) he
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at ht2
  have ht3 := ht2.trans (mul_le_mul_of_nonneg_right (show (C:ℝ) ≤ C+1 by linarith)
    ENNReal.toReal_nonneg)
  apply hm.trans
  rw [norm_pow_int v 4 (by decide) h4,norm_pow_int g 2 (by decide) h2]
  norm_num only [Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg ht3 4) hb.le).trans ?_
  rw [mul_pow _ _ 2,mul_pow (Real.sqrt B) _ 2, Real.sq_sqrt hb.le]
  exact le_of_eq (by ring)

private theorem energy_eq (η : E d → ℝ) (v : E d → ℝ) (g : E d → E d)
    (k N : ℕ) :
    energy v η g k N = fun x => ‖localized η (clipped v k N) (clippedD v g k N) x‖^2 := by
  funext x
  simp only [energy, localized, clipped, clippedD, smul_smul, mul_assoc]

private theorem flux_eq (η : TestSpace ℝ U) (v : E d → ℝ) (g : E d → E d)
    (A : E d → E d →L[ℝ] E d) (k N : ℕ) :
    flux v η g A k N = fun x => ⟪A x (g x),
      localized (squareTest η) (clipped v (k*2) N) (clippedD v g (k*2) N) x⟫_ℝ := by
  funext x
  have hh : gradient (squareTest η) x = (2*η x) • gradient η x := by
    rw [grad_eq,grad_eq η]
    exact gradient_squareTest η x
  have hs : slope (k*2) N (v x) = 2*slope k N (v x) := by
    unfold slope; split <;> push_cast <;> ring
  simp only [flux,localized,clipped,clippedD,hh,hs,pow_mul,smul_smul]
  change ⟪_,_⟫_ℝ = ⟪_, (η x*η x * _) • g x + _ • gradient η x⟫_ℝ
  congr 3 <;> ring

private theorem extend_int {f : E d → ℝ} {T : Set (E d)}
    (sub : (U : Set (E d)) ⊆ T)
    (h : ∀ x, x ∉ (U : Set (E d)) → f x = 0)
    (hi : IntegrableOn f U) :
    IntegrableOn f T ∧ (∫ x in T, f x) = ∫ x in U, f x := by
  have hf : Function.support f ⊆ U := fun x hx => by_contra fun hu => hx (h x hu)
  refine ⟨((integrableOn_iff_integrable_of_support_subset hf).mp hi).integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h x (fun y => hx (sub y))),
    setIntegral_eq_integral_of_forall_compl_eq_zero h]

private theorem restrict_weak {F : E d → E d} {f : E d → ℝ} {L : ℝ} {c : E d}
    (hu : (U : Set (E d)) ⊆ ball c 1)
    (hw : ∀ φ, Test c φ → (∀ x, 0 ≤ φ x) →
      (∫ x in ball c 1, ⟪F x, gradient φ x⟫_ℝ) ≤ L * ∫ x in ball c 1, f x * φ x)
    (φ : TestSpace ℝ U) (hφ : ∀ x, 0 ≤ φ x) :
      (∫ x in U, ⟪F x, gradient φ x⟫_ℝ) ≤ L * ∫ x in U, f x * φ x := by
  have e := hw φ ⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hu⟩ hφ
  have eq (z : E d → ℝ) (hz : ∀ x, x ∉ (U : Set (E d)) → z x = 0) :
      (∫ x in ball c 1, z x) = ∫ x in U, z x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (fun h => hx (hu h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [eq _ (fun x hx => by rw [grad_eq,show P201Specs.gradient φ x = 0 from
    gradient_zero_on_compl φ hx,inner_zero_right]),eq _ (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),mul_zero])] at e
  exact e

private theorem coeff_mem {c : E d} {B : ℝ} {ρ : E d → ℝ} {A : E d → E d →L[ℝ] E d}
    (hu : (U : Set (E d)) ⊆ ball c 1)
    (hb : 0 < B) (ha : Bounds c B ρ A)
    (hv : MemLp v 2 (domainMeasure U)) (hg : MemLp g 2 (domainMeasure U)) :
    MemLp (fun x => A x (g x)) 2 (domainMeasure U) ∧
      MemLp (fun x => ρ x * v x) 2 (domainMeasure U) := by
  have m : domainMeasure U ≤ volume.restrict (ball c 1) := Measure.restrict_mono hu le_rfl
  have he := ae_mono m ha.2.2
  constructor
  · apply hg.of_le_mul (c := B)
    · have hc : Continuous (fun p : (E d →L[ℝ] E d) × E d => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact hc.comp_aestronglyMeasurable
        ((ha.2.1.mono_measure m).prodMk hg.aestronglyMeasurable)
    filter_upwards [he] with x hx
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx.2.2.1 (norm_nonneg _))
  · apply hv.of_le_mul (c := B) ((ha.1.mono_measure m).mul hv.aestronglyMeasurable)
    filter_upwards [he] with x hx
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg ((inv_pos.mpr hb).le.trans hx.1)]
    exact mul_le_mul_of_nonneg_right hx.2.1 (norm_nonneg _)

private theorem potential_bound {B L : ℝ} {ρ : E d → ℝ} {T : Set (E d)}
    (hb : 0 < B) (hl : L ≤ B) (sub : (U : Set (E d)) ⊆ T)
    (hρ : ∀ᵐ x ∂volume.restrict T, 0 ≤ ρ x)
    (hv : ∀ᵐ x ∂volume.restrict T, 0 ≤ v x)
    (η : TestSpace ℝ U) (hη : ∀ x, η x ∈ Icc (0:ℝ) 1) (k N : ℕ)
    (hi : IntegrableOn (moment ρ v ((k+1)*2)) T)
    (hj : IntegrableOn (fun x => ρ x * v x * (squareTest η x * clipped v (k*2) N x)) U) :
    L * (∫ x in U, ρ x * v x * (squareTest η x * clipped v (k*2) N x)) ≤
      B * (∫ x in T, moment ρ v ((k+1)*2) x) := by
  have hnn : 0 ≤ᵐ[volume.restrict T] moment ρ v ((k+1)*2) := by
    filter_upwards [hρ,hv] with x hx hy
    exact mul_nonneg hx (pow_nonneg hy _)
  have hp := ae_restrict_of_ae_restrict_of_subset sub hρ
  have hn := ae_restrict_of_ae_restrict_of_subset sub hv
  have hz : 0 ≤ ∫ x in U, ρ x * v x * (squareTest η x * clipped v (k*2) N x) := by
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [hp,hn] with x hx hy
    have he := (hη x).1
    change 0 ≤ ρ x * v x * (η x * η x * (v x * min (v x) (N:ℝ)^(k*2)))
    positivity
  refine (mul_le_mul_of_nonneg_right hl hz).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (setIntegral_mono_set hi hnn (Eventually.of_forall sub))) hb.le)
  apply integral_mono_ae hj (hi.mono_set sub)
  filter_upwards [hp,hn] with x hx hy
  have hmin := le_min hy (Nat.cast_nonneg (α := ℝ) N)
  have ht : η x * η x ≤ 1 := (mul_le_of_le_one_right (hη x).1 (hη x).2).trans (hη x).2
  calc
    _ ≤ ρ x * v x * (v x * v x^(k*2)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hx hy)
      exact (mul_le_of_le_one_left (mul_nonneg hy (pow_nonneg hmin _)) ht).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin (min_le_left _ _) _) hy)
    _ = _ := by unfold moment; rw [pow_mul, pow_mul,pow_succ]; ring

private theorem vanish (η : TestSpace ℝ U) {x : E d} (hx : x ∉ (U : Set (E d))) :
    η x = 0 ∧ gradient η x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (η.tsupport_subset h)), by
    rw [grad_eq]; exact gradient_zero_on_compl η hx⟩

set_option maxHeartbeats 1800000 in
theorem clipped_testing : ClippedTesting := by
  intro d hd B hb
  have hb' : 0 < B := by linarith
  obtain ⟨S,hS,hsob⟩ := sobolev_weighted hd B hb'
  obtain ⟨D,hD,hcut⟩ := cutoffs (d := d)
  refine ⟨2*D,S,by positivity,hS,?_⟩
  intro c ρ A ha L hl v hv k N s t hs hst ht m out hi
  obtain ⟨hn,g,hm,hw⟩ := hv
  let r := (s+t)/2
  have sr : s < r := by unfold r; linarith
  have rt : r < t := by unfold r; linarith
  have r1 := rt.trans_le ht
  let U : Domain d := ⟨ball c r,isOpen_ball⟩
  have su : ball c s ⊆ (U : Set (E d)) := ball_subset_ball sr.le
  have ut : (U : Set (E d)) ⊆ ball c t := ball_subset_ball rt.le
  have tu : ball c t ⊆ ball c 1 := ball_subset_ball ht
  have hu := ut.trans tu
  have mu : domainMeasure U ≤ volume.restrict (ball c 1) := Measure.restrict_mono hu le_rfl
  obtain ⟨η₀,hη₀,hcomp,hsupp,rangeη,oneη,gradη⟩ := hcut c s r hs sr
  let η : TestSpace ℝ U := ⟨η₀,hη₀,hcomp,hsupp⟩
  have hη : ∀ x, η x ∈ Icc (0:ℝ) 1 := rangeη
  have hgrad (x : E d) : ‖gradient η x‖ ≤ 2*D/(t-s) := by
    apply (gradη x).trans
    rw [show r-s = (t-s)/2 by unfold r; ring]
    exact le_of_eq (by rw [div_div_eq_mul_div]; ring)
  have nn := ae_mono mu hn
  have hrho : ∀ᵐ x ∂volume.restrict (ball c 1), 0 ≤ ρ x ∧ ρ x ≤ B := by
    filter_upwards [ha.2.2] with x hx
    exact ⟨(inv_pos.mpr hb').le.trans hx.1,hx.2.1⟩
  obtain ⟨hv,hg⟩ := hm r r1
  have loc := localize (U := U) hu hv hg (fun φ hφ => (hw φ hφ).1) nn
  have nclip (j : ℕ) : ∀ᵐ x ∂domainMeasure U, 0 ≤ clipped v j N x := by
    filter_upwards [nn] with x hx
    exact mul_nonneg hx (pow_nonneg (le_min hx (Nat.cast_nonneg N)) _)
  obtain ⟨hout,hen,hsb⟩ := hsob hu ρ _ _ (ha.1.mono_measure mu) (ae_mono mu hrho)
    (loc η k N) (by
      filter_upwards [nclip k] with x hx
      exact mul_nonneg (hη x).1 hx)
  rw [← energy_eq] at hen hsb
  obtain ⟨he,hee⟩ := extend_int ut (f := energy v η g k N) (by
    intro x hx
    obtain ⟨e1,e2⟩ := vanish η hx
    simp [energy,e1,e2]) hen
  have eout : out =ᵐ[volume.restrict (ball c s)]
      moment ρ (fun x => η x * clipped v k N x) 4 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have eq : η x = 1 := oneη x hx
    simp [out,moment,eq]
  have hout' : IntegrableOn out (ball c s) := (hout.mono_set su).congr eout.symm
  have hsb' : (∫ x in ball c s, out x) ≤ (S * ∫ x in ball c t, energy v η g k N x)^2 := by
    rw [hee,integral_congr_ae eout]
    refine (setIntegral_mono_set hout ?_ (Eventually.of_forall su)).trans hsb
    filter_upwards [ae_mono mu hrho] with x hx
    exact mul_nonneg hx.1 (by positivity)
  obtain ⟨hF,hf⟩ := coeff_mem (U := U) hu hb' ha hv hg
  have wtest := restrict_weak (U := U) (F := fun x => A x (g x)) (f := fun x => ρ x*v x)
    (L := L) hu (fun φ hφ => (hw φ hφ).2)
  obtain ⟨hflux,hpot,hineq⟩ := weak_test hF hf wtest (loc (squareTest η) (k*2) N) (by
    filter_upwards [nclip (k*2)] with x hx
    exact mul_nonneg (mul_self_nonneg (η x)) hx)
  rw [← flux_eq] at hflux hineq
  obtain ⟨hq,hqe⟩ := extend_int ut (f := flux v η g A k N) (by
    intro x hx
    obtain ⟨e1,e2⟩ := vanish η hx
    simp [flux,e1]) hflux
  refine ⟨η,g,hgrad,he,hq,hout',?_,hsb'⟩
  rw [hqe]
  exact hineq.trans (potential_bound hb' hl ut
    (ae_restrict_of_ae_restrict_of_subset tu (hrho.mono fun _ hx => hx.1))
    (ae_restrict_of_ae_restrict_of_subset tu hn) η hη k N hi hpot)

theorem l2 : Specs.IndexGeometry.GEO12.MeanValue.l2 := l2_of_testing clipped_testing

theorem l1 : Specs.IndexGeometry.GEO12.MeanValue.l1 := l1_of_l2 l2

end IndexGeometry.GEO12.Support.MeanValue
