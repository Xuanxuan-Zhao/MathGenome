import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CQuarterTurn
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepthDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullback
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Ultrafilter
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

open Filter Set Function MeasureTheory
open scoped Topology ENNReal YeChenExp

namespace YeChenExp

/-- The accumulated error stays within the margin at every intermediate return. -/
private theorem orbit_bound {F : ℂ → ℂ} {c w : ℂ} {r R e : ℝ} {N : ℕ}
    (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ r) (he : 0 ≤ e)
    (hmargin : r + (N : ℝ) * e ≤ R)
    (hF : ∀ v, ‖v‖ ≤ R → ‖F v - c * v‖ ≤ e) :
    ∀ k ≤ N, ‖(F^[k]) w - c ^ k * w‖ ≤ (k : ℝ) * e ∧ ‖(F^[k]) w‖ ≤ R := by
  have hnorm (k : ℕ) : ‖c ^ k * w‖ = ‖w‖ := by simp [norm_pow, hc]
  intro k
  induction k with
  | zero =>
    intro _
    simp only [iterate_zero_apply, pow_zero, one_mul, sub_self, norm_zero, Nat.cast_zero,
      zero_mul, le_refl, true_and]
    exact hw.trans (le_trans (le_add_of_nonneg_right (by positivity)) hmargin)
  | succ k ih =>
    intro hk
    obtain ⟨herr, hstay⟩ := ih (Nat.le_of_succ_le hk)
    have hnext : ‖(F^[k + 1]) w - c ^ (k + 1) * w‖ ≤ (↑(k + 1) : ℝ) * e := by
      rw [iterate_succ_apply', pow_succ']
      calc
        ‖F ((F^[k]) w) - c * c ^ k * w‖ =
            ‖(F ((F^[k]) w) - c * (F^[k]) w) +
                c * ((F^[k]) w - c ^ k * w)‖ := by congr 1; ring
        _ ≤ ‖F ((F^[k]) w) - c * (F^[k]) w‖ +
                ‖c * ((F^[k]) w - c ^ k * w)‖ := norm_add_le _ _
        _ ≤ e + (k : ℝ) * e := by simpa [norm_mul, hc] using add_le_add (hF _ hstay) herr
        _ = _ := by push_cast; ring
    refine ⟨hnext, ?_⟩
    calc
      ‖(F^[k + 1]) w‖ ≤ ‖(F^[k + 1]) w - c ^ (k + 1) * w‖ +
                          ‖c ^ (k + 1) * w‖ := norm_le_norm_sub_add _ _
      _ ≤ (N : ℝ) * e + r := by
        rw [hnorm]
        exact add_le_add (hnext.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) he)) hw
      _ ≤ R := by linarith

private theorem depth_of_inner_disk
    {D : Set ℂ} {φ inv : ℂ → ℂ} {H b R : ℝ}
    (hD : D12Complex.BiholomorphicPair D 𝔻 φ inv)
    (hH : 0 < H) (hR : R < 1) (hbound : b ≤ -(H / (2 * Real.pi)) * Real.log R)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ENNReal.ofReal b ≤ depth D φ H (inv w) := by
  classical
  have hwu : w ∈ 𝔻 := by
    change w ∈ Metric.ball (0 : ℂ) 1
    simpa only [Metric.mem_ball, dist_zero_right] using hw.trans_lt hR
  have him := hD.2.2.2.1 hwu
  have hinv := hD.2.2.2.2.2 hwu
  change ENNReal.ofReal b ≤ Specs.YeChenExp.CDepthDef.depth D φ H (inv w)
  unfold Specs.YeChenExp.CDepthDef.depth
  rw [ite_eq_left him, hinv]
  split_ifs with hw0
  · exact le_top
  · apply ENNReal.ofReal_le_ofReal
    refine hbound.trans ?_
    have hp : 0 < 2 * Real.pi := by positivity
    have hl := Real.log_le_log (norm_pos_iff.mpr hw0) hw
    exact mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr (div_nonneg hH.le hp.le))

private theorem eventually_depth_bound {l : Filter ℕ} {H : ℕ → ℝ}
    (hH : Tendsto H l atTop) {R : ℝ} (hR : 0 < R) (hR' : R < 1) (b : ℝ) :
    ∀ᶠ n in l, b ≤ -(H n / (2 * Real.pi)) * Real.log R := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hlog : 0 < -Real.log R := neg_pos.mpr (Real.log_neg hR hR')
  filter_upwards [(tendsto_atTop.1 hH) ((2 * Real.pi) * b / (-Real.log R))] with n hn
  have hh := (div_le_iff₀ hlog).mp hn
  rw [neg_mul, ← mul_neg, div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).2
  calc
    b * (2 * Real.pi) = (2 * Real.pi) * b := mul_comm _ _
    _ ≤ H n * (-Real.log R) := hh

private theorem quarter_factor_limit {l : Filter ℕ} {a H : ℕ → ℝ}
    {A : ℝ} (hA : 0 < A) (ha : Tendsto a l (𝓝 A)) (hH : Tendsto H l atTop)
    (σ : ℤ) :
    Tendsto (fun n => (Complex.exp (((-(2 * Real.pi) * (σ : ℝ) * a n / H n : ℝ) : ℂ) *
      Complex.I)) ^ ⌊H n / (4 * a n)⌋₊) l
      (𝓝 (Complex.exp (((-(σ : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I))) := by
  let k (n : ℕ) := ⌊H n / (4 * a n)⌋₊
  let Q (n : ℕ) := 4 * a n / H n
  have hQ : Tendsto Q l (𝓝 0) := by
    simpa [Q, div_eq_mul_inv] using (tendsto_const_nhds.mul ha).mul
      ((tendsto_inv_atTop_zero.comp hH) : Tendsto (fun n => (H n)⁻¹) l (𝓝 0))
  have hpos : ∀ᶠ n in l, 0 < a n ∧ 0 < H n :=
    (ha.eventually (lt_mem_nhds hA)).and (hH.eventually_gt_atTop 0)
  have hle : ∀ᶠ n in l, (k n : ℝ) * Q n ≤ 1 := by
    filter_upwards [hpos] with n ⟨han, hhn⟩
    have ht : 0 < 4 * a n := by positivity
    have hk := Nat.floor_le (div_nonneg hhn.le ht.le)
    have h := (le_div_iff₀ ht).mp hk
    simpa [Q, mul_div_assoc] using (div_le_one hhn).mpr h
  have hge : ∀ᶠ n in l, 1 - Q n ≤ (k n : ℝ) * Q n := by
    filter_upwards [hpos] with n ⟨han, hhn⟩
    have ht : 0 < 4 * a n := by positivity
    have hk := Nat.lt_floor_add_one (H n / (4 * a n))
    have h := (div_lt_iff₀ ht).mp hk
    change 1 - 4 * a n / H n ≤ (k n : ℝ) * (4 * a n / H n)
    have hh : H n - 4 * a n ≤ (k n : ℝ) * (4 * a n) := by
      change H n < ((k n : ℝ) + 1) * (4 * a n) at h
      linarith
    calc
      1 - 4 * a n / H n = (H n - 4 * a n) / H n := by rw [sub_div, div_self hhn.ne']
      _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hh hhn.le
  have hkQ : Tendsto (fun n => (k n : ℝ) * Q n) l (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hQ) tendsto_const_nhds hge hle
  have harg : Tendsto (fun n => -(σ : ℝ) * Real.pi / 2 * ((k n : ℝ) * Q n)) l
      (𝓝 (-(σ : ℝ) * Real.pi / 2)) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hkQ
  have hcont : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  refine ((hcont.tendsto _).comp harg).congr' ?_
  filter_upwards with n
  rw [← Complex.exp_nat_mul]
  change Complex.exp ((((-(σ : ℝ) * Real.pi / 2) * ((k n : ℝ) * Q n) : ℝ) : ℂ) * Complex.I) = _
  congr 1
  dsimp only [Q]
  push_cast
  ring

/-- Long returns converge on compact subsets of the original unit disk coordinate. -/
private theorem quarter_returns {l : Filter ℕ} {D : ℕ → Set ℂ} {φ inv : ℕ → ℂ → ℂ}
    {H a : ℕ → ℝ} {p : ℕ → ℕ} {σ : ℤ} {f : ℂ → ℂ} {b : ℝ}
    (hD : DepthDiskFamily l D φ inv H)
    (hp : DepthReturnParameters l f σ p a)
    (hrot : DepthRotationAt l D φ H f σ p a b) :
    let t n := p n * ⌊H n / (4 * a n)⌋₊
    let O n := 𝔻 ∩ (f^[t n] ∘ inv n) ⁻¹' D n
    let G n := φ n ∘ f^[t n] ∘ inv n
    let c := Complex.exp (((-(σ : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
    Specs.YeChenExp.Limits.HolomorphicConvergesOn l O 𝔻 G (fun w => c * w) := by
  dsimp only
  let k (n : ℕ) := ⌊H n / (4 * a n)⌋₊
  let F n := φ n ∘ f^[p n] ∘ inv n
  let m n := Complex.exp (((-(2 * Real.pi) * (σ : ℝ) * a n / H n : ℝ) : ℂ) * Complex.I)
  let c := Complex.exp (((-(σ : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  let O n := 𝔻 ∩ (f^[p n * k n] ∘ inv n) ⁻¹' D n
  let G n := φ n ∘ f^[p n * k n] ∘ inv n
  have hop (n : ℕ) : D12Complex.HolomorphicOn (O n) (G n) := by
    have h := hD.1 n
    have hd : Differentiable ℂ (f^[p n * k n]) := hp.1.iterate _
    have hinv : ContinuousOn (inv n) 𝔻 := fun w hw =>
      (h.2.1.2 _ hw).continuousAt.continuousWithinAt
    refine ⟨(hd.continuous.comp_continuousOn hinv).isOpen_inter_preimage h.2.1.1 h.1.1, ?_⟩
    intro w hw
    exact (h.1.2 _ hw.2).comp w ((hd _).comp w (h.2.1.2 _ hw.1))
  refine ⟨⟨Metric.isOpen_ball, fun w _ => (differentiableAt_const (c := c)).mul differentiableAt_id⟩,
    Eventually.of_forall hop, ?_⟩
  intro K hK hKD
  obtain ⟨A, hA, ha⟩ := hp.2.2.2
  have hm n : ‖m n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hmc := quarter_factor_limit hA ha hD.2.2 σ
  have hA' : ∀ᶠ n in l, A / 2 ≤ a n :=
    ha.eventually (le_mem_nhds (by linarith))
  have hlim₂ (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in l, ‖m n ^ k n - c‖ < ε := by
    have := (Metric.tendsto_nhds.mp hmc) ε hε
    simpa only [Complex.dist_eq] using this
  obtain ⟨r, hr, hr1, hrK⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ w ∈ K, ‖w‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, zero_lt_one, by simp⟩
    obtain ⟨w, hw, hwmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖w‖, norm_nonneg _, by
      have h := hKD hw
      change w ∈ Metric.ball (0 : ℂ) 1 at h
      simpa only [Metric.mem_ball, dist_zero_right] using h,
      fun v hv => hwmax hv⟩
  let R := (r + 1) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hcore (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in l, K ⊆ O n ∧ ∀ w ∈ K, ‖G n w - m n ^ k n * w‖ ≤ ε := by
    let δ := min (R - r) ε * A
    have hδ : 0 < δ := mul_pos (lt_min (sub_pos.mpr hrR) hε) hA
    filter_upwards [hA', hrot.1, hrot.2 δ hδ,
      eventually_depth_bound hD.2.2 hR hR1 b] with n hnA hmaps herror hbound
    have hH := hD.2.1 n
    have han : 0 < a n := by linarith
    let e := δ / H n
    have he : 0 ≤ e := div_nonneg hδ.le hH.le
    have hsize : (k n : ℝ) * e ≤ min (R - r) ε := by
      have hfloor : (k n : ℝ) ≤ H n / (4 * a n) :=
        Nat.floor_le (by positivity)
      have hnum : (k n : ℝ) * A ≤ H n := by
        have hb := (le_div_iff₀ (show 0 < 4 * a n by positivity)).mp hfloor
        exact (mul_le_mul_of_nonneg_left (show A ≤ 4 * a n by linarith) (by positivity)).trans hb
      change (k n : ℝ) * (min (R - r) ε * A / H n) ≤ _
      rw [← mul_div_assoc, div_le_iff₀ hH]
      calc
        (k n : ℝ) * (min (R - r) ε * A) = min (R - r) ε * ((k n : ℝ) * A) := by ring
        _ ≤ min (R - r) ε * H n := mul_le_mul_of_nonneg_left hnum (le_min (by linarith) hε.le)
    have hmargin : r + (k n : ℝ) * e ≤ R := by
      have := hsize.trans (min_le_left _ _)
      linarith
    have hstep (v : ℂ) (hv : ‖v‖ ≤ R) :
        (f^[p n]) (inv n v) ∈ D n ∧ ‖F n v - m n * v‖ ≤ e := by
      have hv' : v ∈ 𝔻 := by
        change v ∈ Metric.ball (0 : ℂ) 1
        simpa [Metric.mem_ball, dist_zero_right] using hv.trans_lt hR1
      have hd := depth_of_inner_disk (hD.1 n) hH hR1 hbound hv
      refine ⟨hmaps _ hd, (le_div_iff₀ hH).2 ?_⟩
      simpa [F, m, mul_comm (H n), (hD.1 n).2.2.2.2.2 hv'] using herror _ hd
    have hout (w : ℂ) (hw : w ∈ K) :
        w ∈ O n ∧ ‖G n w - m n ^ k n * w‖ ≤ ε := by
      have horbit := orbit_bound (hm n) (hrK w hw) he hmargin (fun v hv => (hstep v hv).2)
      have htrack (j : ℕ) (hj : j ≤ k n) :
          ((f^[p n])^[j]) (inv n w) ∈ D n ∧
            φ n (((f^[p n])^[j]) (inv n w)) = ((F n)^[j]) w := by
        induction j with
        | zero =>
          exact ⟨(hD.1 n).2.2.2.1 (hKD hw), (hD.1 n).2.2.2.2.2 (hKD hw)⟩
        | succ j ih =>
          have hj' := Nat.le_of_succ_le hj
          obtain ⟨hd, heq⟩ := ih hj'
          have hi := (hD.1 n).2.2.2.2.1 hd
          have hprev : inv n (((F n)^[j]) w) = ((f^[p n])^[j]) (inv n w) := by
            rw [← heq, hi]
          rw [iterate_succ_apply', iterate_succ_apply']
          exact ⟨hprev ▸ (hstep _ (horbit j hj').2).1, by simp [F, hprev]⟩
      obtain ⟨hdom, hval⟩ := htrack (k n) le_rfl
      rw [← iterate_mul] at hdom hval
      exact ⟨⟨hKD hw, hdom⟩, by
        change ‖φ n ((f^[p n * k n]) (inv n w)) - _‖ ≤ _
        rw [hval]
        exact (horbit (k n) le_rfl).1.trans (hsize.trans (min_le_right _ _))⟩
    exact ⟨fun w hw => (hout w hw).1, fun w hw => (hout w hw).2⟩
  refine ⟨(hcore 1 one_pos).mono (fun _ h => h.1), Metric.tendstoUniformlyOn_iff.2 ?_⟩
  intro ε hε
  filter_upwards [hcore (ε / 2) (by positivity), hlim₂ (ε / 2) (by positivity)] with n hn hmε w hw
  rw [dist_comm, Complex.dist_eq]
  calc
    ‖G n w - c * w‖ ≤ ‖G n w - m n ^ k n * w‖ + ‖m n ^ k n * w - c * w‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by
      rw [← sub_mul, norm_mul]
      have hww : ‖w‖ ≤ 1 := (hrK w hw).trans hr1.le
      have hmul : ‖m n ^ k n - c‖ * ‖w‖ ≤ ‖m n ^ k n - c‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hww
      linarith [hn.2 w hw]


open private rotation_pair from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
open private chart_nonzero component_nonconstant pullback_eqOn_of_eqOn
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

/-- From the original disk coordinate to the coordinate centered at the mark. -/
private def diskChange (r : ℝ) (c : ℂ) (w : ℂ) : ℂ :=
  D12Complex.DiskPhiInv (r : ℂ) ((-c)⁻¹ * w)

private theorem diskChange_pair {r : ℝ} {c : ℂ} (hr : 0 ≤ r) (hr' : r < 1)
    (hc : ‖c‖ = 1) :
    D12Complex.BiholomorphicPair 𝔻 𝔻
      (fun u => c * (((r : ℂ) - u) / (1 - (r : ℂ) * u))) (diskChange r c) := by
  have hrD : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, abs_of_nonneg hr] using hr'
  have hnc : ‖-c‖ = 1 := by simpa using hc
  have h := D12Complex.DiskAutomorphisms.biholomorphicPair_comp
    (D12Complex.DiskAutomorphisms.phi_biholomorphicPair (r : ℂ) hrD) (rotation_pair (-c) hnc)
  have hf : (fun u : ℂ => c * (((r : ℂ) - u) / (1 - (r : ℂ) * u))) =
      (fun u : ℂ => -c * D12Complex.DiskPhi (r : ℂ) u) := by
    funext u
    simp only [D12Complex.DiskPhi, Complex.star_def, Complex.conj_ofReal, ← neg_sub u (r : ℂ), neg_div,
      mul_neg, neg_mul]
  rw [hf]
  exact h

private theorem diskChange_limit {l : Filter ℕ} {r : ℕ → ℝ} {c : ℕ → ℂ}
    {R : ℝ} {C : ℂ} (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n < 1)
    (hc : ∀ n, ‖c n‖ = 1) (hR : 0 ≤ R) (hR' : R < 1) (hC : ‖C‖ = 1)
    (hRlim : Tendsto r l (𝓝 R)) (hClim : Tendsto c l (𝓝 C)) :
    Specs.YeChenExp.Limits.HolomorphicConvergesOn l (fun _ => 𝔻) 𝔻
      (fun n => diskChange (r n) (c n)) (diskChange R C) := by
  have hpair := diskChange_pair hR hR' hC
  refine ⟨hpair.2.1,
    Eventually.of_forall (fun n => (diskChange_pair (hr n) (hr' n) (hc n)).2.1), ?_⟩
  intro K hK hKD
  refine ⟨Eventually.of_forall (fun _ => hKD), Metric.tendstoUniformlyOn_iff.2 ?_⟩
  intro ε hε
  let P (v : ℝ × ℂ) (w : ℂ) := dist (diskChange R C w) (diskChange v.1 v.2 w) < ε
  suffices ∀ᶠ v in 𝓝 (R, C), ∀ w ∈ K, P v w from
    (hRlim.prodMk_nhds hClim).eventually this
  apply hK.eventually_forall_of_forall_eventually
  intro w hw
  have hw' := hKD hw
  change w ∈ Metric.ball (0 : ℂ) 1 at hw'
  have hw1 : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw'
  have hne : C ≠ 0 := by intro he; simp [he] at hC
  have hmul : ‖(R : ℂ) * ((-C)⁻¹ * w)‖ < 1 := by
    simp only [norm_mul, norm_inv, norm_neg, hC, inv_one, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hR]
    exact (mul_le_of_le_one_left (norm_nonneg _) hR'.le).trans_lt hw1
  have hden : (1 : ℂ) + (R : ℂ) * ((-C)⁻¹ * w) ≠ 0 := by
    intro he
    have hv : (R : ℂ) * ((-C)⁻¹ * w) = -1 := by linear_combination he
    rw [hv, norm_neg, norm_one] at hmul
    exact (lt_irrefl _ hmul)
  have hcont : ContinuousAt (fun v : (ℝ × ℂ) × ℂ => diskChange v.1.1 v.1.2 v.2)
      ((R, C), w) := by
    simp only [diskChange, D12Complex.DiskPhiInv, Complex.star_def, Complex.conj_ofReal]
    have hneg : ContinuousAt (fun v : (ℝ × ℂ) × ℂ => -v.1.2) ((R, C), w) :=
      (continuous_snd.comp continuous_fst).continuousAt.neg
    have hvc : ContinuousAt (fun v : (ℝ × ℂ) × ℂ => (-v.1.2)⁻¹ * v.2) ((R, C), w) :=
      (hneg.inv₀ (neg_ne_zero.mpr hne)).mul continuous_snd.continuousAt
    have hvr : ContinuousAt (fun v : (ℝ × ℂ) × ℂ => (v.1.1 : ℂ)) ((R, C), w) :=
      (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).continuousAt
    exact (hvc.add hvr).div (continuousAt_const.add (hvr.mul hvc)) hden
  have hd : ContinuousAt (fun v : (ℝ × ℂ) × ℂ =>
      dist (diskChange R C v.2) (diskChange v.1.1 v.1.2 v.2)) ((R, C), w) := by
    have hfix : ContinuousAt (fun v : (ℝ × ℂ) × ℂ => diskChange R C v.2) ((R, C), w) :=
      ContinuousAt.comp (g := diskChange R C) (f := Prod.snd)
        (hpair.2.1.2 w (hKD hw)).continuousAt continuous_snd.continuousAt
    exact hfix.dist hcont
  exact hd.eventually (gt_mem_nhds (by simpa using hε))

private theorem restrict_l1_convergence {l L : Filter ℕ} (h : L ≤ l)
    {V : Set ℂ} {U : ℕ → Set ℂ} {v : ℕ → ℂ → ℂ} {μ : ℂ → ℂ}
    (hc : Specs.YeChenExp.Field.LocallyL1ConvergesOn l U V v μ) :
    Specs.YeChenExp.Field.LocallyL1ConvergesOn L U V v μ := by
  intro K hK hKV
  obtain ⟨hm, he, ht⟩ := hc hK hKV
  exact ⟨hm, he.filter_mono h, ht.mono_left h⟩

private theorem l1_pullback_congr {l : Filter ℕ} {U : ℕ → Set ℂ} {V : Set ℂ}
    {v v' : ℕ → ℂ → ℂ} {μ : ℂ → ℂ} (heq : ∀ n, EqOn (v n) (v' n) (U n))
    (hc : Specs.YeChenExp.Field.LocallyL1ConvergesOn l U V v μ) :
    Specs.YeChenExp.Field.LocallyL1ConvergesOn l U V v' μ := by
  intro K hK hKV
  obtain ⟨hm, he, ht⟩ := hc hK hKV
  have hEq : ∀ n, K ⊆ U n → v n =ᵐ[planeArea.restrict K] v' n := fun n hn =>
    (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun w hw => heq n (hn hw))
  exact ⟨hm, he.mono (fun n hn => ⟨hn.1, hn.2.congr (hEq n hn.1)⟩),
    ht.congr' (he.mono fun n hn => integral_congr_ae ((hEq n hn.1).mono
      fun w hw => congrArg (fun v => ‖v - μ w‖) hw))⟩

private theorem unit_direction_rotation {c : ℂ} (hc : ‖c‖ = 1) (w : ℂ) :
    c * w / (‖c * w‖ : ℂ) = c * (w / (‖w‖ : ℂ)) := by
  rw [norm_mul, hc, one_mul, mul_div_assoc]

/-- Dividing by the unit direction isolates the nonzero angular leading coefficient. -/
private theorem angular_pullback_limit {B J ν : ℂ → ℂ}
    (hB : D12Complex.BiholomorphicPair 𝔻 𝔻 B J) {ω : ℂ}
    (hω : ‖ω‖ = 1)
    (hν : Tendsto (fun ζ : ℂ => ν (B 0 + ζ) - ω * (ζ / (‖ζ‖ : ℂ)))
      (𝓝[≠] 0) (𝓝 0)) :
    ∃ η : ℂ, η ≠ 0 ∧ Tendsto (fun w : ℂ => pullback B ν w / (w / (‖w‖ : ℂ)))
      (𝓝[≠] 0) (𝓝 η) := by
  have h0 : (0 : ℂ) ∈ 𝔻 := Metric.mem_ball_self zero_lt_one
  let d := deriv B 0
  have hd : d ≠ 0 := chart_nonzero hB h0
  have hdiff := (hB.1.2 0 h0).hasDerivAt
  have hdc : ContinuousAt (deriv B) 0 := by
    have h : DifferentiableOn ℂ B 𝔻 := fun w hw => (hB.1.2 w hw).differentiableWithinAt
    exact ((h.analyticOnNhd hB.1.1).deriv 0 h0).continuousAt
  have hphase : Tendsto (fun w => starRingEnd ℂ (deriv B w) / deriv B w) (𝓝[≠] 0)
      (𝓝 (starRingEnd ℂ d / d)) :=
    (Complex.continuous_conj.continuousAt.comp hdc).tendsto.div hdc.tendsto hd |>.mono_left
      nhdsWithin_le_nhds
  let ζ (w : ℂ) := B w - B 0
  have hζ : Tendsto ζ (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt ζ 0 := hdiff.continuousAt.sub continuousAt_const
      simpa only [ζ, sub_self] using hcont.tendsto.mono_left (
        nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
    · have hmem : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ 𝔻 :=
        nhdsWithin_le_nhds (hB.1.1.mem_nhds h0)
      filter_upwards [hmem, self_mem_nhdsWithin] with w hw hwne
      exact fun hz => hwne (hB.2.2.2.2.1.injOn hw h0 (sub_eq_zero.mp hz))
  have herr : Tendsto (fun w => ν (B w) - ω * (ζ w / (‖ζ w‖ : ℂ))) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ζ, add_sub_cancel] using hν.comp hζ
  let t (w : ℂ) := ζ w / w
  have ht : Tendsto t (𝓝[≠] 0) (𝓝 d) := by
    simpa [t, ζ, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hdiff)
  have ht' : Tendsto (fun w => t w / (‖t w‖ : ℂ)) (𝓝[≠] 0)
      (𝓝 (d / (‖d‖ : ℂ))) :=
    ht.div (Complex.continuous_ofReal.continuousAt.tendsto.comp ht.norm)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd))
  let u (w : ℂ) := w / (‖w‖ : ℂ)
  have herr' : Tendsto (fun w => (ν (B w) - ω * (ζ w / (‖ζ w‖ : ℂ))) / u w)
      (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have herr := tendsto_zero_iff_norm_tendsto_zero.1 herr
    refine herr.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℂ)} : Set ℂ)ᶜ)] with w hw
    have hww : w ≠ 0 := hw
    have hu : ‖u w‖ = 1 := by
      simp [u, norm_ne_zero_iff.mpr hww]
    simp only [norm_div, hu, div_one]
  have hdir : (fun w => (ζ w / (‖ζ w‖ : ℂ)) / u w) =ᶠ[𝓝[≠] 0]
      fun w => t w / (‖t w‖ : ℂ) := by
    filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℂ)} : Set ℂ)ᶜ)] with w hw
    have hww : w ≠ 0 := hw
    have huw : u w ≠ 0 :=
      div_ne_zero hww (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hww))
    have htw : t w * w = ζ w := div_mul_cancel₀ _ hww
    rw [← htw, norm_mul, Complex.ofReal_mul, mul_div_mul_comm, mul_div_cancel_right₀ _ huw]
  have hlead : Tendsto (fun w => ν (B w) / u w) (𝓝[≠] 0)
      (𝓝 (ω * (d / (‖d‖ : ℂ)))) := by
    have := herr'.add ((ht'.congr' hdir.symm).const_mul ω)
    rw [zero_add] at this
    refine this.congr' (Eventually.of_forall fun w => ?_)
    dsimp
    rw [sub_div, mul_div_assoc]
    ring
  refine ⟨(ω * (d / (‖d‖ : ℂ))) * (starRingEnd ℂ d / d), ?_, ?_⟩
  · have hωne : ω ≠ 0 := by intro he; simp [he] at hω
    exact mul_ne_zero (mul_ne_zero hωne
      (div_ne_zero hd (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd))))
      (div_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hd) hd)
  · simpa only [Specs.YeChenExp.Field.pullback, mul_div_right_comm, u] using hlead.mul hphase

private theorem quarter_invariance_impossible {B J ν : ℂ → ℂ} {c : ℂ}
    (hB : D12Complex.BiholomorphicPair 𝔻 𝔻 B J)
    (hν : DepthAngularField ν) (hc : c = Complex.I ∨ c = -Complex.I)
    (heq : pullback (fun w => c * w) (pullback B ν) =ᵐ[planeArea.restrict 𝔻] pullback B ν) :
    False := by
  have h0 : (0 : ℂ) ∈ 𝔻 := Metric.mem_ball_self zero_lt_one
  let v := pullback B ν
  -- This filter approaches zero through points satisfying the invariance equation.
  let L := 𝓝[≠] (0 : ℂ) ⊓ ae planeArea
  have hpunct : ∀ᵐ w ∂planeArea, w ≠ (0 : ℂ) := by
    rw [ae_iff]
    simp
  have hL : L = 𝓝 (0 : ℂ) ⊓ ae planeArea := by
    have hh : ae planeArea ≤ 𝓟 ({(0 : ℂ)} : Set ℂ)ᶜ := le_principal_iff.mpr hpunct
    rw [show L = (𝓝 (0 : ℂ) ⊓ 𝓟 ({(0 : ℂ)} : Set ℂ)ᶜ) ⊓ ae planeArea from rfl, inf_assoc,
      inf_eq_right.mpr hh]
  have : L.NeBot := by
    rw [hL, inf_neBot_iff_frequently_left]
    intro s hs
    exact frequently_ae_mem_iff.2 (Measure.measure_pos_of_mem_nhds planeArea hs).ne'
  have hLe : L ≤ 𝓝[≠] (0 : ℂ) := inf_le_left
  have hLn : L ≤ 𝓝 (0 : ℂ) := hLe.trans nhdsWithin_le_nhds
  have hc1 : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hcn : c ≠ 0 := by intro e; simp [e] at hc1
  have hcn' : c ≠ -1 := by
    rcases hc with rfl | rfl
    · intro e; have := congrArg Complex.im e; simp at this
    · intro e; have := congrArg Complex.im e; simp at this
  have hcphase : starRingEnd ℂ c / c = -1 := by
    apply (div_eq_iff hcn).2
    rcases hc with rfl | rfl <;> simp
  have hrot : HasDerivAt (fun w : ℂ => c * w) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have ht : Tendsto (fun w => c * w) L (𝓝[≠] 0) := by
    simpa only [mul_zero] using (hrot.tendsto_nhdsNE hcn).mono_left hLe
  have hrel : (fun w => v (c * w) * (-1 : ℂ)) =ᶠ[L] v := by
    have hLw : ∀ᶠ w in L, w ∈ 𝔻 := hLn (hB.1.1.mem_nhds h0)
    have hae := ((ae_restrict_iff' hB.1.1.measurableSet).mp heq).filter_mono
      (show L ≤ ae planeArea from inf_le_right)
    filter_upwards [hLw, hae] with w hw he
    have hr : deriv (fun w : ℂ => c * w) w = c := by
      simp
    simpa only [v, Specs.YeChenExp.Field.pullback, hr, hcphase] using he hw
  obtain ⟨S, _, _, hreg, hsing⟩ := hν
  by_cases hs : B 0 ∈ S
  · obtain ⟨ω, hω, hangle⟩ := hsing (B 0) hs
    obtain ⟨η, hη, hlim⟩ := angular_pullback_limit hB hω hangle
    have hleft := hlim.comp ht
    have hright := hlim.mono_left hLe
    have hm : (fun w => (v (c * w) / (c * w / (‖c * w‖ : ℂ))) * (-c)) =ᶠ[L]
        (fun w => v w / (w / (‖w‖ : ℂ))) := by
      have hne : ∀ᶠ w in L, w ≠ 0 := hLe (self_mem_nhdsWithin (s := ({(0 : ℂ)} : Set ℂ)ᶜ))
      filter_upwards [hrel, hne] with w hw hw0
      have hq : w / (‖w‖ : ℂ) ≠ 0 :=
        div_ne_zero hw0 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
      rw [unit_direction_rotation hc1, ← hw]
      field_simp
    have hh := tendsto_nhds_unique ((hleft.mul_const (-c)).congr' hm) hright
    exact hcn' (by
      have he : -c = (1 : ℂ) := mul_left_cancel₀ hη (by simpa using hh)
      linear_combination -he)
  · obtain ⟨hcont, hnorm⟩ := hreg (B 0) ⟨hB.2.2.1 h0, hs⟩
    have hνc := hcont.continuousAt (hB.1.1.mem_nhds (hB.2.2.1 h0))
    have hdc : ContinuousAt (deriv B) 0 := by
      have h : DifferentiableOn ℂ B 𝔻 := fun w hw => (hB.1.2 w hw).differentiableWithinAt
      exact ((h.analyticOnNhd hB.1.1).deriv 0 h0).continuousAt
    have hd := chart_nonzero hB h0
    have hvc : ContinuousAt v 0 :=
      (hνc.comp (hB.1.2 0 h0).continuousAt).mul
        ((Complex.continuous_conj.continuousAt.comp hdc).div hdc hd)
    have hvr : ‖v 0‖ = 1 := (norm_pullback B ν 0 hd).trans hnorm
    have ht' := ht.mono_right nhdsWithin_le_nhds
    have hleft := ((hvc.tendsto.comp ht').mul_const (-1)).congr' hrel
    have hh := tendsto_nhds_unique hleft (hvc.tendsto.mono_left hLn)
    have hv : v 0 = 0 := by linear_combination -(1 / 2 : ℂ) * hh
    simp [hv] at hvr

private theorem entire_invariant_iterate {f μ : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hμ : InvariantCoefficient f μ) (j : ℕ) :
    pullback (f^[j]) μ =ᵐ[planeArea] μ := by
  change pullback f μ =ᵐ[planeArea] μ at hμ
  by_cases h : ∀ x : ℂ, ∃ y : ℂ, f y ≠ f x
  · have hn : ∀ x ∈ (univ : Set ℂ), ∃ y ∈ connectedComponentIn univ x, f y ≠ f x := by
      intro x _
      simpa [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] using h x
    simpa using invariant_pullback_iterate univ f μ ⟨isOpen_univ, fun x _ => hf x⟩ hn
      (mapsTo_univ f univ) (by simpa using hμ) j
  · push Not at h
    obtain ⟨x, hx⟩ := h
    have he : f = fun _ => f x := funext hx
    have hzero (v : ℂ) : pullback (fun _ => v) μ = 0 := by
      funext w
      change μ v * (starRingEnd ℂ (deriv (fun _ : ℂ => v) w) /
        deriv (fun _ : ℂ => v) w) = 0
      rw [deriv_const, div_zero, mul_zero]
    have hz : (0 : ℂ → ℂ) =ᵐ[planeArea] μ := by
      rwa [he, hzero] at hμ
    cases j with
    | zero => exact Eventually.of_forall (by simp [Specs.YeChenExp.Field.pullback])
    | succ j =>
      rwa [iterate_succ f, show f^[j] ∘ f = (fun _ => (f^[j]) (f x)) from
        funext (fun w => congrArg (f^[j]) (hx w)), hzero]

private theorem return_invariance {D : Set ℂ} {φ inv f μ : ℂ → ℂ} {j : ℕ}
    (hD : D12Complex.BiholomorphicPair D 𝔻 φ inv)
    (hf : Differentiable ℂ f) (hμ : InvariantCoefficient f μ)
    {O : Set ℂ} (hO : IsOpen O) (hsub : O ⊆ 𝔻) (hret : MapsTo (f^[j] ∘ inv) O D) :
    pullback (φ ∘ f^[j] ∘ inv) (pullback inv μ) =ᵐ[planeArea.restrict O] pullback inv μ := by
  let G := φ ∘ f^[j] ∘ inv
  have hinv : D12Complex.HolomorphicOn O inv :=
    ⟨hO, fun w hw => hD.2.1.2 w (hsub hw)⟩
  have hG : D12Complex.HolomorphicOn O G := by
    refine ⟨hO, fun w hw => ?_⟩
    exact (hD.1.2 _ (hret hw)).comp w ((hf.iterate j _).comp w (hinv.2 _ hw))
  have hGm : MapsTo G O 𝔻 := hD.2.2.1.comp hret
  have hF : D12Complex.HolomorphicOn univ (f^[j]) :=
    ⟨isOpen_univ, fun w _ => hf.iterate j w⟩
  have hinvPair : D12Complex.BiholomorphicPair 𝔻 D inv φ :=
    ⟨hD.2.1, hD.1, hD.2.2.2.1, hD.2.2.1, hD.2.2.2.2.2, hD.2.2.2.2.1⟩
  have hchain : EqOn (pullback G (pullback inv μ)) (pullback inv (pullback (f^[j]) μ)) O := by
    intro w hw
    have hc : EqOn (inv ∘ G) (f^[j] ∘ inv) O := fun x hx => hD.2.2.2.2.1 (hret hx)
    exact (pullback_comp O 𝔻 G inv μ hG hD.2.1 hGm hw).symm.trans
      ((pullback_eqOn_of_eqOn hO hc hw).trans
        (pullback_comp O univ inv (f^[j]) μ hinv hF (mapsTo_univ inv O) hw))
  have hae := pullback_congr_ae O univ inv (pullback (f^[j]) μ) μ hinv
    (component_nonconstant hO (fun w hw => chart_nonzero hinvPair (hsub hw)))
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ inv O)
    (by simpa using entire_invariant_iterate hf hμ j)
  have he : pullback G (pullback inv μ) =ᵐ[planeArea.restrict O]
      pullback inv (pullback (f^[j]) μ) :=
    (ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall fun w hw => hchain hw)
  exact he.trans hae

/-- A persistent interior marked radius would force a quarter-turn symmetry
at a regular or angular point of the limiting field. -/
theorem depthRadius_tendsto_one : Specs.YeChenExp.CQuarterTurn.depthRadius_tendsto_one_type := by
  intro l _ D φ inv H z f σ p a μ ν b hD hz hp _ hrot hμ hν
  let r n := depthRadius (φ n) (z n)
  let c n := Complex.exp ((depthAngle (φ n) (z n) : ℂ) * Complex.I)
  change Tendsto r l (𝓝 1)
  apply (tendsto_iff_ultrafilter r l (𝓝 1)).2
  intro U hu
  let L : Filter ℕ := U
  have : L.NeBot := U.neBot
  have hr (n : ℕ) : 0 ≤ r n := norm_nonneg _
  have hr' (n : ℕ) : r n < 1 := by
    have h := (hD.1 n).2.2.1 (hz n)
    change φ n (z n) ∈ Metric.ball (0 : ℂ) 1 at h
    simpa [r, depthRadius, Specs.YeChenExp.CDepthDef.depthRadius, Metric.mem_ball,
      dist_zero_right] using h
  have hc (n : ℕ) : ‖c n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  obtain ⟨R, hR, hRlim⟩ :=
    isCompact_Icc.ultrafilter_le_nhds' (U.map r) (show Set.Icc (0 : ℝ) 1 ∈ U.map r from
      Ultrafilter.mem_map.2 (Filter.Eventually.of_forall fun n => ⟨hr n, (hr' n).le⟩))
  change Tendsto r L (𝓝 R) at hRlim
  by_cases hR1 : R = 1
  · exact hR1 ▸ hRlim
  exfalso
  obtain ⟨C, hC, hClim⟩ :=
    (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' (U.map c)
      (Ultrafilter.mem_map.2 (Filter.Eventually.of_forall fun n =>
        by simpa [Metric.mem_sphere, dist_zero_right] using hc n))
  change Tendsto c L (𝓝 C) at hClim
  have hC1 : ‖C‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hC
  have hR' : R < 1 := lt_of_le_of_ne hR.2 hR1
  let B := diskChange R C
  let J (n : ℕ) := diskChange (r n) (c n)
  let ψ n := depthNormalizedChart (φ n) (inv n) (z n)
  let v n := pullback (inv n) μ
  let V := pullback B ν
  have hB := diskChange_pair hR.1 hR' hC1
  have hJ := diskChange_limit hr hr' hc hR.1 hR' hC1 hRlim hClim
  have hD' : DepthDiskFamily L D φ inv H := ⟨hD.1, hD.2.1, hD.2.2.mono_left hu⟩
  have hp' : DepthReturnParameters L f σ p a := by
    obtain ⟨hf, hs, he, A, hA, ha⟩ := hp
    exact ⟨hf, hs, he.filter_mono hu, A, hA, ha.mono_left hu⟩
  have hrot' : DepthRotationAt L D φ H f σ p a b :=
    ⟨hrot.1.filter_mono hu, fun ε hε => (hrot.2 ε hε).filter_mono hu⟩
  have hvl : Specs.YeChenExp.Field.LocallyL1ConvergesOn L (fun _ => 𝔻) 𝔻 v V := by
    have hpb := pullback_locallyL1_of_conformal L (fun _ => 𝔻) (fun _ => 𝔻) 𝔻 𝔻
      J B (fun n => pullback (ψ n) μ) ν hJ
      (fun w hw => chart_nonzero (show D12Complex.BiholomorphicPair 𝔻 𝔻 B _ from
        ⟨hB.2.1, hB.1, hB.2.2.2.1, hB.2.2.1, hB.2.2.2.2.2, hB.2.2.2.2.1⟩) hw)
      hB.1.1 hB.2.2.2.1 (restrict_l1_convergence hu hν.1)
    apply l1_pullback_congr _ hpb
    intro n w hw
    have hn := diskChange_pair (hr n) (hr' n) (hc n)
    obtain ⟨⟨ψInv, hψ⟩, _, _⟩ := depth_normalizedChart_spec (hD.1 n) (hz n)
    have he : EqOn (ψ n ∘ J n) (inv n) 𝔻 := by
      intro w hw
      change inv n (depthDiskNormalization (φ n) (z n) (J n w)) = inv n w
      exact congrArg (inv n) (hn.2.2.2.2.2 hw)
    exact (pullback_comp 𝔻 𝔻 (J n) (ψ n) μ hn.2.1 hψ.1 hn.2.2.2.1 hw).symm.trans
      (pullback_eqOn_of_eqOn hn.1.1 he hw)
  let j n := p n * ⌊H n / (4 * a n)⌋₊
  let O n := 𝔻 ∩ (f^[j n] ∘ inv n) ⁻¹' D n
  let G n := φ n ∘ f^[j n] ∘ inv n
  let q := Complex.exp (((-(σ : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  let g (w : ℂ) := q * w
  have hG : Specs.YeChenExp.Limits.HolomorphicConvergesOn L O 𝔻 G g :=
    quarter_returns hD' hp' hrot'
  have hq : q = Complex.I ∨ q = -Complex.I := by
    rcases hp.2.1 with h | h
    · right
      simpa [q, h, neg_div] using Complex.exp_neg_pi_div_two_mul_I
    · left
      simp [q, h]
  have hq1 : ‖q‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hgm : MapsTo g 𝔻 𝔻 := by
    intro w hw
    change w ∈ Metric.ball (0 : ℂ) 1 at hw
    change q * w ∈ Metric.ball (0 : ℂ) 1
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hq1] using hw
  have hgd (w : ℂ) : deriv g w ≠ 0 := by
    rw [show deriv g w = q from by simp [g]]
    exact Complex.exp_ne_zero _
  have hpb := pullback_locallyL1_of_conformal L O (fun _ => 𝔻) 𝔻 𝔻 G g v V
    hG (fun w _ => hgd w) hB.1.1 hgm hvl
  have he : ∀ᶠ n in L, pullback (G n) (v n) =ᵐ[planeArea.restrict (O n ∩ 𝔻)] v n := by
    filter_upwards [hG.2.1] with n hn
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (return_invariance (hD.1 n) hp.1 hμ hn.1 inter_subset_left inter_subset_right)
  exact quarter_invariance_impossible
    (show D12Complex.BiholomorphicPair 𝔻 𝔻 B _ from
      ⟨hB.2.1, hB.1, hB.2.2.2.1, hB.2.2.1, hB.2.2.2.2.2, hB.2.2.2.2.1⟩)
    hν.2 hq (ae_invariance_of_locallyL1 L O (fun _ => 𝔻) 𝔻 𝔻 G g v V
      hB.1.1 Subset.rfl hvl hpb he)

end YeChenExp
