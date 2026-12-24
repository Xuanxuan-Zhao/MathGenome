import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeEdges
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cusp
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Set
open scoped Asymptotics Topology

namespace YeChenExp

open Cover ThreeMarkedOrbitData Specs.YeChenExp.MThreeEdges
open private hyperbolicComponent_of_two_omissions from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ArrayMetric
open private unitDisk_hyperbolic density_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem sqrt_log {x : ℝ} (hx : 0 < x) :
    2 * Real.log (Real.sqrt x) = Real.log x := by
  rw [Real.log_sqrt hx.le]
  ring

theorem threeMarked_logGap : threeMarked_logGap_type := by
  intro c l s hs
  have hs' : Admissible c l s := hs
  obtain ⟨_, hab, hsmall, _, _, _, hthird, _⟩ := hs'
  obtain ⟨⟨U, hU, hupper⟩, ⟨L, hL, hlower⟩⟩ := hthird
  have hratio : Tendsto (fun k => (s k).b / (s k).a) l atTop := by
    apply tendsto_atTop.mpr
    intro R
    have hR : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hab, hsmall.bound (one_div_pos.mpr hR)] with k hp he
    rw [Real.norm_of_nonneg hp.1.le, Real.norm_of_nonneg hp.2.le] at he
    rw [one_div_mul_eq_div] at he
    have hmul := (le_div_iff₀ hR).mp he
    exact (le_max_left R 1).trans ((le_div_iff₀ hp.1).mpr (by simpa [mul_comm] using hmul))
  have hlogs := Real.tendsto_log_atTop.comp hratio
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [hab, hupper, hlower, tendsto_atTop.mp hlogs
    (max (4 * (R + Real.log L)) (2 * (R + Real.log U)))] with k hp hu hl hbig
  change max _ _ ≤ Real.log ((s k).b / (s k).a) at hbig
  have hQ : 0 < Q (s k) := Real.sqrt_pos_of_pos (mul_pos hp.1 hp.2)
  have hd : 0 < d (s k) := Real.sqrt_pos_of_pos (mul_pos hp.1 hQ)
  have hz : 0 < ‖(s k).z 2‖ := by
    by_contra! hn
    exact (not_lt_of_ge (hl.trans (mul_nonpos_of_nonneg_of_nonpos hL.le hn))) hQ
  have eqQ := sqrt_log (mul_pos hp.1 hp.2)
  have eqd := sqrt_log (mul_pos hp.1 hQ)
  change 2 * Real.log (Q (s k)) = _ at eqQ
  change 2 * Real.log (d (s k)) = _ at eqd
  rw [Real.log_mul hp.1.ne' hp.2.ne'] at eqQ
  rw [Real.log_mul hp.1.ne' hQ.ne'] at eqd
  have hu' := Real.log_le_log hz hu
  have hl' := Real.log_le_log hQ hl
  rw [Real.log_mul hU.ne' hQ.ne'] at hu'
  rw [Real.log_mul hL.ne' hz.ne'] at hl'
  rw [Real.log_div hp.2.ne' hp.1.ne'] at hbig
  change R ≤ min (Real.log (‖(s k).z 2‖ / d (s k))) (Real.log ((s k).b / ‖(s k).z 2‖))
  rw [le_min_iff, Real.log_div hz.ne' hd.ne', Real.log_div hp.2.ne' hz.ne']
  exact ⟨by linarith [le_max_left (4 * (R + Real.log L)) (2 * (R + Real.log U))],
    by linarith [le_max_right (4 * (R + Real.log L)) (2 * (R + Real.log U))]⟩

private theorem finite_punctures (c : Parameter) (s : ThreeMarkedOrbitData) :
    (punctures c s).Finite := by
  apply ((finite_singleton (s.z 2)).insert 0).union
  exact (Set.finite_iUnion (fun i : Fin 3 => (Set.finite_Iio _).image _)).subset
    (fun _ ⟨i, j, _, hj, he⟩ => Set.mem_iUnion.mpr ⟨i, j, hj, he⟩)

private theorem zero_not_X (c : Parameter) (s : ThreeMarkedOrbitData) : 0 ∉ X c s :=
  fun hx => hx (Or.inl (by simp))

private theorem third_not_X (c : Parameter) (s : ThreeMarkedOrbitData) : s.z 2 ∉ X c s :=
  fun hx => hx (Or.inl (by simp))

private theorem open_X (c : Parameter) (s : ThreeMarkedOrbitData) : IsOpen (X c s) :=
  (finite_punctures c s).isClosed.isOpen_compl

theorem threeMarked_cover : threeMarked_cover_type := by
  intro c s
  refine ⟨finite_punctures c s, ?_⟩
  have hsub : X c s ⊆ ({0} : Set ℂ)ᶜ := by
    intro z hz he
    rw [Set.mem_singleton_iff.mp he] at hz
    exact zero_not_X c s hz
  change IsHolomorphicCover planeCharts planeCharts (f (c : ℂ) ⁻¹' X c s) (X c s) (f (c : ℂ))
  simpa only [Set.univ_inter] using
    holomorphic_cover_restrict plane_atlas plane_atlas (f_universal_cover c.property).1
      (open_X c s) hsub

private theorem open_Y (c : Parameter) (s : ThreeMarkedOrbitData) : IsOpen (Y c s) :=
  (continuous_const.mul Complex.continuous_exp).isOpen_preimage _ (open_X c s)

private theorem orbit_not_X (c : Parameter) (s : ThreeMarkedOrbitData)
    (i : Fin 3) (j : ℕ) (hj : 1 ≤ j) (hn : j < s.duration i) :
    (f (c : ℂ))^[j] (s.z i) ∉ X c s :=
  fun hx => hx (Or.inr ⟨i, j, hj, hn, rfl⟩)

private theorem orbit_not_Y (c : Parameter) (s : ThreeMarkedOrbitData)
    (i : Fin 3) (j : ℕ) (hn : j + 1 < s.duration i) :
    (f (c : ℂ))^[j] (s.z i) ∉ Y c s := by
  intro hx
  change f (c : ℂ) ((f (c : ℂ))^[j] (s.z i)) ∈ X c s at hx
  rw [← iterate_succ_apply' (f (c : ℂ)) j (s.z i)] at hx
  exact orbit_not_X c s i (j + 1) (by omega) hn hx

private structure EdgeScale (c : Parameter) (s : ThreeMarkedOrbitData) : Prop where
  a_pos : 0 < s.a
  a_lt_d : s.a < d s
  d_lt_third : d s < ‖s.z 2‖
  third_lt_b : ‖s.z 2‖ < s.b
  gap_pos : 0 < J s
  right_le_neg_one : h c s + J s ≤ -1
  third_lt_one : ‖s.z 2‖ < 1
  orbit : ∀ i : Fin 3, 2 ≤ s.duration i ∧
    (∀ j : ℕ, 1 ≤ j → j < s.duration i → s.b ≤ ‖(f (c : ℂ))^[j] (s.z i)‖) ∧
    ‖(f (c : ℂ))^[s.duration i] (s.z i)‖ ≤ s.a

private theorem eventually_edgeScale {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData}
    (hs : Admissible c l s) : ∀ᶠ k in l, EdgeScale c (s k) := by
  have hc : 0 < ‖(c : ℂ)‖ := norm_pos_iff.mpr c.property
  have hbsmall := hs.1.eventually_lt_const
    (lt_min zero_lt_one (mul_pos hc (Real.exp_pos (-1))))
  filter_upwards [hs.2.1, hs.2.2.2.2.2.2.2, hs.2.2.1.bound (by norm_num : 0 < (1/2 : ℝ)), hbsmall, (tendsto_atTop.mp (threeMarked_logGap hs)) 1]
    with k hp ho hsmall hb hg
  have hQ : 0 < Q (s k) := Real.sqrt_pos_of_pos (mul_pos hp.1 hp.2)
  have hd : 0 < d (s k) := Real.sqrt_pos_of_pos (mul_pos hp.1 hQ)
  have hgd : 0 < Real.log (‖(s k).z 2‖ / d (s k)) :=
    zero_lt_one.trans_le (hg.trans (min_le_left _ _))
  have hgb : 0 < Real.log ((s k).b / ‖(s k).z 2‖) :=
    zero_lt_one.trans_le (hg.trans (min_le_right _ _))
  have hdz := (lt_div_iff₀ hd).mp ((Real.log_pos_iff (div_nonneg (norm_nonneg _) hd.le)).mp hgd)
  rw [one_mul] at hdz
  have hz := hd.trans hdz
  have hzb := (lt_div_iff₀ hz).mp ((Real.log_pos_iff (div_nonneg hp.2.le hz.le)).mp hgb)
  rw [one_mul] at hzb
  rw [Real.norm_of_nonneg hp.1.le, Real.norm_of_nonneg hp.2.le] at hsmall
  have hab : (s k).a < (s k).b := by linarith [hp.2]
  have haq : (s k).a < Q (s k) := by
    apply (Real.lt_sqrt (by exact hp.1.le)).mpr
    simpa [pow_two] using mul_lt_mul_of_pos_left hab hp.1
  have had : (s k).a < d (s k) := by
    apply (Real.lt_sqrt (by exact hp.1.le)).mpr
    simpa [pow_two] using mul_lt_mul_of_pos_left haq hp.1
  refine ⟨hp.1, had, hdz, hzb, zero_lt_one.trans_le hg, ?_, hzb.trans (hb.trans_le (min_le_left _ _)), ho⟩
  calc
    h c (s k) + J (s k) ≤ Real.log ((s k).b / ‖(c : ℂ)‖) := by
      have hm : J (s k) ≤ Real.log ((s k).b / ‖(s k).z 2‖) := min_le_right _ _
      unfold ThreeMarkedOrbitData.h
      rw [Real.log_div hz.ne' hc.ne', Real.log_div hp.2.ne' hc.ne']
      rw [Real.log_div hp.2.ne' hz.ne'] at hm
      linarith
    _ ≤ -1 := (Real.log_le_iff_le_exp (div_pos hp.2 hc)).mpr
      ((div_le_iff₀ hc).mpr (by
        simpa [mul_comm] using (hb.trans_le (min_le_right _ _)).le))

private theorem re_penultimate {c : Parameter} {s : ThreeMarkedOrbitData} (hs : EdgeScale c s)
    {i : Fin 3} {j : ℕ} (hj : j + 1 = s.duration i) :
    ((f (c : ℂ))^[j] (s.z i)).re ≤ h c s - J s := by
  have hc : 0 < ‖(c : ℂ)‖ := norm_pos_iff.mpr c.property
  have hz : 0 < ‖s.z 2‖ := hs.a_pos.trans (hs.a_lt_d.trans hs.d_lt_third)
  have ha := (hs.orbit i).2.2
  rw [← hj, iterate_succ_apply'] at ha
  rw [re_log_f_div c.property, norm_div]
  have hf := norm_pos_iff.mpr (f_ne_zero c.property ((f (c : ℂ))^[j] (s.z i)))
  have hlog := Real.log_le_log (div_pos hf hc)
    (div_le_div_of_nonneg_right (ha.trans hs.a_lt_d.le) hc.le)
  have hJ : J s ≤ Real.log (‖s.z 2‖ / d s) := min_le_left _ _
  unfold ThreeMarkedOrbitData.h
  have hd := hs.a_pos.trans hs.a_lt_d
  rw [Real.log_div hz.ne' hc.ne']
  rw [Real.log_div hz.ne' hd.ne'] at hJ
  rw [Real.log_div hf.ne' hc.ne', Real.log_div hd.ne' hc.ne'] at hlog
  rw [Real.log_div hf.ne' hc.ne']
  linarith

private theorem re_early {c : Parameter} {s : ThreeMarkedOrbitData} (hs : EdgeScale c s)
    {i : Fin 3} {j : ℕ} (hj : j + 1 < s.duration i) :
    h c s + J s ≤ ((f (c : ℂ))^[j] (s.z i)).re := by
  have hc : 0 < ‖(c : ℂ)‖ := norm_pos_iff.mpr c.property
  have hz : 0 < ‖s.z 2‖ := hs.a_pos.trans (hs.a_lt_d.trans hs.d_lt_third)
  have hb := (hs.orbit i).2.1 (j + 1) (by omega) hj
  rw [iterate_succ_apply'] at hb
  rw [re_log_f_div c.property, norm_div]
  have hlog := Real.log_le_log (div_pos (hz.trans hs.third_lt_b) hc)
    (div_le_div_of_nonneg_right hb hc.le)
  have hJ : J s ≤ Real.log (s.b / ‖s.z 2‖) := min_le_right _ _
  unfold ThreeMarkedOrbitData.h
  have hbpos := hz.trans hs.third_lt_b
  have hf := hbpos.trans_le hb
  rw [Real.log_div hz.ne' hc.ne', Real.log_div hf.ne' hc.ne']
  rw [Real.log_div hbpos.ne' hz.ne'] at hJ
  rw [Real.log_div hbpos.ne' hc.ne', Real.log_div hf.ne' hc.ne'] at hlog
  linarith

private theorem puncture_real_part {c : Parameter} {s : ThreeMarkedOrbitData}
    (hs : EdgeScale c s) {z : ℂ} (hz : z ∈ punctures c s) :
    z.re ≤ h c s - J s ∨ h c s + J s ≤ z.re := by
  rcases hz with hspecial | ⟨i, j, _, hj, rfl⟩
  · right
    rcases (show z = 0 ∨ z = s.z 2 from hspecial) with rfl | rfl
    · simp only [Complex.zero_re]
      linarith [hs.right_le_neg_one]
    · have ha := (abs_le.mp (Complex.abs_re_le_norm (s.z 2))).1
      linarith [hs.right_le_neg_one, hs.third_lt_one]
  · obtain he | hl : j + 1 = s.duration i ∨ j + 1 < s.duration i := by omega
    · exact Or.inl (re_penultimate hs he)
    · exact Or.inr (re_early hs hl)

private theorem puncture_norm {c : Parameter} {s : ThreeMarkedOrbitData}
    (hs : EdgeScale c s) {z : ℂ} (hz : z ∈ punctures c s) :
    z = 0 ∨ ‖s.z 2‖ ≤ ‖z‖ := by
  rcases hz with hspecial | ⟨i, j, hj, hn, rfl⟩
  · rcases (show z = 0 ∨ z = s.z 2 from hspecial) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr le_rfl
  · exact Or.inr (hs.third_lt_b.le.trans ((hs.orbit i).2.1 j hj hn))

private theorem strip_subset_X {c : Parameter} {s : ThreeMarkedOrbitData} (hs : EdgeScale c s) :
    {z : ℂ | |z.re - h c s| < J s} ⊆ X c s := by
  intro z hz hp
  change |z.re - h c s| < J s at hz
  have hh := abs_lt.mp hz
  rcases puncture_real_part hs hp with hl | hr <;> linarith

private theorem puncturedDisk_subset_X {c : Parameter} {s : ThreeMarkedOrbitData}
    (hs : EdgeScale c s) : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < ‖s.z 2‖} ⊆ X c s := by
  intro z hz hp
  rcases puncture_norm hs hp with rfl | header
  · exact (lt_irrefl 0) (by simpa using hz.1)
  · exact (not_lt_of_ge header) hz.2

theorem threeMarked_freeRegions : threeMarked_freeRegions_type := by
  intro c l s hs
  filter_upwards [eventually_edgeScale hs] with k hk
  exact ⟨strip_subset_X hk, puncturedDisk_subset_X hk⟩

private theorem eventually_edgeDisplacement {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData}
    {A : ℕ → ℝ} (hA : Tendsto A l atTop) (hAJ : A =o[l] (fun k => J (s k)))
    (hJ : Tendsto (fun k => J (s k)) l atTop) :
    ∀ᶠ k in l, 0 ≤ A k ∧ 2 * A k ≤ J (s k) / 2 := by
  filter_upwards [tendsto_atTop.mp hA 0, tendsto_atTop.mp hJ 0,
    hAJ.bound (by norm_num : 0 < (1/4 : ℝ))] with k ha hj hc
  rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hj] at hc
  exact ⟨ha, by linarith⟩

theorem threeMarked_region : threeMarked_region_type := by
  intro c l s A hs hA hAJ
  filter_upwards [eventually_edgeScale hs,
    eventually_edgeDisplacement hA hAJ (threeMarked_logGap hs)] with k hk ha
  have hd := hk.a_pos.trans hk.a_lt_d
  have hwidth : 2 * A k < J (s k) := by linarith [hk.gap_pos, ha.2]
  refine ⟨?_, ?_⟩
  · intro z hz hnorm hre hp
    change z ∈ Y c (s k) at hz
    change d (s k) ≤ ‖z‖ at hnorm
    change h c (s k) - 2 * A k ≤ z.re at hre
    change z ∈ punctures c (s k) at hp
    rcases hp with hspecial | ⟨i, j, _, hj, rfl⟩
    · rcases (show z = 0 ∨ z = (s k).z 2 from hspecial) with rfl | rfl
      · simp at hnorm
        linarith
      · exact orbit_not_Y c (s k) 2 0 (by have := (hk.orbit 2).1; omega)
          (by simpa using hz)
    · obtain he | hl : j + 1 = (s k).duration i ∨ j + 1 < (s k).duration i := by omega
      · linarith [re_penultimate hk he]
      · exact orbit_not_Y c (s k) i j hl hz
  · intro z hzx _
    change z ∉ X c (s k) at hzx
    have hp : z ∈ punctures c (s k) := by simpa only [ThreeMarkedOrbitData.X, Set.notMem_compl_iff] using hzx
    constructor
    · intro he
      change ‖z‖ = d (s k) at he
      rcases puncture_norm hk hp with rfl | h
      · simp at he
        linarith
      · linarith [hk.d_lt_third]
    · intro he
      apply hzx (strip_subset_X hk ?_)
      change |z.re - h c (s k)| < J (s k)
      change z.re = h c (s k) - 2 * A k at he
      rw [he, show h c (s k) - 2 * A k - h c (s k) = -(2 * A k) by ring,
        abs_neg, abs_of_nonneg (by linarith [ha.1] : 0 ≤ 2 * A k)]
      exact hwidth


open private density_contract_on from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cusp

private theorem hyperbolic_X {c : Parameter} {s : ThreeMarkedOrbitData} (hs : EdgeScale c s)
    {z : ℂ} (hz : z ∈ X c s) : IsHyperbolicComponent (X c s) z :=
  hyperbolicComponent_of_two_omissions (open_X c s)
    (Ne.symm (norm_pos_iff.mp (hs.a_pos.trans (hs.a_lt_d.trans hs.d_lt_third))))
    (zero_not_X c s) (third_not_X c s) hz

private theorem circle_upper {c : Parameter} {s : ThreeMarkedOrbitData} (hs : EdgeScale c s)
    {z : ℂ} (hz : ‖z‖ = d s) :
    hyperbolicDensity (X c s) z ≤ 1 / (d s * Real.log (‖s.z 2‖ / d s)) := by
  let V : Set ℂ := {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ‖s.z 2‖}
  have hp : 0 < ‖z‖ := hz ▸ hs.a_pos.trans hs.a_lt_d
  have hlt : ‖z‖ < ‖s.z 2‖ := hz ▸ hs.d_lt_third
  have hzV : z ∈ V := ⟨hp, hlt⟩
  have ho : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : V ⊆ X c s := puncturedDisk_subset_X hs
  have hypV := hyperbolicComponent_of_two_omissions ho
    (Ne.symm (norm_pos_iff.mp (hp.trans hlt)))
    (fun (h : 0 ∈ V) => by simpa [V] using h.1)
    (fun (h : s.z 2 ∈ V) => lt_irrefl _ h.2) hzV
  calc
    hyperbolicDensity (X c s) z ≤ hyperbolicDensity V z :=
      hyperbolicDensity_mono hsub hypV (hyperbolic_X hs (hsub hzV))
    _ = _ := by rw [show hyperbolicDensity V z = _ from hyperbolicDensity_puncturedDisk hp hlt, hz]

private theorem normalized_density_lower {U : Set ℂ} {u v z : ℂ} (hU : IsOpen U)
    (huv : u ≠ v) (hu : u ∉ U) (hv : v ∉ U) (hz : z ∈ U) {R m : ℝ}
    (hm : ∀ w ∈ ({0, 1} : Set ℂ)ᶜ, ‖w‖ ≤ R →
      m ≤ hyperbolicDensity ({0, 1} : Set ℂ)ᶜ w) (hR : ‖(z - u) / (v - u)‖ ≤ R) :
    m / ‖v - u‖ ≤ hyperbolicDensity U z := by
  let V : Set ℂ := ({0, 1} : Set ℂ)ᶜ
  let g : ℂ → ℂ := fun w => (w - u) / (v - u)
  have hd : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hg (w : ℂ) : HasDerivAt g (1 / (v - u)) w :=
    ((hasDerivAt_id w).sub_const u).div_const _
  have hmaps : MapsTo g U V := by
    intro w hw
    have h0 : g w ≠ 0 := fun he =>
      hu (sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hd) ▸ hw)
    have h1 : g w ≠ 1 := by
      intro he
      have he' : w - u = v - u := by simpa using (div_eq_iff hd).mp he
      exact hv (sub_left_inj.mp he' ▸ hw)
    simpa [V] using And.intro h0 h1
  have hV : IsOpen V := ((finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
  have hypV := hyperbolicComponent_of_two_omissions hV (zero_ne_one' ℂ)
    (by simp [V]) (by simp [V]) (hmaps hz)
  have hcontract := density_contract_on (hyperbolicComponent_of_two_omissions hU huv hu hv hz)
    hypV hz (fun w _ => (hg w).differentiableAt) hmaps
  rw [(hg z).deriv, norm_div, norm_one, ← div_eq_mul_one_div] at hcontract
  exact (div_le_div_of_nonneg_right (hm (g z) (hmaps hz) hR) (norm_nonneg _)).trans hcontract

theorem threeMarked_circleBounds : threeMarked_circleBounds_type := by
  intro c l s hs
  have ha : Admissible c l s := hs
  obtain ⟨C, hC, h0⟩ := ha.2.2.2.1.1
  obtain ⟨⟨B, hB, hsep⟩, ⟨L, hL, hdsep⟩⟩ := ha.2.2.2.2.2.1
  obtain ⟨m, hm, hbound⟩ :=
    hyperbolicDensity_two_punctures_bounded (zero_ne_one' ℂ) ((1 + C) * L)
  refine ⟨m / B, div_pos hm hB, ?_⟩
  filter_upwards [eventually_edgeScale hs, h0, hsep, hdsep] with k hk hnorm hdist hdn
  intro z hz he
  change ‖z‖ = d (s k) at he
  have hd := hk.a_pos.trans hk.a_lt_d
  have huv : (s k).z 0 ≠ (s k).z 1 := by
    intro ha
    rw [ha, sub_self, norm_zero, mul_zero] at hdn
    exact (not_lt_of_ge hdn) hd
  have hu : (s k).z 0 ∉ Y c (s k) := by
    simpa using orbit_not_Y c (s k) 0 0 (by have := (hk.orbit 0).1; omega)
  have hv : (s k).z 1 ∉ Y c (s k) := by
    simpa using orbit_not_Y c (s k) 1 0 (by have := (hk.orbit 1).1; omega)
  have hn : ‖(s k).z 1 - (s k).z 0‖ = ‖(s k).z 0 - (s k).z 1‖ := norm_sub_rev _ _
  have hR : ‖(z - (s k).z 0) / ((s k).z 1 - (s k).z 0)‖ ≤ (1 + C) * L := by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))).mpr
    rw [hn, mul_assoc]
    calc
      ‖z - (s k).z 0‖ ≤ (1 + C) * d (s k) := by linarith [norm_sub_le z ((s k).z 0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdn (by positivity)
  refine ⟨circle_upper hk he, ?_⟩
  calc
    m / B / d (s k) ≤ m / ‖(s k).z 1 - (s k).z 0‖ := by
      rw [div_div, hn]
      exact div_le_div_of_nonneg_left hm.le (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) hdist
    _ ≤ _ := normalized_density_lower (open_Y c (s k)) huv hu hv hz hbound hR

private theorem third_array {c : Parameter} {s : ThreeMarkedOrbitData} (hs : EdgeScale c s) :
    ∃ α : ℝ, ∀ n : ℤ,
      (h c s : ℂ) + (α + 2 * Real.pi * (n : ℝ) : ℝ) * Complex.I ∉ Y c s := by
  let w := Complex.log (s.z 2 / (c : ℂ))
  have hz : s.z 2 ≠ 0 := norm_pos_iff.mp (hs.a_pos.trans (hs.a_lt_d.trans hs.d_lt_third))
  have he : Complex.exp w = s.z 2 / (c : ℂ) :=
    Complex.exp_log (div_ne_zero hz c.property)
  have hr : w.re = h c s := by
    dsimp [w, ThreeMarkedOrbitData.h]
    rw [Complex.log_re, norm_div]
  refine ⟨w.im, fun n hn => third_not_X c s ?_⟩
  have hpoint : (h c s : ℂ) + (w.im + 2 * Real.pi * (n : ℝ) : ℝ) * Complex.I =
      w + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      _ = ((w.re : ℂ) + (w.im : ℂ) * Complex.I) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hr]
        push_cast
        ring
      _ = _ := by rw [Complex.re_add_im]
  change f (c : ℂ) _ ∈ X c s at hn
  rw [hpoint, f, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, he,
    ← mul_div_assoc, mul_div_cancel_left₀ _ c.property] at hn
  exact hn

private theorem density_X_le_of_ball {c : Parameter} {s : ThreeMarkedOrbitData}
    (hs : EdgeScale c s) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball z r ⊆ X c s) :
    hyperbolicDensity (X c s) z ≤ 2 / r := by
  let g : ℂ → ℂ := fun w => z + (r : ℂ) * w
  have hg (w : ℂ) : HasDerivAt g (r : ℂ) w := by
    simpa only [id_eq, mul_one, g] using
      ((hasDerivAt_id w).const_mul (r : ℂ)).const_add z
  have hmaps : MapsTo g unitDisk (X c s) := by
    intro w hw
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖z + (r : ℂ) * w - z‖ < r
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    change dist w 0 < 1 at hw
    rw [dist_zero_right] at hw
    simpa only [mul_one] using mul_lt_mul_of_pos_left hw hr
  have hg0 : g 0 = z := by simp [g]
  have hcontract := density_contract_on (unitDisk_hyperbolic 0 zero_mem_unitDisk)
    (hyperbolic_X hs (hmaps zero_mem_unitDisk)) zero_mem_unitDisk
    (fun w _ => (hg w).differentiableAt) hmaps
  rw [hg0, (hg 0).deriv, Complex.norm_real, Real.norm_of_nonneg hr.le,
    density_disk zero_mem_unitDisk] at hcontract
  apply (le_div_iff₀ hr).mpr
  simpa using hcontract

theorem threeMarked_lineBounds : threeMarked_lineBounds_type := by
  obtain ⟨m, hm, harray⟩ := hyperbolicDensity_vertical_array
  refine ⟨m, 4, hm, by norm_num, ?_⟩
  intro c l s A hs hA hAJ
  filter_upwards [eventually_edgeScale hs,
    eventually_edgeDisplacement hA hAJ (threeMarked_logGap hs)] with k hk ha
  intro z hz he
  change z ∈ Y c (s k) at hz
  change z.re = h c (s k) - 2 * A k at he
  change hyperbolicDensity (X c (s k)) z ≤ 4 / J (s k) ∧
    m / (1 + 2 * A k) ≤ hyperbolicDensity (Y c (s k)) z
  obtain ⟨α, hα⟩ := third_array hk
  have hdist : |z.re - h c (s k)| = 2 * A k := by
    rw [he, show h c (s k) - 2 * A k - h c (s k) = -(2 * A k) by ring,
      abs_neg, abs_of_nonneg (by linarith [ha.1] : 0 ≤ 2 * A k)]
  refine ⟨?_, by simpa only [hdist] using harray (open_Y c (s k)) hα z hz⟩
  have hb : Metric.ball z (J (s k) / 2) ⊆ X c (s k) := by
    intro w hw
    apply strip_subset_X hk
    have hnear : |w.re - z.re| < J (s k) / 2 :=
      (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
        : |w.re - z.re| ≤ ‖w - z‖).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    change |w.re - h c (s k)| < J (s k)
    rw [← sub_add_sub_cancel w.re z.re (h c (s k))]
    exact (abs_add_le ..).trans_lt (by linarith [ha.2, hdist])
  simpa only [div_div_eq_mul_div, show (2 : ℝ) * 2 = 4 by norm_num] using
    density_X_le_of_ball hk (half_pos hk.gap_pos) hb

/-- At a sufficiently large scale, changing from the metric of `Y` to that of
`X` does not increase the density on either edge in `Y`. -/
theorem threeMarked_edgeComparison {c : Parameter} {l : Filter ℕ}
    {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ}
    (hs : Admissible c l s) (hA : Tendsto A l atTop) (hAJ : A =o[l] (fun k => J (s k))) :
    ∀ᶠ k in l, ∀ z ∈ Y c (s k),
      (‖z‖ = d (s k) ∨ z.re = h c (s k) - 2 * A k) →
        hyperbolicDensity (X c (s k)) z ≤ hyperbolicDensity (Y c (s k)) z := by
  obtain ⟨m, hm, hcircle⟩ := threeMarked_circleBounds hs
  obtain ⟨n, M, hn, hM, hline⟩ := threeMarked_lineBounds
  have hJ : Tendsto (fun k => J (s k)) l atTop := threeMarked_logGap hs
  have hsmall := hAJ.bound (div_pos hn (mul_pos (by norm_num : 0 < (4 : ℝ)) hM))
  filter_upwards [hcircle, hline hs hA hAJ, eventually_edgeScale hs, tendsto_atTop.mp hA 0,
    tendsto_atTop.mp hJ (1 / m), tendsto_atTop.mp hJ (2 * M / n), hsmall]
    with k hc hl hk ha hj hj' hsA
  intro z hz he
  rcases he with hrad | hre
  · obtain ⟨hu, hd⟩ := hc z hz hrad
    have hpos : 0 < d (s k) := hk.a_pos.trans hk.a_lt_d
    have hlog : J (s k) ≤ Real.log (‖(s k).z 2‖ / d (s k)) := min_le_left _ _
    have hm' : 1 / Real.log (‖(s k).z 2‖ / d (s k)) ≤ m := by
      apply (div_le_iff₀ (hk.gap_pos.trans_le hlog)).mpr
      simpa [mul_comm] using (div_le_iff₀ hm).mp (hj.trans hlog)
    refine hu.trans (le_trans ?_ hd)
    change 1 / (d (s k) * Real.log (‖(s k).z 2‖ / d (s k))) ≤ m / d (s k)
    rw [mul_comm (d (s k)), ← div_div]
    exact div_le_div_of_nonneg_right hm' hpos.le
  · obtain ⟨hu, hd⟩ := hl z hz hre
    have half1 : 2 * M ≤ J (s k) * n := (div_le_iff₀ hn).mp hj'
    rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hk.gap_pos.le] at hsA
    have half2 : A k * (4 * M) ≤ n * J (s k) := by
      apply (le_div_iff₀ (mul_pos (by norm_num : 0 < (4 : ℝ)) hM)).mp
      simpa only [div_mul_eq_mul_div] using hsA
    refine hu.trans (le_trans ?_ hd)
    apply (div_le_div_iff₀ hk.gap_pos (by linarith)).mpr
    linarith

end YeChenExp
