import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ResolventRange
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Topology
namespace FourVolumeAnalysis.AN09
universe u

abbrev rangeResolvent := @Specs.FourVolumeAnalysis.AN09.rangeResolvent
abbrev resolvent := @Specs.FourVolumeAnalysis.AN09.resolvent

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set (X × X)} {h s : ℝ}

private theorem range_spec (z : shiftRange B h) :
    ∃ a, (rangeResolvent B h z,a) ∈ B ∧ z.val = rangeResolvent B h z + h • a :=
  Classical.choose_spec (show ∃ x a, (x,a) ∈ B ∧ z.val = x + h • a from z.property)

private theorem shift_dist (hb : Accretive B) (hh : 0 < h)
    {x y a b : X} (ha : (x,a) ∈ B) (hc : (y,b) ∈ B) :
    dist x y ≤ dist (x + h • a) (y + h • b) := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_comm, ← smul_sub]
  exact hb ha hc h hh

theorem rangeResolvent_iff (hb : Accretive B) {h : ℝ} (hh : 0 < h)
    (z : shiftRange B h) (x : X) :
    rangeResolvent B h z = x ↔ ∃ a, (x,a) ∈ B ∧ z.val = x + h • a := by
  constructor
  · rintro rfl
    exact range_spec z
  · rintro ⟨a,ha,ea⟩
    obtain ⟨b,hc,eb⟩ := range_spec z
    have hd := shift_dist hb hh hc ha
    rw [← ea, ← eb, dist_self] at hd
    exact dist_le_zero.mp hd

theorem rangeResolvent_contraction (hb : Accretive B) {h : ℝ} (hh : 0 < h) :
    NonlinearContraction (rangeResolvent B h) := by
  apply LipschitzWith.mk_one
  intro z w
  obtain ⟨a,ha,ea⟩ := range_spec z
  obtain ⟨b,hc,eb⟩ := range_spec w
  have hd := shift_dist hb hh ha hc
  rw [← ea, ← eb] at hd
  exact hd

theorem resolvent_on_range {z : X} (hz : z ∈ shiftRange B h) :
    resolvent B h z = rangeResolvent B h ⟨z,hz⟩ := by
  unfold resolvent Specs.FourVolumeAnalysis.AN09.resolvent
  exact dite_eq_left hz

private theorem full_iff (hb : Accretive B) (hh : 0 < h)
    (hr : shiftRange B h = Set.univ) (z x : X) :
    resolvent B h z = x ↔ ∃ a, (x,a) ∈ B ∧ z = x + h • a := by
  have hz : z ∈ shiftRange B h := hr.symm ▸ Set.mem_univ z
  rw [resolvent_on_range hz]
  exact rangeResolvent_iff hb hh _ _

private theorem full_dist (hb : Accretive B) (hh : 0 < h)
    (hr : shiftRange B h = Set.univ) (z w : X) :
    dist (resolvent B h z) (resolvent B h w) ≤ dist z w := by
  obtain ⟨a,ha,ea⟩ := (full_iff hb hh hr z _).mp rfl
  obtain ⟨b,hc,eb⟩ := (full_iff hb hh hr w _).mp rfl
  have hd := shift_dist hb hh ha hc
  rw [← ea, ← eb] at hd
  exact hd

theorem resolvent_iff (hb : MAccretive B) {h : ℝ} (hh : 0 < h) (z x : X) :
    resolvent B h z = x ↔ ∃ a, (x,a) ∈ B ∧ z = x + h • a :=
  full_iff hb.1 hh (hb.2 h hh) z x

theorem resolvent_contraction (hb : MAccretive B) {h : ℝ} (hh : 0 < h) :
    NonlinearContraction (resolvent B h) :=
  LipschitzWith.mk_one (full_dist hb.1 hh (hb.2 h hh))

theorem shiftRange_step [CompleteSpace X] {B : Set (X × X)} (hb : Accretive B) {s h : ℝ} (hs : 0 < s)
    (hr : shiftRange B s = Set.univ) (hlt : s / 2 < h) :
    shiftRange B h = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hh : 0 < h := by linarith
  let q := s / h
  have hq : 0 < q := div_pos hs hh
  have hq2 : q < 2 := (div_lt_iff₀ hh).2 (by linarith)
  let f := fun x : X => resolvent B s (q • z + (1-q) • x)
  have hf : ContractingWith ⟨|1-q|, abs_nonneg _⟩ f := by
    constructor
    · change |1-q| < (1 : ℝ)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      refine (full_dist hb hs hr (q • z + (1-q) • x) (q • z + (1-q) • y)).trans ?_
      rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        dist_eq_norm]
      exact le_rfl
  let x := hf.fixedPoint f
  have hx : f x = x := hf.fixedPoint_isFixedPt
  obtain ⟨a,ha,ea⟩ := (full_iff hb hs hr (q • z + (1-q) • x) x).mp hx
  refine ⟨x,a,ha,?_⟩
  apply smul_right_injective X hq.ne'
  calc
    q • z = (q • z + (1-q) • x) - (1-q) • x := by abel
    _ = x + s • a - (1-q) • x := by rw [ea]
    _ = q • x + s • a := by module
    _ = q • (x + h • a) := by rw [smul_add, smul_smul, show q*h = s from div_mul_cancel₀ s hh.ne']

theorem mAccretive_of_shiftRange [CompleteSpace X] {B : Set (X × X)} (hb : Accretive B) {s : ℝ} (hs : 0 < s)
    (hr : shiftRange B s = Set.univ) : MAccretive B := by
  refine ⟨hb, ?_⟩
  intro h hh
  let t := fun n : ℕ => (3/4 : ℝ)^n * s
  have hp (n : ℕ) : 0 < t n := mul_pos (pow_pos (by norm_num) n) hs
  have all (n : ℕ) : shiftRange B (t n) = Set.univ := by
    induction n with
    | zero => simpa [t] using hr
    | succ n ih =>
      apply shiftRange_step hb (hp n) ih
      have e : t (n+1) = 3/4 * t n := by simp only [t, pow_succ', mul_assoc]
      rw [e]
      linarith [hp n]
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num)).mul_const s
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hh)).exists
  exact shiftRange_step hb (hp n) (all n) (by linarith [show t n < h from hn])

theorem resolvent_shift (hb : MAccretive B) (hh : 0 < h) {x a : X} (ha : (x,a) ∈ B) :
    resolvent B h (x + h • a) = x :=
  (resolvent_iff hb hh _ _).mpr ⟨a,ha,rfl⟩

theorem isClosed_of_mAccretive (hb : MAccretive B) : IsClosed B := by
  have hc : Continuous (resolvent B 1) :=
    (show LipschitzWith 1 (resolvent B 1) from resolvent_contraction hb one_pos).continuous
  have e : B = {p : X × X | resolvent B 1 (p.1 + p.2) = p.1} := by
    ext ⟨x,a⟩
    change (x,a) ∈ B ↔ resolvent B 1 (x + a) = x
    rw [resolvent_iff hb one_pos]
    simp
  rw [e]
  exact isClosed_eq (hc.comp (continuous_fst.add continuous_snd)) continuous_fst

theorem norm_resolvent_sub_le (hb : MAccretive B) {h : ℝ} (hh : 0 < h)
    {x a : X} (ha : (x,a) ∈ B) : ‖resolvent B h x - x‖ ≤ h * ‖a‖ := by
  have hd := full_dist hb.1 hh (hb.2 h hh) x (x + h • a)
  rw [resolvent_shift hb hh ha, dist_eq_norm, dist_comm x, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hd
  exact hd

theorem tendsto_resolvent (hb : MAccretive B) {x : X} (hx : x ∈ closure (graphDomain B)) :
    NormConverges (fun h => resolvent B h x) (𝓝[>] 0) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by linarith)
  obtain ⟨a,ha⟩ := hy
  have ht : Tendsto (fun h : ℝ => h * ‖a‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const ‖a‖
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds
    (show 0 < ε/3 by linarith))] with h hh hsmall
  have hp : 0 < h := hh
  have hd := norm_resolvent_sub_le hb hp (x := y) (a := a) ha
  rw [← dist_eq_norm] at hd
  change dist (resolvent B h x) x < ε
  have hc := full_dist hb.1 hp (hb.2 h hp) x y
  have ht₁ := dist_triangle (resolvent B h x) (resolvent B h y) x
  have ht₂ := dist_triangle (resolvent B h y) y x
  rw [dist_comm y x] at ht₂
  linarith [show h * ‖a‖ < ε/3 from hsmall]

end FourVolumeAnalysis.AN09
