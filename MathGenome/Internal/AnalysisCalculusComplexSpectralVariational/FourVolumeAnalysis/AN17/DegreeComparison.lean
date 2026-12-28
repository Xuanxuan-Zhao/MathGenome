import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeData
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SmoothChoice
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_01
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 Forms Set MeasureTheory
open scoped ContDiff Topology
open private eval_smooth from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PullbackHomotopy

variable {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n} {G H : E n → E n} {w v : field n n}

theorem boundaryDistance_pos (hf : admissible F U y) (hn : 1 ≤ n) (hu : U.Nonempty) :
    0 < boundaryDistance F U y := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hne : U ≠ univ := by
    intro h
    have hc := hf.2.1.isCompact_closure
    rw [h, closure_univ] at hc
    exact (not_compactSpace_iff.mpr inferInstance) (isCompact_univ_iff.mp hc)
  have hc := hf.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact ((hc.image_of_continuousOn (hf.2.2.1.mono frontier_subset_closure)).isClosed.notMem_iff_infDist_pos
    ((nonempty_frontier_iff.mpr ⟨hu,hne⟩).image F)).mp hf.2.2.2

lemma centeredBox_mem {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    centeredBox y r ∈ 𝓝 y := by
  change {z : E n | ∀ i, |z i - y i| < r i} ∈ _
  rw [ofPred_forall]
  apply Filter.iInter_mem.mpr
  intro i
  have h : Continuous (fun z : E n => |z i - y i|) :=
    ((EuclideanSpace.proj i).continuous.sub continuous_const).abs
  exact (isOpen_lt h continuous_const).mem_nhds (by simpa using hr i)

lemma exists_unitForm {V : Set (E n)} (hy : V ∈ 𝓝 y) :
    ∃ w : field n n, smooth w ∧ integral univ w = 1 ∧ tsupport w ⊆ V := by
  obtain ⟨a,ha,_,_,hs,hi⟩ := smoothDensity volume y hy
  let b := AN02.Forms.equiv n n (volumeForm n)
  refine ⟨fun x => a x • b, ha.smul contDiff_const, ?_, ?_⟩
  · have hb : b (standardBasis n) = 1 := by
      change b.toAlternatingMap (standardBasis n) = 1
      rw [show b.toAlternatingMap = _ from AN02.Forms.volumeDet n, Module.Basis.det_self]
    unfold Forms.integral
    rw [setIntegral_univ]
    simpa [top, AN02.Forms.coefficient, hb] using hi
  · refine Subset.trans (closure_mono ?_) hs
    intro x hx h
    exact hx (by simp [h])

lemma exists_testForm (y : E n) {δ : ℝ} (hd : 0 < δ) :
    ∃ w, testForm y δ w := by
  have hc : Continuous (fun x : Fin n → ℝ => (WithLp.toLp 2 x : E n)) := by fun_prop
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (x := y.ofLp) (Metric.ball_mem_nhds y hd))
  have hm := centeredBox_mem (y := y) (r := fun _ => r) (fun _ => hr)
  obtain ⟨w, hw, hi, hs⟩ := exists_unitForm hm
  refine ⟨w, hw, hi, _, fun _ => hr, hs, ?_⟩
  intro z hz
  apply @hsub z.ofLp
  exact (dist_pi_lt_iff hr).mpr fun i => by rw [Real.dist_eq]; exact hz i

theorem exists_choice (hf : admissible F U y) (hn : 1 ≤ n) (hu : U.Nonempty)
    (ε : ℝ) (he : 0 < ε) :
    ∃ G w, choice F U y G w ∧ approximation F U ε G ∧ testForm y ε w := by
  let d := boundaryDistance F U y / 4
  have hd : 0 < d := div_pos (boundaryDistance_pos hf hn hu) (by norm_num)
  have h := lt_min hd he
  obtain ⟨G,V,ho,hs,hg,η,hη,hb⟩ :=
    smoothApproximation hf.2.1.isCompact_closure F hf.2.2.1 h
  obtain ⟨w,hw,hi,r,hr,hsw,hbox⟩ := exists_testForm y h
  have aux (δ : ℝ) (hl : min d ε ≤ δ) : approximation F U δ G ∧ testForm y δ w :=
    ⟨⟨⟨V,ho,hs,hg⟩,η,hη.trans_le hl,fun x hx => by simpa [dist_eq_norm] using hb x hx⟩,
      hw,hi,r,hr,hsw,hbox.trans (Metric.ball_subset_ball hl)⟩
  exact ⟨G,w,⟨hf,hn,hu,aux d (min_le_left _ _)⟩,aux ε (min_le_right _ _)⟩

lemma approximation.smoothAt {δ : ℝ} (hg : approximation F U δ G) :
    ∀ x ∈ closure U, ContDiffAt ℝ ∞ G x := by
  obtain ⟨V,ho,hs,h⟩ := hg.1
  exact fun x hx => h.contDiffAt (ho.mem_nhds (hs hx))

lemma approximation.mem_ball {δ : ℝ} (hg : approximation F U δ G)
    {x : E n} (hx : x ∈ closure U) : G x ∈ Metric.ball (F x) δ := by
  obtain ⟨η,hη,h⟩ := hg.2
  rw [Metric.mem_ball, dist_eq_norm]
  exact (h x hx).trans_lt hη

private lemma separated {x z : E n} (hx : x ∈ frontier U)
    (hz : z ∈ Metric.ball (F x) (boundaryDistance F U y / 4)) :
    z ∉ Metric.ball y (boundaryDistance F U y / 4) := by
  intro h
  have hd : boundaryDistance F U y ≤ dist y (F x) :=
    Metric.infDist_le_dist_of_mem (mem_image_of_mem F hx)
  rw [Metric.mem_ball, dist_comm] at h
  rw [Metric.mem_ball] at hz
  linarith [dist_triangle y z (F x), dist_nonneg (x := y) (y := F x)]

lemma testForm.support_ball {δ : ℝ} (hw : testForm y δ w) : tsupport w ⊆ Metric.ball y δ := by
  obtain ⟨_,_,hs,hb⟩ := hw.2.2
  exact hs.trans hb

lemma compare_maps (hf : admissible F U y) (hn : 1 ≤ n)
    (hg : approximation F U (boundaryDistance F U y / 4) G)
    (hh : approximation F U (boundaryDistance F U y / 4) H)
    (hw : testForm y (boundaryDistance F U y / 4) w) :
    choiceIntegral U G w = choiceIntegral U H w := by
  cases n with
  | zero => omega
  | succ k =>
    let P := fun z : ℝ × E (k+1) => (1 - z.1) • G z.2 + z.1 • H z.2
    have hp : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closure U, ContDiffAt ℝ ∞ P z := by
      intro z hz
      exact ((contDiffAt_const.sub contDiffAt_fst).smul
        ((hg.smoothAt _ hz.2).comp z contDiffAt_snd)).add
          (contDiffAt_fst.smul ((hh.smoothAt _ hz.2).comp z contDiffAt_snd))
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, P (t,x) ∉ tsupport w := by
      intro t ht x hx h
      have hc := frontier_subset_closure hx
      exact separated hx ((convex_ball _ _) (hg.mem_ball hc) (hh.mem_ball hc)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)) (hw.support_ball h)
    simpa [P,choiceIntegral] using homotopy_integral_eq U P w hf.1 hf.2.1 hp hw.1 hb

lemma integrable_pullback (hb : Bornology.IsBounded U)
    (hg : ∀ x ∈ closure U, ContDiffAt ℝ ∞ G x) (hw : smooth w) :
    IntegrableOn (top (pullback G w)) U := by
  have hc : ContinuousOn (top (pullback G w)) (closure U) :=
    fun x hx => (eval_smooth (hg x hx) hw (standardBasis n)).continuousAt.continuousWithinAt
  exact (hc.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- Comparison in any common centered box, including for forms concentrated
near a regular value different from the center. -/
lemma compare_in_box (hf : admissible F U y) (hn : 1 ≤ n)
    (hg : approximation F U (boundaryDistance F U y / 4) G)
    {r : Fin n → ℝ} (hb : centeredBox y r ⊆ Metric.ball y (boundaryDistance F U y / 4))
    (hw : smooth w) (iw : integral univ w = 1) (sw : tsupport w ⊆ centeredBox y r)
    (hv : smooth v) (iv : integral univ v = 1) (sv : tsupport v ⊆ centeredBox y r) :
    choiceIntegral U G w = choiceIntegral U G v := by
  cases n with
  | zero => omega
  | succ k =>
    let I := fun i => Metric.ball (y i) (r i)
    have e : centeredBox y r = {z : E (k+1) | ∀ i, z i ∈ I i} := by
      ext z
      simp [centeredBox, I, Metric.mem_ball, Real.dist_eq]
    have compact (a : field (k+1) (k+1)) (s : tsupport a ⊆ centeredBox y r) :
        HasCompactSupport a :=
      (isCompact_closedBall y (boundaryDistance F U y / 4)).of_isClosed_subset
        (isClosed_tsupport a) (s.trans (hb.trans Metric.ball_subset_closedBall))
    obtain ⟨α,ha,_,sa,da⟩ := testForms_exact I (fun _ => Metric.isOpen_ball)
      (fun _ => convex_ball _ _) w v hw hv (compact w sw) (compact v sv)
      (e ▸ sw) (e ▸ sv) iw iv
    rw [← e] at sa
    have h := integral_pullback_exterior_zero U G α hf.1 hf.2.1 hg.smoothAt ha
      (fun x hx h => separated hx (hg.mem_ball (frontier_subset_closure hx)) (hb (sa h)))
    rw [da] at h
    apply sub_eq_zero.mp
    unfold choiceIntegral Forms.integral
    rw [← integral_sub (integrable_pullback hf.2.1 hg.smoothAt hw)
      (integrable_pullback hf.2.1 hg.smoothAt hv)]
    exact h

/-- The intersection of the two allowed boxes is a neighborhood of the center.
A unit form there gives a common comparison without rescaling either form. -/
lemma compare_tests (hf : admissible F U y) (hn : 1 ≤ n)
    (hg : approximation F U (boundaryDistance F U y / 4) G)
    (hw : testForm y (boundaryDistance F U y / 4) w)
    (hv : testForm y (boundaryDistance F U y / 4) v) :
    choiceIntegral U G w = choiceIntegral U G v := by
  obtain ⟨aw,iw,r,hr,sw,br⟩ := hw
  obtain ⟨av,iv,s,hs,sv,bs⟩ := hv
  obtain ⟨u,au,iu,su⟩ := exists_unitForm
    (Filter.inter_mem (centeredBox_mem (y := y) hr) (centeredBox_mem hs))
  exact (compare_in_box hf hn hg br aw iw sw au iu (su.trans inter_subset_left)).trans
    (compare_in_box hf hn hg bs au iu (su.trans inter_subset_right) av iv sv)

theorem choiceIntegral_eq (h : choice F U y G w) (h' : choice F U y H v) :
    choiceIntegral U G w = choiceIntegral U H v :=
  (compare_maps h.1 h.2.1 h.2.2.2.1 h'.2.2.2.1 h.2.2.2.2).trans
    (compare_tests h.1 h.2.1 h'.2.2.2.1 h.2.2.2.2 h'.2.2.2.2)

end FourVolumeAnalysis.AN17.Brouwer
