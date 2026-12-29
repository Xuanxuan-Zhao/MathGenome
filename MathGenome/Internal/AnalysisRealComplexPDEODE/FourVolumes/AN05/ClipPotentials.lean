import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ClipPotentials
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SmoothMax
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_REGULARIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace FourVolumes.AN05
namespace Clip
open Radial Regularization
open private ofTest testLine addPsh maxPsh scalePsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
open private Hess Q Qsum Qsecond traceH traceCriterion Qsmooth from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
variable {n : ℕ} {D U : Set (Cn n)} {b : Cn n → ℝ}

lemma restrict (hb : IsPlurisubharmonicOn D (fun z => ↑(b z)))
    (ho : IsOpen U) (hs : U ⊆ D) : IsPlurisubharmonicOn U (fun z => ↑(b z)) := by
  apply ofTest ho ⟨hb.2.1.1.mono hs,fun _ _ => EReal.coe_ne_top _⟩
  intro a v hv t ht
  exact ⟨D,hb.1,hs ht,fun _ hr hd => testLine hb a v hv t hr hd⟩

lemma shift (hb : IsPlurisubharmonicOn D (fun z => ↑(b z))) (C : ℝ) :
    IsPlurisubharmonicOn D (fun z => ↑(b z - C)) := by
  have hc : IsPlurisubharmonicOn D (fun _ => ((-C : ℝ) : EReal)) := by
    apply (traceCriterion hb.1 contDiffOn_const).mpr
    intros
    simp [traceH, Hess]
  simpa only [sub_eq_add_neg,EReal.coe_add] using addPsh hb hc

lemma qdiff : ContDiff ℝ ∞ (Q (n := n)) := by
  have e : Q (n := n) = fun v => ∑ j, Complex.normSq (v j) := by
    funext v
    simp [Qsum,Complex.normSq_eq_norm_sq]
  rw [e]
  apply ContDiff.sum
  intro j _
  simp only [Complex.normSq_apply]
  have re := Complex.reCLM.contDiff (n := ∞) |>.comp (contDiff_apply ℝ (fun _ : Fin n => ℂ) j)
  have im := Complex.imCLM.contDiff (n := ∞) |>.comp (contDiff_apply ℝ (fun _ : Fin n => ℂ) j)
  exact (re.mul re).add (im.mul im)

lemma barrier (ho : IsOpen U) (a : Cn n) (R A : ℝ) (ha : 0 < A) :
    let h := fun z => A * (euclideanDist z a ^ 2 - R ^ 2)
    ContDiff ℝ ∞ h ∧ IsPlurisubharmonicOn U (fun z => ↑(h z)) := by
  have hq : IsPlurisubharmonicOn univ (fun z : Cn n => ↑(Q z)) := by
    apply (traceCriterion isOpen_univ Qsmooth.contDiffOn).mpr
    intro z _ v _
    rw [traceH,Qsecond,Qsecond]
    unfold Q
    positivity
  have hd : ContDiff ℝ ∞ (fun z => Q (z-a)) := qdiff.comp (contDiff_id.sub contDiff_const)
  have ht : IsPlurisubharmonicOn U (fun z => ↑(Q (z-a))) := by
    apply ofTest ho ⟨(continuous_coe_real_ereal.comp hd.continuous).continuousOn.upperSemicontinuousOn,
      fun _ _ => EReal.coe_ne_top _⟩
    intro x v hv t _
    refine ⟨univ,isOpen_univ,mem_univ _,fun r hr _ => ?_⟩
    have eq : (fun w : ℂ => (Q (x + w • v - a) : EReal)) =
        (fun w : ℂ => (Q (x-a + w • v) : EReal)) := by
      funext w
      rw [show x + w • v - a = x - a + w • v by abel]
    simp only [Function.comp_apply]
    rw [eq]
    exact testLine hq (x-a) v hv t hr (fun _ _ => mem_univ _)
  refine ⟨contDiff_const.mul (hd.sub contDiff_const),?_⟩
  simpa only [EReal.coe_mul,Q,euclideanDist] using scalePsh (shift ht (R^2)) ha

lemma kernel (n : ℕ) : ∃ ρ : Cn n → ℝ, IsRadialMollifier ρ := by
  let g := fun z : Cn n => Real.smoothTransition (1 - Q z)
  have gd : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (contDiff_const.sub qdiff)
  have gp : 0 ≤ g := fun _ => Real.smoothTransition.nonneg _
  have gs : Function.support g ⊆ euclideanBall 0 1 := by
    intro x hx
    change euclideanLength (x-0) < 1
    rw [sub_zero]
    by_contra! he
    exact hx (Real.smoothTransition.zero_of_nonpos (by unfold Q; nlinarith))
  have gc : HasCompactSupport g :=
    (compact 0 (by norm_num : (0 : ℝ) ≤ 1)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => show euclideanDist x 0 ≤ 1 from le_of_lt (gs hx)) (compact 0 (by norm_num : (0 : ℝ) ≤ 1)).isClosed)
  let I := ∫ x, g x ∂lebesgueVolume n
  letI : (lebesgueVolume n).IsOpenPosMeasure := by unfold lebesgueVolume; infer_instance
  letI : IsFiniteMeasureOnCompacts (lebesgueVolume n) := by unfold lebesgueVolume; infer_instance
  have hi : 0 < I := gd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    gc gp (x := 0) (by simp [g,Q,euclideanLength])
  refine ⟨fun z => I⁻¹ * g z,contDiff_const.mul gd,fun z => mul_nonneg
    (inv_nonneg.mpr hi.le) (gp z),?_,?_,?_⟩
  · intro z w he
    simp only [g,Q,he]
  · exact fun z hz => gs (show g z ≠ 0 from fun he => hz (by simp [he]))
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hi.ne'


lemma approx {h : Cn n → ℝ} {d : ℝ} (hd : 0 < d)
    (ho : IsOpen U) (hs : U ⊆ D) (hr : U ⊆ smoothingRegion D d)
    (hb : IsPlurisubharmonicOn D (fun z => ↑(b z))) (hu : ∀ z ∈ D, b z ≤ -1)
    (hc : ContDiff ℝ ∞ h) (hp : IsPlurisubharmonicOn U (fun z => ↑(h z))) :
    ∃ f : ℕ → Cn n → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (f j) U ∧ IsPlurisubharmonicOn U (fun z => ↑(f j z))) ∧
      ∀ z ∈ U, Antitone (fun j => f j z) ∧ Tendsto (fun j => f j z) atTop (𝓝 (max (b z) (h z))) ∧
        ∀ j, max (b z) (h z) ≤ f j z ∧ (-1/2 < h z → f j z = h z) := by
  obtain ⟨ρ,hρ⟩ := kernel n
  obtain ⟨M,hm,hl⟩ := smoothMax
  obtain ⟨w,hw,hw0,hwt⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let e := fun j => min (w j) (min d (1/2))
  have ep (j) : 0 < e j := lt_min (hw0 j) (lt_min hd (by norm_num))
  have em : Antitone e := fun _ _ hij => min_le_min (hw.antitone hij) le_rfl
  have et : Tendsto e atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_nhdsWithin_iff.mp hwt).1 (fun j => (ep j).le) (fun j => min_le_left _ _),
      Eventually.of_forall ep⟩
  let u := fun z => (b z : EReal)
  have hn : ∀ x ∈ D, ∃ a ∈ connectedComponentIn D x, u a ≠ ⊥ :=
    fun x hx => ⟨x,mem_connectedComponentIn hx,EReal.coe_ne_bot _⟩
  have sub (j) : U ⊆ smoothingRegion D (e j) := by
    intro z hz
    obtain ⟨r,hdr,hrd⟩ := hr hz
    exact ⟨r,lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) hdr,hrd⟩
  let g := fun j => conv u ρ (e j)
  refine ⟨fun j z => M (e j) (g j z,h z),?_,?_⟩
  · intro j
    obtain ⟨cg,pg⟩ := psh hb hn hρ (ep j)
    have H := (hm _ (ep j)).2.2.2.2 (cg.mono (sub j)) hc.contDiffOn (restrict pg ho (sub j)) hp
    exact ⟨H.1,H.2.1⟩
  intro z hz
  have down (j) := compare hb hn hρ (ep j) (region_ball (sub j hz))
  have bounds (j) := (hm _ (ep j)).2.2.2.1 (g j z) (h z)
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact ((hm _ (ep j)).2.2.1 (show (g j z,h z) ≤ (g i z,h z) from
      ⟨(down i).2 _ (ep j) (em hij),le_rfl⟩)).trans
        ((hl (g i z) (h z)).1 (ep j) (ep i) (em hij))
  · have tg : Tendsto (fun j => g j z) atTop (𝓝 (b z)) := by
      have ht := joint hb hn hρ (hs hz) et (w := fun _ => z) tendsto_const_nhds tendsto_const_nhds
      simpa only [Function.comp_def,EReal.toReal_coe] using
        (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp ht
    have tm := tg.max (tendsto_const_nhds (x := h z))
    have te := (tendsto_nhdsWithin_iff.mp et).1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tm
      (by simpa only [zero_div,add_zero] using tm.add (te.div_const 2))
      (fun j => (bounds j).2.1) (fun j => (bounds j).2.2)
  · intro j
    refine ⟨(max_le_max (EReal.coe_le_coe_iff.mp (down j).1) le_rfl).trans (bounds j).2.1,?_⟩
    intro hh
    have hg : g j z ≤ -1 := (deficit hb hn hρ (ep j) (region_ball (sub j hz))
      (M := -1) (fun y hy => EReal.coe_le_coe_iff.mpr (hu y (region_ball (sub j hz) hy)))).2
    have he : e j ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ((bounds j).1 (by linarith [neg_le_abs (g j z - h z)])).trans (max_eq_right (by linarith))

lemma radii {M r R : ℝ} (hm : 0 < M) (hr : 0 < r) (hR : r < R) :
    ∃ A s t : ℝ, 0 < A ∧ r < s ∧ s < t ∧ t < R ∧
      (∀ x : ℝ, 0 ≤ x → x < s → A * (x^2 - R^2) ≤ -M) ∧
      ∀ x : ℝ, t < x → -1/2 < A * (x^2 - R^2) := by
  obtain ⟨s,hrs,hs⟩ := exists_between hR
  have hpos : 0 < R^2 - s^2 := by nlinarith
  let A := M / (R^2 - s^2)
  have ha : 0 < A := div_pos hm hpos
  have hc : Continuous (fun x : ℝ => A * (x^2 - R^2)) := by fun_prop
  have he : ∀ᶠ x in 𝓝[<] R, -1/2 < A * (x^2 - R^2) :=
    hc.continuousWithinAt.eventually (lt_mem_nhds (by simp; norm_num))
  obtain ⟨t,ht,hst,htr⟩ := (he.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hs)).and self_mem_nhdsWithin)).exists
  refine ⟨A,s,t,ha,hrs,hst,htr,?_,?_⟩
  · intro x hx hxs
    have eq : A * (R^2 - s^2) = M := div_mul_cancel₀ _ hpos.ne'
    nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ s^2 by nlinarith) ha.le]
  · intro x hx
    exact ht.trans_le (mul_le_mul_of_nonneg_left (by nlinarith) ha.le)

end Clip
open Clip
open private maxPsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure

theorem clipPotentials : Specs.clipPotentials := by
  intro n m D a r R ho hr hR hD u v hu hv hloc hlim
  have hR0 := (hr.trans hR).le
  have hk := Radial.compact a hR0
  obtain ⟨δ,hδ,hKD⟩ := hk.exists_cthickening_subset_open ho hD
  let K := Metric.cthickening δ (euclideanClosedBall a R)
  have hK : IsCompact K := hk.cthickening
  let G := interior K
  have hG : IsOpen G := isOpen_interior
  have hGD : G ⊆ D := interior_subset.trans hKD
  have hBG : euclideanClosedBall a R ⊆ G :=
    subset_interior_iff_mem_nhdsSet.mpr (Metric.cthickening_mem_nhdsSet _ hδ)
  have hne : K.Nonempty := ⟨a, interior_subset (hBG (by
    simpa [euclideanClosedBall,euclideanDist,euclideanLength] using hR0))⟩
  obtain ⟨d,hd,hs⟩ := (eventually_mem_nhdsWithin.and
    (Regularization.small hG hk hBG)).exists
  change 0 < d at hd
  let U := G ∩ smoothingRegion G d
  have hU : IsOpen U := hG.inter (Regularization.region_open hG hd)
  have hUG : U ⊆ G := inter_subset_left
  have hBU : euclideanClosedBall a R ⊆ U := subset_inter hBG hs
  have up (i : Fin m) : ∃ c : ℝ, ∀ z ∈ K, u i 0 z ≤ c := by
    obtain ⟨x,_,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hK
      ((hu i 0).2.1.1.mono hKD)
    exact ⟨u i 0 x,fun _ hz => EReal.coe_le_coe_iff.mp (hm hz)⟩
  choose c hc using up
  choose l hl using fun i => hloc i K hK hKD
  obtain ⟨P,hP⟩ := Finite.bddAbove_range c
  obtain ⟨L,hL⟩ := Finite.bddAbove_range l
  let C := P + 1
  let M := |L| + |C| + 1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨A,s,t,hA,hrs,hst,htr,low,high⟩ := radii hM hr hR
  obtain ⟨hcH,hpH⟩ := barrier hU a R A hA
  refine ⟨C,M,A,s,t,U,hM,hA,hrs,hst,htr,hU,hBU,hUG.trans hGD,?_⟩
  intro h clip
  refine ⟨hcH,hpH,?_,?_⟩
  · intro i z hz
    obtain ⟨hm,ht⟩ := hlim i z (hGD (hUG hz))
    exact ⟨fun _ _ hij => max_le_max (sub_le_sub (hm hij) le_rfl) le_rfl,
      (ht.sub_const C).max tendsto_const_nhds⟩
  intro i b hb
  have pb : IsPlurisubharmonicOn D (fun z => ↑(b z)) := by
    rcases hb with rfl | ⟨k,rfl⟩
    · exact hv i
    · exact hu i k
  have bound (z) (hz : z ∈ G) : -M ≤ b z - C ∧ b z - C ≤ -1 := by
    have hkz : z ∈ K := interior_subset hz
    obtain ⟨hm,ht⟩ := hlim i z (hGD hz)
    have hh : v i z ≤ b z ∧ b z ≤ u i 0 z := by
      rcases hb with rfl | ⟨k,rfl⟩
      · exact ⟨le_rfl,hm.le_of_tendsto ht _⟩
      · exact ⟨hm.le_of_tendsto ht _,hm (Nat.zero_le _)⟩
    have h1 : |v i z| ≤ L := (hl i z hkz).trans (hL (mem_range_self i))
    have h2 : u i 0 z ≤ P := (hc i z hkz).trans (hP (mem_range_self i))
    constructor
    · unfold M
      linarith [le_abs_self L,le_abs_self C,neg_le_abs (v i z),hh.1]
    · unfold C
      linarith [hh.2]
  have ps := shift (Clip.restrict pb hG hGD) C
  refine ⟨fun z hz => bound z (hUG hz),?_,?_,?_,?_⟩
  · have eq (x y : ℝ) : (↑(max x y) : EReal) = max (x : EReal) (y : EReal) :=
      (show Monotone (fun z : ℝ => (z : EReal)) from
        fun _ _ he => EReal.coe_le_coe_iff.mpr he).map_max
    simp only [clip,eq]
    exact maxPsh (Clip.restrict ps hU hUG) hpH
  · intro z hz
    have hzG := hBG (show euclideanDist z a ≤ R from
      ((show euclideanDist z a < s from hz).trans (hst.trans htr)).le)
    exact max_eq_left ((low _ (Radial.len_nonneg (z-a)) hz).trans (bound z hzG).1)
  · intro z hz htz
    have ht : -1/2 < h z := high _ htz
    exact max_eq_right ((bound z (hUG hz)).2.trans (by linarith))
  · obtain ⟨f,hf,hfz⟩ := approx hd hU hUG inter_subset_right ps
      (fun z hz => (bound z hz).2) hcH hpH
    refine ⟨f,hf,fun z hz => ⟨(hfz z hz).1,(hfz z hz).2.1,fun j => ?_⟩⟩
    exact ⟨((hfz z hz).2.2 j).1,fun ht => ((hfz z hz).2.2 j).2 (high _ ht)⟩

end FourVolumes.AN05
