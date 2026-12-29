import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D03_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D03_02
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Filter
open scoped Topology Real
namespace JointExpansions.AN19.Spectral
namespace TraceLimit

def cut (a t : ℝ) : ℝ := if t < a then 1 else 0

lemma approx (f : ℝ → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (a b : ℝ) (ha : ∀ t < a, f t = 0) (hb : ∀ t ≥ b, f t = 0)
    (G : (ℝ → ℂ) → Prop) (zero : G 0)
    (step : ∀ g, G g → ∀ x y : ℝ, y ≤ b → x ≤ y → ∀ c : ℂ,
      G (fun t => g t + c * ((cut y t : ℂ) - cut x t)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ g, G g ∧ ∀ t, ‖f t - g t‖ ≤ ε * cut b t := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hf) ε he
  let u := fun k : ℕ => min b (a + k * (δ/2))
  have aux (k : ℕ) : ∃ g, G g ∧ (∀ t < u k, ‖f t - g t‖ ≤ ε) ∧
      ∀ t ≥ u k, g t = 0 := by
    induction k with
    | zero =>
      refine ⟨0,zero,fun t ht => ?_,fun _ _ => rfl⟩
      have h : t < a := by simpa using (lt_min_iff.mp ht).2
      simp [ha t h,he.le]
    | succ k ih =>
      obtain ⟨g,hg,err,out⟩ := ih
      have hxy : u k ≤ u (k+1) := by
        unfold u
        apply min_le_min_left
        push_cast
        linarith
      refine ⟨_,step g hg (u k) (u (k+1)) (min_le_left ..) hxy (f (u k)),?_,?_⟩
      · intro t ht
        by_cases h : t < u k
        · simpa [cut,ht,h] using err t h
        have hdist : dist t (u k) < δ := by
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
          unfold u at *
          obtain ⟨h1,h2⟩ := lt_min_iff.mp ht
          push_cast at h2
          rw [min_def]
          split <;> linarith
        simpa [cut,ht,h,out t (le_of_not_gt h),dist_eq_norm] using (hu hdist).le
      · intro t ht
        simp [cut,not_lt.mpr ht,not_lt.mpr (hxy.trans ht),out t (hxy.trans ht)]
  obtain ⟨k,hk⟩ := exists_nat_gt ((b-a)/(δ/2))
  have ek : u k = b := min_eq_left (by linarith [(div_lt_iff₀ (by positivity : 0 < δ/2)).mp hk])
  obtain ⟨g,hg,err,out⟩ := aux k
  rw [ek] at err out
  refine ⟨g,hg,fun t => ?_⟩
  by_cases h : t < b
  · simpa [cut,h] using err t h
  simp [cut,h,hb t (le_of_not_gt h),out t (le_of_not_gt h)]

set_option maxHeartbeats 800000 in
lemma transfer {X : Type} [MeasurableSpace X] (μ : Measure X) (q : X → ℝ)
    (hq : Measurable q) (s : ℝ → Finset ℝ) (w : ℝ → ℝ → ℝ)
    (hw : ∀ h t, 0 ≤ w h t) (b : ℝ)
    (hi : ∀ a, Integrable (fun x => cut a (q x)) μ)
    (hl : ∀ a ≤ b, Tendsto (fun h => ∑ t ∈ s h, w h t * cut a t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, cut a (q x) ∂μ)))
    (f : ℝ → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (hb : ∀ t ≥ b, f t = 0) :
    Integrable (fun x => f (q x)) μ ∧
    Tendsto (fun h => ∑ t ∈ s h, (w h t : ℂ) * f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f (q x) ∂μ)) := by
  let A := fun (g : ℝ → ℂ) h => ∑ t ∈ s h, (w h t : ℂ) * g t
  let I := fun g : ℝ → ℂ => ∫ x, g (q x) ∂μ
  let G := fun g : ℝ → ℂ => Integrable (fun x => g (q x)) μ ∧
    Tendsto (A g) (𝓝[>] (0 : ℝ)) (𝓝 (I g))
  have gc (a : ℝ) (ha : a ≤ b) : G (fun t => (cut a t : ℂ)) := by
    refine ⟨(hi a).ofReal,?_⟩
    simpa [Function.comp_def,A,I,integral_complex_ofReal] using
      (Complex.continuous_ofReal.tendsto _).comp (hl a ha)
  have step : ∀ g, G g → ∀ x y : ℝ, y ≤ b → x ≤ y → ∀ c : ℂ,
      G (fun t => g t + c * ((cut y t : ℂ) - cut x t)) := by
    intro g hg x y hy hx c
    have gy := gc y hy
    have gx := gc x (hx.trans hy)
    have d := (gy.1.sub gx.1).const_mul c
    refine ⟨hg.1.add d,?_⟩
    unfold I
    erw [integral_add hg.1 d, integral_const_mul,integral_sub gy.1 gx.1]
    convert hg.2.add (((gy.2.sub gx.2)).const_mul c) using 1
    ext h : 1
    simp only [A,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  obtain ⟨a,ha⟩ := hs.bddBelow
  have low (t : ℝ) (ht : t < a) : f t = 0 := by
    by_contra ne
    exact ht.not_ge (ha (subset_tsupport f ne))
  have gz : G 0 := by simp [G,A,I]
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hf
  have fi : Integrable (fun x => f (q x)) μ := by
    apply ((hi b).const_mul B).mono' (hf.measurable.comp hq).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    by_cases h : q x < b
    · simp only [cut,h,ite_true,mul_one]
      exact hB _
    simp [cut,h,hb _ (le_of_not_gt h)]
  refine ⟨fi,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let M := ∫ x, cut b (q x) ∂μ
  have mp : 0 ≤ M := integral_nonneg fun x => by unfold cut; split <;> norm_num
  let δ := ε / (2*M+2)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg,err⟩ := approx f hf hs a b low hb G gz step δ dp
  have ei : ‖I f - I g‖ ≤ δ * M := by
    unfold I M
    rw [← integral_sub fi hg.1,← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hi b).const_mul δ)
      (Eventually.of_forall fun x => err (q x))
  filter_upwards [(hl b le_rfl).eventually (Iio_mem_nhds (show M < M+1 by linarith)),
    Metric.tendsto_nhds.mp hg.2 δ dp] with h hm ht
  have ea : ‖A f h - A g h‖ ≤ δ * (M+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_lt hm) dp.le)
    unfold A
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply norm_sum_le_of_le
    intro t _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw h t),
      mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (err t) (hw h t)
  change dist (A f h) (I f) < ε
  have de : δ * (2*M+2) = ε := div_mul_cancel₀ _ (by positivity)
  have tri := dist_triangle (A f h) (A g h) (I f)
  have tri' := dist_triangle (A g h) (I g) (I f)
  rw [dist_comm (I g) (I f)] at tri'
  rw [← dist_eq_norm] at ea ei
  linarith

open TorusEmbedding CubeEmbedding Bracketing
variable {n : ℕ}

lemma cutInt (hn : 1 ≤ n) (L : ℝ) (V : E n → ℝ) (hc : Continuous V) (a : ℝ) :
    Integrable (fun z : E n × E n => cut a (‖z.2‖^2 + V z.1))
      ((volume.restrict (cell L n)).prod volume) := by
  have hm : Measurable (fun z : E n × E n => cut a (‖z.2‖^2 + V z.1)) := by
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (by fun_prop) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro x
    have hs : {ξ : E n | ‖ξ‖ ^ 2 + V x < a} =
        Metric.ball (0 : E n) (Real.sqrt (max (a-V x) 0)) := by
      ext y
      simp only [Set.mem_ofPred_eq,Metric.mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _),
        lt_max_iff,not_lt.mpr (sq_nonneg ‖y‖),or_false,lt_sub_iff_add_lt]
    change Integrable (Set.indicator {ξ : E n | ‖ξ‖ ^ 2 + V x < a}
      (fun _ => (1 : ℝ))) volume
    rw [hs,integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const (measure_ball_lt_top.ne)
  · have e (t : ℝ) : ‖cut a t‖ = cut a t := by unfold cut; split <;> simp
    simp_rw [e]
    change IntegrableOn (fun x => ∫ ξ : E n, Set.indicator {ξ : E n | ‖ξ‖ ^ 2 + V x < a}
      (fun _ => (1 : ℝ)) ξ ∂euclideanVolume n) (cell L n) volume
    simp_rw [Weyl.fiber hn]
    have hc' : Continuous (fun x => Weyl.density n a (V x)) := by unfold Weyl.density; fun_prop
    have hk : IsCompact (closure (cell L n)) := rect_compact (fun _ => 0) (fun _ => L)
    exact (hc'.continuousOn.integrableOn_compact hk).mono_set subset_closure

lemma finiteSpectrum {p : FormData n} (h : SpectralInfo p) (b : ℝ) :
    ∃ s : Finset ℝ, ∀ t < b, t ∉ s → multiplicity p t = 0 := by
  classical
  obtain ⟨c,hr,⟨ι,B,t,he,fin,_⟩,_⟩ := h
  refine ⟨(fin b).toFinset.image t,fun z hz hn => ?_⟩
  rw [multiplicity_eq hr he z ∅]
  · rfl
  intro i
  simp only [Finset.notMem_empty,false_iff]
  intro hi
  exact hn (Finset.mem_image.mpr ⟨i,by simpa using (show t i ≤ b by rw [hi]; exact hz.le),hi⟩)

end TraceLimit
open TraceLimit TorusEmbedding Bracketing

set_option maxHeartbeats 800000 in
theorem smoothTrace : Expected.smoothTrace := by
  classical
  intro n hn L hL V hc hp f hf hs μ F
  obtain ⟨B,hB⟩ := hs.bddAbove
  let b := B + 1
  have hb (t : ℝ) (ht : b ≤ t) : f t = 0 := by
    by_contra ne
    have le : t ≤ B := hB (subset_tsupport f ne)
    unfold b at ht
    linarith
  let P := fun h : ℝ => if hh : 0 < h then torus hn L h hL hh V hc hp
    else torus hn L 1 hL one_pos V hc hp
  have sp (h : ℝ) : SpectralInfo (P h) := by
    unfold P
    split <;> apply torusInfo
  choose s hfin using fun h => finiteSpectrum (sp h) b
  let w := fun h t : ℝ => (2 * π * |h|)^n * (multiplicity (P h) t : ℝ)
  have hw : ∀ h t, 0 ≤ w h t := by intros; unfold w; positivity
  let q := fun z : E n × E n => ‖z.2‖^2 + V z.1
  let ν : Measure (E n × E n) := (volume.restrict (cell L n)).prod volume
  have hl (a : ℝ) (ha : a ≤ b) : Tendsto (fun h => ∑ t ∈ s h, w h t * cut a t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, cut a (q z) ∂ν)) := by
    unfold ν
    rw [integral_prod _ (cutInt hn L V hc a)]
    apply (weyl hn L hL V hc hp a false).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have eq : P h = torus hn L h hL hh V hc hp := dite_eq_left hh
    rw [dite_eq_left hh,← eq]
    change (2 * π * h)^n * (countBelow (P h) a : ℝ) = _
    have sub : Function.support (fun t => if t < a then multiplicity (P h) t else 0) ⊆
        ↑(s h) := by
      intro t ht
      by_contra out
      apply ht
      dsimp
      split
      · exact hfin h t (lt_of_lt_of_le ‹t < a› ha) out
      · rfl
    rw [countBelow,finsum_eq_sum_of_support_subset _ sub,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t < a <;> simp [cut,w,ht,abs_of_pos hh]
  obtain ⟨hi,ht⟩ := transfer ν q (by unfold q; fun_prop) s w hw b
    (cutInt hn L V hc) hl f hf hs hb
  refine ⟨hi,ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  have eq : P h = torus hn L h hL hh V hc hp := dite_eq_left hh
  rw [dite_eq_left hh,← eq,spectralTrace,tsum_eq_sum (s := s h),Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro t _
    simp [w,abs_of_pos hh,mul_assoc]
  intro t out
  by_cases htb : t < b
  · simp [hfin h t htb out]
  simp [hb t (le_of_not_gt htb)]

end JointExpansions.AN19.Spectral
