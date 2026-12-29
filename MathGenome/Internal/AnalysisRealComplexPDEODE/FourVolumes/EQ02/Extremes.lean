import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Extremes
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StrictOrder
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeanoBox
import Mathlib.Analysis.Calculus.MeanValue

open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace FourVolumes.EQ02

variable {s η h b M : ℝ} {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
local notation "J" => Icc s (s+h)
local notation "Q" => Set.prod (Icc s (s+h)) (closedBall η b)

private theorem compactLimit (hf : ContinuousOn (Function.uncurry f) U)
    (sub : Q ⊆ U) (bound : ∀ p ∈ Q, ‖f p.1 p.2‖ ≤ M)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (hd1 : ∀ n, ‖d n‖ ≤ 1)
    {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, ClassicalIVP Q (fun t x => f t x + d n) J (u n) s (η + d n)) :
    ∃ x, ClassicalIVP U f J x s η ∧ (∀ t ∈ J, dist (x t) η ≤ M*(t-s)) ∧
      ∃ φ : ℕ → ℕ, ∀ t ∈ J, Tendsto (fun n => u (φ n) t) atTop (𝓝 (x t)) := by
  have bd (n : ℕ) (t : ℝ) (ht : t ∈ J) : ‖f t (u n t) + d n‖ ≤ M+1 :=
    (norm_add_le _ _).trans (add_le_add (bound _ ((hu n).1.2.1 t ht)) (hd1 n))
  let F : ℕ → BoundedContinuousFunction (J) ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨_, (hu n).1.2.2.1.domRestrict⟩
  have eqc : Equicontinuous ((↑) : range F → (J) → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r => (M+1)*r)
      (by simpa using (tendsto_id.const_mul (M+1) :
        Tendsto (fun r : ℝ => (M+1)*r) (𝓝 0) (𝓝 ((M+1)*0))))
    rintro t r ⟨_, n, rfl⟩
    change dist (u n t) (u n r) ≤ (M+1) * dist (t : ℝ) (r : ℝ)
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_Icc s (s+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hu n).1.2.2.2.2 (bd n) r.property t.property
  have hc : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall η b) _
      (by rintro _ t ⟨n, rfl⟩; exact ((hu n).1.2.1 t t.property).2) eqc
  obtain ⟨v, _, φ, hφ, hv⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let x := fun t : ℝ => if ht : t ∈ J then v ⟨t, ht⟩ else η
  have ex (t : J) : x t = v t := by simp only [x, dif_pos t.property]
  have cx : ContinuousOn x (J) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact v.continuous.congr (fun t => (ex t).symm)
  have lim (t : ℝ) (ht : t ∈ J) : Tendsto (fun n => u (φ n) t) atTop (𝓝 (x t)) := by
    rw [show x t = v ⟨t, ht⟩ from ex ⟨t, ht⟩]
    exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hv).tendsto_at ⟨t, ht⟩
  have gx : GraphIn (Q) (J) x := fun t ht => ⟨ht,
    isClosed_closedBall.mem_of_tendsto (lim t ht)
      (.of_forall fun n => ((hu (φ n)).1.2.1 t ht).2)⟩
  have hs := (hu 0).2.1
  have dl : Tendsto (fun n => d (φ n)) atTop (𝓝 0) := hd.comp hφ.tendsto_atTop
  have sol : ClassicalIVP U f (J) x s η := by
    apply (ivp_iff_integral (hu 0).1.1 hs (fun t ht => sub (gx t ht)) cx hf).mpr
    intro t ht
    have incl : Ι s t ⊆ J := by
      rw [uIoc_of_le ht.1]
      exact fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
    have hi : Tendsto (fun n => ∫ r in s..t, f r (u (φ n) r) + d (φ n)) atTop
        (𝓝 (∫ r in s..t, f r (x r))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M+1)
      · exact .of_forall fun n =>
          ((hu (φ n)).1.2.2.2.1.mono incl).aestronglyMeasurable measurableSet_uIoc
      · exact .of_forall fun n => ae_of_all _ fun r hr => bd (φ n) r (incl hr)
      · exact intervalIntegrable_const
      · apply ae_of_all
        intro r hr
        have hl : Tendsto (fun n => f r (u (φ n) r)) atTop (𝓝 (f r (x r))) :=
          (hf _ (sub (gx r (incl hr)))).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr
              ⟨tendsto_const_nhds.prodMk_nhds (lim r (incl hr)),
               .of_forall fun n => sub ((hu (φ n)).1.2.1 r (incl hr))⟩)
        simpa only [add_zero] using hl.add dl
    have hl : Tendsto (fun n => η + d (φ n)) atTop (𝓝 η) := by
      simpa using dl.const_add η
    apply tendsto_nhds_unique (lim t ht)
    apply (hl.add hi).congr
    intro n
    have he := ((hu (φ n)).1.rebase hs).2.2.2.2.2 t ht
    rw [(hu (φ n)).2.2] at he
    exact he.symm
  refine ⟨x, sol, ?_, φ, lim⟩
  intro t ht
  have le := (convex_Icc s (s+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    sol.1.2.2.2.2 (fun r hr => bound _ (gx r hr)) hs ht
  rw [sol.2.2, Real.norm_eq_abs (t-s), abs_of_nonneg (sub_nonneg.mpr ht.1)] at le
  rwa [dist_eq_norm]

private theorem strictGap {I K : Set ℝ} {u v : ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) U)
    (hu : BarrierCurve U I u) (hv : BarrierCurve U K v)
    (hs : s ∈ I ∩ K) (gap : u s < v s)
    (hr : ∀ t ∈ I ∩ K, barrierResidual f I u t < barrierResidual f K v t)
    (t : ℝ) (ht : t ∈ I ∩ K) (hst : s ≤ t) : u t ≤ v t := by
  rcases hst.eq_or_lt with rfl | h
  · exact gap.le
  have inside : ∀ᶠ r in 𝓝[>] s, r ∈ I ∩ K := by
    filter_upwards [Ioc_mem_nhdsGT h] with r hr
    exact (hu.1.1.inter hv.1.1).out hs ht ⟨hr.1.le, hr.2⟩
  have ev := ((hu.2.2.continuousOn _ hs.1).mono (inter_subset_left (t := K))).tendsto.eventually_lt
    ((hv.2.2.continuousOn _ hs.2).mono inter_subset_right).tendsto gap
  exact (StrictOrder.right hf hu hv
    (inside.and (ev.filter_mono (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr inside))))
    (fun r hr' _ => hr r hr') t ht h).le

private theorem perturbed (hf : ContinuousOn (Function.uncurry f) U)
    (sub : Q ⊆ U) (bound : ∀ p ∈ Q, ‖f p.1 p.2‖ ≤ M)
    (hh : 0 < h) (hb : 0 < b) (room : (M+1)*h ≤ b/2)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (small : ∀ n, ‖d n‖ ≤ min 1 (b/2)) :
    ∃ x, ClassicalIVP U f J x s η ∧ (∀ t ∈ J, dist (x t) η ≤ M*(t-s)) ∧
      ∃ (u : ℕ → ℝ → ℝ) (φ : ℕ → ℕ),
        (∀ n, BarrierCurve U J (u n) ∧ u n s = η + d n ∧
          ∀ t ∈ J, barrierResidual f J (u n) t = d n) ∧
        ∀ t ∈ J, Tendsto (fun n => u (φ n) t) atTop (𝓝 (x t)) := by
  have d1 (n) := (le_min_iff.mp (small n)).1
  have existsU (n : ℕ) : ∃ u, ClassicalIVP Q (fun t x => f t x + d n) J u s (η+d n) := by
    have incl : (J) ×ˢ closedBall (η+d n) (b/2) ⊆ Q := by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      refine ⟨ht, (dist_triangle y (η+d n) η).trans ?_⟩
      rw [dist_eq_norm (η+d n), add_sub_cancel_left]
      change dist y (η+d n) ≤ b/2 at hy
      linarith [(le_min_iff.mp (small n)).2]
    have cont : ContinuousOn (Function.uncurry (fun t x => f t x + d n))
        ((J) ×ˢ closedBall (η+d n) (b/2)) :=
      (hf.mono (incl.trans sub)).add continuousOn_const
    obtain ⟨u, sol, base⟩ := peano_right hh (half_pos hb) hh le_rfl room cont
      (fun p hp => (norm_add_le _ _).trans (add_le_add (bound _ (incl hp)) (d1 n)))
    exact ⟨u, ⟨sol.1, fun t ht => incl (sol.2.1 t ht), sol.2.2⟩, base⟩
  choose u hu using existsU
  obtain ⟨x, hx, bd, φ, lim⟩ := compactLimit hf sub bound hd d1 hu
  refine ⟨x, hx, bd, u, φ, ?_, lim⟩
  intro n
  have sol := (hu n).1
  refine ⟨⟨sol.1, fun t ht => sub (sol.2.1 t ht),
    fun t ht => (sol.2.2.2.2 t ht).differentiableWithinAt⟩, (hu n).2.2, ?_⟩
  intro t ht
  unfold barrierResidual
  rw [(sol.2.2.2.2 t ht).derivWithin (uniqueDiffOn_Icc (by linarith : s < s+h) t ht)]
  exact add_sub_cancel_left _ _

theorem extremes : ExtremeTypes.extremes := by
  intro U f s η hU hf
  obtain ⟨V, hV, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨b, hb, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  have box : Icc s (s+b) ×ˢ closedBall η b ⊆ U := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change s ≤ t ∧ t ≤ s+b at ht
    apply sub
    refine ⟨ball ?_, ht.1, mem_univ _⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨?_, hy⟩
    rw [Real.dist_eq, abs_le]
    dsimp
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall η b)).exists_bound_of_continuousOn
    (hf.mono box)
  let M := max C 0
  have hm : 0 ≤ M := le_max_right _ _
  have hp : 0 < M+1 := by linarith
  let h := min b ((b/2)/(M+1))
  have hh : 0 < h := lt_min hb (div_pos (half_pos hb) hp)
  have room : (M+1)*h ≤ b/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  let T := Icc s (s+h)
  have incl : T ×ˢ closedBall η b ⊆ Icc s (s+b) ×ˢ closedBall η b :=
    prod_mono (Icc_subset_Icc le_rfl (add_le_add_right (min_le_left _ _) _)) Subset.rfl
  have bd : ∀ p ∈ T ×ˢ closedBall η b, ‖f p.1 p.2‖ ≤ M :=
    fun p hP => (hC p (incl hP)).trans (le_max_left _ _)
  refine ⟨h,b,M,hh,hb,hm,by linarith, incl.trans box, bd, ?_⟩
  obtain ⟨a, _, apos, alim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let d := fun n => min (a n) (min 1 (b/2))
  have pos : 0 < min 1 (b/2) := lt_min zero_lt_one (half_pos hb)
  have dp (n) : 0 < d n := lt_min (apos n) pos
  have ds (n) : ‖d n‖ ≤ min 1 (b/2) := by
    rw [Real.norm_eq_abs, abs_of_pos (dp n)]
    exact min_le_right _ _
  have dl : Tendsto d atTop (𝓝 0) := by
    simpa only [min_eq_left pos.le] using alim.min (tendsto_const_nhds (x := min 1 (b/2)))
  obtain ⟨hi, hiSol, hiBd, u, φ, hu, ul⟩ :=
    perturbed hf (incl.trans box) bd hh hb room dl ds
  have neg : Tendsto (fun n => -d n) atTop (𝓝 0) := by simpa using dl.neg
  obtain ⟨lo, loSol, loBd, v, ψ, hv, vl⟩ :=
    perturbed hf (incl.trans box) bd hh hb room neg (fun n => by rw [norm_neg]; exact ds n)
  have upper : ∀ I w, BarrierCurve U I w → s ∈ I → w s ≤ η →
      (∀ t ∈ I, barrierResidual f I w t ≤ 0) → ∀ t ∈ I ∩ T, w t ≤ hi t := by
    intro I w hw hs he hr t ht
    apply ge_of_tendsto (ul t ht.2)
    apply Eventually.of_forall
    intro n
    obtain ⟨bar, init, res⟩ := hu (φ n)
    exact strictGap hf hw bar ⟨hs, hiSol.2.1⟩ (by rw [init]; linarith [dp (φ n)])
      (fun r hR => by rw [res r hR.2]; exact (hr r hR.1).trans_lt (dp _)) t ht ht.2.1
  have lower : ∀ I w, BarrierCurve U I w → s ∈ I → η ≤ w s →
      (∀ t ∈ I, 0 ≤ barrierResidual f I w t) → ∀ t ∈ I ∩ T, lo t ≤ w t := by
    intro I w hw hs he hr t ht
    apply le_of_tendsto (vl t ht.2)
    apply Eventually.of_forall
    intro n
    obtain ⟨bar, init, res⟩ := hv (ψ n)
    exact strictGap hf bar hw ⟨loSol.2.1, hs⟩ (by rw [init]; linarith [dp (ψ n)])
      (fun r hR => by rw [res r hR.1]; exact (neg_neg_of_pos (dp _)).trans_le (hr r hR.2))
      t ⟨ht.2, ht.1⟩ ht.2.1
  refine ⟨lo,hi,loSol,hiSol,fun t ht => ⟨loBd t ht,hiBd t ht⟩,?_,upper,lower⟩
  intro x hx t ht
  have bar : BarrierCurve U T x :=
    ⟨hx.1.1, hx.1.2.1, fun r hr => (hx.1.2.2.2.2 r hr).differentiableWithinAt⟩
  have res (r) (hr : r ∈ T) : barrierResidual f T x r = 0 :=
    sub_eq_zero.mpr ((hx.1.2.2.2.2 r hr).derivWithin
      (uniqueDiffOn_Icc (by linarith : s < s+h) r hr))
  exact ⟨lower T x bar hx.2.1 hx.2.2.ge (fun r hr => (res r hr).ge) t ⟨ht,ht⟩,
    upper T x bar hx.2.1 hx.2.2.le (fun r hr => (res r hr).le) t ⟨ht,ht⟩⟩

end FourVolumes.EQ02
