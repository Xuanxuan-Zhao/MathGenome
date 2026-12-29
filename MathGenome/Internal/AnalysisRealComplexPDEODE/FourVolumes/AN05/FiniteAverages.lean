import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiniteAverages
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RadialMeans

noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal
namespace FourVolumes.AN05
open Radial
variable {n : ℕ} {D : Set (Cn n)} {u : Cn n → EReal}

open private extend from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RadialMeans

private lemma ballOpen (a : Cn n) (r : ℝ) : IsOpen (euclideanBall a r) :=
  isOpen_lt (len_cont.comp (continuous_id.sub continuous_const)) continuous_const

private lemma transfer {a : Cn n} {r : ℝ} (hr : 0 < r) (g : Cn n → ℝ≥0∞)
    (hg : Measurable g) (h : (∫⁻ x, g (a + r • x) ∂ballLaw n) ≠ ∞) :
    (∫⁻ x in euclideanBall a r, g x ∂lebesgueVolume n) ≠ ∞ := by
  let T := fun x : Cn n => a + r • x
  have ht : Measurable T := by unfold T; fun_prop
  have hp : T ⁻¹' euclideanBall a r = euclideanBall 0 1 := by
    ext x
    simp only [T, mem_preimage, euclideanBall, mem_setOf_eq, euclideanDist,
      add_sub_cancel_left, sub_zero, len_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_iff_lt_one_right hr
  let c := ENNReal.ofReal |(r ^ Module.finrank ℝ (Cn n))⁻¹|
  have hc : c ≠ 0 := by unfold c; positivity
  have he : (ballLaw n).map T = c • (lebesgueVolume n).restrict (euclideanBall a r) := by
    unfold ballLaw lebesgueVolume
    rw [← hp, ← Measure.restrict_map ht (ballOpen a r).measurableSet]
    have he' : (volume : Measure (Cn n)).map T = c • volume := by
      rw [show T = (fun x => a + x) ∘ (fun x : Cn n => r • x) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ hr.ne',
        Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
    rw [he', Measure.restrict_smul]
  rw [← lintegral_map hg ht, he, lintegral_smul_measure] at h
  intro hi
  exact h (by rw [hi, smul_eq_mul, ENNReal.mul_top hc])

theorem finiteCenterBall : Expected.finiteCenterBall := by
  intro n D u hu a r hr hd ha
  obtain ⟨⟨M,hM⟩,hb⟩ := meanBounds hu hr.le hd
  have h := hb M hM (ballLaw n) (.inr (.inl rfl)) (left_mem_Icc.mpr hr.le)
    (right_mem_Icc.mpr hr.le) hr.le
  have hac : a ∈ euclideanClosedBall a r := by
    simpa [euclideanClosedBall,euclideanDist,euclideanLength] using hr.le
  have h0 : loss (ballLaw n) u a M 0 < ∞ := by
    have he := EReal.coe_toReal (hu.2.1.2 a (hd hac)) ha
    simp only [loss, zero_smul, add_zero, lintegral_const]
    rw [← he, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let g := fun z => ((M : EReal) - D.indicator u z).toENNReal
  have hg : Measurable g := (measurable_const.sub (extend hu.1.measurableSet
    (upperSemicontinuousOn_iff_restrict.mpr hu.2.1.1).measurable)).ereal_toENNReal
  have hi : (∫⁻ z in euclideanBall a r, g z ∂lebesgueVolume n) ≠ ∞ := by
    apply transfer hr g hg
    have he : (∫⁻ x, g (a + r • x) ∂ballLaw n) = loss (ballLaw n) u a M r := by
      apply lintegral_congr_ae
      filter_upwards [ballAE] with x hx
      simp [g, indicator_of_mem (hd (inBallR hx a (R := r) ⟨hr.le, le_rfl⟩))]
    exact he ▸ (h.trans_lt h0).ne
  have hs : euclideanBall a r ⊆ euclideanClosedBall a r :=
    fun z hz => (show euclideanDist z a < r from hz).le
  have he := ae_restrict_mem (μ := lebesgueVolume n) (ballOpen a r).measurableSet
  have hf : ∀ᵐ z ∂(lebesgueVolume n).restrict (euclideanBall a r), u z ≠ ⊥ ∧ u z ≠ ⊤ := by
    filter_upwards [he, ae_lt_top' hg.aemeasurable hi] with z hz hgz
    refine ⟨fun hb => ?_, hu.2.1.2 z (hd (hs hz))⟩
    simp [g, indicator_of_mem (hd (hs hz)), hb] at hgz
  refine ⟨?_, hf⟩
  let : IsFiniteMeasure ((lebesgueVolume n).restrict (euclideanBall a r)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hs).trans_lt ((Radial.compact a hr.le).measure_lt_top (μ := volume))⟩
  apply ((integrable_const M).sub (integrable_toReal_of_lintegral_ne_top hg.aemeasurable hi)).congr
  filter_upwards [he,hf] with z hz hfz
  have hn := (EReal.sub_nonneg (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).mpr
    (hM z (hs hz))
  simp only [Pi.sub_apply, g, indicator_of_mem (hd (hs hz)), EReal.toReal_toENNReal hn,
    EReal.toReal_sub (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hfz.2 hfz.1,
    EReal.toReal_coe, sub_sub_cancel]

/-- Near a limit of finite points, choose a finite centre close enough
that its Euclidean ball covers the limit and stays inside the domain. -/
private lemma nearFinite (hu : IsPlurisubharmonicOn D u) {x : Cn n} (hx : x ∈ D)
    (hc : x ∈ closure {z | u z ≠ ⊥}) :
    ∃ B ∈ 𝓝 x, IsOpen B ∧ IntegrableOn (fun z => (u z).toReal) B (lebesgueVolume n) ∧
      ∀ᵐ z ∂(lebesgueVolume n).restrict B, u z ≠ ⊥ ∧ u z ≠ ⊤ := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hu.1 x hx
  have hr := half_pos hδ
  let V := {a : Cn n | euclideanLength (x - a) < δ / 2}
  have ho : IsOpen V := isOpen_lt (len_cont.comp (continuous_const.sub continuous_id))
    continuous_const
  have hv : x ∈ V := by simpa [V,euclideanLength] using hr
  obtain ⟨a,⟨ha,hax⟩,hfa⟩ := _root_.mem_closure_iff.mp hc (V ∩ ball x (δ/2))
    (ho.inter isOpen_ball) ⟨hv, mem_ball_self hr⟩
  have hd : euclideanClosedBall a (δ / 2) ⊆ D := by
    intro z hz
    have hza : dist z a ≤ δ / 2 := by
      rw [dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro i
      exact le_trans (Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun j => ‖(z-a) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) hz
    apply hsub
    rw [mem_ball]
    exact (dist_triangle z a x).trans_lt
      ((add_lt_add_of_le_of_lt hza (mem_ball.mp hax)).trans_eq (add_halves δ))
  exact ⟨_, (ballOpen a (δ/2)).mem_nhds ha, ballOpen _ _, finiteCenterBall hu hr hd hfa⟩

theorem locallyIntegrablePSH : Expected.locallyIntegrablePSH := by
  intro n D u hu hn
  let F := closure {z | u z ≠ ⊥}
  have hi : ∀ x ∈ D, x ∈ F → x ∈ interior F := by
    intro x hx hfx
    obtain ⟨B,hB,ho,_,ha⟩ := nearFinite hu hx hfx
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset hB ?_)
    intro y hy
    apply _root_.mem_closure_iff.mpr
    intro U hU hyU
    have hd := Measure.dense_of_ae (μ := (volume : Measure (Cn n))) (ae_imp_of_ae_restrict ha)
    obtain ⟨z,⟨hzU,hzB⟩,hz⟩ := hd.inter_open_nonempty (U ∩ B) (hU.inter ho) ⟨y,hyU,hy⟩
    exact ⟨z,hzU,(hz hzB).1⟩
  have hc : ∀ x ∈ D, x ∈ F := by
    intro x hx
    obtain ⟨a,ha,hfa⟩ := hn x hx
    have hs := connectedComponentIn_subset D x
    have hcov : connectedComponentIn D x ⊆ interior F ∪ Fᶜ := by
      intro y hy
      by_cases h : y ∈ F
      · exact Or.inl (hi y (hs hy) h)
      exact Or.inr h
    have ht := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      isOpen_interior (isClosed_closure.isOpen_compl) (disjoint_compl_right.mono_left
        interior_subset) hcov ⟨a,ha,hi a (hs ha) (subset_closure hfa)⟩
    exact interior_subset (ht (mem_connectedComponentIn hx))
  choose! B hB _ hInt hFin using fun x hx => nearFinite hu hx (hc x hx)
  have hw : ∀ x ∈ D, B x ∈ 𝓝[D] x := fun x hx => mem_nhdsWithin_of_mem_nhds (hB x hx)
  refine ⟨fun x hx => ⟨B x, hw x hx, hInt x hx⟩, ?_⟩
  obtain ⟨t,ht,hct,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hw
  apply ae_restrict_of_ae_restrict_of_subset hcov
  exact (ae_restrict_biUnion_iff B hct _).mpr (fun x hx => hFin x (ht hx))

end FourVolumes.AN05
