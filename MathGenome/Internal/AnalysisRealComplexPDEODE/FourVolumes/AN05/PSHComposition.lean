import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSHComposition
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FourVolumes.AN05.PSHComposition

private abbrev angles := Ico (0 : ℝ) (2 * Real.pi)
private abbrev μ := volume.restrict angles

private instance angleNe : NeZero μ := by
  constructor
  rw [ne_eq, μ, Measure.restrict_eq_zero, angles, Real.volume_Ico, sub_zero]
  positivity

private theorem mean_eq (g : ℂ → ℝ) (a : ℂ) (r B : ℝ)
    (hb : ∀ t, ‖g (circleMap a r t)‖ ≤ B)
    (hi : Integrable (g ∘ circleMap a r) μ) :
    extendedCircleMean (fun x => (g x : EReal)) a r =
      ((⨍ t, g (circleMap a r t) ∂μ : ℝ) : EReal) := by
  let b := g ∘ circleMap a r
  let S := (fun t => (b t : EReal)) '' angles
  let M := (sSup S).toReal
  have ht : sSup S ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b := (B : EReal)) (sSup_le ?_) (EReal.coe_lt_top _))
    rintro _ ⟨t, _, rfl⟩
    exact EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans (hb t))
  have hl (t) (h : t ∈ angles) : (b t : EReal) ≤ sSup S :=
    le_sSup (mem_image_of_mem _ h)
  have hbot : sSup S ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le
    (hl 0 ⟨le_rfl, by positivity⟩))
  have hnn : 0 ≤ᵐ[μ] ((fun _ => M) - b) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0 : ℝ)) (b := 2 * Real.pi))] with t h
    apply sub_nonneg.mpr
    apply EReal.coe_le_coe_iff.mp
    change (b t : EReal) ≤ ((sSup S).toReal : EReal)
    rw [EReal.coe_toReal ht hbot]
    exact hl t h
  have hc : Integrable (fun _ : ℝ => M) μ := integrable_const _
  have hi' : Integrable b μ := hi
  have hlin : (∫⁻ t, ((M : EReal) - (b t : EReal)).toENNReal ∂μ) =
      ENNReal.ofReal (∫ t, (M - b t) ∂μ) := by
    simp only [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact (ofReal_integral_eq_lintegral_ofReal (hc.sub hi') hnn).symm
  change (M : EReal) - (((∫⁻ t, ((M : EReal) - (b t : EReal)).toENNReal ∂μ) /
    ENNReal.ofReal (2 * Real.pi) : ℝ≥0∞) : EReal) = ((⨍ t, b t ∂μ : ℝ) : EReal)
  have hvol : μ univ = ENNReal.ofReal (2 * Real.pi) := by
    simp [μ, angles, Real.volume_Ico]
  rw [hlin, ← hvol, ← ENNReal.ofReal_toReal (measure_ne_top μ univ),
    ← ENNReal.ofReal_div_of_pos (show 0 < (μ univ).toReal by
      rw [hvol, ENNReal.toReal_ofReal (by positivity)]; positivity)]
  have he : (∫ t, (M - b t) ∂μ) / (μ univ).toReal = M - ⨍ t, b t ∂μ := by
    have hav := average_sub hc hi'
    rw [average_const, average_eq] at hav
    rw [← hav, div_eq_inv_mul]
    rfl
  rw [EReal.coe_ennreal_ofReal, max_eq_left, he, ← EReal.coe_sub, sub_sub_cancel]
  exact div_nonneg (integral_nonneg_of_ae hnn) ENNReal.toReal_nonneg


variable {m n : ℕ} {F : (Fin m → ℝ) → ℝ}

private theorem joint_mono
    (hm : ∀ (i : Fin m) (x y : Fin m → ℝ), x i ≤ y i →
      (∀ j, j ≠ i → x j = y j) → F x ≤ F y) : Monotone F := by
  intro x y h
  let w := fun (s : Finset (Fin m)) (j : Fin m) => if j ∈ s then y j else x j
  have aux (s : Finset (Fin m)) : F x ≤ F (w s) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      refine ih.trans (hm i _ _ ?_ ?_)
      · simpa [w, hi] using h i
      · intro j hj
        simp [w, hj]
  simpa [w] using aux Finset.univ

private theorem usc_comp {D : Set (Cn n)} {u : Cn n → Fin m → ℝ}
    (hu : ∀ i, IsPlurisubharmonicOn D (fun z => (u z i : EReal)))
    (hf : Continuous F) (hm : Monotone F) :
    UpperSemicontinuousOn (fun z => (F (u z) : EReal)) D := by
  intro z hz c hc
  let v := fun t : ℝ => fun i => u z i + t
  have hcont : Continuous (fun t => (F (v t) : EReal)) :=
    continuous_coe_real_ereal.comp (hf.comp (by unfold v; fun_prop))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (F (v t) : EReal) < c :=
    (hcont.continuousWithinAt).eventually (gt_mem_nhds (by simpa [v] using hc))
  obtain ⟨t, hct, ht⟩ := (hev.and (eventually_mem_nhdsWithin)).exists
  have hlt : ∀ᶠ w in 𝓝[D] z, ∀ i, (u w i : EReal) < (v t i : EReal) := by
    refine eventually_all.mpr fun i => (hu i).2.1.1 z hz _ ?_
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ ht)
  filter_upwards [hlt] with w hw
  exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (hm (show u w ≤ v t from
    fun i => (EReal.coe_lt_coe_iff.mp (hw i)).le))) hct

private theorem uniform_bound {D K : Set (Cn n)} {u : Cn n → Fin m → ℝ}
    (hb : ∀ z ∈ D, ∃ B : ℝ, ∀ᶠ w in 𝓝[D] z, ‖u w‖ ≤ B)
    (hk : IsCompact K) (hs : K ⊆ D) : ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B := by
  refine hk.induction_on (p := fun s => ∃ B, ∀ z ∈ s, ‖u z‖ ≤ B)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨B, hB⟩
    exact ⟨B, fun z hz => hB z (h hz)⟩
  · rintro s t ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨max A B, fun z h => h.elim (fun h => le_max_of_le_left (hA z h))
      (fun h => le_max_of_le_right (hB z h))⟩
  · intro z hz
    obtain ⟨B, hB⟩ := hb z (hs hz)
    exact ⟨{w | ‖u w‖ ≤ B}, nhdsWithin_mono z hs hB, B, fun _ h => h⟩

theorem pshConvexComposition {n m : ℕ} {D : Set (Cn n)}
    (u : Cn n → Fin m → ℝ) (F : (Fin m → ℝ) → ℝ)
    (hD : IsOpen D)
    (hu : ∀ i, IsPlurisubharmonicOn D (fun z => (u z i : EReal)))
    (hb : ∀ z ∈ D, ∃ B : ℝ, ∀ᶠ w in 𝓝[D] z, ‖u w‖ ≤ B)
    (hcv : ConvexOn ℝ Set.univ F)
    (hmono : ∀ (i : Fin m) (x y : Fin m → ℝ), x i ≤ y i →
      (∀ j, j ≠ i → x j = y j) → F x ≤ F y) :
    IsPlurisubharmonicOn D (fun z => (F (u z) : EReal)) := by
  have hm := joint_mono hmono
  have hf := continuousOn_univ.mp (hcv.continuousOn isOpen_univ)
  have hs := usc_comp hu hf hm
  refine ⟨hD, ⟨hs, fun _ _ => EReal.coe_ne_top _⟩, ?_⟩
  intro p v hv L t ht
  let U := connectedComponentIn (L ⁻¹' D) t
  have hL : Continuous L := by unfold L; fun_prop
  have hU : MapsTo L U D := connectedComponentIn_subset _ _
  refine ⟨(hD.preimage hL).connectedComponentIn,
    ⟨hs.comp hL.continuousOn hU, fun _ _ => EReal.coe_ne_top _⟩, ?_⟩
  intro a ha r hr hd
  let c := circleMap a r
  have hc : Continuous c := by unfold c circleMap; fun_prop
  have hd' (x) : c x ∈ Metric.closedBall a r :=
    Metric.sphere_subset_closedBall (circleMap_mem_sphere a hr.le x)
  have hmap : MapsTo (L ∘ c) univ D := fun x _ => hU (hd (hd' x))
  obtain ⟨B, hB⟩ := uniform_bound hb ((isCompact_closedBall a r).image hL)
    (image_subset_iff.mpr (fun _ h => hU (hd h)))
  let f := u ∘ L ∘ c
  have hbf (x) : ‖f x‖ ≤ B := hB _ (mem_image_of_mem L (hd' x))
  have hmeas (i : Fin m) : Measurable (fun x => f x i) := by
    have hsc := upperSemicontinuousOn_univ_iff.mp
      ((hu i).2.1.1.comp (hL.comp hc).continuousOn hmap)
    have hreal : UpperSemicontinuous (fun x => f x i) := by
      intro x y hy
      exact (hsc x (y : EReal) (EReal.coe_lt_coe_iff.mpr hy)).mono
        fun _ h => EReal.coe_lt_coe_iff.mp h
    exact hreal.measurable
  have hfm : Measurable f := Measurable.of_eval hmeas
  have hfi : Integrable f μ :=
    Integrable.of_bound hfm.aestronglyMeasurable B (Eventually.of_forall hbf)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin m → ℝ) B).exists_bound_of_continuousOn
    hf.continuousOn
  have hbf' (x) : ‖F (f x)‖ ≤ C := hC _ (by simpa [Metric.mem_closedBall] using hbf x)
  have hgi : Integrable (F ∘ f) μ :=
    Integrable.of_bound (hf.measurable.comp hfm).aestronglyMeasurable C (Eventually.of_forall hbf')
  change (F (u (L a)) : EReal) ≤ extendedCircleMean (fun x => (F (u (L x)) : EReal)) a r
  rw [mean_eq (fun x => F (u (L x))) a r C hbf' hgi, EReal.coe_le_coe_iff]
  refine le_trans (hm ?_) (hcv.map_average_le hf.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hfi hgi)
  intro i
  have hsub := ((hu i).2.2 p v hv t ht).2.2 a ha r hr hd
  have hbi (x) : ‖f x i‖ ≤ B := (norm_le_pi_norm _ _).trans (hbf x)
  have hii : Integrable (fun x => f x i) μ :=
    Integrable.of_bound (hmeas i).aestronglyMeasurable B (Eventually.of_forall hbi)
  change (u (L a) i : EReal) ≤ extendedCircleMean (fun x => (u (L x) i : EReal)) a r at hsub
  rw [mean_eq (fun x => u (L x) i) a r B hbi hii, EReal.coe_le_coe_iff] at hsub
  change u (L a) i ≤ ⨍ x, f x i ∂μ at hsub
  let e : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change u (L a) i ≤ e (⨍ x, f x ∂μ)
  rw [average_eq, map_smul, ← e.integral_comp_comm hfi]
  rw [average_eq] at hsub
  exact hsub

end FourVolumes.AN05.PSHComposition
