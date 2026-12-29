import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_01
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Topology Filter TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.C05_01

abbrev PhaseCone : JointExpansions.AN19.Expected.PhaseConeType :=
  @JointExpansions.AN19.PhaseCone

abbrev IsPhase : JointExpansions.AN19.Expected.IsPhaseType :=
  @JointExpansions.AN19.IsPhase

abbrev phasePartial : JointExpansions.AN19.Expected.phasePartialType :=
  @JointExpansions.AN19.phasePartial

abbrev criticalSet : JointExpansions.AN19.Expected.criticalSetType :=
  @JointExpansions.AN19.criticalSet

abbrev phaseLift : JointExpansions.AN19.Expected.phaseLiftType :=
  @JointExpansions.AN19.phaseLift

abbrev NondegeneratePhase : JointExpansions.AN19.Expected.NondegeneratePhaseType :=
  @JointExpansions.AN19.NondegeneratePhase

abbrev twistedRelation : JointExpansions.AN19.Expected.twistedRelationType :=
  @JointExpansions.AN19.twistedRelation

abbrev phaseBounds : JointExpansions.AN19.Expected.phaseBoundsType :=
  @JointExpansions.AN19.phaseBounds

abbrev phaseSymbol : JointExpansions.AN19.Expected.phaseSymbolType :=
  @JointExpansions.AN19.phaseSymbol

abbrev classicalPhaseAmplitude : JointExpansions.AN19.Expected.classicalPhaseAmplitudeType :=
  @JointExpansions.AN19.classicalPhaseAmplitude

abbrev phaseEssentialSupport : JointExpansions.AN19.Expected.phaseEssentialSupportType :=
  @JointExpansions.AN19.phaseEssentialSupport

abbrev angularLocalization : JointExpansions.AN19.Expected.angularLocalizationType :=
  @JointExpansions.AN19.angularLocalization

abbrev phaseOrder : JointExpansions.AN19.Expected.phaseOrderType :=
  @JointExpansions.AN19.phaseOrder

abbrev phaseFactor : JointExpansions.AN19.Expected.phaseFactorType :=
  @JointExpansions.AN19.phaseFactor

abbrev phaseCutoffKernel : JointExpansions.AN19.Expected.phaseCutoffKernelType :=
  @JointExpansions.AN19.phaseCutoffKernel

abbrev phaseRepresentation : JointExpansions.AN19.Expected.phaseRepresentationType :=
  @JointExpansions.AN19.phaseRepresentation

abbrev phaseAction : JointExpansions.AN19.Expected.phaseActionType :=
  @JointExpansions.AN19.phaseAction

abbrev phaseKernel : JointExpansions.AN19.Expected.phaseKernelType :=
  @JointExpansions.AN19.phaseKernel

abbrev productPhaseKernel : JointExpansions.AN19.Expected.productPhaseKernelType :=
  @JointExpansions.AN19.productPhaseKernel

abbrev diagonalPhase : JointExpansions.AN19.Expected.diagonalPhaseType :=
  @JointExpansions.AN19.diagonalPhase

abbrev boundedPhaseChange : JointExpansions.AN19.Expected.boundedPhaseChangeType :=
  @JointExpansions.AN19.boundedPhaseChange

theorem diagonal_normalization : Expected.diagonal_normalization := by
  intro n m
  have h : phaseFactor (n+n) n = ((2 * (Real.pi : ℂ)) ^ n)⁻¹ := by
    unfold phaseFactor JointExpansions.AN19.phaseFactor
    rw [show -(n : ℝ) / 2 - ((n+n : ℕ) : ℝ) / 4 = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    simp
  refine ⟨?_, h, ?_⟩
  · unfold JointExpansions.AN19.phaseOrder
    push_cast
    ring
  intro p χ ε
  funext x
  unfold JointExpansions.AN19.phaseCutoffKernel
  rw [Module.finrank_prod, show Module.finrank ℝ (E n) = n by simp [E],
    show JointExpansions.AN19.phaseFactor (n+n) n = _ from h]
  rfl

private theorem smoothIntegral {Z B : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {N : ℕ} {U : Set Z} (hu : IsOpen U) {S : Set (E N)} (hs : IsCompact S)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P] {T : Set P} (htC : IsCompact T)
    (p : E N → P) (hp : Measurable p) (hpS : Set.MapsTo p S T)
    (k : ℕ) (F : Z × P → B) (hf : ContDiffOn ℝ ∞ F (U ×ˢ Set.univ)) :
    ContDiffOn ℝ k (fun x => ∫ t in S, F (x,p t)) U := by
  induction k generalizing B with
  | _ =>
    let G : Z × P → Z →L[ℝ] B := fun q =>
      (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ Z P)
    have hg : ContDiffOn ℝ ∞ G (U ×ˢ Set.univ) :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen (hu.prod isOpen_univ)).mp hf).2.clm_comp
        contDiffOn_const
    have deriv : ∀ x ∈ U, HasFDerivAt (fun y => ∫ t in S, F (y,p t))
        (∫ t in S, G (x,p t)) x := by
      intro x hx
      obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
      obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod htC).exists_bound_of_continuousOn
        (hg.continuousOn.mono (Set.prod_mono hsub (Set.subset_univ _)))
      have hi {D : Type} [NormedAddCommGroup D] {H : Z × P → D}
          (hc : ContinuousOn H (U ×ˢ Set.univ)) (y : Z) (hy : y ∈ U) :
          IntegrableOn (fun t => H (y,p t)) S := by
        have hh : Continuous (fun u : P => H (y,u)) :=
          continuousOn_univ.mp (hc.comp
            (continuous_const.prodMk continuous_id).continuousOn (fun t _ => ⟨hy,trivial⟩))
        obtain ⟨M,hM⟩ := htC.exists_bound_of_continuousOn hh.continuousOn
        exact (integrableOn_const (C := M) hs.measure_lt_top.ne).mono'
          (hh.stronglyMeasurable.comp_measurable hp).aestronglyMeasurable
          ((ae_restrict_mem hs.measurableSet).mono fun t ht => hM _ (hpS ht))
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun y t => F (y,p t)) (F' := fun y t => G (y,p t)) (bound := fun _ => C)
        (Metric.closedBall_mem_nhds x hr)
        ((eventually_mem_set.mpr (hu.mem_nhds hx)).mono fun y hy => (hi hf.continuousOn y hy).aestronglyMeasurable) (hi hf.continuousOn x hx) ?_ ?_ ?_ ?_
      · exact (hi hg.continuousOn x hx).aestronglyMeasurable
      · exact (ae_restrict_mem hs.measurableSet).mono fun t ht y hy => hC (y,p t) ⟨hy, hpS ht⟩
      · exact integrableOn_const hs.measure_lt_top.ne
      · refine Eventually.of_forall fun t y hy => ?_
        have hd := (hf.contDiffAt ((hu.prod isOpen_univ).mem_nhds
          (show (y,p t) ∈ U ×ˢ Set.univ from ⟨hsub hy, trivial⟩))).differentiableAt (by simp)
        exact hd.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk
          (hasFDerivAt_const (p t) y))
    have hd := fun x hx => (deriv x hx).differentiableAt.differentiableWithinAt (s := U)
    first
    | exact contDiffOn_zero.mpr (DifferentiableOn.continuousOn hd)
    | rename_i n ih _ _ _
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hu]
      exact ⟨hd, by simp, (ih G hg).congr fun x hx => (deriv x hx).fderiv⟩

theorem bounded_change_smooth : Expected.bounded_change_smooth := by
  intro Z _ _ _ N U Ω φ a σ τ hφ ha hs hσ hτ
  let F : Z × E N → ℂ := fun q =>
    Complex.exp (Complex.I * (φ q : ℂ)) * (a q * (σ q.2 - τ q.2))
  have hf : ContDiffOn ℝ ∞ F ((U : Set Z) ×ˢ Set.univ) := by
    rw [(U.isOpen.prod isOpen_univ).contDiffOn_iff]
    intro q hq
    by_cases ht : q.2 = 0
    · have he : F =ᶠ[𝓝 q] fun _ => 0 := by
        have hc : Tendsto Prod.snd (𝓝 q) (𝓝 (0 : E N)) := ht ▸ continuousAt_snd
        filter_upwards [hc.eventually hσ.2.1, hc.eventually hτ.2.1] with r hr hr'
        simp [F, hr, hr']
      exact contDiffAt_const.congr_of_eventuallyEq he
    by_cases h : q ∈ tsupport a
    · obtain ⟨K, _, hk, hl⟩ := ha
      have hm := (hφ.1.2 _ (hk (hl q h ht))).2 ‖q.2‖ (norm_pos_iff.mpr ht)
      have hΩ : q ∈ Ω := by simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr ht)] using hm
      have hp := hφ.2.1.contDiffAt (hφ.1.1.mem_nhds hΩ)
      have hb := hs.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds hq)
      exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q hp)).cexp.mul
        (hb.mul ((hσ.1.contDiffAt.comp q contDiffAt_snd).sub
          (hτ.1.contDiffAt.comp q contDiffAt_snd)))
    · have he : F =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds h] with r hr
        have hz : a r = 0 := by
          by_contra hn
          exact hr (subset_tsupport a hn)
        simp [F, hz]
      exact contDiffAt_const.congr_of_eventuallyEq he
  obtain ⟨R,hR⟩ := hσ.2.2
  obtain ⟨T,hT⟩ := hτ.2.2
  let S := Metric.closedBall (0 : E N) (max R T)
  have hi : ContDiffOn ℝ ∞ (fun x => ∫ t in S, F (x,t)) U :=
    contDiffOn_infty.mpr fun k => smoothIntegral U.isOpen (isCompact_closedBall _ _) (isCompact_closedBall 0 (max R T)) id measurable_id (fun _ h => h) k F hf
  refine (contDiffOn_const (c := JointExpansions.AN19.phaseFactor (Module.finrank ℝ Z) N) |>.mul hi).congr ?_
  intro x _
  unfold JointExpansions.AN19.boundedPhaseChange
  congr 1
  symm
  change (∫ t in S, F (x,t)) = ∫ t, F (x,t)
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  simp only [S, Metric.mem_closedBall, dist_zero_right, not_le, max_lt_iff] at ht
  simp [F,hR t ht.1,hT t ht.2]

theorem first_cutoff_smooth : Expected.first_cutoff_smooth := by
  intro Z _ _ _ N U Ω φ a τ hφ ha hs hτ hzero
  obtain ⟨K,hK,hsub,hl⟩ := ha
  obtain ⟨V,hV,hKV,hcl⟩ := normal_exists_closure_subset hK.isClosed hφ.1.1 hsub
  obtain ⟨b,hb,_,hbV,hbK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  let ψ := fun q => b q * φ q
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases h : q ∈ closure V
    · exact hb.contDiffAt.mul (hφ.2.1.contDiffAt (hφ.1.1.mem_nhds (hcl h)))
    · apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
      have hz : b y = 0 := by
        by_contra hn
        exact hy (subset_closure (hbV ▸ (show y ∈ Function.support b from hn)))
      simp [ψ,hz]
  obtain ⟨R,hR⟩ := hτ.2.2
  let S := Metric.closedBall (0 : E N) R
  let P := E N × ℝ × E N
  let p : E N → P := fun t => (t,‖t‖,‖t‖⁻¹ • t)
  have hp : Measurable p :=
    measurable_id.prodMk (measurable_id.norm.prodMk (measurable_id.norm.inv.smul measurable_id))
  let T := S ×ˢ Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : E N) 1
  have htC : IsCompact T := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hpS : Set.MapsTo p S T := by
    intro t ht
    refine ⟨ht, ?_, ?_⟩
    · simpa [p,S] using ht
    · change ‖t‖⁻¹ • t ∈ Metric.closedBall (0 : E N) 1
      by_cases h : t = 0
      · simp [h]
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  let F : Z × P → ℂ := fun q =>
    Complex.exp (Complex.I * ((q.2.2.1 * ψ (q.1,q.2.2.2) : ℝ) : ℂ)) *
      (a (q.1,q.2.1) * (1 - τ q.2.1))
  have hf : ContDiffOn ℝ ∞ F ((U : Set Z) ×ˢ Set.univ) := by
    have h1 : ContDiff ℝ ∞ (fun q : Z × P => q.2.2.1 * ψ (q.1,q.2.2.2)) :=
      contDiff_snd.snd.fst.mul (hψ.comp (contDiff_fst.prodMk contDiff_snd.snd.snd))
    have h2 : ContDiffOn ℝ ∞ (fun q : Z × P => a (q.1,q.2.1)) ((U : Set Z) ×ˢ Set.univ) :=
      hs.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn (fun _ h => ⟨h.1,trivial⟩)
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1)).cexp.contDiffOn.mul
      (h2.mul (contDiff_const.sub (hτ.1.comp contDiff_snd.fst)).contDiffOn)
  have hi : ContDiffOn ℝ ∞ (fun x => ∫ t in S, F (x,p t)) U :=
    contDiffOn_infty.mpr fun k => smoothIntegral U.isOpen (isCompact_closedBall _ _) htC p hp hpS k F hf
  refine (contDiffOn_const (c := JointExpansions.AN19.phaseFactor (Module.finrank ℝ Z) N) |>.mul hi).congr ?_
  intro x _
  unfold JointExpansions.AN19.boundedPhaseChange
  congr 1
  symm
  change (∫ t in S, F (x,p t)) = ∫ t, _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro t ht
    simp only [S, Metric.mem_closedBall, dist_zero_right, not_le] at ht
    simp [F,p,hR t ht])]
  apply integral_congr_ae
  have he : ∀ᵐ t : E N, t ≠ 0 ∨ φ (x,t) = 0 := by
    rcases hzero with hn | hz
    · let _ : NeZero N := ⟨hn⟩
      have hnz : ∀ᵐ t : E N, t ≠ 0 := by
        rw [ae_iff]
        simp
      exact hnz.mono fun _ h => .inl h
    · exact Eventually.of_forall fun t => or_iff_not_imp_left.mpr fun h => by
        rw [not_not.mp h]; exact hz x
  filter_upwards [he] with t ht
  by_cases ha : a (x,t) = 0
  · simp [F,p,ha]
  have eq : ‖t‖ * ψ (x,‖t‖⁻¹ • t) = φ (x,t) := by
    by_cases h : t = 0
    · simp [h] at ht ⊢
      exact ht.symm
    have hm := hl (x,t) (subset_tsupport a ha) h
    unfold ψ
    rw [(hbK _).mp hm, one_mul, ← hφ.2.2 _ (hsub hm) ‖t‖ (norm_pos_iff.mpr h)]
    simp [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  simp only [F,p,eq]

end JointExpansions.AN19.C05_01
