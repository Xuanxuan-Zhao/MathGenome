import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WeakDuhamel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.MildBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ClassicalDuhamel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_03
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory ExpandedFA.Semigroups C0SemigroupSpec
open ExpandedFA.Unbounded BanachAdjointSpec InhomogeneousEvolution InhomogeneousEvolutionSpec
open scoped NNReal Interval
namespace FourVolumeAnalysis.AN09
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]
local instance weakDuhamelRealNormedSpace : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
local instance weakDuhamelRealScalarTower : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
variable (T : C0Semigroup 𝕜 X) {b : ℝ≥0} {x : X} {f u : ℝ → X}

private theorem triangle_swap (g : X →L[𝕜] 𝕜)
    (hf : IntegrableOn f (Icc 0 (b : ℝ))) {t : ℝ} (ht : t ∈ Icc 0 (b : ℝ)) :
    (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, g (T.operators (r-s).toNNReal (f s))) =
    ∫ s in (0 : ℝ)..t, ∫ r in s..t, g (T.operators (r-s).toNNReal (f s)) := by
  let μ := volume.restrict (Icc 0 t)
  let K : ℝ × ℝ → X := fun p => T.operators (p.1-p.2).toNNReal (f p.2)
  let D := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hi : Integrable f μ := hf.mono_set (Icc_subset_Icc le_rfl ht.2)
  have hk : Integrable K (μ.prod μ) := by
    apply ((hi.norm.const_mul (intervalBound T b)).comp_snd μ).mono'
    · exact (continuous_action T).comp_aestronglyMeasurable
        ((continuous_real_toNNReal.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.prodMk
          hi.aestronglyMeasurable.comp_snd)
    have hm : ∀ᵐ r ∂μ, r ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,
      Measure.quasiMeasurePreserving_snd.ae hm] with p hr hs
    exact kernel_norm_le T b (hr.2.trans ht.2) hs.1 _
  let G := D.indicator (fun p => g (K p))
  have hG : Integrable G (μ.prod μ) :=
    (g.integrable_comp hk).indicator (measurableSet_le measurable_snd measurable_fst)
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap (f := fun r s => G (r,s)) hG).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    change _ = ∫ s in Icc 0 t, (Iic r).indicator (fun s => g (K (r,s))) s
    dsimp only
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hr.1,
      ← integral_Icc_eq_integral_Ioc, show Icc 0 t ∩ Iic r = Icc 0 r by
        ext a; simp only [mem_inter_iff, mem_Icc, mem_Iic]; exact
          ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hr.2⟩,h.2⟩⟩]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change (∫ r in Icc 0 t, (Ici s).indicator (fun r => g (K (r,s))) r) = _
    dsimp only
    rw [setIntegral_indicator measurableSet_Ici, intervalIntegral.integral_of_le hs.2,
      ← integral_Icc_eq_integral_Ioc, show Icc 0 t ∩ Ici s = Icc s t by
        ext a; simp only [mem_inter_iff, mem_Icc, mem_Ici]; exact
          ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩]

private theorem test_orbit (l : (adjointValue (generatorValue T)).domain)
    (y : X) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, adjointValue (generatorValue T) l (T.operators r.toNNReal y)) =
      (l : X →L[𝕜] 𝕜) (T.operators t.toNNReal y - y) := by
  have h := generator_integrated_orbit T t.toNNReal y
  dsimp only at h
  rw [Real.coe_toNNReal t ht] at h
  obtain ⟨hm, he⟩ := h
  rw [ContinuousLinearMap.intervalIntegral_comp_comm _ ((T.continuous_real_orbit y).intervalIntegrable 0 t),
    ← he]
  exact (adjointExtension _ (semigroup_growth_and_graph T).2.2 l _).mp rfl ⟨_, hm⟩

private theorem test_convolution (l : (adjointValue (generatorValue T)).domain)
    (hf : IntegrableOn f (Icc 0 (b : ℝ))) {t : ℝ} (ht : t ∈ Icc 0 (b : ℝ)) :
    (∫ r in (0 : ℝ)..t, adjointValue (generatorValue T) l
      (∫ s in (0 : ℝ)..r, T.operators (r-s).toNNReal (f s))) =
    (l : X →L[𝕜] 𝕜) ((∫ s in (0 : ℝ)..t, T.operators (t-s).toNNReal (f s)) -
      ∫ s in (0 : ℝ)..t, f s) := by
  have hi := kernel_intervalIntegrable T b hf ht
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hf.mono_set (Icc_subset_Icc le_rfl ht.2))
  rw [← intervalIntegral.integral_sub hi hj,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi.sub hj)]
  refine Eq.trans ?_ ((triangle_swap T (adjointValue (generatorValue T) l) hf ht).trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    exact (ContinuousLinearMap.intervalIntegral_comp_comm _
      (kernel_intervalIntegrable T b hf ⟨hr.1, hr.2.trans ht.2⟩)).symm
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    exact (intervalIntegral.integral_comp_sub_right (a := s) (b := t)
      (fun r : ℝ => adjointValue (generatorValue T) l (T.operators r.toNNReal (f s))) s).trans
        (by rw [sub_self]; exact test_orbit T l (f s) (sub_nonneg.mpr hs.2))

omit [CompleteSpace X] in
private theorem test_integrable (l : X →L[𝕜] 𝕜) {t : ℝ}
    (hf : IntegrableOn f (Icc 0 (b : ℝ))) (ht : t ∈ Icc 0 (b : ℝ)) :
    IntervalIntegrable (fun s => l (f s)) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (l.integrable_comp (hf.mono_set (Icc_subset_Icc le_rfl ht.2)))

private theorem weak_of_mild (hu : MildSpec.IsMildSolution T b x f u) :
    MildSpec.IsWeakSolution T b x f u := by
  obtain ⟨hb,hf,hc,he⟩ := hu
  refine ⟨hb,hf,hc,?_⟩
  intro l t ht
  let g := adjointValue (generatorValue T) l
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hf.mono_set (Icc_subset_Icc le_rfl ht.2))
  rw [intervalIntegral.integral_add (test_integrable g (hc.integrableOn_Icc) ht)
    (test_integrable l.val hf ht), ContinuousLinearMap.intervalIntegral_comp_comm l.val hi]
  have eq : (∫ s in (0 : ℝ)..t, g (u s)) =
      (∫ s in (0 : ℝ)..t, g (T.operators s.toNNReal x)) +
      ∫ s in (0 : ℝ)..t, g (∫ r in (0 : ℝ)..s, T.operators (s-r).toNNReal (f r)) := by
    rw [← intervalIntegral.integral_add
      (test_integrable g ((T.continuous_real_orbit x).continuousOn.integrableOn_Icc) ht)
      (test_integrable g (convolution_continuousOn T b hf).integrableOn_Icc ht)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    dsimp only
    rw [he ⟨hs.1,hs.2.trans ht.2⟩, MildSpec.duhamel, map_add]
  rw [eq, he ht, MildSpec.duhamel]
  unfold g
  rw [test_orbit T l x ht.1, test_convolution T l hf ht]
  simp only [map_sub, map_add]
  abel

private theorem weak_difference {v : ℝ → X} (hu : MildSpec.IsWeakSolution T b x f u)
    (hv : MildSpec.IsWeakSolution T b x f v)
    (l g : X →L[𝕜] 𝕜) (he : ∀ y : (generatorValue T).domain,
      g (y : X) = l (generatorValue T y)) {t : ℝ} (ht : t ∈ Icc 0 (b : ℝ)) :
    l (u t - v t) = ∫ s in (0 : ℝ)..t, g (u s - v s) := by
  have hd := (semigroup_growth_and_graph T).2.2
  have hm : l ∈ (adjointValue (generatorValue T)).domain := by
    apply (adjointDomain _ hd l).mpr
    exact ⟨‖g‖, fun y => by rw [← he y]; exact g.le_opNorm _⟩
  have eg := (adjointExtension _ hd ⟨l,hm⟩ g).mpr he
  have eu := hu.2.2.2 ⟨l,hm⟩ t ht
  have ev := hv.2.2.2 ⟨l,hm⟩ t ht
  dsimp only at eu ev
  rw [← eg] at eu ev
  have hi := test_integrable l hu.2.1 ht
  have hj := test_integrable g hu.2.2.1.integrableOn_Icc ht
  have hk := test_integrable g hv.2.2.1.integrableOn_Icc ht
  rw [← sub_sub_sub_cancel_right (u t) (v t) x, map_sub, eu, ev,
    intervalIntegral.integral_add hj hi, intervalIntegral.integral_add hk hi,
    add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub hj hk]
  simp only [map_sub]

private theorem resolvent_identity {v : ℝ → X} (hu : MildSpec.IsWeakSolution T b x f u)
    (hv : MildSpec.IsWeakSolution T b x f v) {ζ : 𝕜}
    (R : ResolventInverse (generatorValue T) ζ)
    {t : ℝ} (ht : t ∈ Icc 0 (b : ℝ)) :
    R.inverse (u t - v t) =
      ∫ s in (0 : ℝ)..t, ζ • R.inverse (u s - v s) - (u s - v s) := by
  let Q := ζ • R.inverse - ContinuousLinearMap.id 𝕜 X
  have hc := Q.continuous.comp_continuousOn (hu.2.2.1.sub hv.2.2.1)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) ht.1).mpr
    (hc.integrableOn_Icc.mono_set (Icc_subset_Icc le_rfl ht.2))
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr
  intro l
  refine (weak_difference T hu hv (l.comp R.inverse) (l.comp Q) ?_ ht).trans
    (l.intervalIntegral_comp_comm hi)
  intro y
  have h := R.left_inverse y
  rw [map_sub, map_smul] at h
  exact congrArg l (show ζ • R.inverse (y : X) - (y : X) = R.inverse (generatorValue T y) by nth_rw 2 [← h]; rw [sub_sub_cancel])

private theorem weak_unique {v : ℝ → X} (hu : MildSpec.IsWeakSolution T b x f u)
    (hv : MildSpec.IsWeakSolution T b x f v) : EqOn u v (Icc 0 (b : ℝ)) := by
  obtain ⟨M,ω,h⟩ := (semigroup_growth_and_graph T).1
  let ζ : 𝕜 := ↑(ω+1)
  have hz : ω < RCLike.re ζ := by simp [ζ]
  obtain ⟨R,_⟩ := (laplace_resolvent_powers T M ω ζ h.2 hz).2.1
  let w := fun s => R.inverse (u s - v s)
  let q := fun s => ζ • w s - (u s - v s)
  have hc : ContinuousOn q (Icc 0 (b : ℝ)) := by
    have hd := hu.2.2.1.sub hv.2.2.1
    exact ((R.inverse.continuous.comp_continuousOn hd).const_smul ζ).sub hd
  have he : ∀ t ∈ Icc 0 (b : ℝ), w t = ∫ s in (0 : ℝ)..t, extendForcing b q s := by
    intro t ht
    refine (resolvent_identity T hu hv R ht).trans ?_
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => (extendForcing_eq b q ⟨hs.1, hs.2.trans ht.2⟩).symm
  have h0 : w 0 = 0 := by rw [he 0 ⟨le_rfl,b.coe_nonneg⟩, intervalIntegral.integral_same]
  have hd : ∀ s ∈ Icc 0 (b : ℝ), ∃ h : w s ∈ (generatorValue T).domain,
      HasDerivWithinAt w (generatorValue T ⟨w s,h⟩) (Icc 0 (b : ℝ)) s := by
    intro s hs
    refine ⟨R.mem_domain (u s - v s), ?_⟩
    have H := extendForcing_continuous b hc
    have d := intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable 0 s)
      H.aestronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt
    rw [extendForcing_eq b q hs] at d
    have eq : q s = generatorValue T ⟨w s,R.mem_domain (u s - v s)⟩ :=
      (congrArg (fun z => ζ • w s - z) (R.right_inverse (u s - v s)).symm).trans (sub_sub_cancel _ _)
    rw [← eq]
    exact d.hasDerivWithinAt.congr he (he s hs)
  intro t ht
  have hw := (homogeneous_solution T b w hd).2 h0 t ht
  have hr := R.right_inverse (u t - v t)
  have hy : (⟨R.inverse (u t - v t),R.mem_domain _⟩ : (generatorValue T).domain) = 0 :=
    Subtype.ext hw
  change R.inverse (u t - v t) = 0 at hw
  rw [hy, show generatorValue T 0 = 0 from map_zero (generatorValue T).toFun, hw, smul_zero, sub_zero] at hr
  exact sub_eq_zero.mp hr.symm

theorem mild_iff_weak : WeakDuhamelSpec.equivalence := by
  intro 𝕜 X _ _ _ _ T b x f u
  refine ⟨weak_of_mild T, fun hu => ⟨hu.1,hu.2.1,hu.2.2.1,?_⟩⟩
  exact weak_unique T hu (weak_of_mild T (mild_existence T b hu.1 x f hu.2.1).2.2.1)

end FourVolumeAnalysis.AN09
