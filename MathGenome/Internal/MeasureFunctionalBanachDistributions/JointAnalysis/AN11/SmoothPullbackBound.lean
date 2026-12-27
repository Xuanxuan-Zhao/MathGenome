import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothPullbackBound
import MathGenome.Internal.FourierSobolev.P102.U4.WholeSpaceDensity
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open Set MeasureTheory P102.U4 Filter
open scoped ContDiff ENNReal NNReal Topology
namespace JointAnalysis.AN11.Collar
variable {d m : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {e : OpenPartialHomeomorph (Space d) (Space d)}
  {K : Set (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem glue {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space d → E} (hg : ContDiffOn ℝ ∞ g e.source)
    (hs : tsupport g ⊆ e.source) : ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ e.source
  · exact hg.contDiffAt (e.open_source.mem_nhds hx)
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))

private inductive Expansion (e : OpenPartialHomeomorph (Space d) (Space d))
    (K : Set (Space d)) (k : ℕ) :
    (WholeTests d 𝕜 → Space d → 𝕜) → Prop
  | term (a : Space d → ℝ) (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ K)
      (β : MultiIndex d) (hb : β.card ≤ k) :
      Expansion e K k (fun f x => a x • multiPartial f β (e x))
  | add {F G} (hF : Expansion e K k F) (hG : Expansion e K k G) :
      Expansion e K k (fun f x => F f x + G f x)

private theorem Expansion.smooth {F : WholeTests d 𝕜 → Space d → 𝕜}
    (h : Expansion e K m F) (he : ContDiffOn ℝ ∞ e e.source)
    (hs : K ⊆ e.source) (f : WholeTests d 𝕜) : ContDiff ℝ ∞ (F f) := by
  induction h with
  | add _ _ ih ig => exact ih.add ig
  | term a ha hK β hb =>
    exact glue (e := e) (ha.contDiffOn.smul
      ((partialWord_contDiff f.contDiff (β.sort (· ≤ ·))).comp_contDiffOn he))
      ((tsupport_smul_subset_left _ _).trans (hK.trans hs))

private theorem Expansion.deriv {F : WholeTests d 𝕜 → Space d → 𝕜}
    (h : Expansion e K m F) (he : ContDiffOn ℝ ∞ e e.source)
    (hs : K ⊆ e.source) (i : Fin d) :
    Expansion e K (m+1) (fun f x => fderiv ℝ (F f) x (coordinateVector d i)) := by
  induction h with
  | add h g ih ig =>
    convert ih.add ig using 1
    funext f x
    rw [fderiv_fun_add ((h.smooth he hs f).differentiable (by simp) x)
      ((g.smooth he hs f).differentiable (by simp) x)]
    rfl
  | term a ha hK β hb =>
    let v := coordinateVector d i
    let b := fun x => fderiv ℝ a x v
    let w := fun x => fderiv ℝ e x v
    let c := fun j x => a x * w x j
    have bs : tsupport b ⊆ K := by
      apply Subset.trans _ ((tsupport_fderiv_subset ℝ).trans hK)
      apply closure_mono
      intro x hx hzero
      exact hx (by simp [b,hzero])
    have cs (j) : tsupport (c j) ⊆ K := tsupport_mul_subset_left.trans hK
    have cd (j) : ContDiff ℝ ∞ (c j) := by
      apply glue (e := e) _ ((cs j).trans hs)
      have hw : ContDiffOn ℝ ∞ w e.source :=
        (he.fderiv_of_isOpen e.open_source (by simp)).clm_apply contDiffOn_const
      exact ha.contDiffOn.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hw)
    have H (s : Finset (Fin d)) : Expansion e K (m+1) (fun (f : WholeTests d 𝕜) x =>
        (∑ j ∈ s, c j x • multiPartial f (j ::ₘ β) (e x)) + b x • multiPartial f β (e x)) := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, zero_add]
        exact .term b ((ha.fderiv_right (by simp)).clm_apply contDiff_const) bs β (by omega)
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj, add_assoc]
        exact .add (.term _ (cd j) (cs j) _ (by simpa using hb)) ih
    convert H Finset.univ using 1
    funext f x
    by_cases hx : x ∈ e.source
    · have de := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
      have df : DifferentiableAt ℝ (multiPartial f β) (e x) :=
        (partialWord_contDiff f.contDiff _).differentiable (by simp) _
      have hD := ((ha.differentiable (by simp) x).hasFDerivAt.smul
        (df.hasFDerivAt.comp x de.hasFDerivAt)).fderiv
      change fderiv ℝ (a • (multiPartial f β ∘ e)) x v = _
      rw [hD, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply]
      congr 1
      have hw : ∑ j, w x j • coordinateVector d j = w x :=
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr _
      change a x • (fderiv ℝ (multiPartial f β) (e x) (w x)) = _
      rw [← hw, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_smul]
      have eq := partialWord_perm f.contDiff (l := j :: β.sort (· ≤ ·))
        (l' := (j ::ₘ β).sort (· ≤ ·)) (by
          apply Multiset.coe_eq_coe.mp
          rw [Multiset.sort_eq]
          change j ::ₘ (↑(β.sort (· ≤ ·)) : MultiIndex d) = _
          rw [Multiset.sort_eq])
      exact congrArg (fun z => c j x • z) (congrFun eq (e x))
    · have hz : a =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs (hK h)))
      have hz' : (fun y => a y • multiPartial f β (e y)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hz] with y hy
        simp [show a y = 0 from hy]
      rw [hz'.fderiv_eq]
      simp [c,b,show a x = 0 from hz.eq_of_nhds,hz.fderiv_eq]

private theorem compositionBound (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hc : IsCompact K) (hs : K ⊆ e.source) (hp : p ≠ ⊤) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Space d → 𝕜, Continuous g →
      eLpNorm (g ∘ e) p (volume.restrict K) ≤ B * eLpNorm g p volume := by
  let S := e '' K
  have hS : IsCompact S := hc.image_of_continuousOn (e.continuousOn.mono hs)
  have st : S ⊆ e.target := image_subset_iff.mpr fun _ h => e.map_source (hs h)
  have eq : e.symm '' S = K := by
    exact Set.LeftInvOn.image_image (f' := ⇑e.symm) (f := ⇑e) (fun x hx => e.left_inv (hs hx))
  have hd : ContinuousOn (fderiv ℝ e.symm) S :=
    ((hi.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).continuousOn.mono st)
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_det.comp_continuousOn hd)
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  refine ⟨ENNReal.ofReal C ^ (1 / p.toReal),
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne, ?_⟩
  intro g hg
  have hg' : ContinuousOn (g ∘ e) K := hg.comp_continuousOn (e.continuousOn.mono hs)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
      (hg'.aestronglyMeasurable hc.measurableSet),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hg.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have df : ∀ y ∈ S, HasFDerivWithinAt e.symm (fderiv ℝ e.symm y) S y := fun y hy =>
    ((hi.contDiffAt (e.open_target.mem_nhds (st hy))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS.measurableSet df
    (e.symm.injOn.mono st), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral S _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
  simp only [Function.comp_apply, e.right_inv (st hy)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hC y hy)) _

private theorem coordNorm {f : Space d → 𝕜} {u : Sobolev (d := d) 𝕜 ⊤ m p}
    (hu : RepresentsSobolev f u) (α : SobolevIndex d m) :
    eLpNorm (multiPartial f α.val) p volume = ‖sobolevDerivative u α‖ₑ := by
  rw [Lp.enorm_def]
  simpa using (eLpNorm_congr_ae (p := p) (hu α).symm)

private theorem Expansion.bound {F : WholeTests d 𝕜 → Space d → 𝕜} {k : ℕ}
    (h : Expansion e K k F) (hk : k ≤ m)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hc : IsCompact K) (hs : K ⊆ e.source) (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : WholeTests d 𝕜) (u : Sobolev (d := d) 𝕜 ⊤ m p),
      RepresentsSobolev f u → eLpNorm (F f) p volume ≤ C * ‖u‖ₑ := by
  induction h with
  | add h g ih ig =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ig
    refine ⟨A+B, ENNReal.add_ne_top.mpr ⟨hA,hB⟩, fun f u hu => ?_⟩
    rw [add_mul]
    exact (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add (ha f u hu) (hb f u hu))
  | term a ha hK β hb =>
    obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn ha.continuous.continuousOn
    obtain ⟨B,hB,hb'⟩ := compositionBound (𝕜 := 𝕜) hi hc hs hp
    refine ⟨ENNReal.ofReal A * B, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB,
      fun f u hu => ?_⟩
    let g := multiPartial f β
    let t := fun x => a x • g (e x)
    have ht : Continuous t :=
      ((Expansion.term (𝕜 := 𝕜) a ha hK β hb).smooth he hs f).continuous
    have H : eLpNorm t p volume ≤
        ENNReal.ofReal A * eLpNorm (K.indicator (g ∘ e)) p volume := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ht.aestronglyMeasurable
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Function.comp_apply]
        unfold t
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hA x hx) (norm_nonneg _)
      · have hz : a x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hK h))
        simp [t,hz,hx]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hc.measurableSet.nullMeasurableSet] at H
    rw [mul_assoc]
    apply H.trans
    apply mul_le_mul_right
    apply (hb' g (partialWord_contDiff f.contDiff _).continuous).trans
    apply mul_le_mul_right
    let α : SobolevIndex d m := ⟨β,hb.trans hk⟩
    change eLpNorm (multiPartial f α.val) p volume ≤ _
    rw [coordNorm hu α]
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [P102.U4.sobolev_norm]
    exact Finset.single_le_sum (f := fun j => ‖sobolevDerivative u j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ α)

private theorem underlying {f : Space d → 𝕜} {u : Sobolev (d := d) 𝕜 ⊤ m p}
    (hu : RepresentsSobolev f u) : sobolevUnderlying u =ᵐ[volume] f := by
  simpa [sobolevUnderlying,zeroSobolevIndex,multiPartial,partialWord] using
    hu (zeroSobolevIndex _ _)

theorem smoothPullbackBound : Expected.smoothPullbackBound := by
  intro n _ e he hi χ hd hc hs 𝕜 _ m _ p _ hp
  let F := fun (f : WholeTests (n+1) 𝕜) x => χ x • f (e x)
  have base : Expansion e (tsupport χ) 0 F := by
    simpa [multiPartial,partialWord,F] using
      (Expansion.term (𝕜 := 𝕜) (e := e) (k := 0) χ hd (Subset.refl _) 0 (by simp))
  have words (l : List (Fin (n+1))) :
      Expansion e (tsupport χ) l.length (fun f => partialWord (F f) l) := by
    induction l with
    | nil => exact base
    | cons i l ih => exact ih.deriv he hs i
  have bounds (α : SobolevIndex (n+1) m) :
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : WholeTests (n+1) 𝕜)
        (u : Sobolev (d := n+1) 𝕜 ⊤ m p), RepresentsSobolev f u →
        eLpNorm (multiPartial (F f) α.val) p volume ≤ C * ‖u‖ₑ :=
    (words (α.val.sort (· ≤ ·))).bound (by simpa using α.property) he hi hc hs hp
  choose C hC hbound using bounds
  refine ⟨∑ α, (C α).toReal, fun f u hu => ?_⟩
  obtain ⟨w,hw⟩ := smoothTest_hasSobolevRepresentative m p f
  have eq : u = w := by
    apply P102.U4.sobolevUnderlying_injective ⊤ m p
    exact Lp.ext (ae_restrict_of_ae (hu.trans (underlying hw).symm))
  subst w
  have hK : tsupport (F f) ⊆ tsupport χ :=
    tsupport_smul_subset_left χ (fun x => f (e x))
  let g : WholeTests (n+1) 𝕜 := ⟨F f,base.smooth he hs f,
    IsCompact.of_isClosed_subset hc isClosed_closure hK, fun _ _ => trivial⟩
  obtain ⟨v,hv⟩ := smoothTest_hasSobolevRepresentative m p g
  refine ⟨v,underlying hv,?_⟩
  rw [P102.U4.sobolev_norm _ _ _ v, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro α _
  have h := hbound α f u hw
  change eLpNorm (multiPartial g α.val) p volume ≤ _ at h
  rw [coordNorm hv α] at h
  simpa [ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (hC α) (enorm_ne_top)) h

end JointAnalysis.AN11.Collar
