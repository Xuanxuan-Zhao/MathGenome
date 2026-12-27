import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CompactTranslate
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_02
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionConvolution

noncomputable section
open P102.U4 P102.U3 Set Filter Topology
open JointAnalysis.AN07 (splitCoords productTest)
open scoped ContDiff Pointwise
namespace JointAnalysis.AN11.Conv
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {d : ℕ}

private def shift (f : Space d → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (y : Space d) :
    SmoothFunctions ℂ (whole d) :=
  ⟨fun x => f (y + x), (hf.comp (contDiff_const.add contDiff_id)).contDiffOn,
    fun _ h => False.elim (h trivial)⟩

private def tr (u : Dist d) (χ : WholeTests d ℂ) (f : Test d) (y : Space d) :=
  extensionUsingCutoff u χ (shift f (f.smooth ⊤) y)

private lemma tr_test (u : Dist d) {χ : WholeTests d ℂ} (hc : IsSupportCutoff u χ)
    (φ : WholeTests d ℂ) :
    tr u χ (testToSchwartz d ℂ φ) = convolutionInner u φ := by
  funext y
  exact (extensionUsingCutoff_apply u χ (testToSmooth ℂ (additionTest φ y))).trans
    (smoothCutoff_agrees u χ hc _)

-- A single truncation agrees for every translate in the unit ball about y.
private lemma localTest (u : Dist d) {χ : WholeTests d ℂ} (hc : IsSupportCutoff u χ)
    (f : Test d) (y : Space d) :
    ∃ φ : WholeTests d ℂ, tr u χ f =ᶠ[𝓝 y] convolutionInner u φ ∧
      ∀ x ∈ tsupport χ, φ =ᶠ[𝓝 (y+x)] (f : Space d → ℂ) := by
  have hk : IsCompact (Metric.closedBall y 1 + tsupport χ) :=
    (isCompact_closedBall y 1).add (show IsCompact (tsupport χ) from χ.hasCompactSupport)
  obtain ⟨η,hη⟩ := Push.bump (𝕜 := ℂ) (U := whole d) hk (subset_univ _)
  let φ : WholeTests d ℂ := ⟨fun z => η z * f z, η.contDiff.mul (f.smooth ⊤),
    η.hasCompactSupport.mul_right (f' := ⇑f), subset_univ _⟩
  have he (z) (hz : z ∈ Metric.closedBall y 1 + tsupport χ) :
      φ =ᶠ[𝓝 z] (f : Space d → ℂ) := by
    filter_upwards [hη z hz] with w hw
    exact (congrArg (· * f w) hw).trans (one_mul _)
  refine ⟨φ, ?_, fun x hx => he _ (mem_add.mpr
    ⟨y,Metric.mem_closedBall_self (by norm_num),x,hx,rfl⟩)⟩
  rw [← tr_test u hc]
  filter_upwards [Metric.closedBall_mem_nhds y zero_lt_one] with z hz
  unfold tr
  rw [extensionUsingCutoff_apply, extensionUsingCutoff_apply]
  apply congrArg u
  ext x
  change f (z+x) * χ x = φ (z+x) * χ x
  by_cases hx : x ∈ tsupport χ
  · rw [(he _ (mem_add.mpr ⟨z,hz,x,hx,rfl⟩)).eq_of_nhds]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

private lemma tr_smooth (u : Dist d) {χ : WholeTests d ℂ} (hc : IsSupportCutoff u χ)
    (f : Test d) : ContDiff ℝ (⊤ : ℕ∞) (tr u χ f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨φ,h,_⟩ := localTest u hc f y
  exact (convolutionInner_smooth u φ).contDiffAt.congr_of_eventuallyEq h

private lemma tr_word (u : Dist d) {χ : WholeTests d ℂ} (hc : IsSupportCutoff u χ)
    (f : Test d) (l : List (Fin d)) (y : Space d) :
    partialWord (tr u χ f) l y =
      extensionUsingCutoff u χ (shift (partialWord f l) (partialWord_contDiff (f.smooth ⊤) l) y) := by
  obtain ⟨φ,h,he⟩ := localTest u hc f y
  rw [(partialWord_eventuallyEq h l).eq_of_nhds, convolutionInner_partialWord,
    ← tr_test u hc]
  unfold tr
  rw [extensionUsingCutoff_apply, extensionUsingCutoff_apply]
  apply congrArg u
  ext x
  change testPartialWord ⊤ l φ (y+x) * χ x = partialWord f l (y+x) * χ x
  rw [testPartialWord_coe]
  by_cases hx : x ∈ tsupport χ
  · rw [(partialWord_eventuallyEq (he x hx) l).eq_of_nhds]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

private lemma weightedWord (f : Test d) (N m : ℕ) (l : List (Fin d))
    (hl : l.length ≤ m) (z : Space d) :
    (1 + ‖z‖)^N * ‖partialWord f l z‖ ≤ manuscriptSeminorm N m f := by
  have h := radialPoint_le_manuscript N m ⟨l.length,Nat.lt_succ_of_le hl⟩ l.get z f
  rw [radialPoint_apply, coordinatePartial_apply] at h
  have e := partialWord_ofFn (f.smooth ⊤) l.get z
  rw [List.ofFn_get] at e
  rw [e]
  exact h

-- The cutoff fixes the order k and radius R independently of the input and translate.
private lemma tr_bound (u : Dist d) {χ : WholeTests d ℂ} (hc : IsSupportCutoff u χ)
    (N n : ℕ) :
    ∃ (m : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ (f : Test d) (y : Space d) (l : List (Fin d)),
      l.length = n → (1 + ‖y‖)^N * ‖partialWord (tr u χ f) l y‖ ≤
        D * manuscriptSeminorm N m f := by
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport χ) from χ.hasCompactSupport).isBounded.exists_norm_le
  let R := max 0 r
  have hR : 0 ≤ R := le_max_left _ _
  obtain ⟨k,C,hC,hb⟩ := extensionUsingCutoff_bound u χ
  refine ⟨k+n,C * (1+R)^N,by positivity,?_⟩
  intro f y l hl
  rw [tr_word u hc]
  let q := manuscriptSeminorm N (k+n) f
  have hq : 0 ≤ q := apply_nonneg _ _
  have hy : 0 < (1 + ‖y‖)^N := by positivity
  let B := (1+R)^N * q / (1+‖y‖)^N
  have hB : 0 ≤ B := by unfold B; positivity
  let g := shift (partialWord f l) (partialWord_contDiff (f.smooth ⊤) l) y
  have hg : smoothSeminorm ℂ ⟨tsupport χ, χ.hasCompactSupport⟩ χ.tsupport_subset k g ≤ B := by
    apply (smoothSeminorm_le_iff _ _ _ _ _ hB).mpr
    intro i hi a x hx
    have hs : ContDiff ℝ (⊤ : ℕ∞) g.val :=
      (partialWord_contDiff (f.smooth ⊤) l).comp (contDiff_const.add contDiff_id)
    rw [← partialWord_ofFn hs a]
    change ‖partialWord (fun t => partialWord f l (y+t)) (List.ofFn a) x‖ ≤ _
    rw [partialWord_const_add (partialWord_contDiff (f.smooth ⊤) l), ← partialWord_append]
    have hw : 1 + ‖y‖ ≤ (1+R) * (1+‖y+x‖) := by
      have hxR : ‖x‖ ≤ R := (hr x hx).trans (le_max_right _ _)
      have h := norm_sub_le (y+x) x
      rw [add_sub_cancel_right] at h
      nlinarith [norm_nonneg (y+x)]
    apply (le_div_iff₀ hy).mpr
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw N)
      (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weightedWord f N (k+n) _ (by simp [hl,hi]) _) (by positivity)
  calc
    _ ≤ (1 + ‖y‖)^N * (C * B) := mul_le_mul_of_nonneg_left
      ((hb g).trans (mul_le_mul_of_nonneg_left hg hC)) hy.le
    _ = _ := by
      change (1 + ‖y‖)^N * (C * ((1+R)^N * q / (1+‖y‖)^N)) = C * (1+R)^N * q
      field_simp

private lemma tr_operator (u : Dist d) {χ : WholeTests d ℂ} (hc : IsSupportCutoff u χ) :
    ∃ T : Test d →L[ℂ] Test d, ∀ f, ⇑(T f) = tr u χ f := by
  suffices h : ∀ p : ℕ × ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : Test d) (y : Space d), ‖y‖^p.1 * ‖iteratedFDeriv ℝ p.2 (tr u χ f) y‖ ≤
        C * s.sup (schwartzSeminormFamily ℂ (Space d) ℂ) f by
    refine ⟨SchwartzMap.mkCLM (tr u χ) ?_ ?_ (tr_smooth u hc) h, fun _ => rfl⟩
    · intro f g y
      exact map_add (extensionUsingCutoff u χ) (shift f (f.smooth ⊤) y) (shift g g.smooth' y)
    · intro c f y
      exact map_smul (extensionUsingCutoff u χ) c (shift f (f.smooth ⊤) y)
  rintro ⟨N,n⟩
  obtain ⟨m,D,hD,h⟩ := tr_bound u hc N n
  refine ⟨Finset.Iic (N,m),(d : ℝ)^n * (D * 2^N),by positivity,?_⟩
  intro f y
  let J := iteratedFDeriv ℝ n (tr u χ f) y
  have ha : ‖(‖y‖^N : ℝ) • J‖ ≤ (d : ℝ)^n * (D * manuscriptSeminorm N m f) := by
    apply multilinear_norm_le_coordinate_bound
    intro β
    rw [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hb := h f y (List.ofFn β) (by simp)
    rw [partialWord_ofFn (tr_smooth u hc f) β] at hb
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y)
      (le_add_of_nonneg_left zero_le_one) N) (norm_nonneg _)).trans hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ha
  apply ha.trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (manuscriptSeminorm_le_native N m f) hD) (by positivity)

/-- The compact inner pairing realizes the sum pushforward. -/
theorem compactPairing (u v : Dist d) (hu : IsCompact (relativeSupport u)) :
    Proper u v ∧ Convolution u v (rightCompactConvolution v u hu) := by
  have hp := (compactCase u v u (.inr (.inl ⟨hu,hu⟩))).2.1
  obtain ⟨S,hS,hrev,hs⟩ := tensorProduct d d _ _ u v
  refine ⟨hp,S,hS,?_⟩
  intro φ ψ hψ
  obtain ⟨χ,hχ⟩ := exists_supportCutoff u hu
  obtain ⟨η,hη⟩ := Push.bump (𝕜 := ℂ) (U := whole d)
    (compact_sub_set φ.hasCompactSupport hu) (subset_univ _)
  have hd : ContDiffOn ℝ ∞ (@sumMap d) (pairDomain d) :=
    ((splitCoords d d).contDiff.fst.add (splitCoords d d).contDiff.snd).contDiffOn
  let Φ := Push.pull hd (productTest χ η) φ
  have he : S Φ = S ψ := by
    apply Push.localEq
    intro z hz
    refine (Push.germ hd (productTest χ η) φ (u := S) ?_ z hz).trans (hψ z hz).symm
    rw [hs]
    rintro t ⟨ht,htφ⟩
    obtain ⟨U,hU,hχ'⟩ := hχ
    have htη : (splitCoords d d t).2 ∈ tsupport φ - relativeSupport u :=
      mem_sub.mpr ⟨sumMap t,htφ,_,ht.1,by unfold sumMap; abel⟩
    filter_upwards [((splitCoords d d).continuous.fst.continuousAt
      (U.isOpen.mem_nhds (hU ht.1))),
      (splitCoords d d).continuous.snd.continuousAt.eventually (hη _ htη)] with w hw hw'
    change χ (splitCoords d d w).1 * η (splitCoords d d w).2 = 1
    rw [hχ' _ hw, show η (splitCoords d d w).2 = 1 from hw', mul_one]
  obtain ⟨g,hg,hg'⟩ := hrev Φ
  rw [← he,hg,rightCompactConvolution_apply]
  apply congrArg v
  ext y
  obtain ⟨a,ha,hya⟩ := hg' y
  have ea : a = η y • smoothCutoffProduct χ (testToSmooth ℂ (additionTest φ y)) := by
    ext x
    rw [ha]
    change (χ (splitCoords d d ((splitCoords d d).symm (x,y))).1 *
      η (splitCoords d d ((splitCoords d d).symm (x,y))).2) *
      φ (sumMap ((splitCoords d d).symm (x,y))) = η y * (φ (y+x) * χ x)
    unfold sumMap
    rw [ContinuousLinearEquiv.apply_symm_apply]
    dsimp
    rw [add_comm x y]
    ring
  rw [hya,ea,map_smul,smoothCutoff_agrees u χ hχ]
  change convolutionInner u φ y = η y * convolutionInner u φ y
  by_cases hy : y ∈ tsupport φ - relativeSupport u
  · rw [(hη y hy).self_of_nhds,one_mul]
  · rw [convolutionInner_eq_zero u φ y hy,mul_zero]

theorem kernelConvolution : Expected.kernelConvolution := by
  intro d v ρ
  have h := localConvolution_smooth d ℂ ⊤ v ρ
  rw [convolutionDomain_top] at h
  refine ⟨contDiffOn_univ.mp h, fun x =>
    localConvolution_pairing d ℂ ⊤ v ρ x (by simp [convolutionDomain]), ?_⟩
  rw [← rightCompactConvolution_smoothKernel]
  exact (compactPairing _ _ _).2

theorem compactTranslate : Expected.compactTranslate := by
  intro d u hu
  obtain ⟨χ,hχ⟩ := exists_supportCutoff u hu
  obtain ⟨T,hT⟩ := tr_operator u hχ
  refine ⟨T,?_,?_,?_⟩
  · intro f y η hη ψ hψ
    rw [hT,tr,extensionUsingCutoff_apply,smoothCutoff_independent u χ η hχ hη]
    apply congrArg u
    ext x
    change f (y+x) * η x = ψ x
    rw [hψ,add_comm,mul_comm]
  · intro φ
    rw [hT,tr_test u hχ]
    exact convolutionInner_tsupport_subset u hu φ
  · intro v V W hV hW
    have e : W = rightCompactConvolution V u hu := by
      ext φ
      rw [hW,rightCompactConvolution_apply,hV,ContinuousLinearMap.comp_apply]
      apply congrArg v
      ext y
      rw [hT,tr_test u hχ]
      rfl
    rw [e]
    exact compactPairing u V hu

end JointAnalysis.AN11.Conv
