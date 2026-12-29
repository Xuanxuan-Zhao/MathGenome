import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.KernelUniqueness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.Adjoint
open KernelLimit AmplitudeReduction CompactSymbolTransform ProperAction
variable {n : ℕ} {U : Opens (E n)} {m : ℝ} {d : E n → ℝ} {a : Sym n}

theorem matrix_of_weighted (h : Expected.weighted) : Expected.matrix := by
  intro n p q U m K a d hd hp ha
  choose H b hb using fun i j => h hd (hp j i) (ha j i)
  exact ⟨H, fun z i j => b i j z, hb⟩

theorem conj_partials {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (ho : IsOpen S) {f : V → ℂ} (hf : ContDiffOn ℝ ∞ f S)
    (l : List V) (x : V) (hx : x ∈ S) :
    partials l (fun z => conj (f z)) x = conj (partials l f x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have e : partials l (fun z => conj (f z)) =ᶠ[𝓝 x] Complex.conjCLE ∘ partials l f :=
      by filter_upwards [ho.mem_nhds hx] with y hy using ih y hy
    have df := ((smooth_partials ho hf l).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (partials l (fun z => conj (f z))) x v = _
    rw [e.fderiv_eq, (Complex.conjCLE.hasFDerivAt.comp x df.hasFDerivAt).fderiv]
    rfl

theorem conj_symbol (ha : IsSymbol U m a) : IsSymbol U m (fun z => conj (a z)) := by
  refine ⟨ha.1,Complex.conjCLE.contDiff.comp_contDiffOn ha.2.1,?_⟩
  intro X hX hx α β
  obtain ⟨C,hC,bd⟩ := ha.2.2 X hX hx α β
  refine ⟨C,hC,fun x h ξ => ?_⟩
  unfold mixed
  rw [conj_partials (ha.1.prod isOpen_univ) ha.2.1 _ _ ⟨hX h,trivial⟩,RCLike.norm_conj]
  exact bd x h ξ

def swapBase (n : ℕ) : Triple n →L[ℝ] Triple n :=
  let x : Triple n →L[ℝ] E n := .fst ℝ _ _
  let t : Triple n →L[ℝ] Base n := .snd ℝ _ _
  let y := (ContinuousLinearMap.fst ℝ (E n) (E n)).comp t
  let ξ := (ContinuousLinearMap.snd ℝ (E n) (E n)).comp t
  y.prod (x.prod ξ)

theorem swap_amp {p : Amplitude n} (hp : IsAmplitude U m p) :
    IsAmplitude U m (p ∘ swapBase n) := by
  refine ⟨hp.1,hp.2.1.comp (swapBase n).contDiff.contDiffOn
    (fun _ h => ⟨h.2.1,h.1,trivial⟩),?_⟩
  intro X hX hx Y hY hy α γ β
  obtain ⟨C,hC,bd⟩ := hp.2.2 Y hY hy X hX hx γ α β
  refine ⟨C,hC,fun x ax y ay ξ => ?_⟩
  let r := (coords α).map fun v => ((0 : E n),v,(0 : E n))
  let s := (coords γ).map fun v => (v,(0 : E n),(0 : E n))
  let t := (coords β).map fun v => ((0 : E n),(0 : E n),v)
  have ho := hp.1.prod (hp.1.prod (isOpen_univ (X := E n)))
  have hw : swapBase n (x,y,ξ) ∈ (U : Set _) ×ˢ (U : Set _) ×ˢ Set.univ :=
    ⟨hY ay,hX ax,trivial⟩
  rw [pull_partials ho hp.2.1 _ _ _ hw]
  have em : (((coords α).map (fun v => (v,0,0)) ++
      (coords γ).map (fun v => (0,v,0)) ++ (coords β).map (fun v => (0,0,v))).map
        (swapBase n)) = (r ++ s) ++ t := by
    simp [r,s,t,List.map_map,Function.comp_def,swapBase]
  rw [em,partials_perm ho hp.2.1 ((List.perm_append_comm (l₁ := r) (l₂ := s)).append_right t) hw]
  exact bd y ay x ax ξ

def ratio (d : E n → ℝ) (z : Base n) : ℂ := (d z.1 : ℂ) / d z.2

theorem ratio_smooth (hd : Density U d) : ContDiffOn ℝ ∞ (ratio d) (kernelDomain U : Set _) := by
  have h := Complex.ofRealCLM.contDiff.comp_contDiffOn hd.1
  have f : ContDiffOn ℝ ∞ (fun z : Base n => (d z.1 : ℂ)) (kernelDomain U : Set _) :=
    h.comp contDiffOn_fst (fun _ hz => hz.1)
  have g : ContDiffOn ℝ ∞ (fun z : Base n => (d z.2 : ℂ)) (kernelDomain U : Set _) :=
    h.comp contDiffOn_snd (fun _ hz => hz.2)
  unfold ratio
  simp only [div_eq_mul_inv]
  exact f.mul (g.inv fun z hz => Complex.ofReal_ne_zero.mpr (hd.2 _ hz.2).ne')

theorem star_amp (hd : Density U d) (ha : IsSymbol U m a) :
    IsAmplitude U m (rightStar d a) :=
  swap_amp (cut_amp (ratio_smooth hd) (conj_symbol ha))


theorem swap_test (φ : KernelTest U) {f : Base n → ℂ}
    (hf : ContDiffOn ℝ ∞ f (kernelDomain U : Set _))
    (hz : ∀ z, φ z.swap = 0 → f z = 0) :
    ∃ ψ : KernelTest U, (∀ z, ψ z = f z) ∧ tsupport ψ ⊆ Prod.swap ⁻¹' tsupport φ := by
  have hc : IsCompact (Prod.swap ⁻¹' tsupport φ) := by
    rw [show Prod.swap ⁻¹' tsupport φ = Prod.swap '' tsupport φ by
      ext z
      exact ⟨fun h => ⟨z.swap,h,rfl⟩,by rintro ⟨x,h,rfl⟩; exact h⟩]
    exact φ.hasCompactSupport.image continuous_swap
  have hs : tsupport f ⊆ Prod.swap ⁻¹' tsupport φ :=
    closure_minimal (fun z h => subset_tsupport φ (mt (hz z) h)) hc.isClosed
  have hu : tsupport f ⊆ (kernelDomain U : Set _) := by
    intro z h
    have w := φ.tsupport_subset (hs h)
    exact ⟨w.2,w.1⟩
  have hd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ tsupport f
    · exact hf.contDiffAt ((kernelDomain U).isOpen.mem_nhds (hu h))
    apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  exact ⟨⟨f,hd,hc.of_isClosed_subset (isClosed_tsupport _) hs,hu⟩,fun _ => rfl,hs⟩

theorem star_test (hd : Density U d) (φ : KernelTest U) :
    ∃ ψ : KernelTest U, (∀ z, ψ z = ratio d z * conj (φ z.swap)) ∧
      tsupport ψ ⊆ Prod.swap ⁻¹' tsupport φ :=
  swap_test φ ((ratio_smooth hd).mul
    (Complex.conjCLE.contDiff.comp (φ.contDiff.comp (contDiff_snd.prodMk contDiff_fst))).contDiffOn)
    (fun z h => by simp [h])

theorem proper_swap {K H : Kernel U} (hp : ProperlySupported K)
    (h : ∀ φ : KernelTest U, ∃ ψ : KernelTest U,
      tsupport ψ ⊆ Prod.swap ⁻¹' tsupport φ ∧ (K ψ = 0 → H φ = 0)) :
    ProperlySupported H := by
  have sub : kernelSupport H ⊆ Prod.swap ⁻¹' kernelSupport K := by
    intro z hz
    refine ⟨⟨hz.1.2,hz.1.1⟩,?_⟩
    rintro ⟨W,⟨ho,hu,hw⟩,hzW⟩
    apply hz.2
    refine ⟨Prod.swap ⁻¹' W,⟨ho.preimage continuous_swap,?_,?_⟩,hzW⟩
    · exact fun x hx => ⟨(hu hx).2,(hu hx).1⟩
    · intro φ hφ
      obtain ⟨ψ,hs,he⟩ := h φ
      exact he (hw ψ fun x hx => hφ (hs hx))
  intro C hu hc
  obtain ⟨h₁,h₂⟩ := hp C hu hc
  constructor
  · have eq : kernelSupport H ∩ Prod.fst ⁻¹' C =
        kernelSupport H ∩ Prod.swap '' (kernelSupport K ∩ Prod.snd ⁻¹' C) := by
      ext z
      exact ⟨fun h => ⟨h.1,z.swap,⟨sub h.1,h.2⟩,rfl⟩,by rintro ⟨h,x,hx,rfl⟩; exact ⟨h,hx.2⟩⟩
    rw [eq]
    apply compact_support_piece (h₂.image continuous_swap)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.1.1.2,hx.1.1.1⟩
  · have eq : kernelSupport H ∩ Prod.snd ⁻¹' C =
        kernelSupport H ∩ Prod.swap '' (kernelSupport K ∩ Prod.fst ⁻¹' C) := by
      ext z
      exact ⟨fun h => ⟨h.1,z.swap,⟨sub h.1,h.2⟩,rfl⟩,by rintro ⟨h,x,hx,rfl⟩; exact ⟨h,hx.2⟩⟩
    rw [eq]
    apply compact_support_piece (h₁.image continuous_swap)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.1.1.2,hx.1.1.1⟩


theorem smooth_distribution {g : Base n → ℂ}
    (hg : ContDiffOn ℝ ∞ g (kernelDomain U : Set _)) :
    ∃ R : Kernel U, ∀ φ, R φ = kernelPairing g φ := by
  refine ⟨TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
    (volume.prod volume) g, fun φ => ?_⟩
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (hg.continuousOn.locallyIntegrableOn (kernelDomain U).isOpen.measurableSet)]
  apply integral_congr_ae
  filter_upwards with z
  exact mul_comm (φ z) (g z)

theorem star_pair (g : Base n → ℂ) (φ ψ : KernelTest U)
    (he : ∀ z, ψ z = ratio d z * conj (φ z.swap)) :
    kernelPairing (fun z => ratio d z.swap * conj (g z.swap)) φ =
      conj (kernelPairing g ψ) := by
  unfold kernelPairing euclideanVolume
  rw [← integral_conj, ← integral_prod_swap (fun z => conj (g z * ψ z))]
  apply integral_congr_ae
  filter_upwards with z
  simp [he,ratio]
  ring

theorem star_cut (a : Sym n) (d : E n → ℝ) (χ : E n → ℂ) (ε : ℝ) (z : Base n) :
    cutoffKernel (rightStar d a) (fun ξ => conj (χ ξ)) ε z =
      ratio d z.swap * conj (cutoffKernel (left a) χ ε z.swap) := by
  unfold cutoffKernel inverseFourier
  rw [map_mul, ← integral_conj, mul_left_comm, ← integral_const_mul (ratio d z.swap)]
  simp only [map_inv₀,map_pow,map_mul,map_ofNat,Complex.conj_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  have eq : z.swap.1 - z.swap.2 = -(z.1 - z.2) := (neg_sub _ _).symm
  rw [eq]
  simp [-neg_sub, ← Complex.exp_conj, dot, inner_neg_left, rightStar, left, ratio]
  ring

theorem star_limit {A B : Kernel U} (ha : IsAmplitudeKernel (left a) A)
    (hb : IsAmplitudeKernel (rightStar d a) B) (φ ψ : KernelTest U)
    (he : ∀ z, ψ z = ratio d z * conj (φ z.swap)) : B φ = conj (A ψ) := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have hc : FrequencyCutoff (fun ξ => conj (χ ξ)) := by
    refine ⟨Complex.conjCLE.contDiff.comp hχ.1,
      hχ.2.1.comp_left (g := conj) (by simp),?_⟩
    filter_upwards [hχ.2.2] with ξ h
    simp [h]
  apply tendsto_nhds_unique (hb _ hc φ)
  apply ((Complex.conjCLE.continuous.tendsto _).comp (ha _ hχ ψ)).congr'
  filter_upwards with ε
  exact (star_pair (cutoffKernel (left a) χ ε) φ ψ he).symm.trans
    (congrArg (fun f => kernelPairing f φ) (funext (star_cut a d χ ε)).symm)


variable {K : Kernel U}

theorem star_kernel (hd : Density U d) (hk : ProperlySupported K) (ha : HasLeftSymbol m K a) :
    ∃ H B : Kernel U, StarKernel d K H ∧ ProperlySupported H ∧
      IsAmplitudeKernel (rightStar d a) B ∧ IsSmoothingKernel (H - B) := by
  obtain ⟨hs,A,hA,g,hg,eg⟩ := ha
  obtain ⟨B,hB,_⟩ := distributionLimit (star_amp hd hs)
  have sw : ContDiffOn ℝ ∞ Prod.swap (kernelDomain U : Set (Base n)) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  have maps : Set.MapsTo Prod.swap (kernelDomain U : Set (Base n)) (kernelDomain U : Set (Base n)) :=
    fun z hz => ⟨hz.2,hz.1⟩
  have h := ((ratio_smooth hd).comp sw maps).mul
    (Complex.conjCLE.contDiff.comp_contDiffOn (hg.comp sw maps))
  obtain ⟨R,eR⟩ := smooth_distribution h
  have act (φ ψ : KernelTest U) (he : ∀ z, ψ z = ratio d z * conj (φ z.swap)) :
      (B + R) φ = conj (K ψ) := by
    rw [add_apply,eR,star_limit hA hB φ ψ he]
    change _ + kernelPairing (fun z => ratio d z.swap * conj (g z.swap)) φ = _
    rw [star_pair g φ ψ he,← eg,sub_apply,map_sub]
    abel
  refine ⟨B+R,B,?_,proper_swap hk ?_,hB,?_⟩
  · intro φ
    obtain ⟨ψ,he,_⟩ := star_test hd φ
    exact ⟨ψ,fun z _ => he z,act φ ψ he⟩
  · intro φ
    obtain ⟨ψ,he,hψ⟩ := star_test hd φ
    exact ⟨ψ,hψ,fun hz => by rw [act φ ψ he,hz,map_zero]⟩
  · rw [add_sub_cancel_left]
    exact ⟨_,h,eR⟩

theorem transpose_limit {A B : Kernel U} (ha : IsAmplitudeKernel (left a) A)
    (hb : IsAmplitudeKernel (left a ∘ reflect n) B) (φ ψ : KernelTest U)
    (he : ∀ z, ψ z = φ z.swap) : B φ = A ψ := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,one_pos,one_lt_two⟩
  let χ := fun x => (b x : ℂ)
  have hc : FrequencyCutoff χ := by
    refine ⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),?_⟩
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [χ,show b x = 1 from hx]
  apply tendsto_nhds_unique (hb χ hc φ)
  apply (ha χ hc ψ).congr'
  filter_upwards with ε
  unfold kernelPairing euclideanVolume
  rw [← integral_prod_swap (fun z => cutoffKernel (left a) χ ε z * ψ z)]
  apply integral_congr_ae
  filter_upwards with z
  rw [he,Prod.swap_swap]
  congr 1
  unfold cutoffKernel inverseFourier euclideanVolume
  congr 1
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with ξ
  simp [χ,smul_neg,b.neg,dot,inner_neg_right,inner_sub_left,neg_sub,reflect,left]

theorem transpose_kernel (hk : ProperlySupported K) (ha : HasLeftSymbol m K a) :
    ∃ T B : Kernel U, TransposeKernel K T ∧ ProperlySupported T ∧
      IsAmplitudeKernel (left a ∘ reflect n) B ∧ IsSmoothingKernel (T - B) := by
  obtain ⟨hs,A,hA,g,hg,eg⟩ := ha
  obtain ⟨B,hB,_⟩ := distributionLimit (transpose_amp (leftAmplitude hs))
  have sw : ContDiffOn ℝ ∞ Prod.swap (kernelDomain U : Set (Base n)) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  have h := hg.comp sw (fun z hz => ⟨hz.2,hz.1⟩)
  obtain ⟨R,eR⟩ := smooth_distribution h
  have act (φ ψ : KernelTest U) (he : ∀ z, ψ z = φ z.swap) :
      (B + R) φ = K ψ := by
    have eq : kernelPairing (g ∘ Prod.swap) φ = kernelPairing g ψ := by
      unfold kernelPairing euclideanVolume
      rw [← integral_prod_swap (fun z => g z * ψ z)]
      simp [he]
    rw [add_apply,eR,transpose_limit hA hB φ ψ he,eq,← eg,
      sub_apply]
    abel
  have test (φ : KernelTest U) := swap_test φ (f := fun z => φ z.swap)
    (φ.contDiff.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn (fun _ h => h)
  refine ⟨B+R,B,?_,proper_swap hk ?_,hB,?_⟩
  · intro φ
    obtain ⟨ψ,he,_⟩ := test φ
    exact ⟨ψ,he,act φ ψ he⟩
  · intro φ
    obtain ⟨ψ,he,hψ⟩ := test φ
    exact ⟨ψ,hψ,fun hz => (act φ ψ he).trans hz⟩
  · rw [add_sub_cancel_left]
    exact ⟨_,h,eR⟩

theorem conjugated_of_swap {H T : Kernel U} (hh : StarKernel (fun _ => 1) K H)
    (ht : TransposeKernel K T) : Conjugated H T := by
  intro φ
  let ψ : KernelTest U := ⟨fun z => conj (φ z), Complex.conjCLE.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left (g := conj) (by simp),
    (tsupport_comp_subset (g := conj) (by simp) _).trans φ.tsupport_subset⟩
  obtain ⟨w,hw,ew⟩ := hh ψ
  obtain ⟨v,hv,ev⟩ := ht φ
  have eq : w = v := by
    apply TestFunction.ext
    intro z
    by_cases hz : z ∈ kernelDomain U
    · rw [hw z hz,hv]
      change _ * conj (conj (φ z.swap)) = _
      simp
    · rw [image_eq_zero_of_notMem_tsupport (f := w) (x := z) (fun h => hz (w.tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (f := v) (x := z) (fun h => hz (v.tsupport_subset h))]
  exact ⟨ψ,fun _ => rfl,by rw [ew,eq,ev,starRingEnd_self_apply]⟩


open JointAnalysis.AN07 (splitCoords productOpen)
open scoped Distributions
private def splitCompact (C : Compacts (E (n+n))) : Compacts (Base n) :=
  ⟨splitCoords n n '' (C : Set _), C.isCompact.image (splitCoords n n).continuous⟩

private def splitStage (C : Compacts (E (n+n))) :
    ContDiffMapSupportedIn (E (n+n)) ℂ ⊤ C →L[ℂ]
      ContDiffMapSupportedIn (Base n) ℂ ⊤ (splitCompact C) := by
  let L := (splitCoords n n).symm.toContinuousLinearMap
  let T : ContDiffMapSupportedIn (E (n+n)) ℂ ⊤ C →ₗ[ℂ]
      ContDiffMapSupportedIn (Base n) ℂ ⊤ (splitCompact C) := {
    toFun := fun f => ⟨f ∘ L, f.contDiff.comp L.contDiff, fun z hz =>
      image_eq_zero_of_notMem_tsupport (f := f) (x := L z)
        (fun h => hz ⟨L z,f.tsupport_subset h,(splitCoords n n).apply_symm_apply z⟩)⟩
    map_add' := fun _ _ => by ext; rfl
    map_smul' := fun _ _ => by ext; rfl }
  refine ⟨T,?_⟩
  refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
    (ContDiffMapSupportedIn.withSeminorms ..) T (.of_real fun i => ⟨{i},‖L‖^i,fun f => ?_⟩)
  simp only [Finset.sup_singleton]
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) i (T f)).mpr
  intro z _
  change ‖iteratedFDeriv ℝ i (f ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right f.contDiff z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ) (by positivity)

private def splitTest (U : Opens (E n)) :
    TestFunction (productOpen U U) ℂ ⊤ →L[ℂ] KernelTest U := by
  let e := splitCoords n n
  let F (f : TestFunction (productOpen U U) ℂ ⊤) : KernelTest U := by
    have hs : tsupport (f ∘ e.symm) ⊆ e '' tsupport f := by
      apply closure_minimal _ (f.hasCompactSupport.image e.continuous).isClosed
      exact fun z hz => ⟨e.symm z,subset_tsupport f hz,e.apply_symm_apply z⟩
    exact ⟨f ∘ e.symm,f.contDiff.comp e.symm.contDiff,
      (f.hasCompactSupport.image e.continuous).of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans (by rintro _ ⟨z,hz,rfl⟩;exact f.tsupport_subset hz)⟩
  refine TestFunction.limitCLM ℂ F (fun C hC =>
    (TestFunction.ofSupportedInCLM ℂ (K := splitCompact C) ?_).comp (splitStage C)) ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact hC hz
  · intro C hC f
    ext
    rfl

/-- Transfer uniqueness on separated tests from concatenated Euclidean coordinates. -/
theorem kernel_ext {L : Kernel U} (h : ∀ u v, kernelAction K u v = kernelAction L u v) :
    K = L := by
  let e := splitCoords n n
  have eq : K.comp (splitTest U) = L.comp (splitTest U) := by
    apply JointAnalysis.AN07.kernelUniqueness n n U U
    intro f g t ht
    have he : splitTest U t = kernelTensor f g := by
      apply TestFunction.ext
      intro z
      change t (e.symm z) = f z.1 * g z.2
      rw [ht,show splitCoords n n (e.symm z) = z from e.apply_symm_apply z]
    change K (splitTest U t) = L (splitTest U t)
    rw [he]
    exact h g f
  apply ContinuousLinearMap.ext
  intro φ
  have hs : tsupport (φ ∘ e) ⊆ e ⁻¹' tsupport φ :=
    closure_minimal (fun _ h => subset_tsupport φ h) ((isClosed_tsupport _).preimage e.continuous)
  let t : TestFunction (productOpen U U) ℂ ⊤ :=
    ⟨φ ∘ e,φ.contDiff.comp e.contDiff,
      (e.toHomeomorph.isCompact_preimage.mpr φ.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport _) hs,fun _ hz => φ.tsupport_subset (hs hz)⟩
  have he : splitTest U t = φ := TestFunction.ext fun z => congrArg φ (e.apply_symm_apply z)
  rw [← he]
  exact DFunLike.congr_fun eq t


section Reduction
variable {p q : Amplitude n} {b : Base n → ℂ}

abbrev NearBase (x : E n) (a c : Sym n) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ ξ, a (y,ξ) = c (y,ξ)

theorem NearBase.atPair {x : E n} {c : Sym n} (h : NearBase x a c) (ξ : E n) :
    a =ᶠ[𝓝 (x,ξ)] c := by
  filter_upwards [(show ContinuousAt Prod.fst (x,ξ) from continuousAt_fst).eventually h] with w hw
  exact hw _

theorem symbol_from_local {V : Set (E n)} (loc : ∀ S : Set (E n), S ⊆ U → IsCompact S →
    ∃ c : Sym n, IsSymbol V m c ∧ S ⊆ V ∧ ∀ x ∈ S, NearBase x a c) :
    IsSymbol U m a := by
  have eq {c : Sym n} {z : Base n} (h : a =ᶠ[𝓝 z] c) (l : List (Base n)) :
      partials l a z = partials l c z := by
    induction l generalizing z with
    | nil => exact h.self_of_nhds
    | cons v l ih =>
      have e : partials l a =ᶠ[𝓝 z] partials l c :=
        h.eventually_nhds.mono fun _ hw => ih hw
      exact congrArg (fun L : Base n →L[ℝ] ℂ => L v) e.fderiv_eq
  refine ⟨U.isOpen,?_,?_⟩
  · rintro ⟨x,ξ⟩ hx
    obtain ⟨c,hc,hv,h⟩ := loc {x} (Set.singleton_subset_iff.mpr hx.1) isCompact_singleton
    exact ((hc.2.1.contDiffAt ((hc.1.prod isOpen_univ).mem_nhds
      ⟨hv (Set.mem_singleton x),trivial⟩)).congr_of_eventuallyEq ((h x rfl).atPair ξ)).contDiffWithinAt
  · intro S hu hs α β
    obtain ⟨c,hc,hv,h⟩ := loc S hu hs
    obtain ⟨C,hC,bd⟩ := hc.2.2 S hv hs α β
    refine ⟨C,hC,fun x hx ξ => ?_⟩
    unfold mixed
    rw [eq ((h x hx).atPair ξ)]
    exact bd x hx ξ

/-- For outputs near a compact set, the localized amplitude agrees with the
zero extension in every input fibre. Equality near the diagonal preserves all Taylor terms. -/
def LocalReduction (U : Opens (E n)) (m : ℝ) (p q : Amplitude n) : Prop :=
  ∀ S : Set (E n), S ⊆ U → IsCompact S →
    ∃ (X : Set (E n)) (r : Amplitude n), IsCompact X ∧ Supported X X m r ∧
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∀ t ξ, r (y,t,ξ) = extend U q (y,t,ξ)) ∧
      (∀ x ∈ S, ∀ ξ, r =ᶠ[𝓝 (x,x,ξ)] p) ∧
      (ClassicalAmplitude U m q → ClassicalAmplitude Set.univ m r)

theorem local_reduction (hb : DiagonalCutoff U b) (hq : IsAmplitude U m (scaleBase b p)) :
    LocalReduction U m p (scaleBase b p) := by
  intro S hu hs
  obtain ⟨C,hc,hSC,hcu⟩ := exists_compact_between hs U.isOpen hu
  obtain ⟨D,hdu,hd,bd⟩ := hb.2.2 C hcu hc
  obtain ⟨X,f,hx,hxu,hf,hfs,he⟩ := bump U.isOpen (hc.union hd) (Set.union_subset hcu hdu)
  have one (y t : E n) (hy : y ∈ C) (ht : t ∈ D ∪ C) : f (y,t) = 1 :=
    mem_of_mem_nhds (x := (y,t)) (s := {z | f z = 1}) (mem_nhdsSet_iff_forall.mp he (y,t) ⟨Or.inl hy,ht.elim Or.inr Or.inl⟩)
  refine ⟨X,_,hx,scale_supported hf hx hxu hfs hq,?_,?_,scale_classical hf hx hxu hfs⟩
  · intro x hx'
    filter_upwards [isOpen_interior.mem_nhds (hSC hx')] with y hy
    intro t ξ
    have yc := interior_subset hy
    change f (y,t) * (b (y,t) * p (y,t,ξ)) = _
    by_cases ht : t ∈ U
    · rw [AmplitudeReduction.extend,Set.indicator_of_mem (show (y,t,ξ) ∈ (U : Set _) ×ˢ (U : Set _) ×ˢ
          Set.univ from ⟨hcu yc,ht,trivial⟩)]
      change _ = b (y,t) * p (y,t,ξ)
      by_cases hz : b (y,t) = 0
      · simp [hz]
      rw [one y t yc (Or.inl ((bd (y,t) ⟨hcu yc,ht⟩ hz).1 yc)),one_mul]
    · have hz : f (y,t) = 0 := by
        by_contra ne
        exact ht (hxu (hfs (show (y,t) ∈ Function.support f from ne)).2)
      rw [hz,zero_mul,AmplitudeReduction.extend,Set.indicator_of_notMem (fun h => ht h.2.1)]
  · intro x hx' ξ
    have near : ∀ᶠ z in 𝓝 (x,x), f z = 1 :=
      mem_nhdsSet_iff_forall.mp he _ ⟨Or.inl (interior_subset (hSC hx')),
        Or.inl (interior_subset (hSC hx'))⟩
    have ct : ContinuousAt (xy n) (x,x,ξ) := (xy n).continuous.continuousAt
    filter_upwards [ct.eventually near,ct.eventually (hb.2.1 x (hu hx'))] with w hw hw'
    simp [scaleBase,hw,hw']

theorem symbol_near {x : E n}
    (h : ∀ᶠ y in 𝓝 x, ∀ t ξ, p (y,t,ξ) = q (y,t,ξ)) :
    NearBase x (symbol p) (symbol q) := by
  filter_upwards [h] with y hy
  intro ξ
  simp [symbol,transform,hy]

theorem reduced_symbol (h : LocalReduction U m p q) :
    IsSymbol U m (symbol (extend U q)) := by
  apply symbol_from_local (V := Set.univ)
  intro S hu hs
  obtain ⟨X,r,hx,hr,he,_⟩ := h S hu hs
  exact ⟨_,(reduction hx hx hr).2.2.1,Set.subset_univ _,fun x hx' =>
    (symbol_near (he x hx')).mono fun _ eq ξ => (eq ξ).symm⟩


theorem reduced_expansion (h : LocalReduction U m p q) :
    Expansion U m p (symbol (extend U q)) := by
  intro N hn
  apply symbol_from_local (V := Set.univ)
  intro S hu hs
  obtain ⟨C,hc,hSC,hcu⟩ := exists_compact_between hs U.isOpen hu
  obtain ⟨X,r,hx,hr,he,hd,_⟩ := h C hcu hc
  refine ⟨_,expansion hx hx hr N hn,Set.subset_univ _,fun x hx' => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hSC hx'),
    symbol_near (he x (interior_subset (hSC hx')))] with y hy ey
  intro ξ
  simp only [remainder,Pi.sub_apply,Finset.sum_apply,ey]
  congr 1
  exact Finset.sum_congr rfl fun α _ => by
    unfold term
    rw [partials_congr (hd y (interior_subset hy) ξ)]

theorem reduced_kernel {Q : Kernel U} (h : LocalReduction U m p q)
    (hQ : IsAmplitudeKernel q Q) : IsAmplitudeKernel (left (symbol (extend U q))) Q := by
  have ha := reduced_symbol h
  obtain ⟨L,hL,_⟩ := distributionLimit (leftAmplitude ha)
  suffices Q = L by rwa [this]
  apply kernel_ext
  intro u v
  obtain ⟨X,r,hx,hr,he,_⟩ := h _ v.tsupport_subset v.hasCompactSupport
  have e (x) (hx' : x ∈ tsupport v) (y) (hy : y ∈ tsupport u) (ξ) :
      r (x,y,ξ) = q (x,y,ξ) := by
    rw [(he x hx').self_of_nhds,AmplitudeReduction.extend,
      Set.indicator_of_mem (show (x,y,ξ) ∈ (U : Set _) ×ˢ (U : Set _) ×ˢ Set.univ from
        ⟨v.tsupport_subset hx',u.tsupport_subset hy,trivial⟩)]
  rw [localized_action hQ hx hx hr u v e,agreement ha hL]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx' : x ∈ tsupport v
  · simp only [Op,(symbol_near (he x hx')).self_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hx']

open private tested from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
theorem smooth_add {L : Kernel U} (hK : IsSmoothingKernel K) (hL : IsSmoothingKernel L) :
    IsSmoothingKernel (K + L) := by
  obtain ⟨f,hf,ef⟩ := hK
  obtain ⟨g,hg,eg⟩ := hL
  refine ⟨f+g,hf.add hg,fun φ => ?_⟩
  rw [add_apply,ef,eg]
  unfold kernelPairing
  rw [← integral_add (tested hf φ) (tested hg φ)]
  simp only [Pi.add_apply,add_mul]

theorem reduction_result {B : Kernel U} (hb : DiagonalCutoff U b)
    (hp : IsAmplitude U m p) (hq : IsAmplitude U m (scaleBase b p))
    (hr : IsAmplitude U m (scaleBase (fun z => 1 - b z) p))
    (hB : IsAmplitudeKernel p B) (hK : IsSmoothingKernel (K-B)) :
    HasLeftSymbol m K (symbol (extend U (scaleBase b p))) ∧
      Expansion U m p (symbol (extend U (scaleBase b p))) := by
  have h := local_reduction hb hq
  obtain ⟨Q,hQ,_⟩ := distributionLimit hq
  refine ⟨⟨reduced_symbol h,Q,reduced_kernel h hQ,?_⟩,reduced_expansion h⟩
  rw [show K-Q = (K-B)+(B-Q) by abel]
  apply smooth_add hK
  have eq : scaleBase (fun z => 1 - b z) p = p - scaleBase b p := by
    funext w
    simp [scaleBase,sub_mul]
  rw [eq] at hr
  apply away hr (kernel_sub hp hq hB hQ)
  intro x hx
  rw [baseSupport,mem_closure_iff_frequently]
  rw [not_frequently]
  filter_upwards [hb.2.1 x hx] with z hz
  simp [scaleBase,xy,hz]

end Reduction


theorem first_term (p : Amplitude n) :
    (∑ α ∈ indices n 1, term α p) = fun z => p (z.1,z.1,z.2) := by
  have eq : indices n 1 = {0} := by
    ext α
    rw [indices,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro h
      exact funext fun i => Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp h.1 i)))
    · rintro rfl
      simp [Bookkeeping.degree]
      rfl
  rw [eq,Finset.sum_singleton]
  funext z
  have hz : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  simp [term,hz,Bookkeeping.degree,partials]

theorem star_scale {b : Base n → ℂ} (hb : ContDiffOn ℝ ∞ b (kernelDomain U : Set _))
    (hd : Density U d) (ha : IsSymbol U m a) :
    IsAmplitude U m (scaleBase b (rightStar d a)) := by
  have sw : ContDiffOn ℝ ∞ Prod.swap (kernelDomain U : Set (Base n)) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  have h := (hb.comp sw (fun _ hz => ⟨hz.2,hz.1⟩)).mul (ratio_smooth hd)
  convert swap_amp (cut_amp h (conj_symbol ha)) using 1
  funext w
  change b (w.1,w.2.1) * (ratio d (w.2.1,w.1) * conj (a (w.2.1,w.2.2))) =
    b (w.1,w.2.1) * ratio d (w.2.1,w.1) * conj (a (w.2.1,w.2.2))
  rw [mul_assoc]

theorem weighted_conditional : Expected.weighted := by
  intro n U m K a d hd hk ha
  obtain ⟨H,B,hh,hp,hB,hr⟩ := star_kernel hd hk ha
  obtain ⟨b,hb⟩ := ProperAction.cutoff U
  obtain ⟨hl,he⟩ := reduction_result hb (star_amp hd ha.1)
    (star_scale hb.1 hd ha.1) (star_scale (contDiffOn_const.sub hb.1) hd ha.1) hB hr
  refine ⟨H,_,hh,hp,hl,he,conj_symbol ha.1,?_⟩
  have h := he 1 one_pos
  rw [Nat.cast_one,first_term] at h
  have eq : ∀ x ∈ U, ∀ ξ, rightStar d a (x,x,ξ) = conj (a (x,ξ)) := by
    intro x hx ξ
    simp [rightStar, div_self (Complex.ofReal_ne_zero.mpr (hd.2 x hx).ne')]
  apply symbol_from_local (V := U)
  intro S hs _
  refine ⟨_,h,hs,fun x hx => ?_⟩
  filter_upwards [U.isOpen.mem_nhds (hs hx)] with y hy
  intro ξ
  simp [eq y hy]

theorem matrix_conditional : Expected.matrix := matrix_of_weighted weighted_conditional


section Classical
variable {χ : E n → ℂ} {b c : ℕ → Sym n} {f g : Sym n}

theorem restrict_expansion (h : ClassicalExpansion Set.univ m f χ b)
    (he : ∀ x ∈ U, ∀ ξ, g (x,ξ) = f (x,ξ)) : ClassicalExpansion U m g χ b := by
  refine ⟨?_,h.2.1,fun j => ⟨fun x _ => (h.2.2.1 j).1 x trivial,
    (h.2.2.1 j).2.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _))⟩,?_⟩
  · apply symbol_from_local (V := Set.univ)
    intro S hs _
    refine ⟨f,h.1,Set.subset_univ _,fun x hx => ?_⟩
    filter_upwards [U.isOpen.mem_nhds (hs hx)] with y hy using he y hy
  · intro N hn
    apply symbol_from_local (V := Set.univ)
    intro S hs _
    refine ⟨_,h.2.2.2 N hn,Set.subset_univ _,fun x hx => ?_⟩
    filter_upwards [U.isOpen.mem_nhds (hs hx)] with y hy
    intro ξ
    simp [remainderSym,he y hy]

theorem coefficients_local {x : E n} (hf : ClassicalExpansion Set.univ m f χ b)
    (hg : ClassicalExpansion Set.univ m g χ c) (he : NearBase x f g) :
    ∀ j ξ, ξ ≠ 0 → b j (x,ξ) = c j (x,ξ) := by
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp he
  let W : Opens (E n) := ⟨V,ho⟩
  exact fun j => C01_01.unique_coefficients
    (restrict_expansion (U := W) (g := f) hf (fun _ _ _ => rfl))
    (restrict_expansion hg (fun _ h => hV h)) j x hx

/-- Glue the local homogeneous coefficients using their uniqueness away from zero. -/
theorem reduced_classical {p q : Amplitude n} (h : LocalReduction U m p q)
    (hq : ClassicalAmplitude U m q) (hχ : SymbolCutoff χ) :
    ∃ b, ClassicalExpansion U m (symbol (extend U q)) χ b := by
  classical
  let a := symbol (extend U q)
  have loc (S : Set (E n)) (hs : S ⊆ U) (hc : IsCompact S) :
      ∃ f b, ClassicalExpansion Set.univ m f χ b ∧ ∀ x ∈ S, NearBase x f a := by
    obtain ⟨X,r,hx,hr,he,_,hcl⟩ := h S hs hc
    obtain ⟨ψ,b,hb⟩ := AmplitudeReduction.classical hx hx hr (hcl hq)
    exact ⟨_,b,C01_01.change_cutoff hb hχ,fun x hx => symbol_near (he x hx)⟩
  choose F B hF using fun x (hx : x ∈ U) =>
    loc {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton
  let b : ℕ → Sym n := fun j z => if hx : z.1 ∈ U then B z.1 hx j z else 0
  have agree {x : E n} (hx : x ∈ U) {f c}
      (hf : ClassicalExpansion Set.univ m f χ c) (he : NearBase x f a) :
      ∀ j ξ, ξ ≠ 0 → b j (x,ξ) = c j (x,ξ) := by
    have e : NearBase x (F x hx) f := by
      filter_upwards [(hF x hx).2 x rfl,he] with y hy ey
      exact fun ξ => (hy ξ).trans (ey ξ).symm
    intro j ξ hξ
    simpa only [b,dite_eq_left hx] using coefficients_local (hF x hx).1 hf e j ξ hξ
  refine ⟨b,reduced_symbol h,hχ,fun j => ⟨?_,?_⟩,?_⟩
  · intro x hx ξ hξ r hr
    have e := agree hx (hF x hx).1 ((hF x hx).2 x rfl) j
    rw [e _ (smul_ne_zero hr.ne' hξ),e _ hξ]
    exact ((hF x hx).1.2.2.1 j).1 x trivial ξ hξ r hr
  · rintro ⟨x,ξ⟩ hx
    have xu : x ∈ U := hx.1
    have op : IsOpen {t : E n | t ≠ 0} := isOpen_ne_fun continuous_id' continuous_const
    have hd := ((hF x xu).1.2.2.1 j).2.contDiffAt
      ((isOpen_univ.prod op).mem_nhds (show (x,ξ) ∈ Set.univ ×ˢ {t | t ≠ 0} from
        ⟨trivial,hx.2⟩))
    apply ContDiffAt.contDiffWithinAt
    apply hd.congr_of_eventuallyEq
    have near := ((hF x xu).2 x rfl).eventually_nhds
    have ct : ContinuousAt Prod.fst (x,ξ) := continuousAt_fst
    filter_upwards [ct.eventually near,(U.isOpen.prod op).mem_nhds hx] with z hz hu
    exact agree hu.1 (hF x xu).1 hz j z.2 hu.2
  · intro N hn
    apply symbol_from_local (V := Set.univ)
    intro S hu hs
    obtain ⟨C,hc,hSC,hcu⟩ := exists_compact_between hs U.isOpen hu
    obtain ⟨f,c,hf,he⟩ := loc C hcu hc
    refine ⟨_,hf.2.2.2 N hn,Set.subset_univ _,fun x hx => ?_⟩
    filter_upwards [isOpen_interior.mem_nhds (hSC hx)] with y hy
    intro ξ
    have ey := he y (interior_subset hy)
    change remainderSym a χ b N (y,ξ) = _
    unfold remainderSym
    rw [ey.self_of_nhds]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hξ : ξ = 0
    · simp [hξ,hχ.2.1.self_of_nhds]
    rw [agree (hcu (interior_subset hy)) hf ey j ξ hξ]


def rightTranspose (a : Sym n) : Amplitude n := left a ∘ reflect n

theorem trans_scale {w : Base n → ℂ} (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    (ha : IsSymbol U m a) : IsAmplitude U m (scaleBase w (rightTranspose a)) := by
  have sw : ContDiffOn ℝ ∞ Prod.swap (kernelDomain U : Set (Base n)) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  exact transpose_amp (cut_amp (hw.comp sw (fun _ hz => ⟨hz.2,hz.1⟩)) ha)

theorem trans_classical {w : Base n → ℂ} (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    (ha : ClassicalExpansion U m a χ b) :
    ClassicalAmplitude U m (scaleBase w (rightTranspose a)) := by
  have hc : SymbolCutoff (fun ξ => χ (-ξ)) := by
    refine ⟨ha.2.1.1.comp contDiff_neg,?_,?_⟩
    · have ct : Tendsto (fun ξ : E n => -ξ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0 : E n))
      exact ct.eventually ha.2.1.2.1
    · obtain ⟨R,hR⟩ := ha.2.1.2.2
      exact ⟨R,fun ξ hξ => hR _ (by simpa)⟩
  refine ⟨trans_scale hw ha.1,_,fun j => scaleBase w (rightTranspose (b j)),hc,?_,?_⟩
  · intro j
    constructor
    · let L : Triple n →L[ℝ] Base n :=
        (ContinuousLinearMap.id ℝ (E n)).prodMap (-(ContinuousLinearMap.id ℝ (E n))) |>.comp
          (ContinuousLinearMap.snd ℝ (E n) (Base n))
      exact (hw.comp (xy n).contDiff.contDiffOn (fun _ h => ⟨h.1,h.2.1⟩)).mul
        (((ha.2.2.1 j).2).comp L.contDiff.contDiffOn
          (fun z hz => ⟨hz.2.1,neg_ne_zero.mpr hz.2.2⟩))
    · intro x _ y hy ξ hξ r hr
      change w (x,y) * b j (y,-(r • ξ)) = _ • (w (x,y) * b j (y,-ξ))
      rw [← smul_neg,(ha.2.2.1 j).1 y hy _ (neg_ne_zero.mpr hξ) r hr,mul_smul_comm]
  · intro N hn
    convert trans_scale hw (ha.2.2.2 N hn) using 1
    funext z
    change w (z.1,z.2.1) * a (z.2.1,-z.2.2) -
      ∑ j ∈ Finset.range N, χ (-z.2.2) * (w (z.1,z.2.1) * b j (z.2.1,-z.2.2)) =
      w (z.1,z.2.1) * remainderSym a χ b N (z.2.1,-z.2.2)
    simp only [remainderSym,mul_sub,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

open private pointBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

/-- Compare both order-one remainders at high frequency to identify the leading term. -/
theorem trans_principal (ha : ClassicalExpansion U m a χ b)
    (hf : ClassicalExpansion U m f χ c)
    (he : Expansion U m (rightTranspose a) f) :
    ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → b 0 (x,-ξ) = c 0 (x,ξ) := by
  let g : Sym n := fun z => b 0 (z.1,-z.2) - c 0 z
  have hh : HomogeneousOn U m g := by
    intro x hx ξ hξ r hr
    simp only [g,← smul_neg,(ha.2.2.1 0).1 x hx _ (neg_ne_zero.mpr hξ) r hr,
      (hf.2.2.1 0).1 x hx ξ hξ r hr,Nat.cast_zero,sub_zero,smul_sub]
  have h := he 1 one_pos
  rw [first_term,Nat.cast_one] at h
  have bd : ∀ x ∈ U, ∃ C R : ℝ, ∀ ξ, R < ‖ξ‖ → ‖g (x,ξ)‖ ≤ C * rho ξ ^ (m-1) := by
    intro x hx
    obtain ⟨A,hA⟩ := pointBound (ha.2.2.2 1 one_pos) hx
    obtain ⟨B,hB⟩ := pointBound (hf.2.2.2 1 one_pos) hx
    obtain ⟨D,hD⟩ := pointBound h hx
    obtain ⟨R,hR⟩ := ha.2.1.2.2
    refine ⟨B+D+A,R,fun ξ hξ => ?_⟩
    have h₁ := hA (-ξ)
    have h₂ := hB ξ
    have h₃ := hD ξ
    have hn := hR (-ξ) (by simpa)
    simp only [remainderSym,Finset.sum_range_one,hR ξ hξ,hn,one_mul,Nat.cast_one] at h₁ h₂
    rw [show rho (-ξ) = rho ξ by simp [rho]] at h₁
    change ‖f (x,ξ) - a (x,-ξ)‖ ≤ _ at h₃
    have eq : g (x,ξ) = (f (x,ξ) - c 0 (x,ξ)) - (f (x,ξ) - a (x,-ξ)) -
        (a (x,-ξ) - b 0 (x,-ξ)) := by unfold g; ring
    rw [eq,add_mul,add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h₂ h₃)) h₁)
  exact fun x hx ξ hξ => sub_eq_zero.mp (C01_01.homogeneous_vanishes hh bd x hx ξ hξ)

end Classical

theorem euclidean_conditional : Expected.euclidean := by
  intro n U m K a hk ha
  have hd : Density U (fun _ => 1) := ⟨contDiffOn_const,fun _ _ => one_pos⟩
  obtain ⟨H,b,hh⟩ := weighted_conditional hd hk ha
  obtain ⟨T,B,ht,hp,hB,hr⟩ := transpose_kernel hk ha
  obtain ⟨w,hw⟩ := ProperAction.cutoff U
  have hq := trans_scale hw.1 ha.1
  obtain ⟨hl,he⟩ := reduction_result hw (transpose_amp (leftAmplitude ha.1)) hq
    (trans_scale (contDiffOn_const.sub hw.1) ha.1) hB hr
  refine ⟨H,b,T,_,hh,⟨ht,hp,hl,?_⟩,conjugated_of_swap hh.1 ht⟩
  rintro p ⟨χ,c,hc,ec⟩
  obtain ⟨g,hg⟩ := reduced_classical (local_reduction hw hq) (trans_classical hw.1 hc) hc.2.1
  refine ⟨χ,g,hg,fun x hx ξ hξ => ?_⟩
  exact (ec x hx _ (neg_ne_zero.mpr hξ)).trans (trans_principal hc hg he x hx ξ hξ)

end JointExpansions.AN19.Adjoint

theorem _root_.«JointExpansions».«AN19».«Adjoint».«euclidean» : _root_.«JointExpansions».«AN19».«Adjoint».«Expected».«euclidean» :=
  @_root_.«JointExpansions».«AN19».«Adjoint».«euclidean_conditional»
theorem _root_.«JointExpansions».«AN19».«Adjoint».«matrix» : _root_.«JointExpansions».«AN19».«Adjoint».«Expected».«matrix» :=
  @_root_.«JointExpansions».«AN19».«Adjoint».«matrix_conditional»
theorem _root_.«JointExpansions».«AN19».«Adjoint».«weighted» : _root_.«JointExpansions».«AN19».«Adjoint».«Expected».«weighted» :=
  @_root_.«JointExpansions».«AN19».«Adjoint».«weighted_conditional»
