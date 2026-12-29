import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleAdjointLocal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate Distributions
namespace JointExpansions.AN19.BundleAdjointLocal
open Adjoint KernelLimit AmplitudeReduction CompactSymbolTransform ProperAction _root_.JointExpansions.AN19.Composition
variable {n : ℕ} {U V : Opens (E n)} {m : ℝ} {a : Sym n} {K D : Kernel U}
  {w : Base n → ℂ}

private def swapped (C : Compacts (Base n)) : Compacts (Base n) :=
  ⟨_,C.isCompact.image continuous_swap⟩

private def stage (C : Compacts (Base n)) :
    ContDiffMapSupportedIn (Base n) ℂ ⊤ C →L[ℂ]
      ContDiffMapSupportedIn (Base n) ℂ ⊤ (swapped C) := by
  let L : Base n →L[ℝ] Base n := (ContinuousLinearEquiv.prodComm ℝ (E n) (E n)).toContinuousLinearMap
  let T : ContDiffMapSupportedIn (Base n) ℂ ⊤ C →ₗ[ℂ]
      ContDiffMapSupportedIn (Base n) ℂ ⊤ (swapped C) := {
    toFun := fun f => ⟨f ∘ L, f.contDiff.comp L.contDiff, fun z hz =>
      image_eq_zero_of_notMem_tsupport (f := f) (x := L z)
        (fun h => hz ⟨L z,f.tsupport_subset h,rfl⟩)⟩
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

private def exchange (U : Opens (E n)) : KernelTest U →L[ℂ] KernelTest U := by
  let F (φ : KernelTest U) : KernelTest U := by
    have hs : tsupport (φ ∘ Prod.swap) ⊆ Prod.swap '' tsupport φ := by
      apply closure_minimal _ (φ.hasCompactSupport.image continuous_swap).isClosed
      exact fun z hz => ⟨z.swap,subset_tsupport φ hz,rfl⟩
    refine ⟨φ ∘ Prod.swap,φ.contDiff.comp (contDiff_snd.prodMk contDiff_fst),
      (φ.hasCompactSupport.image continuous_swap).of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
    rintro z hz
    obtain ⟨y,hy,rfl⟩ := hs hz
    exact ⟨(φ.tsupport_subset hy).2,(φ.tsupport_subset hy).1⟩
  refine TestFunction.limitCLM ℂ F (fun C hC =>
    (TestFunction.ofSupportedInCLM ℂ (K := swapped C) ?_).comp (stage C)) ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hC hz).2,(hC hz).1⟩
  · intro C hC f
    ext
    rfl

private def bar : KernelTest U →L[ℝ] KernelTest U :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap

private def adj (K : Kernel U) : Kernel U where
  toFun φ := conj (K (bar (exchange U φ)))
  map_add' φ ψ := by rw [map_add,map_add,map_add,map_add]
  map_smul' c φ := by
    have he : bar (c • exchange U φ) = conj c • bar (exchange U φ) := by
      ext z
      exact map_mul (starRingEnd ℂ) c (φ z.swap)
    simp [he]
  cont := Complex.continuous_conj.comp (K.continuous.comp (bar.continuous.comp (exchange U).continuous))

private def times (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _)) :=
  Change.moveCLM (P102.U4.SmoothChart.refl U) hw

private lemma times_eq (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    (φ : KernelTest U) (z : Base n) : times hw φ z = w z * φ z := by
  change Change.move (P102.U4.SmoothChart.refl U) w φ z = _
  unfold Change.move
  by_cases hz : z ∈ kernelDomain U
  · rw [Set.indicator_of_mem hz]
    rfl
  rw [Set.indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport
    (show z ∉ tsupport φ from fun h => hz (φ.tsupport_subset h)),mul_zero]

private def acts (w : Base n → ℂ) (K D : Kernel U) : Prop :=
  ∀ φ ψ : KernelTest U, (∀ z, ψ z = conj (w z.swap * φ z.swap)) → D φ = conj (K ψ)

private lemma unitAct (K : Kernel U) : acts (fun _ => 1) K (adj K) := by
  intro φ ψ he
  have e : ψ = bar (exchange U φ) := by
    ext z
    rw [he,one_mul]
    rfl
  rw [e]
  rfl

private lemma unitStar (K : Kernel U) : StarKernel (fun _ => 1) K (adj K) := by
  intro φ
  refine ⟨bar (exchange U φ),fun z _ => ?_,rfl⟩
  simp only [Complex.ofReal_one,div_one,one_mul]
  rfl

private lemma off (hk : SmoothOffDiagonal K) : SmoothOffDiagonal (adj K) := by
  obtain ⟨g,hg,eg⟩ := hk
  refine ⟨fun z => conj (g z.swap),Complex.conjCLE.contDiff.comp_contDiffOn
    (hg.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun z hz => ⟨⟨hz.1.2,hz.1.1⟩,Ne.symm hz.2⟩)),?_⟩
  intro φ hφ
  obtain ⟨ψ,e,h⟩ := star_test (d := fun _ => 1) ⟨contDiffOn_const,fun _ _ => one_pos⟩ φ
  have hψ : tsupport ψ ⊆ Change.off U := fun z hz =>
    ⟨ψ.tsupport_subset hz,Ne.symm (hφ (h hz)).2⟩
  rw [unitAct K φ ψ (by simpa [ratio] using e),eg ψ hψ,← star_pair g φ ψ e]
  simp [ratio]

private def right (w : Base n → ℂ) (a : Sym n) : Amplitude n :=
  fun z => w (z.1,z.2.1) * conj (a z.2)

private lemma right_amp (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    (ha : IsSymbol U m a) : IsAmplitude U m (right w a) := by
  convert star_scale hw (d := fun _ => 1) ⟨contDiffOn_const,fun _ _ => one_pos⟩ ha using 1
  funext z
  change _ = w (z.1,z.2.1) * rightStar (fun _ => 1) a z
  simp [right,rightStar]

private lemma scale_right (b w : Base n → ℂ) (a : Sym n) :
    scaleBase b (right w a) = right (b*w) a := by
  funext z
  exact (mul_assoc (b (z.1,z.2.1)) (w (z.1,z.2.1)) _).symm

private lemma right_class (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    {χ : E n → ℂ} {b : ℕ → Sym n} (ha : ClassicalExpansion U m a χ b) :
    ClassicalAmplitude U m (right w a) := by
  refine ⟨right_amp hw ha.1,fun ξ => conj (χ ξ),fun j => right w (b j),?_,?_,?_⟩
  · obtain ⟨hs,hz,R,hR⟩ := ha.2.1
    refine ⟨Complex.conjCLE.contDiff.comp hs,?_,R,fun ξ hξ => by simp [hR ξ hξ]⟩
    filter_upwards [hz] with ξ h
    simp [h]
  · intro j
    constructor
    · exact (hw.comp (xy n).contDiff.contDiffOn (fun _ h => ⟨h.1,h.2.1⟩)).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn
          ((ha.2.2.1 j).2.comp contDiffOn_snd (fun _ h => h.2)))
    · intro x _ y hy ξ hξ r hr
      simp only [right,(ha.2.2.1 j).1 y hy ξ hξ r hr,Complex.real_smul,
        map_mul,Complex.conj_ofReal]
      ring
  · intro N hn
    convert right_amp hw (ha.2.2.2 N hn) using 1
    funext z
    change w (z.1,z.2.1) * conj (a z.2) -
      ∑ j ∈ Finset.range N, conj (χ z.2.2) * (w (z.1,z.2.1) * conj (b j z.2)) =
      w (z.1,z.2.1) * conj (remainderSym a χ b N z.2)
    simp only [remainderSym,map_sub,map_sum,map_mul,mul_sub,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private lemma right_limit (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    (hs : IsSymbol U m a) {A B : Kernel U} (ha : IsAmplitudeKernel (left a) A)
    (hb : IsAmplitudeKernel (right w a) B) : acts w A B := by
  intro φ ψ e
  obtain ⟨Q,hQ,_⟩ := distributionLimit (star_amp (d := fun _ => 1)
    ⟨contDiffOn_const,fun _ _ => one_pos⟩ hs)
  rw [← star_limit ha hQ (times hw φ) ψ (by intro z; simp [e,ratio,times_eq])]
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (hb χ hχ φ)
  apply (hQ χ hχ (times hw φ)).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  have h : cutoffKernel (right w a) χ ε z =
      w z * cutoffKernel (rightStar (fun _ => 1) a) χ ε z := by
    unfold cutoffKernel inverseFourier
    rw [mul_left_comm (w z),← integral_const_mul (w z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    simp [right,rightStar]
    ring
  rw [h,times_eq]
  ring

private lemma realize (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    (hd : acts w K D) (ha : HasLeftSymbol m K a) :
    ∃ B : Kernel U, IsAmplitudeKernel (right w a) B ∧ IsSmoothingKernel (D-B) := by
  obtain ⟨hs,A,hA,g,hg,eg⟩ := ha
  obtain ⟨B,hB,_⟩ := distributionLimit (right_amp hw hs)
  refine ⟨B,hB,fun z => w z * conj (g z.swap),hw.mul
    (Complex.conjCLE.contDiff.comp_contDiffOn
      (hg.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ h => ⟨h.2,h.1⟩))),?_⟩
  intro φ
  let ψ := bar (exchange U (times hw φ))
  have e : ∀ z, ψ z = conj (w z.swap * φ z.swap) := by
    intro z
    rw [← times_eq hw]
    rfl
  rw [sub_apply,hd φ ψ e,right_limit hw hs hA hB φ ψ e,← map_sub,
    ← sub_apply,eg]
  unfold kernelPairing euclideanVolume
  rw [← integral_conj,← integral_prod_swap (fun z => conj (g z * ψ z))]
  apply integral_congr_ae
  filter_upwards with z
  simp [e]
  ring

private lemma localLaw (hw : ContDiffOn ℝ ∞ w (kernelDomain U : Set _))
    (hd : acts w K D) (ha : HasLocalLeftSymbol V m K a) :
    ∃ f, HasLocalLeftSymbol V m D f ∧
      (fun z => w (z.1,z.1) * conj (a z)) ∈ LeadingSymbol V m f ∧
      (ClassicalSymbol V m a → ClassicalSymbol V m f) := by
  obtain ⟨L,⟨h,e⟩,hl⟩ := ha
  have hv : ContDiffOn ℝ ∞ w (kernelDomain V : Set _) := hw.mono (fun _ hz => ⟨h hz.1,h hz.2⟩)
  have act : acts w L (Change.restrictK D h) := by
    intro φ ψ he
    rw [Change.restrictK_apply,← e]
    exact hd _ _ he
  obtain ⟨B,hB,hr⟩ := realize hv act hl
  obtain ⟨b,hb⟩ := ProperAction.cutoff V
  have hq : IsAmplitude V m (scaleBase b (right w a)) := by
    rw [scale_right]
    exact right_amp (hb.1.mul hv) hl.1
  obtain ⟨hf,he⟩ := reduction_result hb (right_amp hv hl.1) hq
    (by rw [scale_right]; exact right_amp ((contDiffOn_const.sub hb.1).mul hv) hl.1) hB hr
  refine ⟨_,⟨_,⟨h,fun φ => (Change.restrictK_apply D h φ).symm⟩,hf⟩,?_,?_⟩
  · have hs := he 1 one_pos
    rw [Nat.cast_one,first_term] at hs
    refine ⟨?_,hs⟩
    have hh := ProperCalculus.symbol_sub hf.1 hs le_rfl (sub_le_self _ zero_le_one)
    rw [sub_sub_cancel] at hh
    exact hh
  · rintro ⟨χ,c,hc⟩
    exact ⟨χ,reduced_classical (local_reduction hb hq)
      (by rw [scale_right]; exact right_class (hb.1.mul hv) hc) hc.2.1⟩

private lemma adjPsi (hk : IsPsi m K) : IsPsi m (adj K) := by
  apply Change.psi_of_left (off hk.1)
  intro x hx
  obtain ⟨W,a,hw,ha⟩ := Change.psi_left (Change.tensorDetermines n) hk hx
  obtain ⟨b,hb,_⟩ := localLaw contDiffOn_const (unitAct K) ha
  exact ⟨W,b,hw,hb⟩

theorem scalarPsi : Expected.scalarPsi := by
  intro n U m K hk
  exact ⟨_,unitStar K,adjPsi hk⟩

theorem scalarClassical : Expected.scalarClassical := by
  intro n U m K hk
  have cl : IsClassicalPsi m (adj K) := by
    refine ⟨adjPsi hk.1,fun x hx => ?_⟩
    obtain ⟨V,hv,a,ha,hc⟩ := hk.2 x hx
    obtain ⟨b,hb,_,h⟩ := localLaw contDiffOn_const (unitAct K) ha
    exact ⟨V,hv,b,hb,h hc⟩
  refine ⟨_,unitStar K,cl,fun x hx ξ hn c hc => ?_⟩
  obtain ⟨V,hv,a,ha,hc'⟩ := hk.2 x hx
  obtain ⟨b,hb,hl,h⟩ := localLaw contDiffOn_const (unitAct K) ha
  obtain ⟨χ,f,hf⟩ := h hc'
  have hp : Change.PrincipalAt (adj K) m x ξ (f 0 (x,ξ)) :=
    ⟨V,b,f 0,hv,hb,⟨χ,f,hf,fun _ _ _ _ => rfl⟩,rfl⟩
  have ht := (Change.ray_small hl.2 hv hn).add
    ((Complex.continuous_conj.tendsto c).comp (Change.ray_principal ha hv hn hc))
  rw [zero_add] at ht
  have he : f 0 (x,ξ) = conj c := by
    apply tendsto_nhds_unique (Change.ray_principal hb hv hn hp)
    apply ht.congr'
    filter_upwards with r
    simp [Change.ray,Complex.real_smul,mul_sub]
  rwa [← he]

variable {p q : ℕ}

private lemma sumLeading {b f : Fin p → Sym n}
    (h : ∀ i, b i ∈ LeadingSymbol V m (f i)) :
    (∑ i, b i) ∈ LeadingSymbol V m (∑ i, f i) := by
  constructor
  · exact symbol_sum _ _ (fun i _ => (h i).1)
  · rw [← Finset.sum_sub_distrib]
    exact symbol_sum _ _ (fun i _ => (h i).2)

private lemma replaceLeading {b f g : Sym n} (h : b ∈ LeadingSymbol V m f)
    (he : ∀ x ∈ V, ∀ ξ, g (x,ξ) = b (x,ξ)) : g ∈ LeadingSymbol V m f := by
  constructor
  · apply symbol_from_local (V := V)
    intro S hs _
    refine ⟨b,h.1,hs,fun x hx => ?_⟩
    filter_upwards [V.isOpen.mem_nhds (hs hx)] with y hy
    exact he y hy
  · apply symbol_from_local (V := V)
    intro S hs _
    refine ⟨_,h.2,hs,fun x hx => ?_⟩
    filter_upwards [V.isOpen.mem_nhds (hs hx)] with y hy
    intro ξ
    simp only [Pi.sub_apply,he y hy]

private lemma entry {K : MatrixKernel U p q} {a : MatrixSym n p q}
    (hv : V ≤ U) (ha : LocalMatrixSymbol V m K a)
    (w : Fin p → Fin q → Base n → ℂ)
    (hw : ∀ c d, ContDiffOn ℝ ∞ (w c d) (kernelDomain U : Set _))
    (hD : ∀ φ : KernelTest U, ∃ ψ : Fin p → Fin q → KernelTest U,
      (∀ c d z, ψ c d z = conj (w c d z.swap * φ z.swap)) ∧
      D φ = ∑ c, ∑ d, conj (K c d (ψ c d)))
    (g : Sym n) (hg : ∀ x ∈ V, ∀ ξ, g (x,ξ) =
      ∑ c, ∑ d, w c d (x,x) * conj (a (x,ξ) c d)) :
    ∃ f, HasLocalLeftSymbol V m D f ∧ g ∈ LeadingSymbol V m f := by
  let Q := fun c d => (adj (K c d)).comp (times (hw c d))
  have act (c d) : acts (w c d) (K c d) (Q c d) := by
    intro φ ψ e
    apply unitAct (K c d) (times (hw c d) φ) ψ
    intro z
    rw [one_mul,times_eq,e]
  have eq : D = ∑ c, ∑ d, Q c d := by
    apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨ψ,e,h⟩ := hD φ
    simp only [h,sum_apply]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      (act c d φ _ (e c d)).symm
  choose f hf using fun c d => localLaw (hw c d) (act c d) (ha c d)
  rw [eq]
  refine ⟨_,local_sum (f := fun c => ∑ d, f c d) hv
    (fun c => local_sum (f := f c) hv (fun d => (hf c d).1)),?_⟩
  apply replaceLeading (sumLeading (fun c => sumLeading (fun d => (hf c d).2.1)))
  intro x hx ξ
  simpa only [Finset.sum_apply] using hg x hx ξ

private lemma gram_det {A : SmoothAtlas n} {B : FrameBundle A q}
    (G : HermitianMetric B) (i : A.Index) (x : E n) (hx : x ∈ patch A i) :
    (G.gram i x).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hp := G.positive i x hx v hv
  simp [fiberPair,e] at hp

theorem weightedLeading : Expected.weightedLeading := by
  intro n p q A B R G H μ i K L W T h m V a hv ha
  have reg (u d) : ContDiffOn ℝ ∞ (fun x => (W x)⁻¹ u d) (patch A i : Set _) := by
    apply Coordinate.inverse_smooth
    · intro j k
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (μ.smooth i)).mul (G.smooth i j k)
    · intro x hx
      dsimp only [W]
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (μ.positive i x hx).ne'))
        (gram_det G i x hx)
  have reg' (c v) : ContDiffOn ℝ ∞ (fun x => T x c v) (patch A i : Set _) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (μ.smooth i)).mul (H.smooth i c v)
  have each (u : Fin q) (v : Fin p) : ∃ f, HasLocalLeftSymbol V m (L u v) f ∧
      (fun z => BundleCalculus.star G H i a z u v) ∈ LeadingSymbol V m f := by
    refine entry hv ha (fun c d z => (W z.1)⁻¹ u d * T z.2 c v)
      (fun c d => ((reg u d).comp contDiffOn_fst (fun _ hz => hz.1)).mul
        ((reg' c v).comp contDiffOn_snd (fun _ hz => hz.2))) (h u v) _ ?_
    intro x hx ξ
    have hn : (μ.weight i x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (μ.positive i x (hv hx)).ne'
    have eq : (W x)⁻¹ * (a (x,ξ)).conjTranspose * T x =
        (G.gram i x)⁻¹ * (a (x,ξ)).conjTranspose * H.gram i x := by
      let := invertibleOfNonzero hn
      dsimp only [W,T]
      rw [Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr (gram_det G i x (hv hx))),Matrix.smul_mul,
        Matrix.smul_mul,Matrix.mul_smul,invOf_eq_inv,inv_smul_smul₀ hn]
    change ((G.gram i x)⁻¹ * (a (x,ξ)).conjTranspose * H.gram i x) u v = _
    rw [← eq]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,starRingEnd_apply]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  choose f hf using each
  exact ⟨fun z => Matrix.of fun u v => f u v z,fun u v => (hf u v).1,fun u v => (hf u v).2⟩

end JointExpansions.AN19.BundleAdjointLocal
