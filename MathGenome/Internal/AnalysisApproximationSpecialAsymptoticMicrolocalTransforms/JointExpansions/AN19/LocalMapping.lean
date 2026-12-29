import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LocalMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeightedMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter TopologicalSpace Topology
open P102.U4 (testToSchwartz coefficientTestProduct)
open P102.Specs.U3.TemperedFourier (Induces)
namespace JointExpansions.AN19.LocalMapping
open SobolevCore ProperAction
open private synth recover member R W pos coord coord_eq norm_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J onto ae_J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open private scaled stretch from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
open private pairCLM pair_apply pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {n : ℕ} {U : Opens (E n)} {m s : ℝ}
private abbrev Global (n : ℕ) := TestSpace (⊤ : Opens (E n))
private def cutTest (χ : TestSpace U) (v : Global n) :=
  coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ

private lemma extension (u : DistributionSpace U) (χ : TestSpace U) :
    ∃ t : Tempered n, (∀ v : Global n, t (testToSchwartz n ℂ v) = u (cutTest χ v)) ∧
      Induces (fourierDual t) (localizedFourier u χ) := by
  obtain ⟨hc,he⟩ := JointAnalysis.AN11.localize_spec u χ
  obtain ⟨t,ht,_,hf,_⟩ := JointAnalysis.AN11.compactFourierRepresentation _ hc
  refine ⟨t,fun v => (ht v).trans (he v),?_⟩
  have hh := scaled (v := fourierDual t) hf 1 (fun φ => by
    rw [one_mul]
    exact (TemperedTransform.scaling t φ (stretch φ) (fun _ => rfl)).1)
  obtain ⟨_,eq⟩ := JointAnalysis.AN11.localizedFourier_spec u χ
  unfold localizedFourier
  rw [eq]
  simp only [one_mul] at hh
  exact hh

private lemma norm_rep (u : SobolevSpace n s) {f : E n → ℂ}
    (h : isSobolevRepresentative s u.val f) :
    sobolevNorm u = sobolevFourierNorm s f := by
  erw [norm_eq,coord_eq (u := u) h,norm_smul (factor n) (h.1.toLp _ : Hilbert n),Real.norm_of_nonneg (pos n).le,Lp.norm_def]
  exact congrArg (fun t : ENNReal => factor n * t.toReal) (eLpNorm_congr_ae h.1.coeFn_toLp)

private lemma eval_cont (s : ℝ) (v : SchwartzTests n) :
    Continuous (fun g : Hilbert n => (coord s g).val v) := by
  change Continuous (fun g : Hilbert n =>
    R n ((factor n)⁻¹ • g) (W (-s) (inverseFourierSchwartz n v)))
  exact (PointwiseConvergenceCLM.evalCLM _ ℂ (W (-s) (inverseFourierSchwartz n v))).continuous.comp
    ((R n).continuous.comp (show Continuous (fun g : Hilbert n => (factor n)⁻¹ • g) by fun_prop))


private lemma coord_add (s : ℝ) (g h : Hilbert n) :
    (coord s (g+h)).val = (coord s g).val + (coord s h).val := by
  change synth s ((factor n)⁻¹ • (g+h)) = synth s _ + synth s _
  rw [smul_add]
  unfold synth
  rw [map_add]
  rfl

private lemma transferTest {r L : ℝ} (T : SobolevSpace n s → SobolevSpace n r)
    (ha : ∀ u v w : SobolevSpace n s, w.val = u.val + v.val →
      (T w).val = (T u).val + (T v).val)
    (hl : 0 ≤ L) (hb : ∀ u, sobolevNorm (T u) ≤ L * sobolevNorm u)
    (v w : Global n)
    (h : ∀ (φ : Global n) (u : SobolevSpace n s),
      (∀ ψ, u.val ψ = testPairing φ ψ) →
      (T u).val (testToSchwartz n ℂ v) = u.val (testToSchwartz n ℂ w))
    (u : SobolevSpace n s) :
    (T u).val (testToSchwartz n ℂ v) = u.val (testToSchwartz n ℂ w) := by
  let F := fun g : Hilbert n => (coord r).symm (T (coord s g))
  have add (g k : Hilbert n) : F (g+k) = F g + F k := by
    apply (coord r).injective
    apply Subtype.ext
    rw [coord_add]
    unfold F
    simp only [Equiv.apply_symm_apply]
    exact ha _ _ _ (coord_add s g k)
  have lip : LipschitzWith ⟨L,hl⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro g k
    rw [dist_eq_norm,dist_eq_norm,show F g - F k = F (g-k) from by
      symm; rw [eq_sub_iff_add_eq,← add,sub_add_cancel]]
    exact (show ‖F (g-k)‖ ≤ L * ‖g-k‖ from by
      simpa only [norm_eq,Equiv.symm_apply_apply] using hb (coord s (g-k)))
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hj : DenseRange (@J n s) :=
    hd.comp (onto s).denseRange (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous
  have hs : DenseRange (fun g : Hilbert n => factor n • g) :=
    Function.Surjective.denseRange (fun g => ⟨(factor n)⁻¹ • g,smul_inv_smul₀ (pos n).ne' _⟩)
  have dense := hs.comp (hj.comp (P102.U4.testToSchwartz_denseRange n ℂ)
    (J s).continuous) (by fun_prop)
  have eq := dense.equalizer ((eval_cont r (testToSchwartz n ℂ v)).comp lip.continuous)
    (eval_cont s (testToSchwartz n ℂ w)) (by
      funext φ
      obtain ⟨t,ht,hr⟩ := SobolevDensity.inclusion n s (testToSchwartz n ℂ φ)
      let z : SobolevSpace n s := ⟨t,_,hr⟩
      have hz : (coord s).symm z = factor n • J s (testToSchwartz n ℂ φ) := by
        rw [coord_eq (u := z) hr]
        apply congrArg (fun g : Hilbert n => factor n • g)
        exact Lp.ext (hr.1.coeFn_toLp.trans (ae_J _ _).symm)
      change (coord r (F (factor n • J s (testToSchwartz n ℂ φ)))).val _ =
        (coord s (factor n • J s (testToSchwartz n ℂ φ))).val _
      unfold F
      rw [← hz,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact h φ z ht)
  have e := congrFun eq ((coord s).symm u)
  simp only [Function.comp_apply,F,Equiv.apply_symm_apply] at e
  exact e

private def whole (u : TestSpace U) : Global n :=
  ⟨u,u.contDiff,u.hasCompactSupport,Set.subset_univ _⟩

private lemma transposed {K : Kernel U} {χ ψ θ : TestSpace U}
    (hp : ∀ z ∈ kernelSupport K, z.1 ∈ tsupport χ → ∀ᶠ y in 𝓝 z.2, ψ y = 1)
    (ht : ∀ x ∈ tsupport ψ, ∀ᶠ y in 𝓝 x, θ y = 1)
    {S : TestSpace U →L[ℂ] TestSpace U}
    (hs : ∀ u v, kernelAction K u v = testPairing (S v) u)
    {a : Sym n} (he : Exact K χ ψ m a) (v : Global n) :
    ∃ w : Global n, cutTest θ w = S (cutTest χ v) ∧
      ∀ φ : Global n, testPairing (Op a φ) v = testPairing φ w := by
  let b := S (cutTest χ v)
  let d := cutTest ψ (whole b)
  have eq : d = b := by
    apply pair_ext
    intro u
    rw [pair_apply,pair_apply]
    have h : kernelAction K (cutTest ψ (whole u)) (cutTest χ v) =
        kernelAction K u (cutTest χ v) := by
      unfold kernelAction
      rw [← sub_eq_zero,← map_sub]
      apply vanish
      intro z hz
      change ∀ᶠ p : E n × E n in 𝓝 z, v p.1 * χ p.1 * (u p.2 * ψ p.2) -
        v p.1 * χ p.1 * u p.2 = 0
      by_cases hx : z.1 ∈ tsupport χ
      · filter_upwards [continuous_snd.continuousAt.eventually (hp z hz hx)] with p e
        simp [e]
      · filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds hx]
          with p e
        simp [image_eq_zero_of_notMem_tsupport (show p.1 ∉ tsupport χ from e)]
    rw [hs,hs] at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards with x
    change b x * ψ x * u x = b x * (u x * ψ x)
    ring
  refine ⟨whole d,?_,?_⟩
  · refine Eq.trans ?_ eq
    ext x
    change b x * ψ x * θ x = b x * ψ x
    by_cases hx : x ∈ tsupport ψ
    · rw [(ht x hx).self_of_nhds,mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · intro φ
    rw [← he.2.2 φ v,hs]
    apply integral_congr_ae
    filter_upwards with x
    change b x * (φ x * ψ x) = φ x * (b x * ψ x)
    ring

private lemma agree {K : Kernel U} {χ ψ θ : TestSpace U}
    (hp : ∀ z ∈ kernelSupport K, z.1 ∈ tsupport χ → ∀ᶠ y in 𝓝 z.2, ψ y = 1)
    (ht : ∀ x ∈ tsupport ψ, ∀ᶠ y in 𝓝 x, θ y = 1)
    {A} (ha : DualAction K A) {a : Sym n} (he : Exact K χ ψ m a)
    {L : ℝ} (T : SobolevSpace n s → SobolevSpace n (s-m))
    (hadd : ∀ u v w : SobolevSpace n s, w.val = u.val + v.val →
      (T w).val = (T u).val + (T v).val)
    (hl : 0 ≤ L) (hb : ∀ u, sobolevNorm (T u) ≤ L * sobolevNorm u)
    (hop : ∀ (φ : Global n) (u : SobolevSpace n s),
      (∀ ψ, u.val ψ = testPairing φ ψ) →
      ∀ v : SchwartzTests n, (T u).val v = testPairing (Op a φ) v)
    (u : DistributionSpace U) (hu : memLocalSobolev s u) :
    MemLp (sobolevWeight (s-m) (localizedFourier (A u) χ)) 2 (euclideanVolume n) ∧
      localSobolevSeminorm (s-m) χ (A u) ≤ L * localSobolevSeminorm s θ u := by
  obtain ⟨S,hs,hA⟩ := ha
  obtain ⟨t,hit,hft⟩ := extension u θ
  obtain ⟨q,hoq,hfq⟩ := extension (A u) χ
  have hr : isSobolevRepresentative s t (localizedFourier u θ) := ⟨hu θ,hft⟩
  let z : SobolevSpace n s := ⟨t,_,hr⟩
  have eq : (T z).val = q := by
    apply ContinuousLinearMap.ext
    intro φ
    refine congrFun ?_ φ
    apply (P102.U4.testToSchwartz_denseRange n ℂ).equalizer (T z).val.continuous q.continuous
    funext v
    obtain ⟨w,hw,hh⟩ := transposed hp ht hs he v
    simp only [Function.comp_apply,hoq,hA,← hw,← hit]
    exact transferTest T hadd hl hb v w (fun φ y hy =>
      (hop φ y hy _).trans ((hh φ).trans (hy (testToSchwartz n ℂ w)).symm)) z
  rw [← eq] at hfq
  have hmem := (T z).property
  obtain ⟨f,hf⟩ := hmem
  have hae : f =ᵐ[volume] localizedFourier (A u) χ := by
    have loc {g : E n → ℂ} (hg : Induces (fourierDual (T z).val) g) :
        LocallyIntegrable g volume := by
      apply locallyIntegrable_iff.mpr
      intro D hD
      obtain ⟨b,hb⟩ := compact_cutoff (U := ⊤) hD (Set.subset_univ _)
      apply (hg (testToSchwartz n ℂ b)).1.integrableOn.congr_fun _ hD.measurableSet
      intro x hx
      change g x * b x = g x
      rw [(hb x hx).self_of_nhds,mul_one]
    apply ae_eq_of_integral_contDiff_smul_eq (loc (g := f) hf.2) (loc hfq)
    intro g hg hc
    let φ : SchwartzTests n := (hc.comp_left (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    have e := (hf.2 φ).2.symm.trans (hfq φ).2
    change (∫ x, f x * (g x : ℂ)) = ∫ x, localizedFourier (A u) χ x * (g x : ℂ) at e
    simpa only [Complex.real_smul,mul_comm] using e
  have hm : MemLp (sobolevWeight (s-m) (localizedFourier (A u) χ)) 2 (euclideanVolume n) := by
    apply MemLp.ae_eq _ hf.1
    filter_upwards [hae] with x hx
    simp only [sobolevWeight,hx]
  refine ⟨hm,?_⟩
  unfold localSobolevSeminorm
  rw [← norm_rep (T z) ⟨hm,hfq⟩,← norm_rep z hr]
  exact hb z

theorem uniform_conditional : Expected.uniform := by
  intro n U m χ D hc hu
  obtain ⟨ψ,hψ⟩ := compact_cutoff hc hu
  obtain ⟨θ,hθ⟩ := compact_cutoff (U := U) ψ.hasCompactSupport ψ.tsupport_subset
  refine ⟨ψ,θ,hψ,hθ,?_⟩
  intro s
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n s m (tsupport χ) χ.hasCompactSupport
  refine ⟨N,C,hC,?_⟩
  intro K hk hd
  constructor
  · obtain ⟨p,L,hp,hL,e⟩ := local_rectangle hk.1 χ ψ
    obtain ⟨a,ha,hs,act⟩ := localized_amplitude hp hL χ ψ
    exact ⟨a,ha,hs,fun u v => (e u v).1.trans (act u v)⟩
  intro A ha a he B hb hB u h
  obtain ⟨T,add,_,bound,act⟩ := H 0 a he.1 (by simpa only [sub_zero] using
    (show ∀ x ξ, x ∉ tsupport χ → a (x,ξ) = 0 from fun x ξ hx => he.2.1 x hx ξ))
  exact agree (χ := χ) (fun z hz hx => hψ _ (hd z hz hx)) hθ ha he T add
    (mul_nonneg hC hb) (bound B hb (by simpa only [sub_zero] using hB))
    (fun φ y hy v => (act φ y hy v).2) u h

theorem mapping_conditional : Expected.mapping := by
  intro n U m K h
  constructor
  · obtain ⟨_,_,_,S,_,hs,_,_,A,_,ha,_⟩ := ProperAction.actions h
    exact ⟨A,S,fun u v => hs.1 v u,ha⟩
  intro A ha
  have step (χ : TestSpace U) :
      ∃ θ : TestSpace U,
        (∀ z ∈ kernelSupport K, z.1 ∈ tsupport χ → ∀ᶠ y in 𝓝 z.2, θ y = 1) ∧
        ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, memLocalSobolev s u →
          MemLp (sobolevWeight (s-m) (localizedFourier (A u) χ)) 2 (euclideanVolume n) ∧
          localSobolevSeminorm (s-m) χ (A u) ≤ C * localSobolevSeminorm s θ u := by
    let D := Prod.snd '' (kernelSupport K ∩ Prod.fst ⁻¹' tsupport χ)
    have hc : IsCompact D :=
      (h.2 _ χ.tsupport_subset χ.hasCompactSupport).1.image continuous_snd
    have hu : D ⊆ U := by
      rintro _ ⟨z,hz,rfl⟩
      exact hz.1.1.2
    have hd : ∀ z ∈ kernelSupport K, z.1 ∈ tsupport χ → z.2 ∈ D :=
      fun z hz hx => ⟨z,⟨hz,hx⟩,rfl⟩
    obtain ⟨ψ,θ,hψ,hθ,H⟩ := uniform_conditional m χ D hc hu
    refine ⟨θ,fun z hz hx => hθ _ (subset_tsupport ψ (by
      change ψ z.2 ≠ 0
      rw [(hψ _ (hd z hz hx)).self_of_nhds]
      exact one_ne_zero)),?_⟩
    intro s
    obtain ⟨N,C,hC,H'⟩ := H s
    obtain ⟨⟨a,he⟩,hb⟩ := H' K h hd
    obtain ⟨B,hB,b⟩ := C01_02.finite_bounds
      (he.1.2.2 _ (Set.subset_univ _) χ.hasCompactSupport) N
    exact ⟨C*B,mul_nonneg hC hB,hb A ha a he B hB b⟩
  constructor
  · intro s u hu χ
    obtain ⟨_,_,H⟩ := step χ
    obtain ⟨_,_,hb⟩ := H s
    exact (hb u hu).1
  · intro χ
    obtain ⟨θ,hθ,H⟩ := step χ
    refine ⟨θ,hθ,fun s => ?_⟩
    obtain ⟨C,hC,hb⟩ := H s
    exact ⟨C,hC,fun u hu => (hb u hu).2⟩

end JointExpansions.AN19.LocalMapping

theorem _root_.«JointExpansions».«AN19».«LocalMapping».«mapping» : _root_.«JointExpansions».«AN19».«LocalMapping».«Expected».«mapping» :=
  @_root_.«JointExpansions».«AN19».«LocalMapping».«mapping_conditional»
theorem _root_.«JointExpansions».«AN19».«LocalMapping».«uniform» : _root_.«JointExpansions».«AN19».«LocalMapping».«Expected».«uniform» :=
  @_root_.«JointExpansions».«AN19».«LocalMapping».«uniform_conditional»
