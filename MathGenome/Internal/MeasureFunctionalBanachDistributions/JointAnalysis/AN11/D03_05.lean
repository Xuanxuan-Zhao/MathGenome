import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackCones
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackLimit
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_06
import Batteries.Tactic.OpenPrivate

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory Set
open scoped Topology ContDiff FourierTransform
namespace JointAnalysis.AN11
open Expected (Ambient IsPullbackLimit agreesNear pullbackIntegrand wavefrontSetValue localizedFourierValue)
open private cutoff_agrees swap phase wave_neg from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackLimit
open private wave from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
open private integralFormula from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_04
open private unitKernel from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothApprox
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Pull
variable {d m : ℕ} {U X : Opens (Space d)} {V : Opens (Space m)}
  {F : Space d → Space m} {u : DistributionSpace ℂ V}

lemma pairing {g : Space d → ℂ} (hg : ContinuousOn g U) (φ : TestSpace ℂ U) :
    regularDistribution U g φ = ∫ x, g x * φ x := by
  rw [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral
    (hg.locallyIntegrableOn U.isOpen.measurableSet)]
  change (∫ x, φ x * g x) = _
  simp only [mul_comm]

lemma compactImage (hf : ContDiffOn ℝ ∞ F U) (φ : TestSpace ℂ U) :
    IsCompact (F '' tsupport φ) :=
  (show IsCompact (tsupport φ) from φ.hasCompactSupport).image_of_continuousOn
    (hf.continuousOn.mono φ.tsupport_subset)

lemma patch (hm : MapsTo F U V) (hf : ContDiffOn ℝ ∞ F U)
    (x ξ : Space d) (hx : x ∈ U)
    (hn : ∀ η, (F x, η) ∈ wavefrontSetValue u → (fderiv ℝ F x).adjoint η ≠ 0)
    (he : ∀ η, (F x, η) ∈ wavefrontSetValue u → (fderiv ℝ F x).adjoint η ≠ ξ) :
    ∃ X : Opens (Space d), x ∈ X ∧ X ≤ U ∧
    ∃ (a : TestSpace ℂ V) (w : DistributionSpace ℂ X),
      (∀ z ∈ X, ∀ᶠ y in 𝓝 (F z), a y = 1) ∧
      (∀ φ : TestSpace ℂ X, Integrable (pullbackIntegrand F u a φ) ∧
        w φ = ∫ η, pullbackIntegrand F u a φ η) ∧
      (x, ξ) ∉ wavefrontSetValue w := by
  obtain ⟨S,Y,Γ,c,ho,hx',hc,hs,hy,_,_,hv,hmap,hΓ,hw,hc',hb,hsep⟩ :=
    pullbackCones F u x ξ hx hm hf hn he
  let W : Opens (Space d) := ⟨S,ho⟩
  have hW : W ≤ U := subset_closure.trans hs
  obtain ⟨b,hb'⟩ := Push.bump (𝕜 := ℂ) (U := (⟨Y,hy⟩ : Opens (Space m)))
    (hc.image_of_continuousOn (hf.continuousOn.mono hs)) hmap.image_subset
  let a : TestSpace ℂ V := ⟨b,b.contDiff,b.hasCompactSupport,
    b.tsupport_subset.trans (subset_closure.trans hv)⟩
  obtain ⟨w,hw',hr⟩ := pullbackIntegral W F u a Γ (hf.mono hW) hΓ
    (fun y h => hw y (subset_closure (b.tsupport_subset h))) c hc' hb
  refine ⟨W,hx',hW,a,w,fun z hz => hb' _ ⟨z,subset_closure hz,rfl⟩,hw',?_⟩
  rintro ⟨_,hne,hbad⟩
  obtain ⟨Λ,r,hΛ,hi,hp,hq⟩ := hsep hne
  obtain ⟨χ,hχ⟩ := Push.bump (𝕜 := ℂ) (U := W) (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr hx')
  exact hbad ⟨χ,hχ x rfl,Λ,hΛ,hi,hr Λ r hp hq χ⟩

lemma smoothFormula (hm : MapsTo F U V) (hf : ContDiffOn ℝ ∞ F U)
    {f : Space m → ℂ} (hg : ContDiffOn ℝ ∞ f V)
    (a : TestSpace ℂ V) (ha : ∀ x ∈ U, ∀ᶠ y in 𝓝 (F x), a y = 1)
    (φ : TestSpace ℂ U) :
    (∫ η, pullbackIntegrand F (regularDistribution V f) a φ η) =
      regularDistribution U (f ∘ F) φ := by
  let b := coefficientTestProduct (⟨f,hg⟩ : SmoothCoefficient ℂ V) a
  let p := testToSchwartz m ℂ (⟨b,b.contDiff,b.hasCompactSupport,subset_univ _⟩ : WholeTests m ℂ)
  have eq : localizedFourierValue (regularDistribution V f) a = 𝓕 p := by
    funext η
    unfold localizedFourierValue
    dsimp only
    rw [pairing hg.continuousOn, integralFormula]
    apply integral_congr_ae
    filter_upwards with y
    change f y * (wave η y * a y) = wave η y * (f y * a y)
    ring
  have inv (y : Space m) : (∫ η, 𝓕 p η * phase y η) = p y := by
    have e : 𝓕⁻ (𝓕 p : SchwartzTests m ℂ) = p := by rw [FourierTransform.fourierInv_fourier_eq]
    refine Eq.trans ?_ (DFunLike.congr_fun e y)
    change _ = 𝓕 (𝓕 p : SchwartzTests m ℂ) (-y)
    rw [integralFormula]
    simp only [wave_neg, mul_comm]
  unfold pullbackIntegrand
  rw [eq]
  change (∫ η, 𝓕 p η * ∫ x, phase (F x) η * φ x) = _
  rw [← swap F hf φ (𝓕 p : SchwartzTests m ℂ) (𝓕 p).continuous (𝓕 p).integrable,
    pairing (hg.continuousOn.comp hf.continuousOn hm)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inv]
  by_cases hx : x ∈ tsupport φ
  · change f (F x) * a (F x) * φ x = f (F x) * φ x
    rw [(ha x (φ.tsupport_subset hx)).self_of_nhds, mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma globalLimit {ι : Type} (hm : MapsTo F U V) (hf : ContDiffOn ℝ ∞ F U)
    (W : ι → Opens (Space d)) (hw : ∀ i, W i ≤ U) (hc : (⨆ i, W i) = U)
    (w : DistributionSpace ℂ U)
    (hl : ∀ i, IsPullbackLimit F u (restrictDistribution (hw i) w)) :
    IsPullbackLimit F u w := by
  intro φ v _ hv ρ hi
  obtain ⟨s,p,hp⟩ := Submersion.decompose W hw hc φ
  let K := F '' tsupport φ ∪ ⋃ i ∈ s, F '' tsupport (p i)
  have hk : IsCompact K := (compactImage hf φ).union
    (s.isCompact_biUnion (fun i _ => compactImage (hf.mono (hw i)) (p i)))
  have hV : K ⊆ V := by
    refine union_subset ((hm.mono_left φ.tsupport_subset).image_subset) ?_
    exact iUnion₂_subset fun i _ =>
      (hm.mono_left ((p i).tsupport_subset.trans (hw i))).image_subset
  obtain ⟨a,ha⟩ := Push.bump (𝕜 := ℂ) hk hV
  let z := localize u a
  let g := fun ε => localConvolution z (Mollification.scaledKernel ρ ε)
  let T := fun ε => regularDistribution U (g ε ∘ F)
  have hT (ε : ℝ) (ψ : TestSpace ℂ U) : T ε ψ = ∫ x, g ε (F x) * ψ x :=
    pairing ((Conv.kernelConvolution z _).1.continuous.comp_continuousOn hf.continuousOn) ψ
  have ht : Tendsto (fun ε => T ε φ) (𝓝[>] 0) (𝓝 (w φ)) := by
    simp only [hp,map_sum]
    apply tendsto_finsetSum
    intro i hi'
    simp only [hT, (zeroExtensionProperties d ℂ (W i) U (hw i) (p i)).1]
    exact hl i (p i) z (localize_spec u a).1 (cutoff_agrees u a
      (fun y hy => ha y (Or.inr (mem_iUnion₂.mpr ⟨i,hi',hy⟩)))) ρ hi
  apply ht.congr'
  filter_upwards [smoothing_agrees u z v (compactImage hf φ)
    (cutoff_agrees u a (fun y hy => ha y (Or.inl hy))) hv ρ] with ε he
  rw [hT]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · exact congrArg (· * φ x) (he _ ⟨x,hx,rfl⟩)
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma unique (hm : MapsTo F U V) (hf : ContDiffOn ℝ ∞ F U)
    {w z : DistributionSpace ℂ U} (hw : IsPullbackLimit F u w)
    (hz : IsPullbackLimit F u z) : w = z := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨a,ha⟩ := Push.bump (𝕜 := ℂ) (compactImage hf φ)
    ((hm.mono_left φ.tsupport_subset).image_subset)
  obtain ⟨ρ,_,hi,_⟩ := unitKernel m
  have hr : (∫ x, complexKernel ρ x) = 1 := by
    change (∫ x, (↑(ρ x) : ℂ)) = 1
    rw [integral_complex_ofReal, hi, Complex.ofReal_one]
  exact tendsto_nhds_unique
    (hw φ _ (localize_spec u a).1 (cutoff_agrees u a ha) _ hr)
    (hz φ _ (localize_spec u a).1 (cutoff_agrees u a ha) _ hr)

lemma submersion (hm : MapsTo F U V) (hf : ContDiffOn ℝ ∞ F U)
    {w : DistributionSpace ℂ U} (hw : IsPullbackLimit F u w)
    (hs : ∀ x ∈ U, Function.Surjective (fderiv ℝ F x))
    (T : Submersion.Operator U V) (ht : Submersion.Extends U V F T) : w = T u := by
  obtain ⟨S,he,hu,_,htest⟩ := Submersion.general d m U V F hm hf hs
  rw [hu T ht]
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ψ,hψ⟩ := htest φ
  obtain ⟨a,ha⟩ := Push.bump (𝕜 := ℂ)
    ((compactImage hf φ).union (show IsCompact (tsupport ψ) from ψ.hasCompactSupport))
    (union_subset ((hm.mono_left φ.tsupport_subset).image_subset) ψ.tsupport_subset)
  obtain ⟨ρ,hn,hi,hr⟩ := unitKernel m
  have hρ : (∫ x, complexKernel ρ x) = 1 := by
    change (∫ x, (↑(ρ x) : ℂ)) = 1
    rw [integral_complex_ofReal, hi, Complex.ofReal_one]
  let v := localize u a
  have hl := hw φ v (localize_spec u a).1
    (cutoff_agrees u a (fun y hy => ha y (Or.inl hy))) _ hρ
  let θ := zeroExtension ℂ (le_top : V ≤ ⊤) ψ
  have eq (x) : θ x = ψ x := (zeroExtensionProperties m ℂ V ⊤ le_top ψ).1 x
  have hv : v θ = u ψ := by
    obtain ⟨A,hA,_,h⟩ := cutoff_agrees u a ha
    apply h θ _ ψ (fun x => (eq x).symm)
    rw [show ⇑θ = ⇑ψ from funext eq]
    exact fun _ hy => hA (Or.inr hy)
  rw [hψ, ← hv]
  refine tendsto_nhds_unique hl (((regularization ⊤ v ρ hn hi hr).2.1 θ).congr' ?_)
  filter_upwards with ε
  let g := regularize v ρ ε
  have hg : ContDiff ℝ ∞ g := (Conv.kernelConvolution v _).1
  have e := hψ (regularDistribution V g)
  rw [he.1 _ hg.contDiffOn, pairing (hg.continuous.comp_continuousOn hf.continuousOn),
    pairing hg.continuous.continuousOn] at e
  simp only [eq]
  exact e.symm

lemma wfRestrict (h : X ≤ U) (w : DistributionSpace ℂ U) (x ξ : Space d)
    (hx : x ∈ X) (hw : (x,ξ) ∈ wavefrontSetValue w) :
    (x,ξ) ∈ wavefrontSetValue (restrictDistribution h w) := by
  refine ⟨hx,hw.2.1,?_⟩
  rintro ⟨a,ha,Γ,hΓ,hi,hr⟩
  let b : TestSpace ℂ U := ⟨a,a.contDiff,a.hasCompactSupport,a.tsupport_subset.trans h⟩
  apply hw.2.2
  refine ⟨b,ha,Γ,hΓ,hi,?_⟩
  have eq : localizedFourierValue w b =
      localizedFourierValue (restrictDistribution h w) a := by
    funext η
    unfold localizedFourierValue
    dsimp only
    unfold restrictDistribution
    rw [ContinuousLinearMap.comp_apply]
    apply congrArg w
    apply TestFunction.ext
    intro y
    rw [(zeroExtensionProperties d ℂ X U h _).1 y]
    rfl
  rwa [eq]

end Pull

theorem noncharacteristicPullback : Expected.noncharacteristicPullback := by
  classical
  intro d m U V F u hm hf hn
  let I := {p : Space d × Space d // p.1 ∈ U ∧
    ∀ η, (F p.1, η) ∈ wavefrontSetValue u → (fderiv ℝ F p.1).adjoint η ≠ p.2}
  choose W hx hw a z ha hz hreg using fun i : I =>
    Pull.patch hm hf i.val.1 i.val.2 i.property.1 (hn _ i.property.1) i.property.2
  have hc : (⨆ i, W i) = U := by
    apply le_antisymm (iSup_le hw)
    intro x h
    let i : I := ⟨(x,0),h,hn x h⟩
    exact (le_iSup W i) (hx i)
  obtain ⟨w,hwz⟩ := (distributionGluing d I U W hw hc z (fun i j =>
    pullback_restrict_eq F u (a i) (a j) (z i) (z j) (hf.mono (hw i))
      (ha i) (ha j) (hz i) (hz j))).exists
  have hl : IsPullbackLimit F u w := by
    apply Pull.globalLimit hm hf W hw hc
    intro i
    rw [hwz]
    intro φ v hv hv' ρ hi
    rw [(hz i φ).2]
    exact pullbackLimit F u (a i) φ (hf.mono (hw i))
      (by rintro _ ⟨x,h,rfl⟩; exact ha i x (φ.tsupport_subset h))
      (hz i φ).1 v hv hv' ρ hi
  refine ⟨w,hl,fun _ h => Pull.unique hm hf h hl,?_,Pull.submersion hm hf hl,?_⟩
  · intro f hg he
    apply (distributionLocality d I U W hw hc _ _).mpr
    intro i
    have h := hg.continuousOn.comp hf.continuousOn hm
    rw [hwz, Submersion.regular_restrict (hw i) h (h.mono (hw i)) (fun _ _ => rfl)]
    apply ContinuousLinearMap.ext
    intro φ
    rw [(hz i φ).2, he]
    exact Pull.smoothFormula (hm.mono_left (hw i)) (hf.mono (hw i)) hg (a i) (ha i) φ
  · intro x ξ h
    by_contra he
    let i : I := ⟨(x,ξ),h.1,fun η hη eq => he ⟨η,hη,eq⟩⟩
    have h' := Pull.wfRestrict (hw i) w x ξ (hx i) h
    rw [hwz] at h'
    exact hreg i h'

end JointAnalysis.AN11
