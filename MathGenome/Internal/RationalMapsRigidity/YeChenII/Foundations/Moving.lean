import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Moving
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicOmittedNormality

noncomputable section

open Set Filter
open scoped Topology

set_option linter.style.haveILetI false

namespace YeChenII

open DiskSpec (S sphereFinite sphereInfty sphericalDist)
open GermSpec LimitSpec MovingSpec NormalitySpec
open MobiusSpec (tripleSeparation)

open private isCompact_separated from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius
open private sphericalSpace sphericalSpace_dist normalOn_pullback chart_pullback_holomorphic
  model_locallyCompact model_secondCountable from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private chart_continuous chart_open_preimage chart_inverse_open_preimage
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

local instance : MetricSpace S := sphericalSpace

private def standardTriple : MobiusTriple :=
  ⟨(sphereFinite 0, sphereFinite 1, sphereInfty),
    fun h => zero_ne_one (D12Complex.sphereFinite_injective h),
    OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩

private theorem normalizer_omits {X : Type*} {U : Set X} {f : X → S}
    {t : X → MobiusTriple} (hf : OmitsTriple U f t) :
    OmitsTriple U (fun z => mobiusNormalization (t z) standardTriple (f z))
      (fun _ => standardTriple) := by
  intro z hz
  have hinj := (mobiusNormalization_inverse (t z) standardTriple).2.2.1.injective
  obtain ⟨_, h₀, h₁, hinfty, _⟩ := mobiusNormalization_unique (t z) standardTriple
  obtain ⟨ho₀, ho₁, hoinfty⟩ := hf z hz
  exact ⟨fun h => ho₀ (hinj (h.trans h₀.symm)),
    fun h => ho₁ (hinj (h.trans h₁.symm)), fun h => hoinfty (hinj (h.trans hinfty.symm))⟩

private def standardFamily {M : Model} (U : Set M.Point) : Set (M.Point → S) :=
  {f | Holomorphic (M := M) (N := .sphere) U f ∧ OmitsTriple U f (fun _ => standardTriple)}

/-- On a plane domain the omission of infinity excludes the exceptional
constant-infinity case in the scalar-meromorphic bridge. -/
private theorem standardNormalDomain {U : Set ℂ} (hU : DiskSpec.IsDomain U) :
    NormalSpec.NormalOn U (standardFamily (M := .plane) U) := by
  let T := standardTriple
  have hmem (f : ℂ → S) :
      f ∈ standardFamily (M := .plane) U ↔
        D12Complex.ScalarMeromorphicOn U f ∧
        (∀ z ∈ U, f z ≠ T.val.1) ∧ (∀ z ∈ U, f z ≠ T.val.2.1) ∧
        (∀ z ∈ U, f z ≠ T.val.2.2) := by
    constructor
    · rintro ⟨hf, ho⟩
      refine ⟨?_, fun z hz => (ho z hz).1, fun z hz => (ho z hz).2.1,
        fun z hz => (ho z hz).2.2⟩
      rcases (Germs.plane_scalar_bridge U f hU).mp hf with hs | hinfty
      · exact hs
      · obtain ⟨z, hz⟩ := hU.1
        exact ((ho z hz).2.2 (hinfty hz)).elim
    · rintro ⟨hf, h₀, h₁, hinfty⟩
      exact ⟨(Germs.plane_scalar_bridge U f hU).mpr (Or.inl hf),
        fun z hz => ⟨h₀ z hz, h₁ z hz, hinfty z hz⟩⟩
  apply (normalOn_iff_sphericallyNormal hU (fun _ hf => hf.1)).mpr
  have hn := D12Complex.MeromorphicOmittedNormality.spherically_normal
    U T.val.1 T.val.2.1 T.val.2.2 hU T.property.1 T.property.2.1 T.property.2.2
  exact ⟨fun f hf => hn.1 f ((hmem f).mp hf), fun F hF => hn.2 F (fun n => (hmem _).mp (hF n))⟩

private theorem standardNormal {M : Model} {U : Set M.Point} (hU : IsOpen U) :
    NormalSpec.NormalOn U (standardFamily (M := M) U) := by
  letI := model_locallyCompact M
  letI := model_secondCountable M
  apply normalOn_of_locallyNormal hU
  intro x hx
  let c := chosenChart M x
  have hc := Germs.chart_valid M x
  let W := (chart c).target ∩ (chart c).symm ⁻¹' U
  have hW : IsOpen W := chart_inverse_open_preimage c hU
  have hxW : chart c x ∈ W :=
    ⟨(chart c).map_source hc, by
      change (chart c).symm (chart c x) ∈ U
      rwa [(chart c).left_inv hc]⟩
  obtain ⟨r, hr, hBW⟩ := Metric.isOpen_iff.mp hW _ hxW
  let B := Metric.ball (chart c x) r
  let V := (chart c).source ∩ chart c ⁻¹' B
  have hVU : V ⊆ U := fun y hy => by
    have h := (hBW hy.2).2
    change (chart c).symm (chart c y) ∈ U at h
    rwa [(chart c).left_inv hy.1] at h
  refine ⟨V, hVU, ⟨hc, Metric.mem_ball_self hr⟩, ?_⟩
  have hB : DiskSpec.IsDomain B :=
    ⟨⟨_, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, Metric.isPreconnected_ball⟩
  apply normalOn_pullback (standardNormalDomain hB) (chart_open_preimage c hB.2.1)
    (fun y hy => (chart_continuous c hy.1).continuousWithinAt) (fun y hy => hy.2)
  intro f hf
  refine ⟨f ∘ (chart c).symm, ?_, fun y hy => ?_⟩
  · exact ⟨chart_pullback_holomorphic c hB.2.1 (fun z hz => (hBW hz).1)
      (fun z hz => (hBW hz).2) hf.1, fun z hz => hf.2 _ (hBW hz).2⟩
  · change f y = f ((chart c).symm (chart c y))
    rw [(chart c).left_inv hy.1]

private theorem continuous_denormalizer :
    Continuous (fun p : MobiusTriple × S => mobiusNormalization standardTriple p.1 p.2) := by
  have h : MobiusSpec.mobiusNormalization_continuous_type := mobiusNormalization_continuous
  exact h.snd.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

/-- Undo normalization uniformly on each compact by taking the inverse
evaluation map on a compact set of triples times the entire sphere. -/
private theorem limit_denormalized {X : Type*} [TopologicalSpace X] {U : Set X}
    {F G : ℕ → X → S} {g : X → S} {t : ℕ → X → MobiusTriple} {s : X → MobiusTriple}
    (hg : ContinuousOn g U) (hs : ContinuousOn s U)
    (hG : TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U) G U g)
    (ht : ∀ K : Set X, IsCompact K → K ⊆ U →
      ∃ T : Set MobiusTriple, IsCompact T ∧ MapsTo s K T ∧
        (∀ n, MapsTo (t n) K T) ∧ TendstoUniformlyOn t s atTop K)
    (hF : ∀ n z, F n z = mobiusNormalization standardTriple (t n z) (G n z)) :
    ∃ f : X → S, ContinuousOn f U ∧
      TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U) F U f := by
  let H := fun p : MobiusTriple × S => mobiusNormalization standardTriple p.1 p.2
  refine ⟨fun x => H (s x, g x), continuous_denormalizer.comp_continuousOn (hs.prodMk hg),
    fun _ _ hKU => Eventually.of_forall fun _ => hKU, ?_⟩
  intro K hK hKU η hη
  obtain ⟨T, hT, hsT, htT, htK⟩ := ht K hK hKU
  have hGK : TendstoUniformlyOn G g atTop K := Metric.tendstoUniformlyOn_iff.mpr (by
    simpa only [dist_comm, sphericalSpace_dist] using hG.2 K hK hKU)
  have hpair := htK.prodMk hGK
  have hp : TendstoUniformlyOn (fun n z => (t n z, G n z)) (fun z => (s z, g z)) atTop K :=
    fun V hV => tendsto_diag.eventually (hpair V hV)
  have huc : UniformContinuousOn H (T ×ˢ (univ : Set S)) :=
    (hT.prod isCompact_univ).uniformContinuousOn_of_continuous continuous_denormalizer.continuousOn
  have hh := UniformContinuousOn.comp_tendstoUniformlyOn_eventually
    (Eventually.of_forall fun n z hz => show (t n z, G n z) ∈ T ×ˢ (univ : Set S) from
      ⟨htT n hz, mem_univ _⟩)
    (fun z hz => ⟨hsT hz, mem_univ _⟩) huc hp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh η hη] with n hn z hz
  rw [hF n z]
  simpa only [H, dist_comm, sphericalSpace_dist] using hn z hz

theorem separatedOmissions : separatedOmissions_type := by
  classical
  intro M U ε hU hε
  let family : Set (M.Point → S) :=
    {f | Holomorphic (M := M) (N := .sphere) U f ∧
      ∃ t : MobiusTriple, tripleSeparation ε t ∧ OmitsTriple U f (fun _ => t)}
  change NormalSpec.NormalOn U family ∧ LocallyBoundedSphericalDerivatives (M := M) U family
  suffices h : NormalSpec.NormalOn U family from
    ⟨h, (normalOn_iff_locallyBoundedSphericalDerivatives hU (fun _ hf => hf.1)).mp h⟩
  refine ⟨hU, fun F hF => ?_⟩
  choose t ht ho using fun n => (hF n).2
  let T : Set MobiusTriple := {u | tripleSeparation ε u}
  have hT : IsCompact T := isCompact_separated ε hε
  obtain ⟨s, hs, σ, hσ, hlim⟩ := hT.isSeqCompact ht
  let G (n : ℕ) := mobiusNormalization (t (σ n)) standardTriple ∘ F (σ n)
  have hG (n) : G n ∈ standardFamily (M := M) U := by
    refine ⟨Germs.holomorphic_comp (hF (σ n)).1
      (mobiusNormalization_inverse (t (σ n)) standardTriple).1 (mapsTo_univ _ _), ?_⟩
    exact normalizer_omits (ho (σ n))
  obtain ⟨τ, g, hτ, hgc, hg⟩ := (standardNormal hU).2 G hG
  have hlim' := hlim.comp hτ.tendsto_atTop
  obtain ⟨f, hfc, hf⟩ := limit_denormalized (F := F ∘ σ ∘ τ) (G := G ∘ τ)
    (t := fun n _ => t (σ (τ n))) (s := fun _ => s) hgc continuousOn_const hg
    (fun K _ _ => ⟨T, hT, fun _ _ => hs, fun n _ _ => ht _, hlim'.tendstoUniformlyOn_const K⟩)
    (fun n z => ((mobiusNormalization_inverse (t (σ (τ n))) standardTriple).2.2.1 _).symm)
  exact ⟨σ ∘ τ, f, hσ.comp hτ, hfc, hf⟩

theorem holomorphicOmissions : holomorphicOmissions_type := by
  intro U t hU h₀ h₁ hinfty
  let family : Set (ℂ → S) := {f | DiskSpec.PlaneSphereHolomorphicOn U f ∧ OmitsTriple U f t}
  change NormalSpec.NormalOn U family ∧ LocallyBoundedSphericalDerivatives (M := .plane) U family
  suffices h : NormalSpec.NormalOn U family from
    ⟨h, (normalOn_iff_locallyBoundedSphericalDerivatives (M := .plane) hU
      (fun _ hf => hf.1)).mp h⟩
  have ht : ContinuousOn t U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    change Continuous (U.domRestrict (fun z => (t z).val))
    apply continuousOn_iff_continuous_domRestrict.mp
    exact fun z hz => ((h₀.2 z hz).1.continuousWithinAt).prodMk
      (((h₁.2 z hz).1.continuousWithinAt).prodMk ((hinfty.2 z hz).1.continuousWithinAt))
  refine ⟨hU, fun F hF => ?_⟩
  let G (n : ℕ) := fun z => mobiusNormalization (t z) standardTriple (F n z)
  have hG (n) : G n ∈ standardFamily (M := .plane) U := by
    refine ⟨⟨hU, fun z hz => ?_⟩, normalizer_omits (hF n).2⟩
    have hconst (w : S) : D12Complex.PlaneSphereHolomorphicAt (fun _ => w) z :=
      (Germs.holomorphic_const (M := .plane) (N := .sphere) U w hU).2 z hz
    exact mobiusNormalization_holomorphic t (fun _ => standardTriple) (F n) z
      (h₀.2 z hz) (h₁.2 z hz) (hinfty.2 z hz) (hconst _) (hconst _) (hconst _) ((hF n).1.2 z hz)
  obtain ⟨σ, g, hσ, hgc, hg⟩ := (standardNormal (M := .plane) hU).2 G hG
  obtain ⟨f, hfc, hf⟩ := limit_denormalized (F := F ∘ σ) (G := G ∘ σ)
    (t := fun _ => t) (s := t) hgc ht hg
    (fun K hK hKU => ⟨t '' K, hK.image_of_continuousOn (ht.mono hKU),
      mapsTo_image _ _, fun _ => mapsTo_image _ _,
      fun _ hV => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV⟩)
    (fun n z => ((mobiusNormalization_inverse (t z) standardTriple).2.2.1 _).symm)
  exact ⟨σ, f, hσ, hfc, hf⟩

/-- Three sections given separately only need to have distinct values on
the parameter domain. Their extensions outside that domain are immaterial. -/
theorem holomorphicOmissions_of_sections {U : Set ℂ} {a b c : ℂ → S}
    (ha : DiskSpec.PlaneSphereHolomorphicOn U a)
    (hb : DiskSpec.PlaneSphereHolomorphicOn U b)
    (hc : DiskSpec.PlaneSphereHolomorphicOn U c)
    (hne : ∀ z ∈ U, a z ≠ b z ∧ a z ≠ c z ∧ b z ≠ c z) :
    let family : Set (ℂ → S) :=
      {f | DiskSpec.PlaneSphereHolomorphicOn U f ∧
        ∀ z ∈ U, f z ≠ a z ∧ f z ≠ b z ∧ f z ≠ c z}
    NormalSpec.NormalOn U family ∧ LocallyBoundedSphericalDerivatives (M := .plane) U family := by
  classical
  let t (z : ℂ) : MobiusTriple :=
    if hz : z ∈ U then ⟨(a z, b z, c z), hne z hz⟩ else standardTriple
  have ht (z) (hz : z ∈ U) : (t z).val = (a z, b z, c z) := by simp [t, hz]
  have htAt (z) (hz : z ∈ U) :
      (fun w => (t w).val) =ᶠ[𝓝 z] fun w => (a w, b w, c w) :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U from ha.1.mem_nhds hz).mono fun w hw => ht w hw
  obtain ⟨hn, hd⟩ := holomorphicOmissions t ha.1
    ⟨ha.1, fun z hz => (ha.2 z hz).congr ((htAt z hz).symm.fun_comp Prod.fst)⟩
    ⟨ha.1, fun z hz => (hb.2 z hz).congr ((htAt z hz).symm.fun_comp fun p => p.2.1)⟩
    ⟨ha.1, fun z hz => (hc.2 z hz).congr ((htAt z hz).symm.fun_comp fun p => p.2.2)⟩
  have homit (f : ℂ → S) :
      (∀ z ∈ U, f z ≠ a z ∧ f z ≠ b z ∧ f z ≠ c z) → OmitsTriple U f t := by
    intro hf z hz
    simpa only [ht z hz] using hf z hz
  refine ⟨⟨hn.1, fun F hF => hn.2 F (fun n => ⟨(hF n).1, homit _ (hF n).2⟩)⟩, ?_⟩
  intro K hK hKU
  obtain ⟨B, hB⟩ := hd K hK hKU
  exact ⟨B, fun f hf => hB f ⟨hf.1, homit f hf.2⟩⟩

end YeChenII
