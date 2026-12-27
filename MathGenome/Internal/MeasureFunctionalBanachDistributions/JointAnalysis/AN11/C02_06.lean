import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackCharts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothApprox

noncomputable section
open TopologicalSpace Set MeasureTheory P102.U4 Filter
open scoped ContDiff Topology
namespace JointAnalysis.AN11.Submersion
open PullbackCharts

variable {d m : ℕ} {U W : Opens (Space d)} {V : Opens (Space m)}
  {F : Space d → Space m}

lemma unique {S T : Operator U V} (hs : Extends U V F S) (ht : Extends U V F T) :
    S = T := by
  apply LinearMap.ext
  intro u
  obtain ⟨f, hf, h⟩ := smoothApprox V u
  apply ContinuousLinearMap.ext
  intro φ
  have a := hs.2 _ u h φ
  have b := ht.2 _ u h φ
  simp only [hs.1 _ (hf _)] at a
  simp only [ht.1 _ (hf _)] at b
  exact tendsto_nhds_unique a b

def transpose (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V) : Operator U V where
  toFun u := u.comp A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma transpose_extends (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V)
    (h : ∀ f : Space m → ℂ, ContDiffOn ℝ ∞ f V →
      (regularDistribution V f).comp A = regularDistribution U (f ∘ F)) :
    Extends U V F (transpose A) :=
  ⟨h, fun _ _ hu φ => hu (A φ)⟩

theorem projections : Projections := by
  intro d m k e he U V hm
  obtain ⟨A, ha, _⟩ := projection d m k e U V hm
  have h := transpose_extends A (projectionRegular d m k e he U V hm A ha)
  exact ⟨transpose A, A, h, fun _ hs => unique hs h, ha, fun _ => rfl⟩

theorem diffeomorphisms : Diffeomorphisms := by
  intro d U V g
  obtain ⟨A, ha, _⟩ := charts.1 d ℂ V U g
  have h : Extends U V g.toFun (transpose A) := by
    apply transpose_extends
    intro f hf
    exact (charts.2.2.1 d ℂ V U g A ha f
      (hf.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)).2
  exact ⟨transpose A, A, h, fun _ hs => unique hs h, ha, fun _ => rfl⟩

lemma regular_restrict (h : W ≤ U) {f g : Space d → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g W) (he : EqOn f g W) :
    restrictDistribution h (regularDistribution U f) = regularDistribution W g := by
  apply ContinuousLinearMap.ext
  intro φ
  change regularDistribution U f (zeroExtension ℂ h φ) = regularDistribution W g φ
  rw [regularDistribution, regularDistribution,
    TestFunction.integralAgainstBilinCLM_eq_integral
      (hf.locallyIntegrableOn U.isOpen.measurableSet),
    TestFunction.integralAgainstBilinCLM_eq_integral
      (hg.locallyIntegrableOn W.isOpen.measurableSet)]
  change (∫ x, zeroExtension ℂ h φ x * f x) = ∫ x, φ x * g x
  apply integral_congr_ae
  filter_upwards with x
  rw [(zeroExtensionProperties d ℂ W U h φ).1 x]
  by_cases hx : x ∈ W
  · rw [he hx]
  · simp [φ.zero_on_compl hx]

lemma localMap (hm : MapsTo F U V) (hf : ContDiffOn ℝ ∞ F U)
    (x : U) (hs : Function.Surjective (fderiv ℝ F x)) :
    ∃ W : Opens (Space d), x.val ∈ W ∧ W ≤ U ∧
      ∃ A : TestSpace ℂ W →L[ℂ] TestSpace ℂ V, Extends W V F (transpose A) ∧
        ∀ u : DistributionSpace ℂ V,
          relativeSupport (u.comp A) = (W : Set _) ∩ F ⁻¹' relativeSupport u := by
  obtain ⟨k,e,W,P,B,Z,g,he,hx,hw,hb,hp,eq⟩ :=
    localCharts d m U V F hm hf x x.property hs
  have hbase : MapsTo (base e) P V := by
    intro y hy
    change y ∈ (P : Set _) at hy
    rw [hp] at hy
    exact hb hy.1
  obtain ⟨A, ha, _⟩ := projection d m k e P V hbase
  obtain ⟨C, hc, _⟩ := charts.1 d ℂ P W g
  refine ⟨W,hx,hw,A.comp C,transpose_extends _ ?_,?_⟩
  · intro f h
    have hcont := h.continuousOn.comp (base_cont e).continuousOn hbase
    change ((regularDistribution V f).comp A).comp C = _
    rw [projectionRegular d m k e he P V hbase A ha f h,
      (charts.2.2.1 d ℂ P W g C hc _ (hcont.locallyIntegrableOn P.isOpen.measurableSet)).2]
    have hr := regular_restrict (le_refl W) (hcont.comp g.smooth.continuousOn g.mapsTo)
      ((h.continuousOn.comp hf.continuousOn hm).mono hw)
      (fun y hy => congrArg f (eq hy))
    apply ContinuousLinearMap.ext
    intro φ
    have hv := DFunLike.congr_fun hr φ
    unfold restrictDistribution at hv
    rw [ContinuousLinearMap.comp_apply, show zeroExtension ℂ (le_refl W) φ = φ by
      ext y
      exact (zeroExtensionProperties d ℂ W W le_rfl φ).1 y] at hv
    exact hv
  · intro u
    change relativeSupport ((u.comp A).comp C) = _
    rw [charts.2.2.2 d W P g C hc, projectionSupport d m k e P V hbase A ha]
    ext y
    change (y ∈ W ∧ g.toFun y ∈ P ∧ base e (g.toFun y) ∈ relativeSupport u) ↔
      y ∈ W ∧ F y ∈ relativeSupport u
    constructor
    · rintro ⟨hy,_,hz⟩
      exact ⟨hy, (eq hy) ▸ (show (base e ∘ g.toFun) y ∈ relativeSupport u from hz)⟩
    · rintro ⟨hy,hz⟩
      exact ⟨hy,g.mapsTo hy, show (base e ∘ g.toFun) y ∈ relativeSupport u by rwa [eq hy]⟩

open AN07 (coordOpen coordinates testEquiv testEquiv_zeroExtension) in
open ExpandedFA.Distributions in
lemma decompose {ι : Type} (W : ι → Opens (Space d)) (hw : ∀ i, W i ≤ U)
    (hc : (⨆ i, W i) = U) (φ : TestSpace ℂ U) :
    ∃ (s : Finset ι) (p : ∀ i, TestSpace ℂ (W i)),
      φ = ∑ i ∈ s, zeroExtension ℂ (hw i) (p i) := by
  have hcover : tsupport (testEquiv ℂ U φ) ⊆ ⋃ i, (coordOpen (W i) : Set (Domain d)) := by
    intro y hy
    have h : (coordinates d).symm y ∈ (U : Set _) := (testEquiv ℂ U φ).tsupport_subset hy
    rw [← hc, Opens.coe_iSup] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨s,ψ,hψ,eq⟩ := finite_test_decomposition
    (fun i => (coordOpen (W i) : Set (Domain d))) (fun i => (coordOpen (W i)).isOpen)
    (testEquiv ℂ U φ) hcover
  let p := fun i => (testEquiv ℂ (W i)).symm (rehomeTest (U := coordOpen (W i)) (ψ i) (hψ i))
  refine ⟨s,p,(testEquiv ℂ U).injective ?_⟩
  rw [eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [testEquiv_zeroExtension ℂ (hw i)]
  unfold p
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext y
  exact (inclusion_apply (show coordOpen (W i) ≤ coordOpen U from fun _ h => hw i h)
    (rehomeTest (ψ i) (hψ i)) y).symm

lemma restrict_extends (h : W ≤ U) (hm : MapsTo F U V) (hf : ContDiffOn ℝ ∞ F U)
    (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V) (ha : Extends U V F (transpose A)) :
    Extends W V F (transpose (A.comp (zeroExtension ℂ h))) := by
  apply transpose_extends
  intro f hfc
  have hcont := hfc.continuousOn.comp hf.continuousOn hm
  change restrictDistribution h (transpose A (regularDistribution V f)) = _
  rw [ha.1 f hfc]
  exact regular_restrict h hcont (hcont.mono h) (fun _ _ => rfl)

theorem general : General := by
  classical
  intro d m U V F hm hf hs
  choose W hx hw A ha hsup using fun x : U => localMap hm hf x (hs x x.property)
  have hc : (⨆ i, W i) = U := by
    apply le_antisymm (iSup_le hw)
    intro x h
    exact (le_iSup W (⟨x,h⟩ : U)) (hx ⟨x,h⟩)
  have compat (u : DistributionSpace ℂ V) (i j : U) :
      restrictDistribution (inf_le_left : W i ⊓ W j ≤ W i) (u.comp (A i)) =
        restrictDistribution inf_le_right (u.comp (A j)) := by
    have hi := restrict_extends (inf_le_left : W i ⊓ W j ≤ W i)
      (hm.mono_left (hw i)) (hf.mono (hw i)) (A i) (ha i)
    have hj := restrict_extends (inf_le_right : W i ⊓ W j ≤ W j)
      (hm.mono_left (hw j)) (hf.mono (hw j)) (A j) (ha j)
    exact DFunLike.congr_fun (unique hi hj) u
  choose t ht using fun u : DistributionSpace ℂ V =>
    (distributionGluing d U U W hw hc (fun i => u.comp (A i)) (compat u)).exists
  have rep (φ : TestSpace ℂ U) : ∃ ψ : TestSpace ℂ V, ∀ u, t u φ = u ψ := by
    obtain ⟨s,p,hp⟩ := decompose W hw hc φ
    refine ⟨∑ i ∈ s, A i (p i), fun u => ?_⟩
    rw [hp,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact DFunLike.congr_fun (ht u i) (p i)
  let T : Operator U V := {
    toFun := t
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro φ
      obtain ⟨ψ,hψ⟩ := rep φ
      change t (u + v) φ = t u φ + t v φ
      rw [hψ,hψ,hψ]
      rfl
    map_smul' := by
      intro c u
      apply ContinuousLinearMap.ext
      intro φ
      obtain ⟨ψ,hψ⟩ := rep φ
      change t (c • u) φ = c • t u φ
      rw [hψ,hψ]
      rfl }
  have he : Extends U V F T := by
    constructor
    · intro f h
      apply (distributionLocality d U U W hw hc _ _).mpr
      intro i
      have hcont := h.continuousOn.comp hf.continuousOn hm
      exact (ht _ i).trans (((ha i).1 f h).trans
        (regular_restrict (hw i) hcont (hcont.mono (hw i)) (fun _ _ => rfl)).symm)
    · intro u v hu φ
      obtain ⟨ψ,hψ⟩ := rep φ
      change Tendsto (fun n => t (u n) φ) atTop (𝓝 (t v φ))
      simp only [hψ]
      exact hu ψ
  refine ⟨T, he, fun _ h => unique h he, ?_, rep⟩
  intro u
  have loc (i : U) : (W i : Set _) ∩ relativeSupport (t u) =
      (W i : Set _) ∩ F ⁻¹' relativeSupport u := by
    rw [← supportRestriction d (W i) U (hw i), ht, hsup]
  ext x
  constructor
  · intro h
    have hU : x ∈ U := h.1
    exact ⟨hU, ((loc ⟨x,hU⟩).subset ⟨hx ⟨x,hU⟩,h⟩).2⟩
  · rintro ⟨hU,h⟩
    exact ((loc ⟨x,hU⟩).symm.subset ⟨hx ⟨x,hU⟩,h⟩).2

end JointAnalysis.AN11.Submersion
