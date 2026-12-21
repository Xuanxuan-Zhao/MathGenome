import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilLocalProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilNecessity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilIntegration
import Batteries.Tactic.OpenPrivate

open Function Set MeasureTheory Module Filter
open scoped CompactlySupported ContDiff Manifold Topology ENNReal

namespace GeoEleven.C06.WeilIntegration

open Specs.GeoEleven.C06.WeilIntegration
open Specs.GeoEleven.C06.WeilNecessity (IsInvariantRadon)
open Specs.GeoEleven.C06.WeilTest (IsFiberAverage)
open Specs.GeoEleven.DensityDefs Specs.GeoEleven.DensityMeasure
open Specs.GeoEleven.HaarDensity Specs.GeoEleven.InvariantDensity
open Specs.GeoEleven.DensityChange (pullbackDensity)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

local instance (priority := 20000) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    MeasurableSpace (X × Y) := Prod.instMeasurableSpace
local instance (priority := 20000) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopologyEither X Y] : BorelSpace (X × Y) := Prod.borelSpace

open private chartCoefficient_prod extChartAt_model_prod_mem_source from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityMeasure
open private chartCoefficient_reindex from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityChange
open private coordinateAbsDet_same coordinateAbsDet_eq_zero_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

section Density

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace F X]
  [IsManifold 𝓘(ℝ, F) ∞ X]

private theorem smoothPositive_smul {d : DensityFieldValue (M := X) 𝓘(ℝ, F)}
    {ν : Measure X} (hs : SmoothFieldValue 𝓘(ℝ, F) d)
    (hp : PositiveFieldValue 𝓘(ℝ, F) d) (hm : IsDensityMeasure d ν)
    {a : ℝ} (ha : 0 < a) :
    ∃ u : DensityFieldValue (M := X) 𝓘(ℝ, F), SmoothFieldValue 𝓘(ℝ, F) u ∧
      PositiveFieldValue 𝓘(ℝ, F) u ∧ IsDensityMeasure u (ENNReal.ofReal a • ν) := by
  let u : DensityFieldValue (M := X) 𝓘(ℝ, F) := fun x =>
    ⟨fun b => a * (d x).val b, ⟨by
      intro ι _ b c
      change a * (d x).val c = _ * (a * (d x).val b)
      rw [(d x).property.change b c, mul_left_comm a], by
      intro ι κ _ _ b e
      change a * (d x).val (b.reindex e) = a * (d x).val b
      rw [(d x).property.reindex b e]⟩⟩
  refine ⟨u, ?_, ?_, densityMeasure_smul d u ν a ha hm (fun _ {_} [_] _ => rfl)⟩
  · intro p
    refine ((contMDiffOn_const (c := a)).mul (hs p)).congr ?_
    intro x hx
    simp only [Pi.mul_apply, chartCoefficientValue, dite_eq_left hx]
    rfl
  · intro x ι _ b
    exact mul_pos ha (hp x b)

end Density

section Coset

variable {E F K G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G)
  [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
  [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]
  [SecondCountableTopology H] [ChartedSpace K H] [IsManifold 𝓘(ℝ, K) ∞ H]

local notation "Q" => G ⧸ H
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "𝕀" => 𝓘(ℝ, E)
local notation "𝕁" => 𝓘(ℝ, F)
local notation "𝕃" => 𝓘(ℝ, K)
local notation "ℙ" => 𝓘(ℝ, F × K)

local instance : ChartedSpace (F × K) (Q × H) :=
  inferInstanceAs (ChartedSpace (ModelProd F K) (Q × H))

local instance : IsManifold ℙ ∞ (Q × H) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝕁) (I' := 𝕃) Q H

private theorem invariantRadon_of_density [LocallyCompactSpace Q]
    (hs : ContMDiffSMul 𝕀 𝕁 ∞ G Q) (d : DensityFieldValue (M := Q) 𝕁)
    (hds : SmoothFieldValue 𝕁 d) (hdp : PositiveFieldValue 𝕁 d)
    (hdi : IsInvariant H hs d) (ν : Measure Q) (hν : IsDensityMeasure d ν) :
    ν ≠ 0 ∧ IsInvariantRadon ν := by
  obtain ⟨hreg, _, _, hopen⟩ := densityMeasure_regular d ν hds hdp hν
  refine ⟨fun h => (hopen univ isOpen_univ ⟨π 1, mem_univ _⟩).ne' (by simp [h]),
    (D11.Ch18.isRadon_iff_regular ν).mpr hreg, ?_⟩
  intro g
  let e := actionDiffeomorph H hs g
  let f := e.toHomeomorph.toOpenPartialHomeomorph
  have hder (x : Q) (_ : x ∈ f.source) : (mfderiv 𝕁 𝕁 f x).IsInvertible :=
    e.isInvertible_mfderiv (by simp)
  have hpb (x : f.source) : pullbackDensity f f.source hder d x = d x.1 := by
    have hL : (hder x.1 x.2).choose.toLinearEquiv = actionDifferential H hs g x.1 := by
      ext v
      exact DFunLike.congr_fun (hder x.1 x.2).choose_spec v
    change pullbackValue (hder x.1 x.2).choose.toLinearEquiv (d (g • x.1)) = d x.1
    rw [hL]
    exact hdi g x.1
  have hmap := densityMeasure_preserving rfl f hder d d ν ν
    e.contMDiff.contMDiffOn e.symm.contMDiff.contMDiffOn hds hds hdp hdp hν hν hpb
  simp only [show f.source = univ from rfl, show f.target = univ from rfl,
    Measure.restrict_univ] at hmap
  change Measure.map (⇑f) ν = ν
  exact hmap

/-- Multiplication in section coordinates and its inverse on the preimage of the section domain. -/
private theorem exists_sectionChart (hp : SmoothSubmersion 𝕀 𝕁 π)
    (hi : SmoothEmbedding 𝕃 𝕀 (H.subtype : H → G)) {U : Set Q} {s : Q → G}
    (ho : IsOpen U) (hs : ContMDiffOn 𝕁 𝕀 ∞ s U) (hsec : ∀ x ∈ U, π (s x) = x) :
    ∃ f : OpenPartialHomeomorph (Q × H) G,
      f.source = Prod.fst ⁻¹' U ∧ f.target = π ⁻¹' U ∧
      (∀ z : Q × H, f z = s z.1 * (z.2 : G)) ∧
      ContMDiffOn ℙ 𝕀 ∞ f f.source ∧ ContMDiffOn 𝕀 ℙ ∞ f.symm f.target := by
  classical
  let a (g : G) : G := (s (π g))⁻¹ * g
  have ha (g : G) (hg : π g ∈ U) : a g ∈ H :=
    QuotientGroup.eq.mp ((hsec _ hg).trans rfl)
  let k (g : G) : H := if hg : π g ∈ U then ⟨a g, ha g hg⟩ else 1
  have hk (g : G) (hg : π g ∈ U) : (k g : G) = a g := by simp [k, hg]
  let f : Q × H → G := fun z => s z.1 * (z.2 : G)
  let j : G → Q × H := fun g => (π g, k g)
  have hf (z : Q × H) (hz : z.1 ∈ U) : π (f z) = z.1 := by
    change π (s z.1 * (z.2 : G)) = z.1
    rw [QuotientGroup.mk_mul_of_mem _ z.2.prop, hsec _ hz]
  have hleft (z : Q × H) (hz : z.1 ∈ U) : j (f z) = z := by
    refine Prod.ext (hf z hz) (Subtype.ext ?_)
    change (k (f z) : G) = z.2.val
    rw [hk _ ((hf z hz).symm ▸ hz)]
    simp [a, hf z hz, f]
  have hright (g : G) (hg : π g ∈ U) : f (j g) = g := by
    change s (π g) * (k g : G) = g
    rw [hk g hg]
    simp [a]
  have hfs : ContMDiffOn ℙ 𝕀 ∞ f (Prod.fst ⁻¹' U) := by
    exact ((hs.comp contMDiff_fst.contMDiffOn (fun _ hz => hz)).mul
      (hi.1.1.comp contMDiff_snd).contMDiffOn)
  have has : ContMDiffOn 𝕀 𝕀 ∞ a (π ⁻¹' U) :=
    ((hs.comp hp.1.contMDiffOn (fun _ hg => hg)).inv).mul contMDiffOn_id
  have hks : ContMDiffOn 𝕀 𝕃 ∞ k (π ⁻¹' U) := by
    intro g hg
    have hU : IsOpen (π ⁻¹' U) := ho.preimage hp.1.continuous
    have hka : ContMDiffAt 𝕀 𝕀 ∞ ((H.subtype : H → G) ∘ k) g := by
      apply ((has g hg).contMDiffAt (hU.mem_nhds hg)).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hg] with y hy
      exact hk y hy
    have hkc : ContinuousAt k g :=
      hi.2.isInducing.continuousAt_iff.mpr hka.continuousAt
    obtain ⟨_, b, c, hb, _, hc, _, hmap, heq⟩ :=
      immersionNormalForm (x := k g) hi.1.1 (hi.1.2 (k g))
    let : Subsingleton (EuclideanSpace ℝ (Fin (finrank ℝ K - finrank ℝ K))) := by
      rw [Nat.sub_self]
      infer_instance
    have hbk : ContMDiffAt 𝕀 𝓘(ℝ, RankCoordinates (finrank ℝ K) (finrank ℝ K - finrank ℝ K))
        ∞ (b ∘ k) g := by
      have hck := (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hc)).comp g hka
      let firstBlock : RankCoordinates (finrank ℝ K) (finrank ℝ E - finrank ℝ K) →
          RankCoordinates (finrank ℝ K) (finrank ℝ K - finrank ℝ K) := fun z => (z.1, 0)
      have hfirst : ContMDiff 𝓘(ℝ, _) 𝓘(ℝ, _) ∞ firstBlock :=
        (contDiff_fst.prodMk contDiff_const).contMDiff
      apply (hfirst.contMDiffAt.comp g hck).congr_of_eventuallyEq
      filter_upwards [hkc.preimage_mem_nhds (b.open_source.mem_nhds hb)] with y hy
      change b (k y) = firstBlock (c (H.subtype (k y)))
      rw [heq _ hy]
      exact Prod.ext rfl (Subsingleton.elim _ _)
    have hbj := (b.contMDiffOn_invFun.contMDiffAt
      (b.open_target.mem_nhds (b.map_source hb))).comp g hbk
    apply ContMDiffAt.contMDiffWithinAt
    apply hbj.congr_of_eventuallyEq
    filter_upwards [hkc.preimage_mem_nhds (b.open_source.mem_nhds hb)] with y hy
    exact (b.left_inv hy).symm
  have hjs : ContMDiffOn 𝕀 ℙ ∞ j (π ⁻¹' U) := hp.1.contMDiffOn.prodMk hks
  let e : OpenPartialHomeomorph (Q × H) G :=
    { toFun := f, invFun := j, source := Prod.fst ⁻¹' U, target := π ⁻¹' U
      map_source' := fun z hz => by change π (f z) ∈ U; rwa [hf z hz]
      map_target' := fun _ h => h
      left_inv' := hleft
      right_inv' := hright
      open_source := ho.preimage continuous_fst
      open_target := ho.preimage hp.1.continuous
      continuousOn_toFun := hfs.continuousOn
      continuousOn_invFun := hjs.continuousOn }
  exact ⟨e, rfl, rfl, fun _ => rfl, hfs, hjs⟩

private def productDensity (d : DensityFieldValue (M := Q) 𝕁)
    (u : DensityFieldValue (M := H) 𝕃) : DensityFieldValue (M := Q × H) ℙ :=
  fun z => ⟨productValues (d z.1) (u z.2), Density.product_isDensity (d z.1) (u z.2)⟩

private theorem productDensity_smooth_positive (d : DensityFieldValue (M := Q) 𝕁)
    (u : DensityFieldValue (M := H) 𝕃) (hd : SmoothFieldValue 𝕁 d) (hu : SmoothFieldValue 𝕃 u)
    (dp : PositiveFieldValue 𝕁 d) (up : PositiveFieldValue 𝕃 u) :
    SmoothFieldValue ℙ (productDensity H d u) ∧ PositiveFieldValue ℙ (productDensity H d u) := by
  classical
  let v := productDensity H d u
  let b := Module.finBasis ℝ F
  let c := Module.finBasis ℝ K
  let c₀ := Module.finBasis ℝ (F × K)
  let e := (b.prod c).indexEquiv c₀
  let c₁ := (b.prod c).reindex e
  constructor
  · intro p
    let a := coordinateAbsDet c₀ c₁ (Equiv.refl _) LinearMap.id
    have hm₁ : MapsTo Prod.fst (extChartAt ℙ p).source (extChartAt 𝕁 p.1).source :=
      fun _ hx => (extChartAt_model_prod_mem_source hx).1
    have hm₂ : MapsTo Prod.snd (extChartAt ℙ p).source (extChartAt 𝕃 p.2).source :=
      fun _ hx => (extChartAt_model_prod_mem_source hx).2
    have hsm := ((contMDiffOn_const (c := a)).mul
      (((hd p.1).comp contMDiff_fst.contMDiffOn hm₁).mul
        ((hu p.2).comp contMDiff_snd.contMDiffOn hm₂)))
    refine hsm.congr ?_
    intro x hx
    have hval : chartCoefficientValue ℙ v c₀ p x = a * chartCoefficientValue ℙ v c₁ p x := by
      simp only [chartCoefficientValue, dite_eq_left hx]
      rw [(v x).property.change (chartFrameValue ℙ c₁ hx) (chartFrameValue ℙ c₀ hx)]
      congr 1
      simp only [chartFrameValue, coordinateAbsDet_same]
      congr 2
      ext i j
      simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
    have hrc : chartCoefficientValue ℙ v c₁ p = chartCoefficientValue ℙ v (b.prod c) p :=
      chartCoefficient_reindex v (b.prod c) e p
    have hpr : chartCoefficientValue ℙ v (b.prod c) p x =
        chartCoefficientValue 𝕁 d b p.1 x.1 * chartCoefficientValue 𝕃 u c p.2 x.2 :=
      chartCoefficient_prod d u v (fun _ => rfl) b c hx
    rw [hval, hrc, hpr]
    rfl
  · intro z ι _ frame
    have hmul : 0 < (d z.1).val (Module.finBasis ℝ _) * (u z.2).val (Module.finBasis ℝ _) :=
      mul_pos (dp _ _) (up _ _)
    let base : Basis _ ℝ (TangentSpace ℙ z) :=
      (Module.finBasis ℝ (TangentSpace 𝕁 z.1)).prod
      (Module.finBasis ℝ (TangentSpace 𝕃 z.2))
    let r := base.indexEquiv frame
    have hc : 0 < coordinateAbsDet frame (base.reindex r) (Equiv.refl _) LinearMap.id :=
      lt_of_le_of_ne (abs_nonneg _)
        (fun h => (coordinateAbsDet_eq_zero_iff _ _ _).mp h.symm injective_id)
    change 0 < (v z).val frame
    rw [(v z).property.change (base.reindex r) frame, (v z).property.reindex base r]
    exact mul_pos hc (by
      change 0 < productValues (d z.1) (u z.2) base
      change 0 < productValues (d z.1) (u z.2)
        ((Module.finBasis ℝ (TangentSpace 𝕁 z.1)).prod (Module.finBasis ℝ (TangentSpace 𝕃 z.2)))
      rw [Density.product_apply]
      exact hmul)

/-- Fubini on a measurable piece of a section domain. -/
private theorem integral_sectionPiece {𝕜 : Type*} [RCLike 𝕜]
    {μG : Measure G} {μH : Measure H} {ν : Measure Q}
    [SigmaFinite μH] [SigmaFinite ν] [IsFiniteMeasureOnCompacts μG]
    (T : C_c(G, 𝕜) →ₗ[𝕜] C_c(Q, 𝕜)) (hT : IsFiberAverage μH T)
    (f : OpenPartialHomeomorph (Q × H) G) {U V : Set Q} {s : Q → G}
    (hV : MeasurableSet V) (hVU : V ⊆ U)
    (hf₁ : f.source = Prod.fst ⁻¹' U) (hf₂ : f.target = π ⁻¹' U)
    (hf₃ : ∀ z : Q × H, f z = s z.1 * (z.2 : G))
    (hs : ∀ x ∈ U, π (s x) = x) (hπ : Measurable π)
    (hm : Measure.map f ((ν.prod μH).restrict f.source) = μG.restrict f.target)
    (g : C_c(G, 𝕜)) :
    (∫ y in π ⁻¹' V, g y ∂μG) = ∫ x in V, T g x ∂ν := by
  have fπ (z : Q × H) (hz : z ∈ f.source) : π (f z) = z.1 := by
    rw [hf₁] at hz
    rw [hf₃, QuotientGroup.mk_mul_of_mem _ z.2.prop, hs _ hz]
  have hpV : MeasurableSet (Prod.fst ⁻¹' V : Set (Q × H)) := measurable_fst hV
  have hmap : Measure.map f ((ν.prod μH).restrict (Prod.fst ⁻¹' V)) =
      μG.restrict (π ⁻¹' V) := by
    have heq : (ν.prod μH).restrict (Prod.fst ⁻¹' V) =
        ((ν.prod μH).restrict f.source).restrict (f ⁻¹' (π ⁻¹' V)) := by
      rw [Measure.restrict_restrict' f.open_source.measurableSet]
      congr 1
      ext z
      constructor
      · intro hzV
        have hzS : z ∈ f.source := by rw [hf₁]; exact hVU hzV
        exact ⟨by change π (f z) ∈ V; rwa [fπ z hzS], hzS⟩
      · rintro ⟨hzV, hzS⟩
        change π (f z) ∈ V at hzV
        rwa [fπ z hzS] at hzV
    rw [heq, ← Measure.restrict_map_of_aemeasurable
      (f.continuousOn.aemeasurable f.open_source.measurableSet) (hπ hV),
      hm, Measure.restrict_restrict (hπ hV), hf₂, inter_eq_left.mpr (preimage_mono hVU)]
  have hr : (ν.prod μH).restrict (Prod.fst ⁻¹' V) = (ν.restrict V).prod μH := by
    rw [show (Prod.fst ⁻¹' V : Set (Q × H)) = V ×ˢ univ from by ext z; simp]
    exact (Measure.restrict_prod_eq_prod_univ (ν := μH) V).symm
  have ha := (f.continuousOn.mono (by rw [hf₁]; exact preimage_mono hVU)).aemeasurable
    (μ := ν.prod μH) hpV
  have hg : Integrable g (μG.restrict (π ⁻¹' V)) :=
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).restrict
  have hgf : Integrable (g ∘ f) ((ν.restrict V).prod μH) := by
    rw [← hr]
    apply Integrable.comp_aemeasurable _ ha
    rwa [hmap]
  rw [← hmap, integral_map ha (by rw [hmap]; exact hg.aestronglyMeasurable),
    hr]
  change (∫ z, ((g : G → 𝕜) ∘ f) z ∂(ν.restrict V).prod μH) = _
  rw [integral_prod _ hgf]
  apply setIntegral_congr_fun hV
  intro x hx
  have hrep : (s x : Q) = x := hs x (hVU hx)
  calc
    _ = ∫ h : H, g (s x * (h : G)) ∂μH := by
      apply integral_congr_ae
      filter_upwards with h
      rw [Function.comp_apply, hf₃]
    _ = T g x := (hT.1 g (s x)).symm.trans (congrArg (T g) hrep)

/-- The local density identity gives the integrated identity on a countable cover. -/
private theorem integral_of_sectionProducts {𝕜 : Type*} [RCLike 𝕜]
    {μG : Measure G} {μH : Measure H} {ν : Measure Q}
    [IsFiniteMeasureOnCompacts μG] [IsFiniteMeasureOnCompacts ν] [SigmaFinite μH] [SigmaFinite ν]
    (hp : SmoothSubmersion 𝕀 𝕁 π) (hi : SmoothEmbedding 𝕃 𝕀 (H.subtype : H → G))
    (dG : DensityFieldValue (M := G) 𝕀) (dQ : DensityFieldValue (M := Q) 𝕁)
    (dH : DensityFieldValue (M := H) 𝕃)
    (hGs : SmoothFieldValue 𝕀 dG) (hQs : SmoothFieldValue 𝕁 dQ) (hHs : SmoothFieldValue 𝕃 dH)
    (hGp : PositiveFieldValue 𝕀 dG) (hQp : PositiveFieldValue 𝕁 dQ) (hHp : PositiveFieldValue 𝕃 dH)
    (hGm : IsDensityMeasure dG μG) (hQm : IsDensityMeasure dQ ν) (hHm : IsDensityMeasure dH μH)
    (hprod : ∀ (U : Set Q) (s : Q → G), IsOpen U → ContMDiffOn 𝕁 𝕀 ∞ s U →
      (∀ x ∈ U, π (s x) = x) → ∀ x ∈ U, ∀ h : H,
        let f : Q × H → G := fun z => s z.1 * (z.2 : G)
        ∃ D : TangentSpace ℙ (x, h) ≃ₗ[ℝ] TangentSpace 𝕀 (f (x, h)),
          D.toLinearMap = (mfderiv ℙ 𝕀 f (x, h)).toLinearMap ∧
          ∀ {ι : Type} [Fintype ι] (b : Basis ι ℝ (TangentSpace ℙ (x, h))),
            (pullbackValue D (dG (f (x, h)))).val b = productValues (dQ x) (dH h) b)
    (T : C_c(G, 𝕜) →ₗ[𝕜] C_c(Q, 𝕜)) (hT : IsFiberAverage μH T) (g : C_c(G, 𝕜)) :
    (∫ y, g y ∂μG) = ∫ x, T g x ∂ν := by
  classical
  have hsections (x : Q) : ∃ (U : Set Q) (s : Q → G),
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝕁 𝕀 ∞ s U ∧ ∀ y ∈ U, π (s y) = y := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨U, s, ho, hx, hs, _, hsec⟩ := submersionLocalSection hp b
    exact ⟨U, s, ho, hx, hs, hsec⟩
  choose U s ho hx hs hsec using hsections
  let : Nonempty Q := ⟨π 1⟩
  obtain ⟨j, hj⟩ := isLindelof_univ.indexed_countable_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  let V := disjointed (U ∘ j)
  have hV : ∀ n, MeasurableSet (V n) := MeasurableSet.disjointed fun n => (ho (j n)).measurableSet
  have hsub (n : ℕ) : V n ⊆ U (j n) := disjointed_subset _ _
  have hcover : (⋃ n, V n) = univ := iUnion_disjointed.trans (univ_subset_iff.mp hj)
  have hcoverG : (⋃ n, π ⁻¹' V n) = univ := by rw [← preimage_iUnion, hcover, preimage_univ]
  have hdj : Pairwise (Disjoint on V) := disjoint_disjointed _
  have hdjG : Pairwise (Disjoint on fun n => π ⁻¹' V n) := fun n m h => (hdj h).preimage π
  let hπ : Measurable π := hp.1.continuous.measurable
  let d := productDensity H dQ dH
  obtain ⟨hds, hdp⟩ := productDensity_smooth_positive H dQ dH hQs hHs hQp hHp
  have hdm : IsDensityMeasure d (ν.prod μH) :=
    densityMeasure_prod dQ dH d ν μH hQs hQp hHs hHp hQm hHm (fun _ => rfl)
  have hpiece (n : ℕ) : (∫ y in π ⁻¹' V n, g y ∂μG) = ∫ x in V n, T g x ∂ν := by
    let i := j n
    obtain ⟨f, hf₁, hf₂, hf₃, hfs, hfi⟩ := exists_sectionChart H hp hi (ho i) (hs i) (hsec i)
    have hder := isInvertible_mfderiv_openDiffeomorph f hfs hfi
    have hdim : finrank ℝ (F × K) = finrank ℝ E := by
      obtain ⟨D, -, -⟩ := hprod (U i) (s i) (ho i) (hs i) (hsec i) i (hx i) 1
      exact D.finrank_eq
    have hpb (z : f.source) : pullbackDensity f f.source hder dG z = d z.1 := by
      have hz : z.1.1 ∈ U i := by
        exact Eq.mp (congrArg (fun S : Set (Q × H) => z.1 ∈ S) hf₁) z.2
      have heq : (⇑f : Q × H → G) = (fun w => s i w.1 * (w.2 : G)) := funext hf₃
      have hex : ∃ D : TangentSpace ℙ z.1 ≃ₗ[ℝ] TangentSpace 𝕀 (f z.1),
          D.toLinearMap = (mfderiv ℙ 𝕀 f z.1).toLinearMap ∧
          ∀ {ι : Type} [Fintype ι] (b : Basis ι ℝ (TangentSpace ℙ z.1)),
            (pullbackValue D (dG (f z.1))).val b = productValues (dQ z.1.1) (dH z.1.2) b := by
        rw [heq]
        exact hprod (U i) (s i) (ho i) (hs i) (hsec i) z.1.1 hz z.1.2
      obtain ⟨D, hD, hform⟩ := hex
      have hL : (hder z.1 z.2).choose.toLinearEquiv = D := by
        ext v
        exact (DFunLike.congr_fun (hder z.1 z.2).choose_spec v).trans
          ((DFunLike.congr_fun hD v).symm)
      apply Subtype.ext
      funext ι hι b
      change (pullbackValue (hder z.1 z.2).choose.toLinearEquiv (dG (f z.1))).val b = _
      rw [hL]
      exact hform b
    have hm := densityMeasure_preserving hdim f hder d dG (ν.prod μH) μG
      hfs hfi hds hGs hdp hGp hdm hGm hpb
    exact integral_sectionPiece H T hT f (hV n) (hsub n)
      hf₁ hf₂ hf₃ (hsec i) hπ hm g
  have hGint : IntegrableOn g (⋃ n, π ⁻¹' V n) μG :=
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).integrableOn
  have hQint : IntegrableOn (T g) (⋃ n, V n) ν :=
    ((T g).continuous.integrable_of_hasCompactSupport (T g).hasCompactSupport).integrableOn
  have hG := integral_iUnion (fun n => hπ (hV n)) hdjG hGint
  have hQ := integral_iUnion hV hdj hQint
  rw [hcoverG, Measure.restrict_univ] at hG
  rw [hcover, Measure.restrict_univ] at hQ
  rw [hG, hQ]
  exact tsum_congr hpiece

end Coset

theorem weilIntegration : weilIntegrationType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, sc, A, B, _, _, cQ, cH, mQ, mH, lH, hp, hi, hs, e, ρ, S,
    _, _, _, _, hlocal⟩ := GeoEleven.WeilLocalProduct.localProduct (E := E) H hH
  let := t
  let := sc
  let := cQ
  let := cH
  let := mQ
  let := mH
  let := lH
  let := hH
  let : SecondCountableTopology H := hi.2.secondCountableTopology
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : LocallyCompactSpace (G ⧸ H) := ChartedSpace.locallyCompactSpace B (G ⧸ H)
  refine ⟨A, B, cH, cQ, mH, lH, mQ, hi, hp, hs, ?_⟩
  intro μG μH hG hHaar
  let : μG.IsHaarMeasure := (HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μG).mp hG
  let : μH.IsHaarMeasure := (HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μH).mp hHaar
  obtain ⟨T, TC, hT, hTC, _, _⟩ := WeilTest.existsWeilTest H μH hH
  dsimp only
  have exists_density (hmod : ∀ h : H, modularFunction_value μG (h : G) =
      modularFunction_value μH h) :
      ∃ (ν : Measure (G ⧸ H)) (d : DensityFieldValue (M := G ⧸ H) 𝓘(ℝ, B)),
        ν ≠ 0 ∧ IsInvariantRadon ν ∧ SmoothFieldValue 𝓘(ℝ, B) d ∧
        PositiveFieldValue 𝓘(ℝ, B) d ∧ IsDensityMeasure d ν ∧
        (∀ f : C_c(G, ℝ), (∫ g, f g ∂μG) = ∫ x, T f x ∂ν) ∧
        (∀ f : C_c(G, ℂ), (∫ g, f g ∂μG) = ∫ x, TC f x ∂ν) := by
    obtain ⟨_, uG, uH, d, hpG, hpH, hmG, hmH, hds, hdi, hdp, _, hp'⟩ :=
      hlocal μG μH hG hHaar hmod
    obtain ⟨ν, hν, -⟩ := existsUnique_densityMeasure d hds hdp
    obtain ⟨hνne, hνinv⟩ := invariantRadon_of_density H hs d hds hdp hdi ν hν
    let : ν.Regular := (D11.Ch18.isRadon_iff_regular ν).mp hνinv.1
    obtain ⟨hGs, hGp⟩ := HaarDensity.leftDensity_smooth_positive uG hpG
    obtain ⟨hHs, hHp⟩ := HaarDensity.leftDensity_smooth_positive uH hpH
    have integrate {𝕜 : Type} [RCLike 𝕜]
        (T₀ : C_c(G, 𝕜) →ₗ[𝕜] C_c(G ⧸ H, 𝕜)) (hT₀ : IsFiberAverage μH T₀)
        (f : C_c(G, 𝕜)) : (∫ g, f g ∂μG) = ∫ x, T₀ f x ∂ν := by
      refine integral_of_sectionProducts H hp hi _ d _ hGs hds hHs hGp hdp hHp hmG hν hmH
        ?_ T₀ hT₀ f
      intro U s ho hsm hsec x hx h
      obtain ⟨D, hD, _, _, hform⟩ := hp' U s ho hsm hsec x hx h
      exact ⟨D, hD, @hform⟩
    exact ⟨ν, d, hνne, hνinv, hds, hdp, hν, integrate T hT, integrate TC hTC⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ν, hn, hv⟩
    exact WeilNecessity.modular_eq_of_invariantRadon H hH μG μH hG hHaar ν hn hv
  · intro hmod
    obtain ⟨ν, _, hn, hv, _⟩ := exists_density hmod
    exact ⟨ν, hn, hv⟩
  · intro hmod
    obtain ⟨ν, d, hn, hv, hds, hdp, hdm, hReal, hComplex⟩ := exists_density hmod
    refine ⟨ν, ⟨hn, hv⟩, ⟨d, hds, hdp, hdm⟩, ⟨T, TC, hT, hTC, hReal, hComplex⟩,
      ?_, ?_⟩
    · rintro η ⟨hηne, hη⟩
      obtain ⟨a, ha, rfl⟩ := WeilNecessity.invariantRadon_unique H hH ν η hn hv hηne hη
      exact ⟨smoothPositive_smul hds hdp hdm ha, a, ha, rfl⟩
    · rintro η ⟨_, hη⟩ ⟨T', _, hT', _, hReal', _⟩
      refine WeilNecessity.eq_of_equalLifts H hH μH hHaar T hT η ν hη.1 hv.1 fun f => ?_
      have heq : T f = T' f := by
        ext x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        exact (hT.1 f g).trans (hT'.1 f g).symm
      exact (congrArg (fun φ : C_c(G ⧸ H, ℝ) => ∫ x, φ x ∂η) heq).trans
        ((hReal' f).symm.trans (hReal f))

end
end GeoEleven.C06.WeilIntegration
