import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompatibleParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases

namespace Geo06.CompatibleParametrizations

open Set Function Filter Topology TopologicalSpace
open _root_.SmoothManifolds.ModelData (ModelSpace)
open Specs.Geo06.SmoothAtlases
open scoped ENat

open Specs.Geo06.CompatibleParametrizations

variable {n : ℕ} {ι : Type*} {M : Type*} (p : ParametrizationCover n ι M)

private theorem param_transition (i j : ι) (x : overlap p i j) :
    p.param j (transition p i j x) = p.param i x :=
  Equiv.apply_ofInjective_symm _ _

private theorem continuous_transition (hs : HasSmoothOverlaps p) (i j : ι) :
    Continuous (transition p i j) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun y : overlap p i j => (transition p i j y).val.val)
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U, hU, hxU, g, hg, heq⟩ := hs i j x
  have hin : Continuous (fun y : overlap p i j => y.val.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hgAt : ContinuousAt g x.val.val.val := hg.continuousOn.continuousAt (hU.mem_nhds hxU)
  have hcomp : ContinuousAt (fun y : overlap p i j => g y.val.val.val) x :=
    hgAt.comp (f := fun y : overlap p i j => y.val.val.val) (hin.continuousAt (x := x))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(hin.continuousAt (x := x)).preimage_mem_nhds (hU.mem_nhds hxU)] with y hy
  exact (heq y hy).symm

private theorem preimage_param_image (i j : ι) (V : Set (p.domain j)) :
    p.param i ⁻¹' (p.param j '' V) =
      Subtype.val '' (transition p i j ⁻¹' V) := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    let z : overlap p i j := ⟨x, ⟨y, hyx⟩⟩
    refine ⟨z, ?_, rfl⟩
    have h : transition p i j z = y :=
      p.injective j ((param_transition p i j z).trans hyx.symm)
    change transition p i j z ∈ V
    rwa [h]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨transition p i j y, hy, param_transition p i j y⟩

private theorem continuous_param (ho : HasOpenOverlaps p) (hs : HasSmoothOverlaps p)
    (i : ι) :
    @Continuous (p.domain i) M _ (parametrizationTopology p) (p.param i) := by
  let : TopologicalSpace M := parametrizationTopology p
  change Continuous (p.param i)
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨j, V, hV, rfl⟩
  rw [preimage_param_image p]
  exact (ho i j).isOpenEmbedding_subtypeVal.isOpenMap _
    (hV.preimage (continuous_transition p hs i j))

private theorem isOpen_param_image (i : ι) (V : Set (p.domain i)) (hV : IsOpen V) :
    @IsOpen M (parametrizationTopology p) (p.param i '' V) :=
  GenerateOpen.basic _ ⟨i, V, hV, rfl⟩

private theorem param_openEmbedding (ho : HasOpenOverlaps p) (hs : HasSmoothOverlaps p)
    (i : ι) :
    letI : TopologicalSpace M := parametrizationTopology p
    IsOpenEmbedding (p.param i) := by
  let : TopologicalSpace M := parametrizationTopology p
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_param p ho hs i) (p.injective i) (isOpen_param_image p i)

theorem isTopologicalBasis_parametrizationBasis.{u, v} :
    isTopologicalBasis_parametrizationBasisType.{u, v} := by
  intro n ι M p ho hs
  let : TopologicalSpace M := parametrizationTopology p
  change IsTopologicalBasis (parametrizationBasis p)
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨i, V, hV, rfl⟩ _ ⟨j, W, hW, rfl⟩ x hx
    have hopen := (isOpen_param_image p j W hW).preimage (continuous_param p ho hs i)
    refine ⟨p.param i '' (V ∩ p.param i ⁻¹' (p.param j '' W)),
      ⟨i, _, hV.inter hopen, rfl⟩, ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hx.1
      exact ⟨y, ⟨hy, hx.2⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
  · apply sUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨i, y, rfl⟩ := p.cover x
    exact ⟨p.param i '' univ, ⟨i, univ, isOpen_univ, rfl⟩, ⟨y, mem_univ _, rfl⟩⟩

theorem isOpen_parametrizationTopology_iff.{u, v} :
    isOpen_parametrizationTopology_iffType.{u, v} := by
  intro n ι M p ho hs U
  let : TopologicalSpace M := parametrizationTopology p
  constructor
  · exact fun h i => h.preimage (continuous_param p ho hs i)
  · intro h
    have heq : U = ⋃ i, p.param i '' (p.param i ⁻¹' U) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, y, rfl⟩ := p.cover x
        exact mem_iUnion.mpr ⟨i, y, hx, rfl⟩
      · intro hx
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
        exact hy
    rw [heq]
    exact isOpen_iUnion fun i => isOpen_param_image p i _ (h i)

theorem parametrization_homeomorph.{u, v} :
    parametrization_homeomorphType.{u, v} := by
  intro n ι M p ho hs
  let : TopologicalSpace M := parametrizationTopology p
  intro i
  let he := param_openEmbedding p ho hs i
  exact ⟨he.isOpen_range, he.isEmbedding.toHomeomorph, fun _ => rfl⟩

theorem secondCountable_parametrizationTopology.{u, v} :
    secondCountable_parametrizationTopologyType.{u, v} := by
  intro n ι M p ho hs hcover
  let : TopologicalSpace M := parametrizationTopology p
  obtain ⟨B, hB, hcover⟩ := hcover
  have := hB.to_subtype
  have (i : B) : SecondCountableTopology (range (p.param i.val)) :=
    (param_openEmbedding p ho hs i.val).isEmbedding.toHomeomorph.symm.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := fun i : B => range (p.param i.val))
    (fun i => (param_openEmbedding p ho hs i.val).isOpen_range)
  apply iUnion_eq_univ_iff.mpr
  intro x
  obtain ⟨i, hi, hx⟩ := hcover x
  exact ⟨⟨i, hi⟩, hx⟩


private def allParams (x : Σ i, p.domain i) : M := p.param x.1 x.2

private theorem allParams_surjective : Surjective (allParams p) := by
  intro x
  obtain ⟨i, a, ha⟩ := p.cover x
  exact ⟨⟨i, a⟩, ha⟩

/-- Values outside the chart source are supplied by the cover. In particular,
no default point or nonemptiness assumption is needed for an empty cover. -/
private noncomputable def coreChart (i : ι) : PartialEquiv M (Σ j, p.domain j) := by
  classical
  exact
    { toFun := fun x =>
        if hx : x ∈ range (p.param i) then
          ⟨i, (Equiv.ofInjective _ (p.injective i)).symm ⟨x, hx⟩⟩
        else Classical.choose (allParams_surjective p x)
      invFun := allParams p
      source := range (p.param i)
      target := range ((@Sigma.mk ι (fun j => ↥(p.domain j)) i))
      map_source' := fun x hx => by rw [dite_eq_left hx]; exact mem_range_self _
      map_target' := by rintro _ ⟨a, rfl⟩; exact mem_range_self a
      left_inv' := fun x hx => by
        rw [dite_eq_left hx]
        exact Equiv.apply_ofInjective_symm _ _
      right_inv' := by
        rintro _ ⟨a, rfl⟩
        have ha : allParams p ⟨i, a⟩ ∈ range (p.param i) := mem_range_self a
        rw [dite_eq_left ha]
        congr 1
        exact Equiv.ofInjective_symm_apply _ _ }

private theorem coreChart_apply_of_mem (i : ι) {x : M} (hx : x ∈ range (p.param i)) :
    coreChart p i x = ⟨i, (Equiv.ofInjective _ (p.injective i)).symm ⟨x, hx⟩⟩ := by
  classical
  exact dite_eq_left hx

private theorem coreChart_overlap (i j : ι) :
    ((coreChart p i).symm.trans (coreChart p j)).source = (@Sigma.mk ι (fun j => ↥(p.domain j)) i) '' overlap p i j := by
  rw [PartialEquiv.trans_source]
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x, hx⟩

private theorem coreChart_continuousOn (hs : HasSmoothOverlaps p) (i j : ι) :
    ContinuousOn ((coreChart p i).symm.trans (coreChart p j))
      ((coreChart p i).symm.trans (coreChart p j)).source := by
  rw [coreChart_overlap p i j, IsOpenEmbedding.sigmaMk.isEmbedding.isInducing.continuousOn_image_iff,
    continuousOn_iff_continuous_domRestrict]
  have heq : (overlap p i j).domRestrict
      (((coreChart p i).symm.trans (coreChart p j)) ∘ (@Sigma.mk ι (fun j => ↥(p.domain j)) i)) =
      (@Sigma.mk ι (fun k => ↥(p.domain k)) j) ∘ transition p i j := by
    funext x
    change coreChart p j (p.param i x.val) = _
    exact coreChart_apply_of_mem p j x.property
  rw [heq]
  exact continuous_sigmaMk.comp (continuous_transition p hs i j)

private noncomputable def coreOfCover (ho : HasOpenOverlaps p) (hs : HasSmoothOverlaps p) :
    ChartedSpaceCore (Σ i, p.domain i) M where
  atlas := range (coreChart p)
  chartAt x := coreChart p (Classical.choose (p.cover x))
  mem_chart_source x := Classical.choose_spec (p.cover x)
  chart_mem_atlas _ := mem_range_self _
  open_source := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rw [coreChart_overlap p i j]
    exact isOpenMap_sigmaMk _ (ho i j)
  continuousOn_toFun := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact coreChart_continuousOn p hs i j

private theorem coreChart_basic (i : ι) (U : Set (Σ j, p.domain j)) :
    coreChart p i ⁻¹' U ∩ (coreChart p i).source = p.param i '' ((@Sigma.mk ι (fun j => ↥(p.domain j)) i) ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨hxU, y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    have heq : coreChart p i (p.param i y) = ⟨i, y⟩ := by
      rw [coreChart_apply_of_mem p i (mem_range_self y), Equiv.ofInjective_symm_apply]
    change coreChart p i (p.param i y) ∈ U at hxU
    rwa [heq] at hxU
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, mem_range_self y⟩
    change coreChart p i (p.param i y) ∈ U
    rwa [coreChart_apply_of_mem p i (mem_range_self y), Equiv.ofInjective_symm_apply]

theorem parametrizationAtlasOfCover.{u, v} :
    parametrizationAtlasOfCoverType.{u, v} := by
  intro n ι M p ho hs
  let C := coreOfCover p ho hs
  refine ⟨C, ?_, coreChart p, rfl, fun i => ⟨rfl, rfl, fun _ => rfl⟩⟩
  apply le_antisymm
  · apply le_generateFrom
    rintro _ ⟨i, V, hV, rfl⟩
    let U := (@Sigma.mk ι (fun j => ↥(p.domain j)) i) '' V
    have hU : IsOpen U := isOpenMap_sigmaMk _ hV
    have heq : coreChart p i ⁻¹' U ∩ (coreChart p i).source = p.param i '' V := by
      rw [coreChart_basic p, preimage_image_eq _ sigma_mk_injective]
    rw [← heq]
    apply GenerateOpen.basic
    simp only [mem_iUnion, mem_singleton_iff, exists_prop]
    exact ⟨coreChart p i, mem_range_self i, U, hU, rfl⟩
  · apply le_generateFrom
    intro Z hZ
    simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hZ
    obtain ⟨_, ⟨i, rfl⟩, U, hU, rfl⟩ := hZ
    rw [coreChart_basic p]
    exact isOpen_param_image p i _ (hU.preimage continuous_sigmaMk)


private theorem exists_parametrizationChart (ho : HasOpenOverlaps p) (hs : HasSmoothOverlaps p)
    (i : ι) [Nonempty (p.domain i)] :
    letI : TopologicalSpace M := parametrizationTopology p
    ∃ c : OpenPartialHomeomorph M (ModelSpace n (p.kind i)),
      c.source = range (p.param i) ∧ c.target = p.domain i ∧
        ∀ x : p.domain i, c.symm x.val = p.param i x := by
  let : TopologicalSpace M := parametrizationTopology p
  let ha := param_openEmbedding p ho hs i
  let hb := (p.open_domain i).isOpenEmbedding_subtypeVal
  let a := ha.toOpenPartialHomeomorph (p.param i)
  let b := hb.toOpenPartialHomeomorph (Subtype.val : p.domain i → ModelSpace n (p.kind i))
  have hsa : a.source = univ := ha.toOpenPartialHomeomorph_source _
  have hta : a.target = range (p.param i) := ha.toOpenPartialHomeomorph_target _
  have hsb : b.source = univ := hb.toOpenPartialHomeomorph_source _
  have htb : b.target = p.domain i := by
    rw [show b.target = range (Subtype.val : p.domain i → ModelSpace n (p.kind i)) from
      hb.toOpenPartialHomeomorph_target _, Subtype.range_val]
  refine ⟨a.symm.trans b, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hta, hsb,
      preimage_univ, inter_univ]
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hsa, htb,
      preimage_univ, inter_univ]
  · intro x
    change a (b.symm x.val) = _
    rw [show b.symm x.val = x from hb.toOpenPartialHomeomorph_left_inv _]
    exact congr_fun (ha.toOpenPartialHomeomorph_apply _) x

private theorem parametrizationCharts_cover (ho : HasOpenOverlaps p) (hs : HasSmoothOverlaps p) :
    letI : TopologicalSpace M := parametrizationTopology p
    IsMixedAtlasValue (parametrizationCharts p) := by
  let : TopologicalSpace M := parametrizationTopology p
  intro x
  obtain ⟨i, a, rfl⟩ := p.cover x
  have : Nonempty (p.domain i) := ⟨a⟩
  obtain ⟨c, hsource, htarget, hinv⟩ := exists_parametrizationChart p ho hs i
  refine ⟨⟨p.kind i, c⟩, mem_iUnion.mpr ⟨i, c, ⟨hsource, htarget, hinv⟩, rfl⟩, ?_⟩
  rw [hsource]
  exact mem_range_self a

private theorem chart_transition_smooth [TopologicalSpace M]
    (hs : HasSmoothOverlaps p) (i j : ι)
    (c : OpenPartialHomeomorph M (ModelSpace n (p.kind i)))
    (d : OpenPartialHomeomorph M (ModelSpace n (p.kind j)))
    (hct : c.target = p.domain i) (hds : d.source = range (p.param j))
    (hdt : d.target = p.domain j)
    (hci : ∀ x : p.domain i, c.symm x.val = p.param i x)
    (hdi : ∀ x : p.domain j, d.symm x.val = p.param j x) :
    _root_.SmoothManifolds.ModelData.ModelMapContDiffOn (⊤ : ℕ∞) (c.symm.trans d).source
      (fun x => (c.symm.trans d) x.val) := by
  let e := c.symm.trans d
  let lift (z : e.source) : overlap p i j := by
    have hz : z.val ∈ c.target ∧ c.symm z.val ∈ d.source := z.property
    let a : p.domain i := ⟨z.val, hct ▸ hz.1⟩
    refine ⟨a, ?_⟩
    change p.param i a ∈ range (p.param j)
    rw [← hci a, ← hds]
    exact hz.2
  have happly (z : e.source) : (transition p i j (lift z)).val = e z.val := by
    let b := transition p i j (lift z)
    have hbt : b.val ∈ d.target := hdt.symm ▸ b.property
    calc
      b.val = d (d.symm b.val) := (d.right_inv hbt).symm
      _ = d (p.param j b) := congrArg d (hdi b)
      _ = d (p.param i (lift z).val) := congrArg d (param_transition p i j (lift z))
      _ = d (c.symm z.val) := congrArg d (hci (lift z).val).symm
      _ = e z.val := rfl
  intro z
  obtain ⟨U, hU, hz, g, hg, hEq⟩ := hs i j (lift z)
  refine ⟨U, hU, hz, g, hg, fun y hy => ?_⟩
  exact (hEq (lift y) hy).trans
    (congrArg (fun w : ModelSpace n (p.kind j) => w.val) (happly y))

private theorem parametrizationCharts_isMixedContDiffAtlas
    (ho : HasOpenOverlaps p) (hs : HasSmoothOverlaps p) :
    letI : TopologicalSpace M := parametrizationTopology p
    IsMixedContDiffAtlasValue (⊤ : ℕ∞) (parametrizationCharts p) := by
  let : TopologicalSpace M := parametrizationTopology p
  refine ⟨parametrizationCharts_cover p ho hs, ?_⟩
  intro c hc d hd
  obtain ⟨i, c, ⟨hcs, hct, hci⟩, rfl⟩ := mem_iUnion.mp hc
  obtain ⟨j, d, ⟨hds, hdt, hdi⟩, rfl⟩ := mem_iUnion.mp hd
  constructor
  · exact chart_transition_smooth p hs i j c d hct hds hdt hci hdi
  · exact chart_transition_smooth p hs j i d c hdt hcs hct hdi hci

theorem exists_smoothManifold_from_parametrizations.{u, v} :
    exists_smoothManifold_from_parametrizationsType.{u, v} := by
  intro n ι M p ho hs
  let : TopologicalSpace M := parametrizationTopology p
  intro hHaus hSecond
  have hAtlas := parametrizationCharts_isMixedContDiffAtlas p ho hs
  have hMaximal := Geo06.SmoothAtlases.mixedMaximalExtension_isMaximal hAtlas
  exact ⟨hAtlas, ⟨⟨hHaus, hSecond, ⟨_, hMaximal⟩⟩, rfl⟩⟩

abbrev ParametrizationCover.{u, v} : ParametrizationCoverType.{u, v} :=
  Specs.Geo06.CompatibleParametrizations.ParametrizationCover

def parametrizationBasis.{u, v} : parametrizationBasisType.{u, v} :=
  @Specs.Geo06.CompatibleParametrizations.parametrizationBasis

def parametrizationTopology.{u, v} : parametrizationTopologyType.{u, v} :=
  @Specs.Geo06.CompatibleParametrizations.parametrizationTopology

def parametrizationCharts.{u, v} : parametrizationChartsType.{u, v} :=
  @Specs.Geo06.CompatibleParametrizations.parametrizationCharts

end Geo06.CompatibleParametrizations
