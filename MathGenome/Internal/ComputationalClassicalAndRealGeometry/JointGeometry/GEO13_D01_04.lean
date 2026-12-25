import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LocalizeModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A01
import Batteries.Tactic.OpenPrivate

open Set Function Filter MvPolynomial
open JointGeometry.Nash
open Specs.JointGeometry.RealAffine Specs.JointGeometry.LabeledUnion
open scoped Topology

namespace JointGeometry.GEO13_D01_04

noncomputable section

open private LocallyAnalyticExtension
  IsAnalyticMap.localExtension
  analyticMap_of_localExtension
  JointGeometry.Nash.AnalyticGraphChart.lift JointGeometry.Nash.AnalyticGraphChart.project
  JointGeometry.Nash.AnalyticGraphChart.lift_analytic JointGeometry.Nash.AnalyticGraphChart.project_lift
  JointGeometry.Nash.AnalyticGraphChart.lift_project
  embedded_inter_open
  graphSet graphSet_iff
  semialgebraic_range
  semialgebraic_graph_inverse
  semialgebraic_linear_preimage
  semialgebraic_inter coordinates_unsplit
  firstBlock secondBlock
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
open private finite_components
  semialgebraic_finite_union from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_02
open private nashLocus regularOfSystem from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LabeledUnion
open private polynomialMap_hasFDerivAt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
open private continuous_of_extension from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LocalizeModel

private abbrev split (n m : ℕ) :
    Euclidean (n + m) ≃L[ℝ] (Euclidean n × Euclidean m) := EuclideanSpace.finAddEquivProd

private theorem semi_iUnion {n : ℕ} {ι : Type} [Finite ι] (A : ι → Set (Euclidean n))
    (hA : ∀ i, IsSemialgebraic (A i)) : IsSemialgebraic (⋃ i, A i) := by
  unfold IsSemialgebraic
  rw [image_iUnion]
  exact semialgebraic_finite_union _ hA

private theorem continuous_analyticMap {n m : ℕ} {A : Set (Euclidean n)}
    {B : Set (Euclidean m)} {f : A → B} (hf : IsAnalyticMap f) : Continuous f :=
  (continuous_of_extension (IsAnalyticMap.localExtension hf)).subtype_mk _

private theorem tuple_graph {n r : ℕ} {M : Set (Euclidean n)}
    (f : Fin r → M → ℝ) (hf : ∀ i, IsNashFunction (f i)) (hM : IsSemialgebraic M) :
    IsSemialgebraic (graphSet (N := univ)
      (fun x => ⟨(coordinates r).symm (fun i => f i x), mem_univ _⟩)) := by
  let L (i : Fin r) : Euclidean (n + r) →L[ℝ] Euclidean (n + 1) :=
    (split n 1).symm.toContinuousLinearMap.comp
      ((firstBlock n r).prod
        (lineCoordinates.toContinuousLinearMap.comp
          (((ContinuousLinearMap.proj i).comp (coordinates r).toContinuousLinearMap).comp
            (secondBlock n r))))
  have hsets : graphSet (N := univ)
      (fun x : M => ⟨(coordinates r).symm (fun i => f i x), mem_univ _⟩) =
      (firstBlock n r) ⁻¹' M ∩ ⋂ i, L i ⁻¹' graphSet (N := univ)
        (fun x : M => ⟨lineCoordinates (f i x), mem_univ _⟩) := by
    ext z
    simp only [graphSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    have hL (i : Fin r) : split n 1 (L i z) =
        ((split n r z).1, lineCoordinates (coordinates r (split n r z).2 i)) :=
      (split n 1).apply_symm_apply _
    simp only [hL, lineCoordinates.injective.eq_iff]
    constructor
    · rintro ⟨x, hx, he⟩
      refine ⟨show (split n r z).1 ∈ M from hx ▸ x.property, fun i => ⟨x, hx, ?_⟩⟩
      rw [← he, ContinuousLinearEquiv.apply_symm_apply]
    · rintro ⟨hx, hi⟩
      refine ⟨⟨_, hx⟩, rfl, (coordinates r).injective ?_⟩
      rw [ContinuousLinearEquiv.apply_symm_apply]
      funext i
      obtain ⟨x, he, hv⟩ := hi i
      exact (congrArg (f i) (Subtype.ext he).symm).trans hv
  rw [hsets]
  apply semialgebraic_inter (semialgebraic_linear_preimage hM _)
  unfold IsSemialgebraic
  rw [Set.image_iInter (coordinates (n + r)).bijective]
  exact (GEO13_C01_06.semialgebraic_finiteBoolean (RingHom.id ℝ)
    (fun i => coordinates (n+r) '' (L i ⁻¹' graphSet (N := univ)
      (fun x : M => ⟨lineCoordinates (f i x), mem_univ _⟩)))
    (fun i => semialgebraic_linear_preimage ((graphSet_iff _).mpr (hf i).2.2.2) _)).1

private theorem tuple_extension {n r : ℕ} {M : Set (Euclidean n)}
    (f : Fin r → M → ℝ) (hf : ∀ i, IsNashFunction (f i)) :
    LocallyAnalyticExtension (M := M) (N := univ)
      (fun x => ⟨(coordinates r).symm (fun i => f i x), mem_univ _⟩) := by
  intro x
  have h (i : Fin r) := IsAnalyticMap.localExtension (hf i).2.2.1 x
  dsimp only [LocallyAnalyticExtension] at h
  choose U F hU hx hF hEq using h
  refine ⟨⋂ i, U i, fun y => (coordinates r).symm (fun i => lineCoordinates.symm (F i y)),
    isOpen_iInter_of_finite hU, mem_iInter.mpr hx, ?_, ?_⟩
  · intro y hy
    refine ((coordinates r).symm.analyticAt _).comp (AnalyticAt.pi fun i => ?_)
    exact (lineCoordinates.symm.analyticAt _).comp (hF i y (mem_iInter.mp hy i))
  · intro y hy
    apply congrArg (coordinates r).symm
    funext i
    rw [hEq i y (mem_iInter.mp hy i), ContinuousLinearEquiv.symm_apply_apply]

private theorem graph_closed {n r : ℕ} {M : Set (Euclidean n)} {f : M → Euclidean r}
    (hf : Continuous f) {h : M → ℝ} (hh : HasCompactPreimages h) (j : Fin r)
    (he : ∀ x, coordinates r (f x) j = h x) :
    IsClosed (range (fun x : M => (split n r).symm (x.val, f x))) := by
  let G (x : M) := (split n r).symm (x.val, f x)
  let H (z : Euclidean (n + r)) := coordinates r (split n r z).2 j
  have hG : Continuous G := (split n r).symm.continuous.comp (continuous_subtype_val.prodMk hf)
  have hH : Continuous H := (continuous_apply j).comp
    ((coordinates r).continuous.comp (continuous_snd.comp (split n r).continuous))
  have hHG (x : M) : H (G x) = h x := by
    simpa [G, H] using he x
  apply isClosed_iff_forall_filter.mpr
  intro z l hl hmem hlim
  have := hl
  have ht : Tendsto id l (𝓝 z) := by simpa only [Tendsto, Filter.map_id] using hlim
  let K := H ⁻¹' Ioo (H z - 1) (H z + 1)
  have hz : z ∈ K := ⟨by linarith, by linarith⟩
  have hK : IsOpen K := isOpen_Ioo.preimage hH
  -- Near a putative limit, the graph lies in the image of a compact sublevel band.
  have hcompact := (hh (Icc (H z - 1) (H z + 1)) isCompact_Icc).image hG
  have hmem' : ∀ᶠ a in l, a ∈ G '' (h ⁻¹' Icc (H z - 1) (H z + 1)) := by
    filter_upwards [le_principal_iff.mp hmem, ht.eventually (hK.mem_nhds hz)] with a ha haK
    obtain ⟨x, rfl⟩ := ha
    exact ⟨x, by simpa only [mem_preimage, hHG] using
      (Ioo_subset_Icc_self haK : H (G x) ∈ Icc _ _), rfl⟩
  exact image_subset_range _ _ (hcompact.isClosed.mem_of_tendsto ht hmem')

private def graphChart {n m d k : ℕ} {M : Set (Euclidean n)}
    {f : M → (univ : Set (Euclidean m))} (c : AnalyticGraphChart M d k)
    {O : Set (Euclidean n)} (hO : IsOpen O) (F : Euclidean n → Euclidean m)
    (hF : AnalyticOnNhd ℝ F O) (he : ∀ x : M, x.val ∈ O → F x.val = (f x).val) :
    AnalyticGraphChart (graphSet f) d (k + m) where
  split := (split n m).trans ((c.split.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr (split k m).symm)))
  ambient := firstBlock n m ⁻¹' (c.ambient ∩ O)
  isOpen_ambient := (c.isOpen_ambient.inter hO).preimage (firstBlock n m).continuous
  base := c.base ∩ c.lift ⁻¹' O
  isOpen_base := c.lift_analytic.continuousOn.isOpen_inter_preimage c.isOpen_base hO
  height := fun a => (split k m).symm (c.height a, F (c.lift a))
  analytic_height := fun a ha => ((split k m).symm.analyticAt _).comp
    ((c.analytic_height a ha.1).prod ((hF _ ha.2).comp (c.lift_analytic a ha.1)))
  eq_graph := by
    have hsplit (a : Euclidean d) (w : Euclidean (k + m)) :
        ((split n m).trans ((c.split.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
          ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
            ((ContinuousLinearEquiv.refl ℝ _).prodCongr (split k m).symm)))).symm (a, w) =
        (split n m).symm (c.split.symm (a, (split k m w).1), (split k m w).2) := rfl
    ext z
    simp only [hsplit, ContinuousLinearEquiv.apply_symm_apply, mem_image, mem_inter_iff]
    change (z ∈ graphSet f ∧ (split n m z).1 ∈ c.ambient ∩ O) ↔
      ∃ a ∈ c.base ∩ c.lift ⁻¹' O, (split n m).symm (c.lift a, F (c.lift a)) = z
    have rhs (a : Euclidean d) :
        (split n m).symm (c.lift a, F (c.lift a)) = z ↔
        c.lift a = (split n m z).1 ∧ F (c.lift a) = (split n m z).2 := by
      rw [(split n m).symm_apply_eq]
      exact Prod.ext_iff
    simp only [rhs]
    constructor
    · rintro ⟨⟨x, hx, hfx⟩, hc, ho⟩
      have hx' : x.val ∈ M ∩ c.ambient := ⟨x.property, hx.symm ▸ hc⟩
      refine ⟨c.project x.val, ⟨c.fst_mem_base hx'.2, ?_⟩, ?_, ?_⟩
      · change c.lift (c.project x.val) ∈ O
        rwa [c.lift_project hx', hx]
      · rw [c.lift_project hx', hx]
      · rw [c.lift_project hx', he x (hx.symm ▸ ho), hfx]
    · rintro ⟨a, ⟨ha, ho⟩, hx, hfx⟩
      let x := c.param ⟨a, ha⟩
      exact ⟨⟨x, hx, (he x ho).symm.trans hfx⟩, hx ▸ c.param_mem_ambient ⟨a, ha⟩, hx ▸ ho⟩

private theorem graph_embedded {n m : ℕ} {M : Set (Euclidean n)}
    {f : M → (univ : Set (Euclidean m))} (hM : IsEmbeddedAnalyticManifold M)
    (hf : LocallyAnalyticExtension f) : IsEmbeddedAnalyticManifold (graphSet f) := by
  intro z
  obtain ⟨x, hx, _⟩ := z.property
  obtain ⟨d, k, c, hc⟩ := hM x
  obtain ⟨O, F, hO, ho, hF, he⟩ := hf x
  refine ⟨d, k + m, graphChart c hO F hF he, ?_⟩
  change (split n m z.val).1 ∈ c.ambient ∩ O
  exact hx ▸ ⟨hc, ho⟩

private theorem chart_dim_le {n d e k l : ℕ} {M : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) (b : AnalyticGraphChart M e l)
    (x : M) (hc : x.val ∈ c.ambient) (hb : x.val ∈ b.ambient) : d ≤ e := by
  -- The chart transition and its inverse compose to the identity near the base point.
  let a := c.project x.val
  let F := b.project ∘ c.lift
  let G := c.project ∘ b.lift
  have ha : a ∈ c.base := c.fst_mem_base hc
  have hca : c.lift a = x.val := c.lift_project ⟨x.property, hc⟩
  have hf : AnalyticAt ℝ F a := (b.project.analyticAt _).comp (c.lift_analytic _ ha)
  have hg : AnalyticAt ℝ G (F a) := (c.project.analyticAt _).comp
    (b.lift_analytic _ (by change b.project (c.lift a) ∈ b.base; rw [hca]; exact b.fst_mem_base hb))
  have hid : id =ᶠ[𝓝 a] G ∘ F := by
    have hn : ∀ᶠ y in 𝓝 a, c.lift y ∈ b.ambient :=
      (c.lift_analytic _ ha).continuousAt.eventually (b.isOpen_ambient.mem_nhds (hca ▸ hb))
    filter_upwards [c.isOpen_base.mem_nhds ha, hn] with y hy hby
    change y = c.project (b.lift (b.project (c.lift y)))
    have hm : c.lift y ∈ M := (c.param ⟨y, hy⟩).property
    rw [b.lift_project ⟨hm, hby⟩, c.project_lift]
  have hd := ((hg.differentiableAt.hasFDerivAt).comp a
    hf.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hid
  have hl := hd.unique (hasFDerivAt_id a)
  have hinj : Injective (fderiv ℝ F a) := by
    intro u v huv
    have hh := congrArg (fun L : Euclidean d →L[ℝ] Euclidean d => L u = L v) hl
    exact hh.mp (congrArg (fderiv ℝ G (F a)) huv)
  simpa using LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℝ F a).toLinearMap) hinj

private theorem connected_fixed_dim {n : ℕ} {M : Set (Euclidean n)}
    (hM : IsAffineNashManifold M) (hc : IsConnected M) :
    ∃ d, IsAffineNashManifoldOfDim M d := by
  classical
  choose d k c ho using hM.1
  let f : M → ℕ := d
  have hl : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    filter_upwards [( (c x).isOpen_ambient.preimage continuous_subtype_val).mem_nhds (ho x)]
      with y hy
    exact (chart_dim_le (c y) (c x) y (ho y) hy).antisymm
      (chart_dim_le (c x) (c y) y hy (ho y))
  have : ConnectedSpace M := isConnected_iff_connectedSpace.mp hc
  obtain ⟨x, hx⟩ := hc.nonempty
  refine ⟨d ⟨x, hx⟩, ?_, hM.2⟩
  intro y
  have he : d y = d ⟨x, hx⟩ := hl.apply_eq_of_preconnectedSpace y ⟨x, hx⟩
  have hcast {x₁ : Euclidean n} (a b : ℕ) (hab : a = b) (z : AnalyticGraphChart M a (k y)) :
      x₁ ∈ z.ambient → x₁ ∈ (hab ▸ z : AnalyticGraphChart M b (k y)).ambient := by
    subst b
    exact id
  exact ⟨k y, he ▸ c y, hcast (x₁ := y.val) _ _ he (c y) (ho y)⟩

private def simultaneousGraphMap {n r : ℕ} {M : Set (Euclidean n)} (f : Fin r → M → ℝ)
    (x : M) : Euclidean (n + r) :=
  (split n r).symm (x.val, (coordinates r).symm (fun i => f i x))

private theorem simultaneousGraphMap_injective {n r : ℕ} {M : Set (Euclidean n)}
    (f : Fin r → M → ℝ) : Injective (simultaneousGraphMap f) := by
  intro x y he
  exact Subtype.ext (congrArg Prod.fst ((split n r).symm.injective he))

private theorem simultaneous_graph {n r : ℕ} {M : Set (Euclidean n)}
    (f : Fin r → M → ℝ) (hM : IsAffineNashManifold M) (hf : ∀ i, IsNashFunction (f i))
    (j : Fin r) (hj : HasCompactPreimages (f j)) :
    let Γ := range (simultaneousGraphMap f)
    IsClosed Γ ∧ IsNashDiffeomorphism (Equiv.ofInjective _ (simultaneousGraphMap_injective f)) := by
  let F (x : M) : (univ : Set (Euclidean r)) :=
    ⟨(coordinates r).symm (fun i => f i x), mem_univ _⟩
  let e := Equiv.ofInjective _ (simultaneousGraphMap_injective f)
  have hΓ : range (simultaneousGraphMap f) = graphSet F := by
    ext z
    change (∃ x : M, simultaneousGraphMap f x = z) ↔
      ∃ x : M, x.val = (split n r z).1 ∧ (F x).val = (split n r z).2
    constructor
    · rintro ⟨x, hx⟩
      have hs : (x.val, (F x).val) = split n r z := by
        rw [← hx, simultaneousGraphMap, ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨x, congrArg Prod.fst hs, congrArg Prod.snd hs⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨x, (split n r).symm_apply_eq.mpr (Prod.ext hx hy)⟩
  have hF := tuple_extension f hf
  have hman : IsAffineNashManifold (range (simultaneousGraphMap f)) := by
    rw [hΓ]
    exact ⟨graph_embedded hM.1 hF, tuple_graph f hf hM.2⟩
  have hP (z : range (simultaneousGraphMap f)) : (e.symm z).val =
      polynomialMap (fun i => X (Fin.castAdd r i)) z.val := by
    have he : simultaneousGraphMap f (e.symm z) = z.val :=
      congrArg Subtype.val (e.apply_symm_apply z)
    apply (coordinates n).injective
    rw [← he, simultaneousGraphMap]
    unfold polynomialMap
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    rw [eval_X, coordinates_unsplit, Fin.append_left]
  have hInv : IsNashMap e.symm := by
    convert (nashPolynomialRestrictions (fun i => X (Fin.castAdd r i))
      (fun z hz => by rw [← hP ⟨z, hz⟩]; exact (e.symm ⟨z, hz⟩).property)
      hman hM) using 1
    exact funext fun z => Subtype.ext (hP z)
  have hExt : LocallyAnalyticExtension e := by
    intro x
    obtain ⟨O, G, hO, hx, hG, he⟩ := hF x
    exact ⟨O, fun y => (split n r).symm (y, G y), hO, hx,
      fun y hy => ((split n r).symm.analyticAt _).comp (analyticAt_id.prod (hG y hy)),
      fun y hy => by change (split n r).symm (y.val, G y.val) = _; rw [he y hy]; rfl⟩
  exact ⟨graph_closed (continuous_of_extension hF) hj j
      (fun x => (coordinates r).apply_symm_apply _ ▸ rfl),
    ⟨hM, hman, analyticMap_of_localExtension hM.1 hman.1 hExt,
      semialgebraic_graph_inverse (e := e.symm) hInv.2.2.2⟩, hInv⟩

private theorem component_partition {n : ℕ} {M : Set (Euclidean n)}
    (hM : IsSemialgebraic M) (hC : IsClosed M) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Set (Euclidean n)),
      (⋃ i, A i) = M ∧ Pairwise (Disjoint on A) ∧
      ∀ i, IsClosed (A i) ∧ IsConnected (A i) ∧ IsSemialgebraic (A i) ∧
        IsOpen (Subtype.val ⁻¹' A i : Set M) := by
  classical
  let A (x : M) := connectedComponentIn M x.val
  let ι := range A
  let E := coordinates n
  have hE (x : M) : E '' A x = connectedComponentIn (E '' M) (E x.val) := by
    apply (E.continuous.continuousOn.image_connectedComponentIn_subset x.property).antisymm
    intro y hy
    have h := E.symm.continuous.continuousOn.image_connectedComponentIn_subset
      (mem_image_of_mem E x.property)
    have hs := h (mem_image_of_mem E.symm hy)
    rw [show E.symm '' (E '' M) = M by rw [image_image]; simp] at hs
    exact ⟨E.symm y, by simpa [A] using hs, E.apply_symm_apply _⟩
  have hFin := (finite_components hM).1
  have hfi : (range A).Finite := by
    apply hFin.of_injOn (f := fun S => E '' S)
    · rintro _ ⟨x, rfl⟩
      exact ⟨⟨E x.val, mem_image_of_mem E x.property⟩, (hE x).symm⟩
    · exact (image_injective.mpr E.injective).injOn
  let : Fintype ι := hfi.fintype
  have hcover : (⋃ i : ι, i.val) = M := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨_, x, rfl⟩, hx⟩ := mem_iUnion.mp hz
      exact connectedComponentIn_subset _ _ hx
    · intro hz
      exact mem_iUnion.mpr ⟨⟨A ⟨z, hz⟩, mem_range_self _⟩, mem_connectedComponentIn hz⟩
  have hdis : Pairwise (Disjoint on fun i : ι => i.val) := by
    intro i j hne
    refine Set.disjoint_left.mpr fun z hz hw => hne (Subtype.ext ?_)
    obtain ⟨x, hx⟩ := i.property
    obtain ⟨y, hy⟩ := j.property
    change z ∈ i.val at hz
    change z ∈ j.val at hw
    rw [← hx] at hz ⊢
    rw [← hy] at hw ⊢
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hw).symm
  have hclosed (i : ι) : IsClosed i.val := by
    obtain ⟨x, hx⟩ := i.property
    rw [← hx, show A x = connectedComponentIn M x.val by rfl, connectedComponentIn_eq_image x.property]
    exact hC.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  refine ⟨ι, inferInstance, Subtype.val, hcover, hdis, ?_⟩
  intro i
  obtain ⟨x, hx⟩ := i.property
  refine ⟨hclosed i, hx ▸ isConnected_connectedComponentIn_iff.mpr x.property, ?_, ?_⟩
  · rw [← hx, IsSemialgebraic, hE x]
    exact (finite_components hM).2 ⟨E x.val, mem_image_of_mem E x.property⟩
  · have heq : (Subtype.val ⁻¹' i.val : Set M)ᶜ =
        ⋃ j : {j : ι // j ≠ i}, (Subtype.val ⁻¹' j.val.val : Set M) := by
      ext z
      constructor
      · intro hz
        have h : z.val ∈ ⋃ j : ι, j.val := hcover.symm ▸ z.property
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨j, fun he => hz (he ▸ hj)⟩, hj⟩
      · intro hz hi
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        exact (Set.disjoint_left.mp (hdis j.property)) hj hi
    apply isClosed_compl_iff.mp
    rw [heq]
    exact isClosed_iUnion_of_finite fun j => (hclosed j.val).preimage continuous_subtype_val

private theorem manifold_of_relative_open {n : ℕ} {A B : Set (Euclidean n)}
    (hA : IsAffineNashManifold A) (hBA : B ⊆ A)
    (ho : IsOpen (Subtype.val ⁻¹' B : Set A)) (hB : IsSemialgebraic B) :
    IsAffineNashManifold B := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp ho
  have h : B = A ∩ O := by
    ext x
    exact ⟨fun hx => ⟨hBA hx, by
      have e := Set.ext_iff.mp he (⟨x, hBA hx⟩ : A)
      exact e.mpr hx⟩, fun ⟨hx, hy⟩ => (Set.ext_iff.mp he (⟨x, hx⟩ : A)).mp hy⟩
  exact ⟨h.symm ▸ embedded_inter_open hA.1 hO, hB⟩

private theorem nash_restrict {n m : ℕ} {A A' : Set (Euclidean n)}
    {B B' : Set (Euclidean m)} {f : A → B} (hf : IsNashMap f) (hAA : A' ⊆ A)
    (hA : IsAffineNashManifold A') (hB : IsAffineNashManifold B')
    (hfB : ∀ x : A', (f ⟨x.val, hAA x.property⟩).val ∈ B') :
    IsNashMap (fun x : A' => (⟨(f ⟨x.val, hAA x.property⟩).val, hfB x⟩ : B')) := by
  let g (x : A') : B' := ⟨(f ⟨x.val, hAA x.property⟩).val, hfB x⟩
  refine ⟨hA, hB, analyticMap_of_localExtension hA.1 hB.1 ?_, (graphSet_iff g).mp ?_⟩
  · intro x
    obtain ⟨O, F, hO, hx, hF, he⟩ := IsAnalyticMap.localExtension hf.2.2.1
      ⟨x.val, hAA x.property⟩
    exact ⟨O, F, hO, hx, hF, fun y hy => he ⟨y.val, hAA y.property⟩ hy⟩
  · have he : graphSet g = graphSet f ∩ (firstBlock n m ⁻¹' A') := by
      ext z
      constructor
      · rintro ⟨x, hx, hy⟩
        exact ⟨⟨⟨x.val, hAA x.property⟩, hx, hy⟩, show (split n m z).1 ∈ A' from hx ▸ x.property⟩
      · rintro ⟨⟨x, hx, hy⟩, hx'⟩
        exact ⟨⟨x.val, hx.symm ▸ (show (split n m z).1 ∈ A' from hx')⟩, hx, hy⟩
    rw [he]
    exact semialgebraic_inter ((graphSet_iff f).mpr hf.2.2.2)
      (semialgebraic_linear_preimage hA.2 _)

private theorem equiv_image_nash {n m : ℕ} {A U : Set (Euclidean n)}
    {B : Set (Euclidean m)} (e : A ≃ B) (he : IsNashDiffeomorphism e)
    (hUA : U ⊆ A) (hc : IsClopen (Subtype.val ⁻¹' U : Set A)) (hs : IsSemialgebraic U) :
    ∃ (W : Set (Euclidean m)) (g : U ≃ W),
      W ⊆ B ∧ IsClopen (Subtype.val ⁻¹' W : Set B) ∧ IsSemialgebraic W ∧
      IsNashDiffeomorphism g ∧ ∀ x : U, (g x).val = (e ⟨x.val, hUA x.property⟩).val := by
  let W : Set (Euclidean m) := {y | ∃ hy : y ∈ B, (e.symm ⟨y, hy⟩).val ∈ U}
  have hWB : W ⊆ B := fun _ h => h.choose
  let g : U ≃ W :=
    { toFun := fun x => ⟨(e ⟨x.val, hUA x.property⟩).val,
        (e ⟨x.val, hUA x.property⟩).property, by simp⟩
      invFun := fun y => ⟨(e.symm ⟨y.val, hWB y.property⟩).val, y.property.choose_spec⟩
      left_inv := fun x => Subtype.ext (congrArg (fun z : A => z.val) (e.symm_apply_apply ⟨x.val, hUA x.property⟩))
      right_inv := fun y => Subtype.ext (congrArg (fun z : B => z.val) (e.apply_symm_apply ⟨y.val, hWB y.property⟩)) }
  have hcl : IsClopen (Subtype.val ⁻¹' W : Set B) := by
    have hp : (Subtype.val ⁻¹' W : Set B) = e.symm ⁻¹' (Subtype.val ⁻¹' U : Set A) := by
      ext y
      exact ⟨fun h => h.choose_spec, fun h => ⟨y.property, h⟩⟩
    rw [hp]
    exact hc.preimage (continuous_analyticMap he.2.2.2.1)
  have hUM := manifold_of_relative_open he.1.1 hUA hc.2 hs
  let f (x : U) := e ⟨x.val, hUA x.property⟩
  have hf : IsNashMap f :=
    nash_restrict he.1 hUA hUM he.1.2.1 fun x => (f x).property
  have hsemi : IsSemialgebraic W := by
    have hr : range (fun x => (f x).val) = W := by
      ext y
      exact ⟨fun ⟨x, hx⟩ => hx ▸ (g x).property,
        fun hy => ⟨g.symm ⟨y, hy⟩, congrArg Subtype.val (g.apply_symm_apply ⟨y, hy⟩)⟩⟩
    exact hr ▸ semialgebraic_range hf.2.2.2
  have hWM := manifold_of_relative_open he.1.2.1 hWB hcl.2 hsemi
  exact ⟨W, g, hWB, hcl, hsemi,
    ⟨nash_restrict he.1 hUA hUM hWM fun x => (g x).property,
      nash_restrict he.2 hWB hWM hUM fun y => (g.symm y).property⟩, fun _ => rfl⟩

private theorem nash_trans {n m k : ℕ} {A : Set (Euclidean n)} {B : Set (Euclidean m)}
    {C : Set (Euclidean k)} {e : A ≃ B} {g : B ≃ C}
    (he : IsNashDiffeomorphism e) (hg : IsNashDiffeomorphism g) :
    IsNashDiffeomorphism (e.trans g) :=
  ⟨nashCompositions e g he.1 hg.1, nashCompositions g.symm e.symm hg.2 he.2⟩

private theorem local_model {n : ℕ} {A : Set (Euclidean n)}
    (ha : IsAffineNashManifold A) (hc : IsConnected A) (hcl : IsClosed A) :
    ∃ (m : ℕ) (V : Set (Point m)) (U : Set (Euclidean m)) (P : Fin n → Poly m),
      isAlgebraic V ∧ isNonsingular V ∧ U ⊆ euclidean V ∧
      IsClopen (Subtype.val ⁻¹' U : Set (euclidean V)) ∧ IsSemialgebraic U ∧
      ∃ e : A ≃ U, IsNashDiffeomorphism e ∧
        ∀ x : A, polynomialMap P (e x).val = x.val := by
  obtain ⟨d, hd⟩ := connected_fixed_dim ha hc
  obtain ⟨hA, m, π, hπ, c, b, hc', hb, hsing, hV, hreg, hE, hloc, P, O, U,
    hP, hO, hU, hclU, hsem, hdense, e, he, hp⟩ :=
    LocalizeModel.localizedNormalization hd hc hcl
  refine ⟨m + 1, _, U, fun i => rename (Fin.castAdd 1) (P i), hV, hreg,
    fun y hy => ?_, hclU, hsem, e, he, fun x => ?_⟩
  · rw [hU] at hy
    exact hy.1
  · rw [← hp, e.symm_apply_apply]

private theorem padded_model {n m N : ℕ} {A : Set (Euclidean n)}
    {V : Set (Point m)} {U : Set (Euclidean m)} (P : Fin n → Poly m)
    (hN : m ≤ N) (hV : isAlgebraic V) (hr : isNonsingular V) (hU : U ⊆ euclidean V)
    (hc : IsClopen (Subtype.val ⁻¹' U : Set (euclidean V))) (hs : IsSemialgebraic U)
    (e : A ≃ U) (he : IsNashDiffeomorphism e) (hp : ∀ x, polynomialMap P (e x).val = x.val) :
    ∃ (W : Set (Point (N + n))) (B : Set (Euclidean (N + n))),
      isAlgebraic W ∧ isNonsingular W ∧ B ⊆ euclidean W ∧
      IsClopen (Subtype.val ⁻¹' B : Set (euclidean W)) ∧ IsSemialgebraic B ∧
      ∃ g : A ≃ B, IsNashDiffeomorphism g ∧
        ∀ x i, coordinates (N + n) (g x).val (Fin.natAdd N i) = coordinates n x.val i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨hW, hw, hg⟩ := LabeledUnion.zeroPadding V k hV hr
  -- Place the remembered coordinates after padding so they have the same indices in every slice.
  let p := fun i => rename (Fin.castAdd k) (P i)
  let Q : Fin n → Poly (m + k) := fun _ => 1
  let Y := graph (padding V k) p Q
  obtain ⟨hY, hy, hG⟩ := LabeledUnion.quotientGraph (padding V k) p Q hW hw
    (fun _ _ _ => by simp [Q])
  let E : euclidean V ≃ euclidean Y := (graphEquiv V (fun _ : Fin k => 0) (fun _ => 1)).trans
    (graphEquiv (padding V k) p Q)
  obtain ⟨B, g, hB, hb, hsb, hgn, hge⟩ := equiv_image_nash E (nash_trans hg hG) hU hc hs
  refine ⟨Y, B, hY, hy, hB, hb, hsb, e.trans g, nash_trans he hgn, fun x i => ?_⟩
  have h := congrArg (fun y => coordinates n y i) (hp x)
  rw [show (e.trans g x).val = (g (e x)).val by rfl, hge]
  change coordinates _ ((graphEquiv _ p Q)
    ((graphEquiv V (fun _ : Fin k => 0) (fun _ => 1)) ⟨(e x).val, _⟩)).val _ = _
  simp only [graphEquiv, Equiv.coe_fn_mk, ContinuousLinearEquiv.apply_symm_apply,
    Fin.append_right, Q, map_one, div_one, p, eval_rename, Function.comp_def, left, Fin.append_left]
  simpa [polynomialMap] using h

private theorem clopen_inclusion {X : Type*} [TopologicalSpace X] {A B C : Set X}
    (hAB : A ⊆ B) (hCA : C ⊆ A)
    (hA : IsClopen (Subtype.val ⁻¹' A : Set B))
    (hC : IsClopen (Subtype.val ⁻¹' C : Set A)) :
    IsClopen (Subtype.val ⁻¹' C : Set B) := by
  have h : (Subtype.val ⁻¹' C : Set B) =
      inclusion hAB '' (Subtype.val ⁻¹' C : Set A) := by
    ext x
    exact ⟨fun hx => ⟨⟨x.val, hCA hx⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [h]
  exact ⟨(Topology.IsClosedEmbedding.inclusion hAB hA.1).isClosedMap _ hC.1,
    (Topology.IsOpenEmbedding.inclusion hAB hA.2).isOpenMap _ hC.2⟩

private theorem assemble_models {n N : ℕ} {Γ : Set (Euclidean n)}
    (hΓ : IsAffineNashManifold Γ) {ι : Type} [Fintype ι] (A : ι → Set (Euclidean n))
    (ha : (⋃ i, A i) = Γ) (hd : Pairwise (Disjoint on A))
    (ho : ∀ i, IsOpen (Subtype.val ⁻¹' A i : Set Γ))
    (W : ι → Set (Point (N + n))) (B : ι → Set (Euclidean (N + n)))
    (hw : ∀ i, isAlgebraic (W i)) (hr : ∀ i, isNonsingular (W i))
    (hb : ∀ i, B i ⊆ euclidean (W i))
    (hc : ∀ i, IsClopen (Subtype.val ⁻¹' B i : Set (euclidean (W i))))
    (hs : ∀ i, IsSemialgebraic (B i))
    (g : ∀ i, A i ≃ B i) (hg : ∀ i, IsNashDiffeomorphism (g i))
    (hp : ∀ i (x : A i) j, coordinates (N + n) (g i x).val (Fin.natAdd N j) =
      coordinates n x.val j) :
    ∃ (V : Set (Point ((N + n) + 1))) (U : Set (Euclidean ((N + n) + 1))),
      isAlgebraic V ∧ isNonsingular V ∧ U ⊆ euclidean V ∧
      IsClopen (Subtype.val ⁻¹' U : Set (euclidean V)) ∧ IsSemialgebraic U ∧
      ∃ e : Γ ≃ U, IsNashDiffeomorphism e ∧
        ∀ x j, coordinates ((N + n) + 1) (e x).val (Fin.castAdd 1 (Fin.natAdd N j)) =
          coordinates n x.val j := by
  classical
  let a (i : ι) : ℝ := ((Fintype.equivFin ι i).val : ℝ)
  have hai : Injective a := fun _ _ h =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))
  let V := labeledUnion W a
  let S (i : ι) := euclidean (slice (W i) (a i))
  obtain ⟨hV, hreg, hS⟩ := LabeledUnion.labeledSlices W a hai hw hr
  have hSV (i : ι) : S i ⊆ euclidean V := fun _ hx => mem_iUnion_of_mem _ hx
  let E (i : ι) : euclidean (W i) ≃ S i := graphEquiv (W i) _ _
  have hmaps (i : ι) :=
    equiv_image_nash (E i) (hS i).1 (hb i) (hc i) (hs i)
  choose C T hCS hC hCs hT hTE using hmaps
  let t (i : ι) : A i ≃ C i := (g i).trans (T i)
  have ht (i : ι) : IsNashDiffeomorphism (t i) := nash_trans (hg i) (hT i)
  have hpT (i : ι) (x : A i) (j : Fin n) :
      coordinates ((N + n) + 1) (t i x).val (Fin.castAdd 1 (Fin.natAdd N j)) =
        coordinates n x.val j := by
    change coordinates _ (T i (g i x)).val _ = _
    rw [hTE]
    change coordinates _ ((graphEquiv (W i) (fun _ : Fin 1 => MvPolynomial.C (a i)) (fun _ => 1))
      ⟨(g i x).val, _⟩).val _ = _
    simp only [graphEquiv, Equiv.coe_fn_mk, ContinuousLinearEquiv.apply_symm_apply, Fin.append_left]
    exact hp i x j
  let U := ⋃ i, C i
  have hUV : U ⊆ euclidean V := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hSV i (hCS i hi)
  have hcU : IsClopen (Subtype.val ⁻¹' U : Set (euclidean V)) := by
    rw [preimage_iUnion]
    exact isClopen_iUnion_of_finite fun i => clopen_inclusion (hSV i) (hCS i) (hS i).2 (hC i)
  have hsU : IsSemialgebraic U := semi_iUnion C hCs
  have hUM := manifold_of_relative_open (nashLocus hV hreg) hUV hcU.2 hsU
  have hAi (i : ι) : A i ⊆ Γ := fun _ hx => ha ▸ mem_iUnion_of_mem i hx
  have hex (x : Γ) : ∃ i, x.val ∈ A i := mem_iUnion.mp (ha.symm ▸ x.property)
  -- Each source point belongs to exactly one component. The projection recovers that point.
  let k (x : Γ) := (hex x).choose
  let F (x : Γ) : U :=
    ⟨(t (k x) ⟨x.val, (hex x).choose_spec⟩).val,
      mem_iUnion_of_mem _ (t (k x) ⟨x.val, (hex x).choose_spec⟩).property⟩
  have hF (i : ι) (x : Γ) (hx : x.val ∈ A i) : (F x).val = (t i ⟨x.val, hx⟩).val := by
    have hki : k x = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) (hex x).choose_spec hx
    change (t (k x) ⟨x.val, (hex x).choose_spec⟩).val = _
    generalize (hex x).choose_spec = hmem
    cases hki
    rfl
  have hpF (x : Γ) (j : Fin n) :
      coordinates ((N + n) + 1) (F x).val (Fin.castAdd 1 (Fin.natAdd N j)) =
        coordinates n x.val j := hpT (k x) ⟨x.val, (hex x).choose_spec⟩ j
  let P : Fin n → Poly ((N + n) + 1) := fun j => X (Fin.castAdd 1 (Fin.natAdd N j))
  have hpF' (x : Γ) : polynomialMap P (F x).val = x.val := by
    apply (coordinates n).injective
    funext j
    simpa [polynomialMap, P] using hpF x j
  let e := Equiv.ofBijective F ⟨fun x y h => Subtype.ext (by rw [← hpF' x, h, hpF' y]),
    fun y => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp y.property
      let x := (t i).symm ⟨y.val, hi⟩
      refine ⟨⟨x.val, hAi i x.property⟩, Subtype.ext ?_⟩
      rw [hF i _ x.property]
      exact congrArg Subtype.val ((t i).apply_symm_apply ⟨y.val, hi⟩)⟩
  have hInvEq (y : U) : (e.symm y).val = polynomialMap P y.val := by
    rw [← hpF' (e.symm y)]
    exact congrArg (fun z : U => polynomialMap P z.val) (e.apply_symm_apply y)
  have hInv : IsNashMap e.symm := by
    convert nashPolynomialRestrictions P
      (fun y hy => by rw [← hInvEq ⟨y, hy⟩]; exact (e.symm ⟨y, hy⟩).property) hUM hΓ using 1
    exact funext fun y => Subtype.ext (hInvEq y)
  have hExt : LocallyAnalyticExtension e := by
    intro x
    let i := k x
    have hx : x.val ∈ A i := (hex x).choose_spec
    obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.mp (ho i)
    have hrel (y : Γ) : y.val ∈ O ↔ y.val ∈ A i := Set.ext_iff.mp hOA y
    obtain ⟨D, G, hD, hxD, hG, hEq⟩ := IsAnalyticMap.localExtension (ht i).1.2.2.1
      ⟨x.val, hx⟩
    exact ⟨O ∩ D, G, hO.inter hD, ⟨(hrel x).mpr hx, hxD⟩, hG.mono inter_subset_right,
      fun y hy => (hEq ⟨y.val, (hrel y).mp hy.1⟩ hy.2).trans (hF i y ((hrel y).mp hy.1)).symm⟩
  exact ⟨V, U, hV, hreg, hUV, hcU, hsU, e,
    ⟨⟨hΓ, hUM, analyticMap_of_localExtension hΓ.1 hUM.1 hExt,
      semialgebraic_graph_inverse (e := e.symm) hInv.2.2.2⟩, hInv⟩, hpF⟩

private theorem affine_line_model (k : ℕ) :
    isAlgebraic (padding (univ : Set (Point 1)) k) ∧
      isNonsingular (padding (univ : Set (Point 1)) k) := by
  have halg : isAlgebraic (univ : Set (Point 1)) :=
    ⟨∅, by ext; simp [zeroLocus]⟩
  have hreg : isNonsingular (univ : Set (Point 1)) := by
    intro x
    let p : Fin 0 → Poly 1 := Fin.elim0
    refine regularOfSystem halg x p 1 (by simp) (fun i => Fin.elim0 i) isOpen_univ
      (mem_univ _) (fun z _ => ?_) (polynomialMap_hasFDerivAt _ _)
      (fun v => ⟨0, Subsingleton.elim _ _⟩)
    exact iff_of_true (mem_univ _) (Subsingleton.elim _ _)
  obtain ⟨ha, hr, _⟩ := LabeledUnion.zeroPadding _ k halg hreg
  exact ⟨ha, hr⟩

theorem simultaneousArtinMazur : Specs.GEO13_D01_04.SimultaneousArtinMazur := by
  classical
  intro n r M f hM hf
  by_cases hempty : M = ∅
  · let V := padding (univ : Set (Point 1)) (n + r)
    let U : Set (Euclidean (1 + (n + r))) := ∅
    let : IsEmpty M := ⟨fun x => by simpa [hempty] using x.property⟩
    let : IsEmpty U := ⟨fun x => x.property⟩
    let e := Equiv.equivOfIsEmpty M U
    have hsemi : IsSemialgebraic U := by
      simpa [U] using semi_iUnion (fun _ : Fin 0 => U) Fin.elim0
    have hN : IsAffineNashManifold U := ⟨fun x => isEmptyElim x, hsemi⟩
    obtain ⟨ha, hr⟩ := affine_line_model (n + r)
    have hNash {a b : ℕ} {S : Set (Euclidean a)} {T : Set (Euclidean b)}
        [IsEmpty S] (hS : IsAffineNashManifold S) (hT : IsAffineNashManifold T)
        (F : S → T) : IsNashMap F := by
      convert nashPolynomialRestrictions (fun _ : Fin b => 0)
        (fun x hx => isEmptyElim (⟨x, hx⟩ : S)) hS hT using 1
    exact ⟨_, V, U, ha, hr, empty_subset _, by simpa [U] using isClopen_empty, hsemi,
      e, Fin.natAddEmb 1, ⟨hNash hM hN e, hNash hN hM e.symm⟩,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  obtain ⟨h, hNash, _, hproper⟩ := positiveProperNash hM
  let fs : Fin (r + 1) → M → ℝ := Fin.snoc f h
  have hfs (i : Fin (r + 1)) : IsNashFunction (fs i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [fs] using hNash
    · simpa [fs] using hf j
  let Γ := range (simultaneousGraphMap fs)
  let e₀ : M ≃ Γ := Equiv.ofInjective _ (simultaneousGraphMap_injective fs)
  obtain ⟨hΓclosed, he₀⟩ := simultaneous_graph fs hM hfs (Fin.last r) (by simpa [fs])
  have hΓ : IsAffineNashManifold Γ := he₀.1.2.1
  obtain ⟨ι, inst, A, hA, hd, ha⟩ := component_partition hΓ.2 hΓclosed
  have hmod (i : ι) := local_model
    (manifold_of_relative_open hΓ (fun _ hx => hA ▸ mem_iUnion_of_mem i hx)
      (ha i).2.2.2 (ha i).2.2.1) (ha i).2.1 (ha i).1
  choose m V U P hV hr hU hc hs e he hp using hmod
  let N := Finset.univ.sup m
  have hN (i : ι) : m i ≤ N := Finset.le_sup (Finset.mem_univ i)
  choose W B hW hreg hb hbc hbs g hg hcoord using fun i =>
    padded_model (P i) (hN i) (hV i) (hr i) (hU i) (hc i) (hs i) (e i) (he i) (hp i)
  obtain ⟨Y, T, hY, hYr, hTY, hTc, hTs, E, hE, hcoordE⟩ :=
    assemble_models hΓ A hA hd (fun i => (ha i).2.2.2) W B hW hreg hb hbc hbs g hg hcoord
  let j : Fin (n + r) ↪ Fin ((N + (n + (r + 1))) + 1) :=
    ((Fin.castLEEmb (by omega : n + r ≤ n + (r + 1))).trans (Fin.natAddEmb N)).trans (Fin.castAddEmb 1)
  refine ⟨_, Y, T, hY, hYr, hTY, hTc, hTs, e₀.trans E, j, nash_trans he₀ hE, ?_, ?_⟩
  · intro x i
    change coordinates _ (E (e₀ x)).val _ = _
    rw [show j (Fin.castAdd r i) = Fin.castAdd 1 (Fin.natAdd N (Fin.castAdd (r + 1) i)) by
      apply Fin.ext; rfl, hcoordE]
    change coordinates _ (simultaneousGraphMap fs x) _ = _
    rw [simultaneousGraphMap, coordinates_unsplit, Fin.append_left]
  · intro x i
    change coordinates _ (E (e₀ x)).val _ = _
    rw [show j (Fin.natAdd n i) = Fin.castAdd 1 (Fin.natAdd N (Fin.natAdd n i.castSucc)) by
      apply Fin.ext; rfl, hcoordE]
    change coordinates _ (simultaneousGraphMap fs x) _ = _
    rw [simultaneousGraphMap, coordinates_unsplit, Fin.append_right,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [fs]

end

end JointGeometry.GEO13_D01_04
