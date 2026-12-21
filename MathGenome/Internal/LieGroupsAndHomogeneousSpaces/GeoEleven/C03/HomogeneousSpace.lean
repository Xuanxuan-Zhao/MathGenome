import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.CosetProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.CosetTopology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SubmersionSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.HomogeneousSpace

open Function Set Topology
open scoped ContDiff Manifold

namespace GeoEleven

namespace CosetAtlas
open GeoEleven.Exponential

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  (H : Subgroup G) (A B : Submodule ℝ E) (D : Set B)
  [ChartedSpace A H]

local notation "q" => (QuotientGroup.mk : G → G ⧸ H)
local notation "GI" => 𝓘(ℝ, E)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ, B) 𝓘(ℝ, A))
local notation "K" => 𝓘(ℝ, B)

/-- A product over a quotient chart, with the whole coset as its fiber. -/
private structure ProductChart where
  product : PartialDiffeomorph J GI (B × H) G ∞
  source_eq : product.source = D ×ˢ (univ : Set H)
  saturated : ∀ ⦃x y : G⦄, x ∈ product.target → q x = q y → y ∈ product.target
  fiber : ∀ ⦃p p' : B × H⦄, p ∈ product.source → p' ∈ product.source →
    (q (product p) = q (product p') ↔ p.1 = p'.1)

variable {H A B D}

private theorem prod_mem (p : ProductChart H A B D) {v : B} (hv : v ∈ D) (h : H) :
    (v, h) ∈ p.product.source := by
  rw [p.source_eq]
  exact ⟨hv, mem_univ _⟩

private theorem fst_mem (p : ProductChart H A B D) {z : B × H}
    (hz : z ∈ p.product.source) : z.1 ∈ D := by
  rw [p.source_eq] at hz
  exact hz.1

variable (p : ProductChart H A B D)

private noncomputable def liftSlice (h : H) (v : B) : G :=
  p.product (v, h)

private theorem smoothLiftSlice (h : H) :
    ContMDiffOn K GI ∞ (liftSlice p h) D :=
  p.product.contMDiffOn.comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    (fun _ hv => prod_mem p hv h)

private noncomputable def inverseCoordinates : PartialEquiv B (G ⧸ H) where
  toFun := q ∘ liftSlice p 1
  invFun := fun y => (p.product.symm (surjInv QuotientGroup.mk_surjective y)).1
  source := D
  target := q '' p.product.target
  map_source' v hv := ⟨_, p.product.map_source' (prod_mem p hv 1), rfl⟩
  map_target' := by
    rintro y ⟨x, hx, rfl⟩
    exact fst_mem p (p.product.map_target' (p.saturated hx (surjInv_eq
      QuotientGroup.mk_surjective (q x)).symm))
  left_inv' := by
    intro v hv
    let x := p.product (v, 1)
    let y := surjInv QuotientGroup.mk_surjective (q x)
    have hyq : q y = q x := surjInv_eq QuotientGroup.mk_surjective _
    have hy := p.saturated (p.product.map_source' (prod_mem p hv 1)) hyq.symm
    apply (p.fiber (p.product.map_target' hy) (prod_mem p hv 1)).1
    rwa [p.product.right_inv' hy]
  right_inv' := by
    rintro z ⟨x, hx, rfl⟩
    let y := surjInv QuotientGroup.mk_surjective (q x)
    have hyq : q y = q x := surjInv_eq QuotientGroup.mk_surjective _
    have hy := p.saturated hx hyq.symm
    have hp := p.product.map_target' hy
    change q (p.product ((p.product.symm y).1, 1)) = q x
    calc
      _ = q (p.product (p.product.symm y)) :=
        (p.fiber (prod_mem p (fst_mem p hp) 1) hp).2 rfl
      _ = q x := (congrArg q (p.product.right_inv' hy)).trans hyq

variable [IsTopologicalGroup G]

private noncomputable def coordinates : OpenPartialHomeomorph (G ⧸ H) B := by
  have hD : IsOpen D := by
    have h : D = (fun v : B => (v, (1 : H))) ⁻¹' p.product.source := by
      ext v
      rw [p.source_eq]
      simp
    rw [h]
    exact p.product.open_source.preimage (continuous_id.prodMk continuous_const)
  apply OpenPartialHomeomorph.symm
  refine OpenPartialHomeomorph.ofContinuousOpenRestrict (inverseCoordinates p) ?_ ?_ hD
  · exact (C03.isOpenQuotientMap_cosetMk H).continuous.comp_continuousOn
      (smoothLiftSlice p 1).continuousOn
  · intro U hU
    have hopen := hD.isOpenMap_subtype_val U hU
    have hsub : Subtype.val '' U ⊆ D := by
      rintro _ ⟨v, _, rfl⟩
      exact v.prop
    have hprod : (Subtype.val '' U) ×ˢ (univ : Set H) ⊆ p.product.source := by
      rw [p.source_eq]
      exact fun _ hz => ⟨hsub hz.1, hz.2⟩
    have himage : (inverseCoordinates p).source.domRestrict (inverseCoordinates p) '' U =
        q '' (p.product '' ((Subtype.val '' U) ×ˢ (univ : Set H))) := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨(v.val, 1), ⟨⟨v, hv, rfl⟩, mem_univ _⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨v, h⟩, ⟨⟨w, hw, rfl⟩, _⟩, rfl⟩, rfl⟩
        exact ⟨w, hw, (p.fiber (prod_mem p w.prop 1) (prod_mem p w.prop h)).2 rfl⟩
    rw [himage]
    exact (C03.isOpenQuotientMap_cosetMk H).isOpenMap _
      (p.product.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hopen.prod isOpen_univ) hprod)

private theorem mem_coordinates_source {x : G} :
    q x ∈ (coordinates p).source ↔ x ∈ p.product.target := by
  change q x ∈ q '' p.product.target ↔ _
  exact ⟨fun ⟨_, hy, he⟩ => p.saturated hy he, fun hx => ⟨x, hx, rfl⟩⟩

private theorem coordinates_apply {x : G} (hx : x ∈ p.product.target) :
    coordinates p (q x) = (p.product.symm x).1 := by
  let y := surjInv QuotientGroup.mk_surjective (q x)
  have he : q y = q x := surjInv_eq QuotientGroup.mk_surjective _
  have hy := p.saturated hx he.symm
  change (p.product.symm y).1 = _
  apply (p.fiber (p.product.map_target' hy) (p.product.map_target' hx)).1
  rw [p.product.right_inv' hx, p.product.right_inv' hy, he]

private theorem coordinates_symm_apply (v : B) :
    (coordinates p).symm v = q (liftSlice p 1 v) := rfl

@[instance_reducible] private noncomputable def atlasFromProducts
    (charts : G → ProductChart H A B D)
    (cover : ∀ x, x ∈ (charts x).product.target) : ChartedSpace B (G ⧸ H) where
  atlas := range (fun x => coordinates (charts x))
  chartAt y := coordinates (charts (surjInv QuotientGroup.mk_surjective y))
  mem_chart_source y := by
    have he : q (surjInv QuotientGroup.mk_surjective y) = y :=
      surjInv_eq QuotientGroup.mk_surjective y
    have hy := (mem_coordinates_source (charts (surjInv QuotientGroup.mk_surjective y))).2
      (cover (surjInv QuotientGroup.mk_surjective y))
    rwa [he] at hy
  chart_mem_atlas _ := mem_range_self _

private theorem atlasFromProducts_isManifold
    (charts : G → ProductChart H A B D)
    (cover : ∀ x, x ∈ (charts x).product.target) :
    let := atlasFromProducts charts cover
    IsManifold K ∞ (G ⧸ H) := by
  let := atlasFromProducts charts cover
  apply isManifold_of_contDiffOn
  rintro e f ⟨g, rfl⟩ ⟨h, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  rw [← contMDiffOn_iff_contDiffOn]
  let a := charts g
  let b := charts h
  let U := ((coordinates a).symm ≫ₕ coordinates b).source
  have hD : U ⊆ D := fun _ hv => hv.1
  have hb : MapsTo (liftSlice a 1) U b.product.target := by
    intro v hv
    apply (mem_coordinates_source b).1
    rw [← coordinates_symm_apply a]
    exact hv.2
  have hsm : ContMDiffOn K J ∞ (b.product.symm ∘ liftSlice a 1) U :=
    b.product.symm.contMDiffOn.comp ((smoothLiftSlice a 1).mono hD) hb
  refine (contMDiff_fst.comp_contMDiffOn hsm).congr ?_
  intro v hv
  exact coordinates_apply b (hb hv)

private theorem atlasFromProducts_submersion
    (charts : G → ProductChart H A B D)
    (cover : ∀ x, x ∈ (charts x).product.target)
    (m : letI := atlasFromProducts charts cover; IsManifold K ∞ (G ⧸ H)) :
    let := atlasFromProducts charts cover
    SmoothSubmersion GI K q := by
  let := atlasFromProducts charts cover
  let : IsManifold K ∞ (G ⧸ H) := m
  have hmem (x : G) : coordinates (charts x) ∈ atlas B (G ⧸ H) := mem_range_self x
  have hmaps (x : G) : MapsTo (Prod.fst ∘ (charts x).product.symm)
      (charts x).product.target (coordinates (charts x)).target :=
    fun _ hy => fst_mem _ ((charts x).product.map_target' hy)
  have hq : ContMDiff GI K ∞ q := by
    intro x
    let a := charts x
    let e := coordinates a
    have he := contMDiffOn_symm_of_mem_maximalAtlas
      (I := K) (n := ∞) (IsManifold.subset_maximalAtlas (hmem x))
    have h := he.comp (contMDiff_fst.comp_contMDiffOn a.product.symm.contMDiffOn) (hmaps x)
    refine (h.congr ?_).contMDiffAt (a.product.open_target.mem_nhds (cover x))
    intro y hy
    change q y = e.symm (a.product.symm y).1
    rw [← coordinates_apply a hy]
    exact (e.left_inv ((mem_coordinates_source a).2 hy)).symm
  refine ⟨hq, fun x => ?_⟩
  let a := charts x
  let e := coordinates a
  let h := (a.product.symm x).2
  let s : G ⧸ H → G := liftSlice a h ∘ e
  have hx := cover x
  have he : q x ∈ e.source := (mem_coordinates_source a).2 hx
  have hs : ContMDiffOn K GI ∞ s e.source :=
    (smoothLiftSlice a h).comp
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hmem x)))
      (fun _ hy => e.map_source hy)
  have hsx : s (q x) = x := by
    change a.product (e (q x), h) = x
    rw [coordinates_apply a hx]
    exact a.product.right_inv' hx
  have hr : (q ∘ s) =ᶠ[𝓝 (q x)] id := by
    filter_upwards [e.open_source.mem_nhds he] with y hy
    change q (a.product (e y, h)) = y
    have hv : e y ∈ D := e.map_source hy
    calc
      _ = q (a.product (e y, 1)) :=
        (a.fiber (prod_mem a hv h) (prod_mem a hv 1)).2 rfl
      _ = y := e.left_inv hy
  have hd := mfderiv_comp_of_eq (hq.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)) hsx
  rw [hr.mfderiv_eq, mfderiv_id] at hd
  intro w
  refine ⟨mfderiv K GI s (q x) w, ?_⟩
  have hw := DFunLike.congr_fun hd.symm w
  change mfderiv GI K q (s (q x)) (mfderiv K GI s (q x) w) = w at hw
  rwa [mfderiv_congr_point hsx] at hw

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

omit [IsTopologicalGroup G] in
private theorem exists_translatedProduct (r : ℝ) (hr : 0 < r)
    (d : PartialDiffeomorph J GI (B × H) G ∞)
    (hs : d.source = Metric.ball 0 r ×ˢ (univ : Set H))
    (hf : EqOn (fun z : B × H => exp (z.1 : E) * z.2.val) d d.source)
    (g : G) :
    ∃ p : ProductChart H A B (Metric.ball 0 r), g ∈ p.product.target := by
  obtain ⟨L, hL⟩ := leftTranslation_isDiffeomorph (E := E) g
  let t := d.trans L.toPartialDiffeomorph
  have ht : t.source = Metric.ball 0 r ×ˢ (univ : Set H) := by
    change d.source ∩ d ⁻¹' (univ : Set G) = _
    rw [preimage_univ, inter_univ, hs]
  have formula (z : B × H) (hz : z ∈ t.source) :
      t z = (g * exp (z.1 : E)) * z.2.val := by
    change L (d z) = _
    have hz' : z ∈ d.source := by rw [hs, ← ht]; exact hz
    rw [congrFun hL, ← hf hz', mul_assoc]
    rfl
  have adjust (z : B × H) (hz : z ∈ t.source) (k : H) :
      t (z.1, z.2 * k) = t z * k.val := by
    have hzk : (z.1, z.2 * k) ∈ t.source := by
      rw [ht] at hz ⊢
      exact ⟨hz.1, mem_univ _⟩
    simp only [formula _ hzk, formula _ hz, Subgroup.coe_mul, mul_assoc]
  let p : ProductChart H A B (Metric.ball 0 r) :=
    { product := t
      source_eq := ht
      saturated := by
        intro x y hx he
        let z := t.symm x
        have hz : z ∈ t.source := t.map_target' hx
        have hx' : t z = x := t.right_inv' hx
        let k : H := ⟨x⁻¹ * y, QuotientGroup.eq.1 he⟩
        have hzk : (z.1, z.2 * k) ∈ t.source := by
          rw [ht] at hz ⊢
          exact ⟨hz.1, mem_univ _⟩
        have hy := t.map_source' hzk
        rwa [adjust z hz k, hx', show k.val = x⁻¹ * y from rfl, mul_inv_cancel_left] at hy
      fiber := by
        intro z w hz hw
        constructor
        · intro he
          let k : H := ⟨(t z)⁻¹ * t w, QuotientGroup.eq.1 he⟩
          have hzk : (z.1, z.2 * k) ∈ t.source := by
            rw [ht] at hz ⊢
            exact ⟨hz.1, mem_univ _⟩
          have heq : t (z.1, z.2 * k) = t w := by
            rw [adjust z hz k, show k.val = (t z)⁻¹ * t w from rfl, mul_inv_cancel_left]
          have he' : (z.1, z.2 * k) = w := t.injOn hzk hw heq
          have hfst := congrArg (fun pair : B × H => pair.1) he'
          exact hfst
        · intro hzw
          rw [formula z hz, formula w hw, hzw]
          apply QuotientGroup.eq.2
          simpa [mul_inv_rev, mul_assoc] using H.mul_mem (H.inv_mem z.2.prop) w.2.prop }
  have h0 : (0, 1) ∈ t.source := prod_mem p (Metric.mem_ball_self hr) 1
  have hg := t.map_source' h0
  rw [formula _ h0] at hg
  refine ⟨p, ?_⟩
  change g ∈ t.target
  have hzero : exp (G := G) (0 : E) = 1 := exp_zero (E := E) (G := G)
  simpa only [Prod.fst, Prod.snd, Submodule.coe_zero, hzero, Subgroup.coe_one, mul_one] using hg

end CosetAtlas

open Specs.GeoEleven.HomogeneousSpace

/-- Translated product coordinates endow the quotient with its submersion structure. -/
theorem exists_homogeneousSpace : exists_homogeneousSpaceType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  let := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞) (G := G)
  obtain ⟨A, hA, cH, mH, lH, _, _, hp⟩ := exists_cosetProduct (E := E) H hH
  let := cH
  let := mH
  let := lH
  obtain ⟨B, hB⟩ := A.exists_isCompl
  obtain ⟨r, hr, d, hd, _, he⟩ := hp B hB
  choose charts cover using CosetAtlas.exists_translatedProduct r hr d hd he
  let c := CosetAtlas.atlasFromProducts charts cover
  have m := CosetAtlas.atlasFromProducts_isManifold charts cover
  exact ⟨C03.t2Space_coset H hH, C03.secondCountableTopology_coset H, A, B, hA, hB, c,
    m, QuotientGroup.mk_surjective, CosetAtlas.atlasFromProducts_submersion charts cover m⟩

/-- A smooth section may be chosen through any prescribed representative. -/
theorem cosetLocalSection : cosetLocalSectionType := by
  intro E G _ _ _ _ _ _ _ _ _ F _ _ _ H _ _ _ _ hp
  exact submersionLocalSection hp

/-- Pullback along the quotient projection gives unique smooth descent on fibers. -/
theorem cosetDescend : cosetDescendType := by
  intro E G _ _ _ _ _ _ _ _ _ F _ _ _ H _ _ K P _ _ _ _ _ _ _ _ _ _ hp
  exact surjectiveSubmersion_descend hp QuotientGroup.mk_surjective

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (H : Subgroup G) [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]

private theorem identity_smooth_of_submersions {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [c : ChartedSpace F (G ⧸ H)] [d : ChartedSpace K (G ⧸ H)]
    [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]
    (hp : SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ H))
    (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, K) ∞ (QuotientGroup.mk : G → G ⧸ H)) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, K) ∞ (id : G ⧸ H → G ⧸ H) := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨V, s, hV, hxV, hs, _, hsec⟩ := submersionLocalSection hp x
  exact ((hq.comp_contMDiffOn hs).congr (fun y hy => (hsec y hy).symm)).contMDiffAt
    (hV.mem_nhds hxV)

end

/-- The quotient has a unique smooth structure for which projection is a submersion. -/
theorem cosetSmoothStructureUnique : cosetSmoothStructureUniqueType := by
  intro E G _ _ _ _ _ _ _ _ _ F _ _ _ H _ _ K _ _ _ c d
  rintro ⟨mc, hc⟩ ⟨md, hd⟩
  let := c
  let := d
  let := mc
  let := md
  exact ⟨{ toEquiv := Equiv.refl _
           contMDiff_toFun := identity_smooth_of_submersions H hc hd.1
           contMDiff_invFun := identity_smooth_of_submersions H hd hc.1 }, fun _ => rfl⟩

end GeoEleven
