import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerManifolds
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Comp

namespace Geo06.CornerManifolds

open Set Filter
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.CornerData SmoothManifolds.CornerProductData SmoothManifolds.MapData
open Specs.Geo06.CornerManifolds
open scoped Topology ContDiff

universe u v

section Atlas

variable {r s : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]

private theorem symm_transition (c d : CornerChart n M) :
    (c.2.symm.trans d.2).symm = d.2.symm.trans c.2 := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

private theorem compatible_symm {c d : CornerChart n M}
    (h : CornerCompatibleAt r c d) : CornerCompatibleAt r d c := by
  unfold CornerCompatibleAt
  rw [← symm_transition]
  exact h.symm

private theorem compatible_of_le {c d : CornerChart n M}
    (hrs : r ≤ s) (h : CornerCompatibleAt s c d) : CornerCompatibleAt r c d := by
  constructor
  · intro x
    obtain ⟨U, hU, hxU, g, hg, heq⟩ := h.1 x
    exact ⟨U, hU, hxU, g, hg.of_le (by exact_mod_cast hrs), heq⟩
  · intro x
    obtain ⟨U, hU, hxU, g, hg, heq⟩ := h.2 x
    exact ⟨U, hU, hxU, g, hg.of_le (by exact_mod_cast hrs), heq⟩

private theorem transition_source_mem (c d : CornerChart n M) {p : M}
    (hc : p ∈ c.2.source) (hd : p ∈ d.2.source) :
    c.2 p ∈ (c.2.symm.trans d.2).source :=
  ⟨c.2.map_source hc, by
    change c.2.symm (c.2 p) ∈ d.2.source
    rwa [c.2.left_inv hc]⟩

private theorem transition_apply (c d : CornerChart n M) {p : M} (hc : p ∈ c.2.source) :
    (c.2.symm.trans d.2) (c.2 p) = d.2 p := by
  change d.2 (c.2.symm (c.2 p)) = d.2 p
  rw [c.2.left_inv hc]

/-- Factor a transition through a chart around the point under consideration. -/
private theorem compatible_forward_of_cover {A : Set (CornerChart n M)} {c d : CornerChart n M}
    (cover : ∀ p : M, p ∈ c.2.source → p ∈ d.2.source → ∃ a ∈ A, p ∈ a.2.source)
    (hc : ∀ a ∈ A, CornerCompatibleAt r c a)
    (hd : ∀ a ∈ A, CornerCompatibleAt r a d) :
    OrthantMapContDiffOn r (c.2.symm.trans d.2).source
      (fun x => ((c.2.symm.trans d.2) x.val)) := by
  intro x
  let p := c.2.symm x.val
  have hpc : p ∈ c.2.source := c.2.map_target x.property.1
  have hpd : p ∈ d.2.source := x.property.2
  obtain ⟨a, ha, hpa⟩ := cover p hpc hpd
  have hpcoord : c.2 p = x.val := c.2.right_inv x.property.1
  obtain ⟨U, hU, hpU, F, hF, Feq⟩ := (hc a ha).1 ⟨c.2 p, transition_source_mem c a hpc hpa⟩
  obtain ⟨V, hV, hpV, G, hG, Geq⟩ := (hd a ha).1 ⟨a.2 p, transition_source_mem a d hpa hpd⟩
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp (c.2.symm.trans a.2).open_source
  have hpW : (c.2 p).val ∈ W := by
    change c.2 p ∈ (Subtype.val ⁻¹' W)
    rw [hWeq]
    exact transition_source_mem c a hpc hpa
  have hpFV : F (c.2 p).val ∈ V := by
    have h := Feq ⟨c.2 p, transition_source_mem c a hpc hpa⟩ hpU
    change F (c.2 p).val = ((c.2.symm.trans a.2) (c.2 p)).val at h
    rw [h, transition_apply c a hpc]
    exact hpV
  refine ⟨(U ∩ W) ∩ F ⁻¹' V,
    (hF.mono inter_subset_left).continuousOn.isOpen_inter_preimage (hU.inter hW) hV,
    ?_, G ∘ F, hG.comp (hF.mono (inter_subset_left.trans inter_subset_left)) (fun _ h => h.2), ?_⟩
  · change x.val.val ∈ _
    rw [← hpcoord]
    exact ⟨⟨hpU, hpW⟩, hpFV⟩
  · intro y hy
    let q := c.2.symm y.val
    have hqc : q ∈ c.2.source := c.2.map_target y.property.1
    have hqd : q ∈ d.2.source := y.property.2
    have hyca : y.val ∈ (c.2.symm.trans a.2).source := by
      rw [← hWeq]
      exact hy.1.2
    have hqa : q ∈ a.2.source := hyca.2
    have hFq : F y.val.val = (a.2 q).val := Feq ⟨y.val, hyca⟩ hy.1.1
    have hqV : (a.2 q).val ∈ V := hFq ▸ hy.2
    change G (F y.val.val) = (d.2 q).val
    have h := Geq ⟨a.2 q, transition_source_mem a d hqa hqd⟩ hqV
    change G (a.2 q).val = ((a.2.symm.trans d.2) (a.2 q)).val at h
    rw [hFq, h, transition_apply a d hqa]

private theorem compatible_of_cover {A : Set (CornerChart n M)} {c d : CornerChart n M}
    (cover : ∀ p : M, p ∈ c.2.source → p ∈ d.2.source → ∃ a ∈ A, p ∈ a.2.source)
    (hc : ∀ a ∈ A, CornerCompatibleAt r c a)
    (hd : ∀ a ∈ A, CornerCompatibleAt r d a) : CornerCompatibleAt r c d := by
  refine ⟨compatible_forward_of_cover cover hc (fun a ha => compatible_symm (hd a ha)), ?_⟩
  rw [symm_transition]
  exact compatible_forward_of_cover (fun p hdp hcp => cover p hcp hdp) hd (fun a ha => compatible_symm (hc a ha))

theorem maximalExtensionAt_isMaximal : maximalExtensionAt_isMaximalType.{u} := by
  intro r n M _ A hA
  have hsub : A ⊆ maximalExtensionAt r A := hA.2
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hsub⟩
  · intro p
    obtain ⟨a, ha, hp⟩ := hA.1 p
    exact ⟨a, hsub ha, hp⟩
  · intro c hc d hd
    exact compatible_of_cover (fun p _ _ => hA.1 p) hc hd
  · intro B hB hAB
    refine Subset.antisymm ?_ hAB
    intro c hc a ha
    exact hB.2 c hc a (hAB (hsub ha))

theorem exists_unique_maximalExtensionAt : exists_unique_maximalExtensionAtType.{u} := by
  intro r n M _ A hA
  obtain ⟨hm, hs⟩ := maximalExtensionAt_isMaximal hA
  refine ⟨_, ⟨hm, hs⟩, ?_⟩
  intro B hB
  exact hB.1.2 _ hm.1 (fun _ hb a ha => hB.1.1.2 _ hb a (hB.2 ha)) |>.symm

theorem isCornerAtlas_of_le : isCornerAtlas_of_leType.{u} := by
  intro r s n M _ A hrs hA
  exact ⟨hA.1, fun c hc d hd => compatible_of_le hrs (hA.2 c hc d hd)⟩

theorem smooth_atlas_at_regularity : smooth_atlas_at_regularityType.{u} := by
  intro n M _ S r
  have hA : IsCornerAtlas (⊤ : ℕ∞) S.atlas := S.maximal.1
  obtain ⟨hm, hs⟩ := maximalExtensionAt_isMaximal
    (isCornerAtlas_of_le le_top hA : IsCornerAtlas r S.atlas)
  exact ⟨⟨S.hausdorff, S.secondCountable, _, hm⟩, rfl, hs⟩

theorem smooth_specialization : smooth_specializationType.{u} :=
  ⟨fun S => ⟨⟨S.hausdorff, S.secondCountable, S.atlas, S.maximal⟩, rfl⟩,
   fun T => ⟨⟨T.hausdorff, T.secondCountable, T.atlas, T.maximal⟩, rfl⟩⟩

theorem cornerMap_smoothAtlas_iff : cornerMap_smoothAtlas_iffType.{u} :=
  fun _ _ _ _ => Iff.rfl

end Atlas

section Derivatives

theorem uniqueDiffOn_orthantDomain : uniqueDiffOn_orthantDomainType := by
  intro n k s hs
  have hmodel : UniqueDiffOn ℝ (orthantSet n k) :=
    show UniqueDiffOn ℝ (Set.pi {i : Fin n | i.val < k.val} (fun _ => Ici (0 : ℝ))) from
      UniqueDiffOn.pi (fun _ _ => uniqueDiffOn_Ici 0)
  obtain ⟨W, hW, hImage⟩ := hs.image_val
  rw [hImage, inter_comm]
  exact hmodel.inter hW

theorem iteratedFDeriv_eq_of_orthant_extensions :
    iteratedFDeriv_eq_of_orthant_extensionsType.{v} := by
  intro n k F _ _ r s hs U V hU hV f g hf hg hfg x hx hxU hxV j hj
  let W : Set (Euclidean n) := (Subtype.val '' s) ∩ U ∩ V
  have hW : UniqueDiffOn ℝ W :=
    ((uniqueDiffOn_orthantDomain hs).inter hU).inter hV
  have hxW : x.val ∈ W := ⟨⟨mem_image_of_mem Subtype.val hx, hxU⟩, hxV⟩
  have heq : EqOn f g W := by
    rintro _ ⟨⟨⟨y, hy, rfl⟩, hyU⟩, hyV⟩
    exact hfg y hy hyU hyV
  have hj' : (j : ℕ∞ω) ≤ r := by exact_mod_cast hj
  have hfAt : ContDiffAt ℝ j f x.val := (hf.contDiffAt (hU.mem_nhds hxU)).of_le hj'
  have hgAt : ContDiffAt ℝ j g x.val := (hg.contDiffAt (hV.mem_nhds hxV)).of_le hj'
  calc
    iteratedFDeriv ℝ j f x.val = iteratedFDerivWithin ℝ j f W x.val :=
      (iteratedFDerivWithin_eq_iteratedFDeriv hW hfAt hxW).symm
    _ = iteratedFDerivWithin ℝ j g W x.val := iteratedFDerivWithin_congr heq hxW j
    _ = iteratedFDeriv ℝ j g x.val := iteratedFDerivWithin_eq_iteratedFDeriv hW hgAt hxW

private noncomputable def orthantValue {n : ℕ} {k : Fin (n+1)} {F : Type v} [Zero F]
    (f : Orthant n k → F) (z : Euclidean n) : F := by
  classical
  exact if h : z ∈ orthantSet n k then f ⟨z, h⟩ else 0

@[simp] private theorem orthantValue_coe {n : ℕ} {k : Fin (n+1)} {F : Type v} [Zero F]
    (f : Orthant n k → F) (z : Orthant n k) : orthantValue f z.val = f z := by
  simp [orthantValue, z.property]

private theorem hasFDerivWithinAt_orthantValue
    {n : ℕ} {k : Fin (n+1)} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (Orthant n k)} {x : Orthant n k} (hx : x ∈ s) {f : Orthant n k → F}
    {U : Set (Euclidean n)} (hU : IsOpen U) (hxU : x.val ∈ U)
    {g : Euclidean n → F} (hg : DifferentiableAt ℝ g x.val)
    (heq : ∀ y ∈ s, y.val ∈ U → g y.val = f y) :
    HasFDerivWithinAt (orthantValue f) (fderiv ℝ g x.val) (Subtype.val '' s) x.val := by
  have heU : ∀ᶠ z in 𝓝 x.val, z ∈ U := hU.mem_nhds hxU
  have hevent : orthantValue f =ᶠ[𝓝[Subtype.val '' s] x.val] g := by
    filter_upwards [self_mem_nhdsWithin, heU.filter_mono nhdsWithin_le_nhds]
      with z hz hzU
    obtain ⟨y, hy, rfl⟩ := hz
    rw [orthantValue_coe, heq y hy hzU]
  exact hg.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hevent (by
    rw [orthantValue_coe, heq x hx hxU])

theorem orthantDerivative_eq_fderiv : orthantDerivative_eq_fderivType.{v} := by
  intro n k F _ _ s hs x hx f U hU hxU g hg heq
  exact (hasFDerivWithinAt_orthantValue hx hU hxU hg heq).fderivWithin
    (uniqueDiffOn_orthantDomain hs x.val (mem_image_of_mem Subtype.val hx))

private theorem transition_hasFDerivWithinAt {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    (hr : 1 ≤ r) {c d : CornerChart n M} {p : M}
    (hc : p ∈ c.2.source) (hd : p ∈ d.2.source) (hcd : CornerCompatibleAt r c d) :
    let t := c.2.symm.trans d.2
    HasFDerivWithinAt (orthantValue (fun x => (t x).val))
      (transitionDerivative c d p) (Subtype.val '' t.source) (c.2 p).val := by
  dsimp only
  have hp := transition_source_mem c d hc hd
  obtain ⟨U, hU, hxU, g, hg, heq⟩ := hcd.1 ⟨c.2 p, hp⟩
  have hr' : 1 ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hdg := (hg.contDiffAt (hU.mem_nhds hxU)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hr'))
  have hEq : ∀ y ∈ (c.2.symm.trans d.2).source, y.val ∈ U →
      g y.val = ((c.2.symm.trans d.2) y).val := fun y hy => heq ⟨y, hy⟩
  unfold transitionDerivative
  rw [orthantDerivative_eq_fderiv (c.2.symm.trans d.2).open_source hp
    hU hxU hdg hEq]
  exact hasFDerivWithinAt_orthantValue hp hU hxU hdg hEq

theorem transitionDerivative_id : transitionDerivative_idType.{u} := by
  intro n M _ c p hp
  unfold transitionDerivative
  refine (orthantDerivative_eq_fderiv (c.2.symm.trans c.2).open_source
    (transition_source_mem c c hp hp) isOpen_univ (mem_univ _) differentiableAt_id ?_).trans
    (fderiv_id (x := (c.2 p).val))
  intro y hy _
  exact congrArg Subtype.val (c.2.right_inv hy.1).symm

theorem transitionDerivative_comp : transitionDerivative_compType.{u} := by
  intro r n M _ hr c d e p hc hd he hcd hde hce
  let s := c.2.symm.trans d.2
  let t := d.2.symm.trans e.2
  let a := c.2.symm.trans e.2
  let S := Subtype.val '' (s.source ∩ a.source)
  let f : Euclidean n → Euclidean n := orthantValue (fun x => (s x).val)
  let g : Euclidean n → Euclidean n := orthantValue (fun x => (t x).val)
  let j : Euclidean n → Euclidean n := orthantValue (fun x => (a x).val)
  have hpf : f (c.2 p).val = (d.2 p).val := by
    rw [show f (c.2 p).val = (s (c.2 p)).val from orthantValue_coe _ _,
      show s (c.2 p) = d.2 p from transition_apply c d hc]
  have hmaps : MapsTo f S (Subtype.val '' t.source) := by
    rintro _ ⟨y, ⟨hys, hya⟩, rfl⟩
    let q := c.2.symm y
    have hqd : q ∈ d.2.source := hys.2
    have hqe : q ∈ e.2.source := hya.2
    exact ⟨d.2 q, transition_source_mem d e hqd hqe, (orthantValue_coe (fun x => (s x).val) y).symm⟩
  have hfg : EqOn (g ∘ f) j S := by
    rintro _ ⟨y, ⟨hys, _⟩, rfl⟩
    change g (f y.val) = j y.val
    simp only [f, g, j, orthantValue_coe]
    exact congrArg Subtype.val (transition_apply d e (p := c.2.symm y) hys.2)
  have h1 : HasFDerivWithinAt f (transitionDerivative c d p) S (c.2 p).val :=
    (transition_hasFDerivWithinAt hr hc hd hcd).mono (image_mono inter_subset_left)
  have h2 := transition_hasFDerivWithinAt hr hd he hde
  change HasFDerivWithinAt g _ (Subtype.val '' t.source) (d.2 p).val at h2
  rw [← hpf] at h2
  have h3 : HasFDerivWithinAt j (transitionDerivative c e p) S (c.2 p).val :=
    (transition_hasFDerivWithinAt hr hc he hce).mono (image_mono inter_subset_right)
  have hpS : (c.2 p).val ∈ S :=
    mem_image_of_mem Subtype.val ⟨transition_source_mem c d hc hd, transition_source_mem c e hc he⟩
  have hu := uniqueDiffOn_orthantDomain (s.open_source.inter a.open_source) _ hpS
  exact hu.eq ((h2.comp _ h1 hmaps).congr hfg.symm (hfg hpS).symm) h3

theorem tangentFiber_coordinates : tangentFiber_coordinatesType.{u} := by
  intro r n M _ A hr hA p
  obtain ⟨b, hb, hp⟩ := hA.1 p
  refine ⟨⟨⟨b, hb, hp⟩⟩, ?_⟩
  intro c
  let lift (w : Euclidean n) : tangentFiber A p :=
    ⟨fun d => transitionDerivative c.val d.val p w, by
      intro d e
      change ((transitionDerivative d.val e.val p).comp (transitionDerivative c.val d.val p)) w =
        transitionDerivative c.val e.val p w
      rw [transitionDerivative_comp hr _ _ _ p c.property.2 d.property.2 e.property.2
        (hA.2 _ c.property.1 _ d.property.1) (hA.2 _ d.property.1 _ e.property.1)
        (hA.2 _ c.property.1 _ e.property.1)]⟩
  let e : tangentFiber A p ≃ₗ[ℝ] Euclidean n :=
    { toFun := fun v => v.val c
      invFun := lift
      left_inv := by
        intro v
        apply Subtype.ext
        funext d
        exact v.property c d
      right_inv := fun w => by
        change transitionDerivative c.val c.val p w = w
        rw [transitionDerivative_id c.val p c.property.2]
        rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨e, fun _ => rfl, fun _ _ => rfl⟩

end Derivatives

section Products

open SmoothManifolds.BoundaryData
open SmoothManifolds.CornerProducts
  (ordinaryCoordinates ordinaryCornerChart_source ordinaryCornerChart_val ordinaryCornerChart_inverse)

theorem ordinaryCorner_structure : ordinaryCorner_structureType.{u} :=
  SmoothManifolds.CornerProducts.ordinary_corner_bridge

theorem product_corner_structure : product_corner_structureType.{u,v} :=
  SmoothManifolds.CornerProducts.product_corner_structure

theorem product_corner_projections : product_corner_projectionsType.{u} :=
  SmoothManifolds.CornerProducts.product_projections

theorem ordinaryCoordinates_exists : ordinaryCoordinates_existsType :=
  ⟨fun n a => ⟨ordinaryCoordinates n a⟩,
    fun n => ⟨ordinaryCoordinates (n + 1) .halfSpace,
      SmoothManifolds.CornerProducts.halfSpaceOrthantLinear_zero n⟩⟩

theorem productCoordinates_exists : productCoordinates_existsType :=
  fun n m => ⟨SmoothManifolds.CornerProducts.productCoordinates n m,
    fun k l => ⟨SmoothManifolds.CornerProducts.productLabels k l⟩⟩

private theorem cornerMaximal_eq_of_cross {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A B : Set (CornerChart n M)} (hA : IsSmoothCornerAtlas A) (hB : IsSmoothCornerAtlas B)
    (h : ∀ a ∈ A, ∀ b ∈ B, CornerCompatible a b) :
    cornerMaximalExtension A = cornerMaximalExtension B := by
  apply Subset.antisymm
  · intro c hc b hb
    exact SmoothManifolds.Corners.cornerCompatible_of_cover hA.1 hc
      (fun a ha => SmoothManifolds.Corners.cornerCompatible_symm (h a ha b hb))
  · intro c hc a ha
    exact SmoothManifolds.Corners.cornerCompatible_of_cover hB.1 hc (fun b hb => h a ha b hb)

/-- Conjugate a transition between ordinary models by their orthant coordinates. -/
private theorem ordinary_transition_forward {r : ℕ∞} {n : ℕ} {a b : ModelKind}
    {M : Type u} [TopologicalSpace M] (E : ModelOrthantCoordinates n a)
    (F : ModelOrthantCoordinates n b) {c : ModelChart n a M} {d : ModelChart n b M}
    (h : ModelMapContDiffOn r (c.symm.trans d).source (fun x => (c.symm.trans d) x.val)) :
    let e := (ordinaryCornerChart E c).2.symm.trans (ordinaryCornerChart F d).2
    OrthantMapContDiffOn r e.source (fun x => e x.val) := by
  dsimp only
  intro x
  let c' := ordinaryCornerChart E c
  let d' := ordinaryCornerChart F d
  let p := c'.2.symm x.val
  have hp : p ∈ c.source := by
    rw [← ordinaryCornerChart_source E c]; exact c'.2.map_target x.property.1
  have hp' : p ∈ d.source := by
    rw [← ordinaryCornerChart_source F d]; exact x.property.2
  have hcp : c p ∈ (c.symm.trans d).source := by
    refine ⟨c.map_source hp, ?_⟩
    change c.symm (c p) ∈ d.source
    rwa [c.left_inv hp]
  obtain ⟨U, hU, hpU, H, hH, hAgree⟩ := h ⟨c p, hcp⟩
  let L := E.linearEquiv
  let K := F.linearEquiv
  refine ⟨L.symm ⁻¹' U, hU.preimage L.symm.continuous, ?_,
    fun z => K (H (L.symm z)), ?_, ?_⟩
  · change L.symm x.val.val ∈ U
    rw [ordinaryCornerChart_inverse E c x.val x.property.1]
    exact hpU
  · exact K.contDiff.contDiffOn.comp
      (hH.comp L.symm.contDiff.contDiffOn (fun _ hz => hz)) (mapsTo_univ _ _)
  · intro y hy
    let q := c'.2.symm y.val
    have hq : q ∈ c.source := by
      rw [← ordinaryCornerChart_source E c]; exact c'.2.map_target y.property.1
    have hq' : q ∈ d.source := by
      rw [← ordinaryCornerChart_source F d]; exact y.property.2
    have hiy : L.symm y.val.val = (c q).val :=
      ordinaryCornerChart_inverse E c y.val y.property.1
    change L.symm y.val.val ∈ U at hy
    rw [hiy] at hy
    have hq'' : c q ∈ (c.symm.trans d).source := by
      refine ⟨c.map_source hq, ?_⟩
      change c.symm (c q) ∈ d.source
      rwa [c.left_inv hq]
    have h := hAgree ⟨c q, hq''⟩ hy
    change H (c q).val = (d (c.symm (c q))).val at h
    rw [c.left_inv hq] at h
    change K (H (L.symm y.val.val)) = (d'.2 q).val
    rw [hiy, h, ordinaryCornerChart_val]

/-- Extend an ordinary identity map in its model coordinates, then conjugate
by the ambient identifications of those models with the two orthants. -/
private theorem ordinary_identity_forward
    {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (T : SmoothManifold n b M) (h : IsSmoothMap S T id)
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates n b)
    {c : ModelChart n a M} {d : ModelChart n b M}
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val) :
    let e := (ordinaryCornerChart E c).2.symm.trans (ordinaryCornerChart F d).2
    OrthantMapContDiffOn (⊤ : ℕ∞) e.source (fun x => e x.val) := by
  apply ordinary_transition_forward E F
  intro x
  let p := c.symm x.val
  have hp : p ∈ c.source := c.map_target x.property.1
  have hp' : p ∈ d.source := x.property.2
  obtain ⟨U, hU, hpU, H, hH, hAgree⟩ :=
    (Geo06.ManifoldMaps.chartContDiffAt_iff_modelExtension
      (⊤ : ℕ∞) c d id p hp hp' (h p).1).mp ((h p).2 c hc d hd hp hp')
  have hxU : x.val.val ∈ U := by
    rw [← c.right_inv x.property.1]
    exact hpU
  exact ⟨U, hU, hxU, H, hH, fun y hy => hAgree y.val y.property.1 y.property.2 hy⟩

theorem mixedOrdinaryCorner_structure : mixedOrdinaryCorner_structureType.{u} := by
  intro r n M _ _ _ A E hA
  have h : IsCornerAtlas r (mixedOrdinaryCornerAtlas E A) := by
    constructor
    · intro p
      obtain ⟨c, hc, hp⟩ := hA.1 p
      exact ⟨ordinaryCornerChart (E c.1) c.2, ⟨c, hc, rfl⟩, by simpa using hp⟩
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      obtain ⟨hcd, hdc⟩ := hA.2 c hc d hd
      refine ⟨ordinary_transition_forward (E c.1) (E d.1) hcd, ?_⟩
      rw [symm_transition]
      have hs : (c.2.symm.trans d.2).symm = d.2.symm.trans c.2 := by
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      change ModelMapContDiffOn r (c.2.symm.trans d.2).symm.source
        (fun x => (c.2.symm.trans d.2).symm x.val) at hdc
      rw [hs] at hdc
      exact ordinary_transition_forward (E d.1) (E c.1) hdc
  obtain ⟨hm, hs⟩ := maximalExtensionAt_isMaximal h
  exact ⟨⟨inferInstance, inferInstance, _, hm⟩, rfl, hs⟩

theorem cornerProduct_originalCharts : cornerProduct_originalChartsType.{u,v} := by
  intro n m a b M N _ _ S T E F C
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let := T.topologicalManifold.hausdorff
  let := T.topologicalManifold.secondCountable
  let A := ordinaryCornerAtlas E S.smoothStructure.val
  let B := ordinaryCornerAtlas F T.smoothStructure.val
  have hA : IsSmoothCornerAtlas A :=
    SmoothManifolds.CornerProducts.ordinary_atlas E S.smoothStructure.property.1
  have hB : IsSmoothCornerAtlas B :=
    SmoothManifolds.CornerProducts.ordinary_atlas F T.smoothStructure.property.1
  have h := SmoothManifolds.CornerProducts.product_atlas C A B hA hB
  obtain ⟨hm, hs⟩ := maximalExtensionAt_isMaximal
    (show IsCornerAtlas (⊤ : ℕ∞) (productAtlas C A B) from h)
  refine ⟨⟨inferInstance, inferInstance, _, hm⟩, rfl, ?_⟩
  intro c hc d hd
  refine ⟨hs ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩, by simp, rfl, fun _ => rfl⟩

private theorem ordinary_realizations_eq {n : ℕ}
    {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (T : SmoothManifold n b M)
    (hST : IsSmoothMap S T id) (hTS : IsSmoothMap T S id)
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates n b) :
    cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val) =
      cornerMaximalExtension (ordinaryCornerAtlas F T.smoothStructure.val) := by
  apply cornerMaximal_eq_of_cross
    (SmoothManifolds.CornerProducts.ordinary_atlas E S.smoothStructure.property.1)
    (SmoothManifolds.CornerProducts.ordinary_atlas F T.smoothStructure.property.1)
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
  refine ⟨ordinary_identity_forward S T hST E F hc hd, ?_⟩
  rw [symm_transition]
  exact ordinary_identity_forward T S hTS F E hd hc

private theorem linear_forward {n : ℕ} {M : Type u} [TopologicalSpace M]
    (c d : CornerChart n M) (L : Euclidean n ≃L[ℝ] Euclidean n)
    (h : ∀ p ∈ c.2.source, p ∈ d.2.source → L (c.2 p).val = (d.2 p).val) :
    OrthantMapContDiffOn (⊤ : ℕ∞) (c.2.symm.trans d.2).source
      (fun x => ((c.2.symm.trans d.2) x.val)) := by
  intro x
  refine ⟨univ, isOpen_univ, trivial, L, L.contDiff.contDiffOn, ?_⟩
  intro y _
  let q := c.2.symm y.val
  have hq := c.2.map_target y.property.1
  have hq' : q ∈ d.2.source := y.property.2
  have hy : c.2 q = y.val := c.2.right_inv y.property.1
  change L y.val.val = (d.2 q).val
  rw [← hy]
  exact h q hq hq'

private theorem compatible_of_linear {n : ℕ} {M : Type u} [TopologicalSpace M]
    (c d : CornerChart n M) (L : Euclidean n ≃L[ℝ] Euclidean n)
    (h : ∀ p ∈ c.2.source, p ∈ d.2.source → L (c.2 p).val = (d.2 p).val) :
    CornerCompatible c d := by
  refine ⟨linear_forward c d L h, ?_⟩
  rw [symm_transition]
  refine linear_forward d c L.symm (fun p hp hc => ?_)
  rw [← h p hc hp, L.symm_apply_apply]

/-- A matched chart has the whole domain of its partner. On a cross overlap,
one may therefore factor through a matched chart from either covering atlas. -/
private theorem cross_of_matching {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A B : Set (CornerChart n M)} (hB : IsSmoothCornerAtlas B)
    (hmatch : ∀ a ∈ A, ∃ b ∈ B, a.2.source = b.2.source ∧ CornerCompatible a b) :
    ∀ a ∈ A, ∀ b ∈ B, CornerCompatible a b := by
  intro a ha b hb
  obtain ⟨x, hx, hsrc, hax⟩ := hmatch a ha
  refine compatible_of_cover (A := {x}) (fun p hp _ => ⟨x, rfl, hsrc ▸ hp⟩) ?_ ?_
  · intro y hy
    rw [show y = x from hy]
    exact hax
  · intro y hy
    rw [show y = x from hy]
    exact hB.2 b hb x hx

private theorem product_generators_eq {n m : ℕ} {a b k : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)}
    (hA : IsContDiffAtlas (⊤ : ℕ∞) A) (hB : IsContDiffAtlas (⊤ : ℕ∞) B)
    (D : SmoothManifolds.ProductData.ProductCoordinates n a m b k)
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
    (G : ModelOrthantCoordinates (n + m) k) (C : ProductCoordinateFamily n m) :
    cornerMaximalExtension (ordinaryCornerAtlas G (SmoothManifolds.ProductData.productAtlas D A B)) =
      cornerMaximalExtension (productAtlas C (ordinaryCornerAtlas E A) (ordinaryCornerAtlas F B)) := by
  have hOrd := SmoothManifolds.CornerProducts.ordinary_atlas G
    (SmoothManifolds.productAtlas_isContDiffAtlas D (⊤ : ℕ∞) A B hA hB)
  have hCorner := SmoothManifolds.CornerProducts.product_atlas C _ _
    (SmoothManifolds.CornerProducts.ordinary_atlas E hA)
    (SmoothManifolds.CornerProducts.ordinary_atlas F hB)
  apply cornerMaximal_eq_of_cross hOrd hCorner
  apply cross_of_matching hCorner
  rintro _ ⟨_, ⟨c, hc, d, hd, rfl⟩, rfl⟩
  let x := ordinaryCornerChart E c
  let y := ordinaryCornerChart F d
  refine ⟨SmoothManifolds.CornerProductData.productChart C x y, ⟨x, ⟨c, hc, rfl⟩, y, ⟨d, hd, rfl⟩, rfl⟩, ?_, ?_⟩
  · simp [x, y, SmoothManifolds.productChart_source]
  · let L := D.linearEquiv.trans G.linearEquiv
    let R := (E.linearEquiv.prodCongr F.linearEquiv).trans (C x.1 y.1).linearEquiv
    refine compatible_of_linear _ _ (L.symm.trans R) (fun p _ _ => ?_)
    change R (L.symm (L ((c p.1).val, (d p.2).val))) = R ((c p.1).val, (d p.2).val)
    rw [L.symm_apply_apply]

theorem ordinaryProduct_eq_cornerProduct :
    ordinaryProduct_eq_cornerProductType.{u,v} := by
  intro n m a b a' b' k M N _ _ S T S' T' hSS hSS' hTT hTT' D P hP E F G C
  let E' := ordinaryCoordinates n a'
  let F' := ordinaryCoordinates m b'
  rw [ordinary_realizations_eq S S' hSS hSS' E E',
    ordinary_realizations_eq T T' hTT hTT' F F']
  let A := S'.smoothStructure.val
  let B := T'.smoothStructure.val
  let J := SmoothManifolds.ProductData.productAtlas D A B
  let U := ordinaryCornerAtlas E' A
  let V := ordinaryCornerAtlas F' B
  have hA := S'.smoothStructure.property.1
  have hB := T'.smoothStructure.property.1
  have hJ := SmoothManifolds.productAtlas_isContDiffAtlas D (⊤ : ℕ∞) A B hA hB
  have hUJ := SmoothManifolds.CornerProducts.ordinary_atlas G hJ
  have hUP := SmoothManifolds.CornerProducts.ordinary_atlas G P.smoothStructure.property.1
  have hJP : J ⊆ P.smoothStructure.val := by
    rw [hP]
    exact SmoothManifolds.subset_maximalExtension hJ
  have hU : IsSmoothCornerAtlas U := SmoothManifolds.CornerProducts.ordinary_atlas E' hA
  have hV : IsSmoothCornerAtlas V := SmoothManifolds.CornerProducts.ordinary_atlas F' hB
  have hProdU : productAtlas C U V ⊆
      productAtlas C (cornerMaximalExtension U) (cornerMaximalExtension V) := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension hU hx,
      y, SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension hV hy, rfl⟩
  calc
    cornerMaximalExtension (ordinaryCornerAtlas G P.smoothStructure.val) =
        cornerMaximalExtension (ordinaryCornerAtlas G J) :=
      (SmoothManifolds.CornerProducts.cornerMaximalExtension_of_subset hUJ hUP (image_mono hJP)).symm
    _ = cornerMaximalExtension (productAtlas C U V) :=
      product_generators_eq hA hB D E' F' G C
    _ = cornerMaximalExtension (productAtlas C (cornerMaximalExtension U) (cornerMaximalExtension V)) :=
      SmoothManifolds.CornerProducts.cornerMaximalExtension_of_subset
        (SmoothManifolds.CornerProducts.product_atlas C _ _ hU hV)
        (SmoothManifolds.CornerProducts.product_atlas C _ _
          (SmoothManifolds.Corners.cornerMaximalExtension_isSmoothAtlas hU)
          (SmoothManifolds.Corners.cornerMaximalExtension_isSmoothAtlas hV)) hProdU

theorem exists_rightBoundaryless_cornerComparison :
    exists_rightBoundaryless_cornerComparisonType.{u,v} := by
  intro n m a b M N _ _ S T hT
  obtain ⟨T', hTT', hT'T, D, P, hPA, hPS, _, _, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_rightBoundaryless.{u,v,u} S T hT
  have hSS : IsSmoothMap S S id :=
    Geo06.ManifoldMaps.manifoldContDiff_id ⊤ S.smoothStructure.val S.smoothStructure.property.1
  exact ⟨T', hTT', hT'T, D, P, hPA, hPA.symm ▸ hPS,
    ordinaryProduct_eq_cornerProduct S T S T' hSS hSS hTT' hT'T D P hPS⟩

theorem exists_leftBoundaryless_cornerComparison :
    exists_leftBoundaryless_cornerComparisonType.{u,v} := by
  intro n m a b M N _ _ S T hS
  obtain ⟨S', hSS', hS'S⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_boundaryless_euclidean_smoothManifold S hS
  obtain ⟨D, P, hPA, hPS⟩ :=
    SmoothManifolds.exists_ordinaryProduct_smoothManifold S' T (Or.inl rfl)
  have hTT : IsSmoothMap T T id :=
    Geo06.ManifoldMaps.manifoldContDiff_id ⊤ T.smoothStructure.val T.smoothStructure.property.1
  exact ⟨S', hSS', hS'S, D, P, hPA, hPA.symm ▸ hPS,
    ordinaryProduct_eq_cornerProduct S T S' T hSS' hS'S hTT hTT D P hPS⟩

theorem exists_boundaryless_cornerComparison :
    exists_boundaryless_cornerComparisonType.{u,v} := by
  intro n m a b M N _ _ S T hS hT
  obtain ⟨S', T', hSS', hS'S, hTT', hT'T, D, P, hPA, hPS, _, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_boundaryless.{u,v,u} S T hS hT
  exact ⟨S', T', hSS', hS'S, hTT', hT'T, D, P, hPA, hPA.symm ▸ hPS,
    ordinaryProduct_eq_cornerProduct S T S' T' hSS' hS'S hTT' hT'T D P hPS⟩

end Products

abbrev CornerChart : CornerChartType.{u} := CornerChartValue
abbrev CornerManifold : CornerManifoldType.{u} := CornerManifoldValue
def CornerCompatibleAt : CornerCompatibleAtType.{u} := CornerCompatibleAtValue
def IsCornerAtlas : IsCornerAtlasType.{u} := IsCornerAtlasValue
def maximalExtensionAt : maximalExtensionAtType.{u} := maximalExtensionAtValue
def IsMaximalCornerAtlas : IsMaximalCornerAtlasType.{u} := IsMaximalCornerAtlasValue
abbrev CornerManifoldAt : CornerManifoldAtType.{u} := CornerManifoldAtValue
def CornerMapContDiffIn : CornerMapContDiffInType.{u,v} := CornerMapContDiffInValue.{u,v}
noncomputable def orthantDerivative : orthantDerivativeType.{v} := orthantDerivativeValue
noncomputable def transitionDerivative : transitionDerivativeType.{u} :=
  transitionDerivativeValue
noncomputable def tangentFiber : tangentFiberType.{u} := tangentFiberValue
def ordinaryCornerChart : ordinaryCornerChartType.{u} := ordinaryCornerChartValue
def productChart : productChartType.{u,v} := productChartValue

def mixedOrdinaryCornerAtlas : mixedOrdinaryCornerAtlasType.{u} :=
  mixedOrdinaryCornerAtlasValue

end Geo06.CornerManifolds
