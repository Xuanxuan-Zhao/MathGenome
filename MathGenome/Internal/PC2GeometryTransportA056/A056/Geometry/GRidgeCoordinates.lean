import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GRidgeCoordinates
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
namespace Ridge
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P Q F : Set V} {x y u v : V} {K L : ConvexBody V}

theorem max_iff (hx : x ∈ P) : x ∈ exposedFace P u ↔ u ∈ normalCone P x := by
  simp [exposedFace, normalCone, hx, inner_sub_right, sub_nonpos]

theorem face (hc : Convex ℝ P) (u : V) : IsFace P (exposedFace P u) := by
  have h : IsExposed ℝ P (exposedFace P u) := fun _ => ⟨innerSL ℝ u, rfl⟩
  exact ⟨h.convex hc, h.isExtreme⟩

theorem exp_poly (hp : IsPolytope P) (u : V) : IsPolytope (exposedFace P u) :=
  ⟨face_polyhedral hp.1 (face hp.1.convex u), hp.2.subset (fun _ h => h.1)⟩

theorem vertex (hp : IsPolytope P) (hn : P.Nonempty) : (P.extremePoints ℝ).Nonempty := by
  by_contra h
  have e := polytope_eq_convexHull_vertices hp hn
  rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at e
  exact hn.ne_empty e

theorem match_vertex (hp : IsPolytope P) (hf : SameNormalFan P Q)
    (hx : x ∈ P.extremePoints ℝ) :
    ∃ y ∈ Q.extremePoints ℝ, normalCone P x = normalCone Q y := by
  have incl {A B : Set V} (he : SameNormalFan A B) {z : V} (hz : z ∈ A.extremePoints ℝ) :
      ∃ w ∈ B.extremePoints ℝ, normalCone A z ⊆ normalCone B w := by
    have hc : Convex ℝ (normalCone A z) := by
      intro a ha b hb r s hr hs _ t ht
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr (ha t ht))
        (mul_nonpos_of_nonneg_of_nonpos hs (hb t ht))
    have hm : normalCone A z ∈ normalFan A := ⟨z,hz,hc,IsExtreme.rfl⟩
    rw [show normalFan A = normalFan B from he] at hm
    obtain ⟨w,hw,h⟩ := hm
    exact ⟨w,hw,h.2.subset⟩
  obtain ⟨y,hy,h⟩ := incl hf hx
  obtain ⟨z,hz,k⟩ := incl (show normalFan Q = normalFan P from Eq.symm hf) hy
  obtain ⟨u,hu⟩ := face_exposed hp.1
    (show IsFace P {x} from ⟨convex_singleton _, isExtreme_singleton.mpr hx⟩) (Set.singleton_nonempty _)
  have he : z = x := show z ∈ ({x} : Set V) by
    rw [hu]
    exact (max_iff hz.1).mpr (k (h ((max_iff hx.1).mp (hu ▸ Set.mem_singleton x))))
  subst z
  exact ⟨y,hy,Set.Subset.antisymm h k⟩

theorem tilt (hp : IsPolytope P) (hx : x ∈ exposedFace P u) :
    v ∈ normalCone (exposedFace P u) x ↔ ∃ t : ℝ, v + t • u ∈ normalCone P x := by
  constructor
  · intro hv
    obtain ⟨t,ht⟩ := ((finite_vertices hp.1).image
      (fun z => ⟪v,z-x⟫ / (-⟪u,z-x⟫))).bddAbove
    refine ⟨t, (max_iff hx.1).mp ⟨hx.1, ?_⟩⟩
    have hc : Convex ℝ {z | ⟪v + t • u,z⟫ ≤ ⟪v + t • u,x⟫} :=
      convex_halfSpace_le (innerSL ℝ (v + t • u)).isLinear _
    suffices P ⊆ {z | ⟪v + t • u,z⟫ ≤ ⟪v + t • u,x⟫} from fun _ hz => this hz
    rw [polytope_eq_convexHull_vertices hp ⟨x,hx.1⟩]
    apply convexHull_min _ hc
    intro z hz
    change ⟪_,z⟫ ≤ ⟪_,x⟫
    rw [← sub_nonpos, ← inner_sub_right, inner_add_left, real_inner_smul_left]
    rcases (((max_iff hx.1).mp hx) z hz.1).lt_or_eq with h|h
    · have hh := (div_le_iff₀ (neg_pos.mpr h)).mp (ht (Set.mem_image_of_mem _ hz))
      linarith
    · rw [h, mul_zero, add_zero]
      rw [inner_sub_right, sub_eq_zero] at h
      exact hv z ⟨hz.1,fun w hw => h.symm ▸ hx.2 w hw⟩
  · rintro ⟨t,ht⟩ z hz
    have h := ht z hz.1
    have he : ⟪u,z-x⟫ = 0 := by
      rw [inner_sub_right, sub_eq_zero]
      exact le_antisymm (hx.2 z hz.1) (hz.2 x hx.1)
    rwa [inner_add_left, real_inner_smul_left, he, mul_zero, add_zero] at h

def Matches (P Q : Set V) : Prop :=
  ∀ x ∈ P.extremePoints ℝ, ∃ y ∈ Q.extremePoints ℝ, normalCone P x = normalCone Q y

theorem Matches.fan (h : Matches P Q) : normalFan P ⊆ normalFan Q := by
  rintro C ⟨x,hx,hc⟩
  obtain ⟨y,hy,e⟩ := h x hx
  exact ⟨y,hy,e ▸ hc⟩

theorem Matches.restrict (h : Matches P Q) (hp : IsPolytope P) (hq : IsPolytope Q) (u : V) :
    Matches (exposedFace P u) (exposedFace Q u) := by
  intro x hx
  rw [(face hp.1.convex u).2.extremePoints_eq] at hx
  obtain ⟨y,hy,e⟩ := h x hx.2
  have hy' := (max_iff (u := u) hy.1).mpr (e ▸ (max_iff hx.2.1).mp hx.1)
  refine ⟨y, ?_, ?_⟩
  · rw [(face hq.1.convex u).2.extremePoints_eq]
    exact ⟨hy',hy⟩
  · ext v
    rw [tilt hp hx.1, tilt hq hy', e]

theorem perp (hx : x ∈ P) :
    v ∈ (affineDirection P)ᗮ ↔ v ∈ normalCone P x ∧ -v ∈ normalCone P x := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h
    have he (y) (hy : y ∈ P) : ⟪v,y-x⟫ = 0 :=
      h _ (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy) (subset_affineSpan ℝ _ hx))
    exact ⟨fun y hy => (he y hy).le, fun y hy => by rw [inner_neg_left, he y hy, neg_zero]⟩
  · rintro ⟨h,k⟩
    have hs : affineDirection P ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
      rw [affineDirection,direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
      rintro _ ⟨y,hy,rfl⟩
      have hh := k y hy
      rw [inner_neg_left, neg_nonpos] at hh
      exact le_antisymm (h y hy) hh
    exact fun _ hz => hs hz

theorem Matches.dim (h : Matches P Q) (hp : IsPolytope P) (hn : P.Nonempty) :
    Q.Nonempty ∧ affineDim P = affineDim Q := by
  obtain ⟨x,hx⟩ := vertex hp hn
  obtain ⟨y,hy,e⟩ := h x hx
  have he : (affineDirection P)ᗮ = (affineDirection Q)ᗮ := by
    ext v
    rw [perp hx.1,perp hy.1,e]
  have hd := congrArg Submodule.orthogonal he
  rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at hd
  exact ⟨⟨y,hy.1⟩,congrArg (fun W : Submodule ℝ V => Module.finrank ℝ W) hd⟩

theorem support_eq (K : ConvexBody V) (u : V) :
    supportFace K u = exposedFace (K : Set V) u := by
  ext x
  have hb := (K.isCompact.image (show Continuous (fun z : V => ⟪z,u⟫) by fun_prop)).bddAbove
  constructor
  · rintro ⟨hx,e⟩
    refine ⟨hx,fun y hy => ?_⟩
    rw [real_inner_comm, real_inner_comm x u,e]
    exact le_csSup hb (Set.mem_image_of_mem _ hy)
  · rintro ⟨hx,h⟩
    refine ⟨hx, Eq.symm (IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hx,?_⟩)⟩
    rintro _ ⟨z,hz,rfl⟩
    change ⟪z,u⟫ ≤ ⟪x,u⟫
    rw [real_inner_comm u z, real_inner_comm u x]
    exact h z hz

theorem bound (hx : x ∈ K) (u : V) : ⟪x,u⟫ ≤ bodySupport K u :=
  le_csSup (K.isCompact.image (show Continuous (fun z : V => ⟪z,u⟫) by fun_prop)).bddAbove
    (Set.mem_image_of_mem _ hx)

theorem sf (K : ConvexBody V) (u : V) : IsFace (K : Set V) (supportFace K u) :=
  support_eq K u ▸ face K.convex u

theorem sp (hp : IsPolytope (K : Set V)) (u : V) : IsPolytope (supportFace K u) := by
  rw [support_eq]
  exact exp_poly hp u

theorem sm (hp : IsPolytope (K : Set V)) (hq : IsPolytope (L : Set V))
    (hf : SameNormalFan (K : Set V) (L : Set V)) (u : V) :
    Matches (supportFace K u) (supportFace L u) := by
  rw [support_eq,support_eq]
  exact Matches.restrict (fun _ hx => match_vertex hp hf hx) hp hq u

theorem inter_eq (h : (supportFace K u ∩ supportFace K v).Nonempty) :
    supportFace K u ∩ supportFace K v = exposedFace (supportFace K u) v := by
  obtain ⟨z,hz,hz'⟩ := h
  rw [support_eq K v] at hz' ⊢
  ext x
  exact ⟨fun hx => ⟨hx.1, fun y hy => hx.2.2 y hy.1⟩,
    fun hx => ⟨hx.1,hx.1.1,fun y hy => (hz'.2 y hy).trans (hx.2 z hz)⟩⟩

theorem fullDim (h : IsFullPolytope P) : affineDim P = Module.finrank ℝ V := by
  rw [affineDim, h.1.1.convex.interior_nonempty_iff_affineSpan_eq_top.mp h.2,
    AffineSubspace.direction_top, finrank_top]

theorem transfer (hp : IsFullPolytope (K : Set V)) (hq : IsFullPolytope (L : Set V))
    (hf : SameNormalFan (K : Set V) (L : Set V)) (hi : IsFacet (K : Set V) (supportFace K u)) :
    IsFacet (L : Set V) (supportFace L u) := by
  obtain ⟨hn,hd⟩ := (sm hp.1 hq.1 hf u).dim (sp hp.1 u) hi.2.1
  have e := hi.2.2.2
  rw [fullDim hp,hd,← fullDim hq] at e
  exact ⟨sf L u,hn,fun he => by rw [he] at e; omega,e⟩

def liftF (K : ConvexBody V) (u : V) : (ℝ ∙ u)ᗮ →ᵃ[ℝ] V :=
  ⟨fun z => z.val + bodySupport K u • u, (ℝ ∙ u)ᗮ.subtype, fun _ _ => add_assoc _ _ _⟩

theorem inj (K : ConvexBody V) (u : V) : Function.Injective (liftF K u) :=
  fun _ _ h => Subtype.ext (add_right_cancel h)

variable {hu : ‖u‖ = 1}

theorem mem {z : (ℝ ∙ u)ᗮ} :
    z ∈ translatedFace K u hu ↔ liftF K u z ∈ supportFace K u := by
  constructor
  · rintro ⟨x,hx,h⟩
    rwa [show liftF K u z = x from (sub_eq_iff_eq_add.mp h).symm]
  · intro hz
    exact ⟨_,hz,add_sub_cancel_right _ _⟩

theorem image (K : ConvexBody V) (hu : ‖u‖ = 1) :
    liftF K u '' translatedFace K u hu = supportFace K u := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact mem.mp hz
  · intro hx
    have hz : x - bodySupport K u • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq,hu,hx.2]
      simp
    exact ⟨⟨_,hz⟩,⟨x,hx,rfl⟩,sub_add_cancel _ _⟩

theorem dim_image (K : ConvexBody V) (S : Set (ℝ ∙ u)ᗮ) :
    affineDim (liftF K u '' S) = affineDim S := by
  rw [affineDim,← AffineSubspace.map_span, AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective (liftF K u).linear
    (show Function.Injective (ℝ ∙ u)ᗮ.subtype from Subtype.val_injective) _).finrank_eq.symm

theorem dimT (K : ConvexBody V) (hu : ‖u‖ = 1) :
    affineDim (translatedFace K u hu) = affineDim (supportFace K u) := by
  rw [← dim_image K, image]

theorem rank (hu : ‖u‖ = 1) : Module.finrank ℝ (ℝ ∙ u)ᗮ + 1 = Module.finrank ℝ V := by
  have e := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (show u ≠ 0 by intro h; simp [h] at hu),add_comm] at e
  exact e

theorem interiorT (hp : IsFullPolytope (K : Set V)) (hi : IsFacet (K : Set V) (supportFace K u))
    (hu : ‖u‖ = 1) : (interior (translatedFace K u hu)).Nonempty := by
  have hc : Convex ℝ (translatedFace K u hu) := by
    rw [show translatedFace K u hu = liftF K u ⁻¹' supportFace K u from Set.ext fun _ => mem]
    exact hi.1.1.affine_preimage _
  have hn := hi.2.1
  rw [← image K hu, Set.image_nonempty] at hn
  apply hc.interior_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    (hn.mono (subset_affineSpan ℝ _))).mp
  apply Submodule.eq_top_of_finrank_eq
  change affineDim _ = _
  rw [dimT]
  exact Nat.add_right_cancel (hi.2.2.2.trans ((fullDim hp).trans (rank hu).symm))

theorem extremeT {z : (ℝ ∙ u)ᗮ} :
    z ∈ (translatedFace K u hu).extremePoints ℝ ↔ liftF K u z ∈ (supportFace K u).extremePoints ℝ := by
  rw [← image K hu]
  constructor
  · intro hz
    refine ⟨Set.mem_image_of_mem _ hz.1,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hs
    rw [← image_openSegment] at hs
    exact congrArg _ (hz.2 ha hb (((inj K u).mem_set_image).mp hs))
  · intro hz
    refine ⟨((inj K u).mem_set_image).mp hz.1,?_⟩
    intro a ha b hb hs
    apply inj K u
    apply hz.2 (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
    rw [← image_openSegment]
    exact Set.mem_image_of_mem _ hs

theorem coneT (K : ConvexBody V) (hu : ‖u‖ = 1) (z w : (ℝ ∙ u)ᗮ) :
    w ∈ normalCone (translatedFace K u hu) z ↔ w.val ∈ normalCone (supportFace K u) (liftF K u z) := by
  rw [← image K hu]
  simp only [normalCone,Set.mem_ofPred_eq, Set.forall_mem_image, show ∀ z, liftF K u z = z.val + bodySupport K u • u from fun _ => rfl,
    add_sub_add_right_eq_sub]
  rfl

theorem matchesT (h : Matches (supportFace K u) (supportFace L u)) (hu : ‖u‖ = 1) :
    Matches (translatedFace K u hu) (translatedFace L u hu) := by
  intro z hz
  obtain ⟨y,hy,e⟩ := h _ (extremeT.mp hz)
  obtain ⟨w,_,rfl⟩ := (show y ∈ liftF L u '' translatedFace L u hu by rw [image]; exact hy.1)
  refine ⟨w,extremeT.mpr hy,?_⟩
  ext a
  rw [coneT,coneT,e]

variable {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ}

theorem roweq (hp : IsFullPolytope P) (ha : IsIrredundantPresentation P a b) :
    P = rowPolyhedron a b := by
  ext z
  rw [ha.1, hp.1.1.convex.interior_nonempty_iff_affineSpan_eq_top.mp hp.2]
  simp

theorem count (hp : IsFullPolytope P) (ha : IsIrredundantPresentation P a b)
    (hx : x ∈ P) :
    (activeIndices a b x).encard = {F : Set V | IsFacet P F ∧ x ∈ F}.encard := by
  have h := facet_bijection hp.1.1 ⟨x,hx⟩ ha
  let f := fun i => {z ∈ P | ⟪a i,z⟫ = b i}
  have e : {F : Set V | IsFacet P F ∧ x ∈ F} = f '' activeIndices a b x := by
    ext F
    constructor
    · rintro ⟨hf,hx'⟩
      obtain ⟨i,_,rfl⟩ := h.2.2 hf
      exact ⟨i,hx'.2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨h.1 (Set.mem_univ i),hx,hi⟩
  rw [e, Set.InjOn.encard_image (h.2.1.mono (Set.subset_univ _))]

theorem lower (hp : IsFullPolytope P) (ha : IsIrredundantPresentation P a b)
    (hx : x ∈ P.extremePoints ℝ) : Module.finrank ℝ V ≤ Nat.card (activeIndices a b x) := by
  have he := roweq hp ha
  rw [he] at hx
  have hk := (vertex_iff_active_kernel hx.1).mp hx
  have hd : affineDirection (rowPolyhedron a b) = ⊤ := by
    rw [← he,affineDirection,hp.1.1.convex.interior_nonempty_iff_affineSpan_eq_top.mp hp.2,
      AffineSubspace.direction_top]
  let f : V →ₗ[ℝ] (↥(activeIndices a b x) → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (a i.val)).toLinearMap
  have hin : Function.Injective f := by
    intro y z h
    apply sub_eq_zero.mp
    change y - z ∈ ({0} : Set V)
    rw [← hk]
    refine ⟨by rw [hd]; trivial,?_⟩
    intro i hi
    rw [inner_sub_right, sub_eq_zero]
    exact congrFun h ⟨i,hi⟩
  letI := Fintype.ofFinite ↥(activeIndices a b x)
  simpa [Module.finrank_pi,Nat.card_eq_fintype_card] using LinearMap.finrank_le_finrank_of_injective hin

theorem presentation (hp : IsPolyhedron P) :
    ∃ (ι : Type) (_ : Finite ι) (a : ι → V) (b : ι → ℝ), IsIrredundantPresentation P a b := by
  obtain ⟨ι,_,a,b,rfl⟩ := hp
  obtain ⟨S,h⟩ := delete_redundant_rows (a := a) (b := b) (P := rowPolyhedron a b)
    (fun x => ⟨fun hx => ⟨subset_affineSpan ℝ _ hx,hx⟩, fun hx => hx.2⟩)
  exact ⟨S,inferInstance,_,_,h⟩

theorem plane (K : ConvexBody V) (hu : ‖u‖ = 1) (z : (ℝ ∙ u)ᗮ) :
    ⟪liftF K u z,u⟫ = bodySupport K u := by
  change ⟪z.val + _,u⟫ = _
  rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property,
    real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  simp

theorem simpleT (hp : IsSimplePolytope (K : Set V))
    (hi : IsFacet (K : Set V) (supportFace K u)) (hu : ‖u‖ = 1) :
    IsSimplePolytope (translatedFace K u hu) := by
  classical
  obtain ⟨ι,_,a,b,ha⟩ := presentation hp.1.1.1
  let A := fun i => (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (a i)
  let B := fun i => b i - ⟪a i,bodySupport K u • u⟫
  let F := translatedFace K u hu
  have er (z : (ℝ ∙ u)ᗮ) (i : ι) :
      ⟪A i,z⟫ = B i ↔ ⟪a i,liftF K u z⟫ = b i := by
    unfold A B
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,eq_sub_iff_add_eq,
      ← inner_add_right]
    rfl
  have e : F = rowPolyhedron A B := by
    ext z
    rw [show z ∈ F ↔ liftF K u z ∈ (K : Set V) from
      mem.trans ⟨fun h => h.1,fun h => ⟨h,plane K hu z⟩⟩,roweq hp.1 ha]
    change (∀ i, ⟪a i,z.val + bodySupport K u • u⟫ ≤ b i) ↔ ∀ i, ⟪A i,z⟫ ≤ B i
    apply forall_congr'
    intro i
    unfold A B
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,le_sub_iff_add_le,inner_add_right]
  have his : Isometry (liftF K u) := by
    apply Isometry.of_dist_eq
    intro z w
    exact dist_add_right _ _ _
  have hf : IsFullPolytope F :=
    ⟨⟨⟨ι,inferInstance,A,B,e⟩, (his.antilipschitz.isBounded_preimage K.isCompact.isBounded).subset
      (fun _ hz => (mem.mp hz).1)⟩,interiorT hp.1 hi hu⟩
  obtain ⟨S,hs⟩ := delete_redundant_rows (a := A) (b := B) (P := F)
    (fun z => ⟨fun hz => ⟨subset_affineSpan ℝ _ hz,e ▸ hz⟩,fun hz => e.symm ▸ hz.2⟩)
  refine ⟨hf,?_⟩
  intro z hz
  have hx := hi.1.2.extremePoints_subset_extremePoints (extremeT.mp hz)
  let I := activeIndices a b (liftF K u z)
  let J := activeIndices (fun i : S => A i) (fun i : S => B i) z
  let f : J → I := fun j => ⟨j.val.val,(er z _).mp j.property⟩
  have hin : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun q : I => q.val) h))
  have hn : ¬ Function.Surjective f := by
    obtain ⟨i,_,he⟩ := (facet_bijection hp.1.1.1 K.nonempty ha).2.2
      (show supportFace K u ∈ {G | IsFacet (K : Set V) G} from hi)
    have hall (w) (hw : w ∈ F) : ⟪a i,liftF K u w⟫ = b i := by
      have hm := mem.mp (show w ∈ translatedFace K u hu from hw)
      rw [← he] at hm
      exact hm.2
    intro sur
    obtain ⟨j,hj⟩ := sur ⟨i,hall z hz.1⟩
    have ej : j.val.val = i := congrArg Subtype.val hj
    apply (hs.row_facet hf.1.1.convex ⟨z,hz.1⟩ j.val).2.2.1
    exact Set.Subset.antisymm (fun _ h => h.1) fun w hw =>
      ⟨hw,(er w _).mpr (ej.symm ▸ hall w hw)⟩
  letI := Fintype.ofFinite ↥I
  letI := Fintype.ofFinite ↥J
  have hlt : Nat.card J < Nat.card I := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective f hin hn
  have hI : Nat.card I = Module.finrank ℝ V := by
    have hh : I.encard = Module.finrank ℝ V := (count hp.1 ha hx.1).trans (hp.2 _ hx)
    rw [Set.encard,ENat.card_eq_coe_natCard] at hh
    exact_mod_cast hh
  have hJ : Nat.card J = Module.finrank ℝ (ℝ ∙ u)ᗮ :=
    le_antisymm (by have := rank hu; omega) (lower hf hs hz)
  rw [← count hf hs hz.1]
  change J.encard = _
  rw [Set.encard,ENat.card_eq_coe_natCard,hJ]

end Ridge
open Ridge

theorem simple_common :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : ConvexBody V), 2 ≤ Module.finrank ℝ V →
    IsSimplePolytope (K : Set V) → IsSimplePolytope (L : Set V) →
    SameNormalFan (K : Set V) (L : Set V) → ∀ i : unitFacetNormals K,
    IsSimplePolytope (translatedFace L i.val i.property.1) ∧
    SameNormalFan (translatedFace K i.val i.property.1) (translatedFace L i.val i.property.1) := by
  intro V _ _ _ K L _ hp hq hf i
  exact ⟨simpleT hq (transfer hp.1 hq.1 hf i.property.2) i.property.1,
    Set.Subset.antisymm (matchesT (sm hp.1.1 hq.1.1 hf _) i.property.1).fan
      (matchesT (sm hq.1.1 hp.1.1 (Eq.symm hf) _) i.property.1).fan⟩

namespace Ridge
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K L : ConvexBody V} {u v : V}

theorem move_inter (hp : IsPolytope (K : Set V)) (hq : IsPolytope (L : Set V))
    (hf : SameNormalFan (K : Set V) (L : Set V))
    (hn : (supportFace K u ∩ supportFace K v).Nonempty) :
    (supportFace L u ∩ supportFace L v).Nonempty ∧
    affineDim (supportFace K u ∩ supportFace K v) = affineDim (supportFace L u ∩ supportFace L v) := by
  have he := inter_eq hn
  rw [he] at hn ⊢
  obtain ⟨x,hx⟩ := vertex (exp_poly (sp hp u) v) hn
  have hx' := (sf K u).2.extremePoints_subset_extremePoints
    ((face (sf K u).1 v).2.extremePoints_subset_extremePoints hx)
  obtain ⟨y,hy,e⟩ := match_vertex hp hf hx'
  have h : (supportFace L u ∩ supportFace L v).Nonempty := by
    have hx'' := hx.1
    rw [← he, support_eq, support_eq] at hx''
    rw [support_eq,support_eq]
    exact ⟨y,(max_iff hy.1).mpr (e ▸ (max_iff hx'.1).mp hx''.1),
      (max_iff hy.1).mpr (e ▸ (max_iff hx'.1).mp hx''.2)⟩
  rw [inter_eq h]
  exact ((sm hp hq hf u).restrict (sp hp u) (sp hq u) v).dim (exp_poly (sp hp u) v) hn

theorem positive (hp : IsFullPolytope (K : Set V)) {i j : unitFacetNormals K}
    (h : RidgeAdjacent K i j) :
    0 < 1 - ⟪i.val,j.val⟫ ^ 2 := by
  let c := ⟪i.val,j.val⟫
  have ne : j.val - c • i.val ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp e
    obtain ⟨x,hx,hx'⟩ := h.1
    have he : supportFace K i.val ∩ supportFace K j.val = supportFace K i.val := by
      apply Set.inter_eq_left.mpr
      intro y hy
      refine ⟨hy.1,?_⟩
      rw [← hx'.2,eq,real_inner_smul_right,real_inner_smul_right,hx.2,hy.2]
    have hd := h.2
    have hd' := i.property.2.2.2.2
    rw [he] at hd
    rw [fullDim hp] at hd'
    omega
  have hh : ‖j.val - c • i.val‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul,real_inner_smul_right, real_inner_comm i.val j.val,
      i.property.1,j.property.1,Real.norm_eq_abs,mul_one,sq_abs]
    unfold c
    ring
  exact hh ▸ sq_pos_of_pos (norm_pos_iff.mpr ne)

theorem unit_projection (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 0 < 1 - ⟪u,v⟫ ^ 2) :
    let c := ⟪u,v⟫
    let d := Real.sqrt (1 - c^2)
    ∃ w : (ℝ ∙ u)ᗮ, w.val = d⁻¹ • (v - c • u) ∧ ‖w‖ = 1 := by
  intro c d
  have hd : 0 < d := Real.sqrt_pos.mpr h
  have ho : d⁻¹ • (v - c • u) ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,real_inner_smul_left,inner_sub_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,hu,real_inner_comm u v]
    simp [c]
  refine ⟨⟨_,ho⟩,rfl,?_⟩
  change ‖d⁻¹ • (v - c • u)‖ = 1
  have he : ‖v - c • u‖ = d := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_sub_sq_real, norm_smul, real_inner_smul_right,
      real_inner_comm u v,hu,hv,Real.norm_eq_abs,mul_one,sq_abs]
    unfold d c
    congr 1
    ring
  rw [norm_smul,he,norm_inv,Real.norm_eq_abs,abs_of_pos hd,inv_mul_cancel₀ hd.ne']

theorem eval (L : ConvexBody V) (z w : (ℝ ∙ u)ᗮ) {d : ℝ}
    (hw : w.val = d⁻¹ • (v - ⟪u,v⟫ • u)) :
    ⟪z,w⟫ = (⟪liftF L u z,v⟫ - ⟪u,v⟫ * bodySupport L u) / d := by
  change ⟪z.val,w.val⟫ = (⟪z.val + bodySupport L u • u,v⟫ - _) / _
  rw [hw,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property,inner_add_left,
    real_inner_smul_left]
  ring

theorem ridge (hu : ‖u‖ = 1) (hi : IsFacet (L : Set V) (supportFace L u))
    (hq : IsFullPolytope (L : Set V))
    (hn : (supportFace L u ∩ supportFace L v).Nonempty)
    (hr : affineDim (supportFace L u ∩ supportFace L v) + 2 = Module.finrank ℝ V)
    {d : ℝ} (hd : 0 < d) (w : (ℝ ∙ u)ᗮ)
    (hw : w.val = d⁻¹ • (v - ⟪u,v⟫ • u)) :
    let F := translatedFace L u hu
    let t := (bodySupport L v - ⟪u,v⟫ * bodySupport L u) / d
    IsGreatest ((fun x => ⟪x,w⟫) '' F) t ∧
    IsFacet F {x ∈ F | ⟪x,w⟫ = t} ∧
    ∀ x ∈ F, ⟪x,w⟫ = t ↔ liftF L u x ∈ supportFace L v := by
  intro F t
  let G := {x ∈ F | ⟪x,w⟫ = t}
  have hle (x) (hx : x ∈ F) : ⟪x,w⟫ ≤ t := by
    rw [eval L x w hw]
    exact div_le_div_of_nonneg_right (sub_le_sub (bound (mem.mp hx).1 v) le_rfl) hd.le
  have he (x) (hx : x ∈ F) : ⟪x,w⟫ = t ↔ liftF L u x ∈ supportFace L v := by
    rw [eval L x w hw]
    unfold t
    rw [div_left_inj' hd.ne',sub_left_inj]
    exact ⟨fun e => ⟨(mem.mp hx).1,e⟩, fun h => h.2⟩
  have ei : liftF L u '' G = supportFace L u ∩ supportFace L v := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem.mp hx.1,(he x hx.1).mp hx.2⟩
    · rintro ⟨hy,hy'⟩
      rw [← image L hu] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨x,⟨hx,(he x hx).mpr hy'⟩,rfl⟩
  rw [← ei,Set.image_nonempty] at hn
  obtain ⟨z,hz⟩ := hn
  have hdim : affineDim G + 1 = affineDim F := by
    rw [← ei,dim_image] at hr
    have hh := hi.2.2.2
    rw [fullDim hq,← dimT L hu] at hh
    change affineDim F + 1 = _ at hh
    omega
  refine ⟨⟨⟨z,hz.1,hz.2⟩,?_⟩,⟨?_,⟨z,hz⟩,?_,hdim⟩,he⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hle x hx
  · have hc : Convex ℝ F := by
      rw [show F = liftF L u ⁻¹' supportFace L u from Set.ext fun _ => mem]
      exact hi.1.1.affine_preimage _
    have e : G = exposedFace F w := by
      ext x
      constructor
      · intro hx
        refine ⟨hx.1,fun y hy => ?_⟩
        rw [real_inner_comm y w,real_inner_comm x w,hx.2]
        exact hle y hy
      · intro hx
        have h := hx.2 z hz.1
        rw [real_inner_comm z w, real_inner_comm x w,hz.2] at h
        exact ⟨hx.1,le_antisymm (hle x hx.1) h⟩
    change IsFace F G
    rw [e]
    exact face hc w
  · intro h
    change G = F at h
    rw [h] at hdim
    omega

end Ridge

theorem ridge_coordinates :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), 2 ≤ Module.finrank ℝ V → IsSimplePolytope (K : Set V) →
    ∀ i : unitFacetNormals K,
    ∃ T : (↥(unitFacetNormals K) → ℝ) →ₗ[ℝ] ({j // RidgeAdjacent K i j} → ℝ),
    ∀ j : {j // RidgeAdjacent K i j},
    let c := ⟪i.val, j.val.val⟫
    let d := Real.sqrt (1 - c^2)
    0 < 1 - c^2 ∧ (∀ p, T p j = (p j.val - c * p i) / d) ∧
    ∃ w : (ℝ ∙ i.val)ᗮ, w.val = d⁻¹ • (j.val.val - c • i.val) ∧ ‖w‖ = 1 ∧
    ∀ L : ConvexBody V, IsFullPolytope (L : Set V) →
      SameNormalFan (K : Set V) (L : Set V) →
      let F := translatedFace L i.val i.property.1
      let t := T (supportCoordinates K L) j
      IsGreatest ((fun x => ⟪x, w⟫) '' F) t ∧
      IsFacet F {x ∈ F | ⟪x, w⟫ = t} ∧
      ∀ x ∈ F, ⟪x, w⟫ = t ↔
        x.val + bodySupport L i.val • i.val ∈ supportFace L j.val.val := by
  intro V _ _ _ K _ hp i
  let c := fun j : {j // RidgeAdjacent K i j} => ⟪i.val,j.val.val⟫
  let d := fun j => Real.sqrt (1 - c j ^ 2)
  let T : (↥(unitFacetNormals K) → ℝ) →ₗ[ℝ] ({j // RidgeAdjacent K i j} → ℝ) :=
    { toFun := fun p j => (p j.val - c j * p i) / d j
      map_add' := by intro p q; ext j; simp only [Pi.add_apply]; ring
      map_smul' := by intro r p; ext j; simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul]; ring }
  refine ⟨T,?_⟩
  intro j
  have h := positive hp.1 j.property
  obtain ⟨w,hw,hw'⟩ := unit_projection i.property.1 j.val.property.1 h
  refine ⟨h,fun _ => rfl,w,hw,hw',?_⟩
  intro L hq hf
  obtain ⟨hn,he⟩ := move_inter hp.1.1 hq.1 hf j.property.1
  exact ridge i.property.1 (transfer hp.1 hq hf i.property.2) hq hn
    (by rw [← he]; exact j.property.2) (Real.sqrt_pos.mpr h) w hw

end A056.Geometry
