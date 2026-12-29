import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanPerturb
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOffsetBody
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets

open Filter Topology Set
open Module (finrank)
open scoped RealInnerProductSpace
noncomputable section
universe u
namespace A056.Geometry.GFanPerturb
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x : V}


private def rows (a : ι → V) (s : Set ι) : V →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun i => innerₗ V (a i)

private def cut (s : Set ι) : (ι → ℝ) →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj i.val

private lemma dim (s : Set ι) : finrank ℝ (s → ℝ) = s.ncard := by
  let := Fintype.ofFinite s
  rw [Module.finrank_pi, ncard_def, encard, ENat.card_eq_coe_fintype_card, ENat.toNat_natCast]

private lemma inj (h : IsFullPolytope (rowPolyhedron a b))
    (hx : x ∈ (rowPolyhedron a b).extremePoints ℝ) :
    Function.Injective (rows a (activeIndices a b x)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change v ∈ ({0} : Set V)
  rw [← (vertex_iff_active_kernel hx.1).mp hx]
  refine ⟨?_, fun i hi => congrFun hv ⟨i, hi⟩⟩
  simp [affineDirection, h.1.1.convex.interior_nonempty_iff_affineSpan_eq_top.mp h.2]

omit [FiniteDimensional ℝ V] in
private lemma vertex {s : Set ι} (hx : x ∈ rowPolyhedron a b)
    (hs : s ⊆ activeIndices a b x) (hi : Function.Injective (rows a s)) :
    x ∈ (rowPolyhedron a b).extremePoints ℝ := by
  apply (vertex_iff_active_kernel hx).mpr
  ext v
  constructor
  · intro hv
    apply hi
    rw [map_zero]
    exact funext fun i => hv.2 i (hs i.property)
  · rintro (rfl : v = 0)
    exact ⟨Submodule.zero_mem _, by simp⟩

private lemma incidence (h : IsIrredundantPresentation (rowPolyhedron a b) a b)
    (hx : x ∈ rowPolyhedron a b) :
    {F : Set V | IsFacet (rowPolyhedron a b) F ∧ x ∈ F}.encard =
      ↑(activeIndices a b x).ncard := by
  let f := fun i => {y ∈ rowPolyhedron a b | ⟪a i, y⟫ = b i}
  have H := facet_bijection ⟨ι, inferInstance, a, b, rfl⟩ ⟨x,hx⟩ h
  have e : {F : Set V | IsFacet (rowPolyhedron a b) F ∧ x ∈ F} =
      f '' activeIndices a b x := by
    ext F
    constructor
    · rintro ⟨hf,hx'⟩
      obtain ⟨i,_,rfl⟩ := H.2.2 hf
      exact ⟨i,hx'.2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨H.1 (mem_univ i),hx,hi⟩
  rw [e, (H.2.1.mono (subset_univ _)).encard_image, (toFinite _).cast_ncard_eq]

/-- Avoid each proper subspace of offsets whose restriction is in the row map range. -/
private lemma generic (a : ι → V) (b : ι → ℝ) :
    ∃ᶠ c in 𝓝 b, ∀ x, Function.Surjective (rows a (activeIndices a c x)) := by
  classical
  let I := {s : Set ι // ¬ Function.Surjective (rows a s)}
  let B (s : I) := (LinearMap.range (rows a s.val)).comap (cut s.val)
  have d (s : I) : Dense (B s : Set (ι → ℝ))ᶜ := by
    intro p
    rw [closure_compl]
    intro hp
    have he := (B s).eq_top_of_nonempty_interior' ⟨p,hp⟩
    apply s.property
    intro v
    let q : ι → ℝ := fun i => if h : i ∈ s.val then v ⟨i,h⟩ else 0
    have hq : q ∈ B s := he.symm ▸ Submodule.mem_top
    have eq : cut s.val q = v := by
      funext i
      change q i = _
      simp [q]
    rw [← eq]
    exact hq
  have D := dense_iInter_of_isOpen (fun s => (B s).closed_of_finiteDimensional.isOpen_compl) d
  apply (mem_closure_iff_frequently.mp (D b)).mono
  intro c hc x
  by_contra hn
  exact (mem_iInter.mp hc ⟨_,hn⟩) ⟨x, funext fun i => i.property⟩


/-- A left inverse reconstructs the only possible intersection. Compatibility and feasibility are closed. -/
private lemma noNew (a : ι → V) (b : ι → ℝ) :
    ∀ᶠ c in 𝓝 b, IsFullPolytope (rowPolyhedron a c) →
      ∀ x ∈ (rowPolyhedron a c).extremePoints ℝ,
        ∃ y ∈ (rowPolyhedron a b).extremePoints ℝ,
          activeIndices a c x ⊆ activeIndices a b y := by
  have aux : ∀ᶠ c in 𝓝 b, ∀ s : Set ι, Function.Injective (rows a s) →
      (∃ x ∈ rowPolyhedron a c, rows a s x = cut s c) →
      ∃ y ∈ (rowPolyhedron a b).extremePoints ℝ, s ⊆ activeIndices a b y := by
    apply eventually_all.mpr
    intro s
    by_cases hi : Function.Injective (rows a s)
    · obtain ⟨g,hg⟩ := (rows a s).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
      let f := g.comp (cut s)
      let D := {c | f c ∈ rowPolyhedron a c ∧ rows a s (f c) = cut s c}
      have hd : IsClosed D := by
        apply IsClosed.inter _ (isClosed_eq ((rows a s).continuous_of_finiteDimensional.comp
          f.continuous_of_finiteDimensional) (cut s).continuous_of_finiteDimensional)
        change IsClosed {c | ∀ i, ⟪a i, f c⟫ ≤ c i}
        rw [ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le
          (continuous_const.inner f.continuous_of_finiteDimensional) (continuous_apply i)
      by_cases hb : b ∈ D
      · have hs : s ⊆ activeIndices a b (f b) := fun i hi => congrFun hb.2 ⟨i,hi⟩
        exact Eventually.of_forall fun _ _ _ => ⟨_,vertex hb.1 hs hi,hs⟩
      filter_upwards [hd.isOpen_compl.mem_nhds hb] with c hc _ hx
      obtain ⟨x,hx,he⟩ := hx
      have ef : f c = x := by
        change g (cut s c) = x
        rw [← he, ← LinearMap.comp_apply, hg, LinearMap.id_apply]
      exact (hc (show c ∈ D from ⟨ef.symm ▸ hx,by rw [ef,he]⟩)).elim
    exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [aux] with c hc hf x hx
  exact hc _ (inj hf hx) ⟨x,hx.1,funext fun i => i.property⟩

/-- For a simple vertex the row map is square. Its inverse moves the vertex continuously. -/
private lemma old (h : IsFullPolytope (rowPolyhedron a b))
    (count : ∀ x ∈ (rowPolyhedron a b).extremePoints ℝ,
      (activeIndices a b x).ncard = finrank ℝ V) :
    ∀ᶠ c in 𝓝 b, ∀ x ∈ (rowPolyhedron a b).extremePoints ℝ,
      ∃ y ∈ (rowPolyhedron a c).extremePoints ℝ, activeIndices a b x = activeIndices a c y := by
  apply (finite_vertices h.1.1).eventually_all.mpr
  intro x hx
  let s := activeIndices a b x
  have hi := inj h hx
  have hd : finrank ℝ V = finrank ℝ (s → ℝ) := (count x hx).symm.trans (dim s).symm
  let e := LinearEquiv.ofBijective (rows a s)
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  let f := e.symm.toLinearMap.comp (cut s)
  have he (c) : rows a s (f c) = cut s c := e.apply_symm_apply _
  have hb : f b = x := hi ((he b).trans (funext fun i => Eq.symm i.property))
  have H : ∀ᶠ c in 𝓝 b, ∀ i, i ∉ s → ⟪a i,f c⟫ < c i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ s
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    have lt : ⟪a i,f b⟫ < b i := hb.symm ▸ lt_of_le_of_ne (hx.1 i) hi
    exact (isOpen_lt (continuous_const.inner f.continuous_of_finiteDimensional)
      (continuous_apply i) |>.eventually_mem lt).mono fun _ hh _ => hh
  filter_upwards [H] with c hc
  have hs : s ⊆ activeIndices a c (f c) := fun i hi => congrFun (he c) ⟨i,hi⟩
  refine ⟨f c,vertex (fun i => ?_) hs hi,subset_antisymm hs ?_⟩
  · by_cases hh : i ∈ s
    · exact le_of_eq (hs hh)
    exact (hc i hh).le
  · exact fun i hh => by_contra fun hn => (hc i hn).ne hh

private lemma nearby (hd : 2 ≤ finrank ℝ V) (ha : Function.Injective a)
    (hu : ∀ i, ‖a i‖ = 1) (h : IsFullPolytope (rowPolyhedron a b))
    (hr : IsIrredundantPresentation (rowPolyhedron a b) a b) :
    ∀ᶠ c in 𝓝 b, IsFullPolytope (rowPolyhedron a c) ∧
      IsIrredundantPresentation (rowPolyhedron a c) a c := by
  obtain ⟨R,hR⟩ := (offsetBody a b hd ha hu h.1.2 h.2).2.1
  have H : ∀ᶠ c in 𝓝 b, ∀ i, ∃ y, c i < ⟪a i,y⟫ ∧ ∀ j, j ≠ i → ⟪a j,y⟫ ≤ c j := by
    apply eventually_all.mpr
    intro i
    obtain ⟨z,hz,he,hs⟩ := hr.crossing h.1.1.convex (h.2.mono interior_subset) i
    obtain ⟨w,_,hw,_⟩ := hr.2 i
    let f (t : ℝ) := z + t • (w - z)
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, j ≠ i → ⟪a j,f t⟫ < b j := by
      apply eventually_all.mpr
      intro j
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ hn => (hn hj).elim
      have hf : Continuous f := by unfold f; fun_prop
      have l : ⟪a j,f 0⟫ < b j := by simpa [f] using hs j hj
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt ((continuous_const (y := a j)).inner hf) (continuous_const (y := b j))).mem_nhds l)] with t ht _
      exact ht
    obtain ⟨t,hj,ht⟩ := (small.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
    have lt : b i < ⟪a i,f t⟫ := by
      unfold f; rw [inner_add_right, real_inner_smul_right, inner_sub_right,he]
      exact lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr hw))
    have ho : ∀ᶠ c in 𝓝 b, ∀ j, j ≠ i → ⟪a j,f t⟫ ≤ c j := by
      apply eventually_all.mpr
      intro j
      by_cases hji : j = i
      · exact Eventually.of_forall fun _ hn => (hn hji).elim
      filter_upwards [(continuous_apply j).continuousAt.eventually (lt_mem_nhds (hj j hji))]
        with c hc _
      exact le_of_lt hc
    filter_upwards [ho,(continuous_apply i).continuousAt.eventually (gt_mem_nhds lt)] with c hc hi
    exact ⟨_,hi,hc⟩
  filter_upwards [hR,H] with c hc hi
  have hp : IsPolyhedron (rowPolyhedron a c) := ⟨ι,inferInstance,a,c,rfl⟩
  refine ⟨⟨⟨hp, (Metric.isBounded_closedBall.subset hc.1)⟩,hc.2⟩,
    fun x => ⟨fun hx => ⟨subset_affineSpan ℝ _ hx,hx⟩,And.right⟩,fun i => ?_⟩
  obtain ⟨y,hy⟩ := hi i
  exact ⟨y,by rw [hp.convex.interior_nonempty_iff_affineSpan_eq_top.mp hc.2]; trivial,hy⟩


private lemma cone (hx : x ∈ rowPolyhedron a b) :
    normalCone (rowPolyhedron a b) x =
      (PointedCone.hull ℝ (a '' activeIndices a b x) : Set V) :=
  (polyhedron_cones a b x hx).2.2.2

theorem perturb :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective a → (∀ i, ‖a i‖ = 1) →
    IsFullPolytope (rowPolyhedron a b) →
    IsIrredundantPresentation (rowPolyhedron a b) a b →
    ∃ᶠ c in 𝓝 b, IsSimplePolytope (rowPolyhedron a c) ∧
      IsIrredundantPresentation (rowPolyhedron a c) a c ∧
      ∀ x ∈ (rowPolyhedron a c).extremePoints ℝ,
        ∃ y ∈ (rowPolyhedron a b).extremePoints ℝ,
          normalCone (rowPolyhedron a c) x ⊆ normalCone (rowPolyhedron a b) y := by
  intro V _ _ _ ι _ a b hd ha hu h hr
  apply ((generic a b).and_eventually ((nearby hd ha hu h hr).and (noNew a b))).mono
  rintro c ⟨hg,⟨hf,hi⟩,hn⟩
  refine ⟨⟨hf,fun x hx => ?_⟩,hi,fun x hx => ?_⟩
  · rw [incidence hi hx.1, ← dim]
    exact congrArg Nat.cast (le_antisymm (LinearMap.finrank_le_finrank_of_surjective (hg x))
      (LinearMap.finrank_le_finrank_of_injective (inj hf hx)))
  · obtain ⟨y,hy,hs⟩ := hn hf x hx
    refine ⟨y,hy,?_⟩
    rw [cone hx.1, cone hy.1]
    exact Submodule.span_mono (image_mono hs)

private lemma preserve (h : IsFullPolytope (rowPolyhedron a b))
    (count : ∀ x ∈ (rowPolyhedron a b).extremePoints ℝ,
      (activeIndices a b x).ncard = finrank ℝ V) :
    ∀ᶠ c in 𝓝 b, IsFullPolytope (rowPolyhedron a c) →
      SameNormalFan (rowPolyhedron a b) (rowPolyhedron a c) ∧
      activeIndices a b '' (rowPolyhedron a b).extremePoints ℝ =
        activeIndices a c '' (rowPolyhedron a c).extremePoints ℝ := by
  filter_upwards [old h count,noNew a b] with c ho hn hf
  have rev (x) (hx : x ∈ (rowPolyhedron a c).extremePoints ℝ) :
      ∃ y ∈ (rowPolyhedron a b).extremePoints ℝ, activeIndices a c x = activeIndices a b y := by
    obtain ⟨y,hy,hs⟩ := hn hf x hx
    refine ⟨y,hy,eq_of_subset_of_ncard_le hs ?_⟩
    rw [count y hy, ← dim]
    exact LinearMap.finrank_le_finrank_of_injective (inj hf hx)
  constructor
  · ext F
    constructor
    · rintro ⟨x,hx,hF⟩
      obtain ⟨y,hy,he⟩ := ho x hx
      refine ⟨y,hy,?_⟩
      rwa [cone hy.1,← he,← cone hx.1]
    · rintro ⟨x,hx,hF⟩
      obtain ⟨y,hy,he⟩ := rev x hx
      refine ⟨y,hy,?_⟩
      rwa [cone hy.1,← he,← cone hx.1]
  · apply subset_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := ho x hx
      exact ⟨y,hy,he.symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := rev x hx
      exact ⟨y,hy,he.symm⟩

private lemma counts (h : IsSimplePolytope (rowPolyhedron a b))
    (hr : IsIrredundantPresentation (rowPolyhedron a b) a b)
    (x) (hx : x ∈ (rowPolyhedron a b).extremePoints ℝ) :
    (activeIndices a b x).ncard = finrank ℝ V :=
  Nat.cast_injective (R := ℕ∞) ((incidence hr hx.1).symm.trans (h.2 x hx))

theorem stable :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective a → (∀ i, ‖a i‖ = 1) →
    IsSimplePolytope (rowPolyhedron a b) →
    IsIrredundantPresentation (rowPolyhedron a b) a b →
    ∀ᶠ c in 𝓝 b, IsSimplePolytope (rowPolyhedron a c) ∧
      IsIrredundantPresentation (rowPolyhedron a c) a c ∧
      SameNormalFan (rowPolyhedron a b) (rowPolyhedron a c) ∧
      activeIndices a b '' (rowPolyhedron a b).extremePoints ℝ =
        activeIndices a c '' (rowPolyhedron a c).extremePoints ℝ := by
  intro V _ _ _ ι _ a b hd ha hu h hr
  filter_upwards [nearby hd ha hu h.1 hr,preserve h.1 (counts h hr)] with c hc hp
  obtain ⟨hf,he⟩ := hp hc.1
  refine ⟨⟨hc.1,fun x hx => ?_⟩,hc.2,hf,he⟩
  obtain ⟨y,hy,ey⟩ := he.symm.subset (mem_image_of_mem _ hx)
  rw [incidence hc.2 hx.1,← ey,counts h hr y hy]


variable {K L : ConvexBody V}

theorem unitPresentation {P : Set V} (h : IsFullPolytope P) :
    ∃ (ι : Type) (_ : Finite ι) (a : ι → V) (b : ι → ℝ),
      P = rowPolyhedron a b ∧ IsIrredundantPresentation P a b ∧
      Function.Injective a ∧ ∀ i, ‖a i‖ = 1 := by
  have top := h.1.1.convex.interior_nonempty_iff_affineSpan_eq_top.mp h.2
  obtain ⟨κ,_,v,d,eq⟩ := h.1.1
  obtain ⟨S,hr⟩ := delete_redundant_rows (P := P) (a := v) (b := d)
    (fun x => by rw [top,eq]; simp)
  let u (i : S) := v i
  have pos (i : S) : 0 < ‖u i‖ := by
    obtain ⟨x,_,he,_⟩ := hr.crossing h.1.1.convex (h.2.mono interior_subset) i
    obtain ⟨y,_,hy,_⟩ := hr.2 i
    apply norm_pos_iff.mpr
    intro hz
    change ⟪u i,x⟫ = d i at he
    change d i < ⟪u i,y⟫ at hy
    rw [hz,inner_zero_left] at he hy
    exact hy.ne he.symm
  let a (i : S) := ‖u i‖⁻¹ • u i
  let b (i : S) := ‖u i‖⁻¹ * d i
  have le (i : S) (x : V) : ⟪a i,x⟫ ≤ b i ↔ ⟪u i,x⟫ ≤ d i := by
    unfold a b
    rw [real_inner_smul_left,mul_le_mul_iff_right₀ (inv_pos.mpr (pos i))]
  have ep : P = rowPolyhedron a b := by
    ext x
    rw [hr.1,top]
    exact ⟨fun hx i => (le i x).mpr (hx.2 i), fun hx => ⟨trivial,fun i => (le i x).mp (hx i)⟩⟩
  have ir : IsIrredundantPresentation P a b := by
    refine ⟨fun x => by rw [top,ep]; simp,fun i => ?_⟩
    obtain ⟨y,hy,ht,ho⟩ := hr.2 i
    exact ⟨y,hy,lt_of_not_ge fun hl => ht.not_ge ((le i y).mp hl),
      fun j hj => (le j y).mpr (ho j hj)⟩
  refine ⟨S,inferInstance,a,b,ep,ir,?_,fun i => ?_⟩
  · intro i j he
    by_contra ne
    obtain ⟨x,_,hi,hx⟩ := ir.crossing h.1.1.convex (h.2.mono interior_subset) i
    obtain ⟨y,_,hj,hy⟩ := ir.crossing h.1.1.convex (h.2.mono interior_subset) j
    have h1 := hx j (Ne.symm ne)
    have h2 := hy i ne
    rw [he] at hi h2
    exact (hi.symm.trans_lt h1).asymm (hj.symm.trans_lt h2)
  · simp [a,norm_smul,(pos i).ne']

omit [FiniteDimensional ℝ V] in
private lemma support_le (K : ConvexBody V) (u : V) {x : V} (hx : x ∈ K) :
    ⟪u,x⟫ ≤ bodySupport K u := by
  rw [real_inner_comm]
  exact le_csSup (K.isCompact.bddAbove_image
    (continuous_id.inner continuous_const).continuousOn) ⟨x,hx,rfl⟩

private lemma support_eq (K : ConvexBody V) (u : V) {r : ℝ}
    (le : ∀ y ∈ K, ⟪u,y⟫ ≤ r) (hx : x ∈ K) (he : ⟪u,x⟫ = r) :
    bodySupport K u = r := by
  refine le_antisymm (csSup_le (K.nonempty.image _) ?_) (he ▸ support_le K u hx)
  rintro _ ⟨y,hy,rfl⟩
  change ⟪y,u⟫ ≤ r
  rw [real_inner_comm]
  exact le y hy

private lemma normal_iff (u : V) (hx : x ∈ K) :
    u ∈ normalCone (K : Set V) x ↔ ⟪u,x⟫ = bodySupport K u := by
  constructor
  · intro h
    exact (support_eq K u (fun y hy => sub_nonpos.mp
      (by rw [← inner_sub_right]; exact h y hy)) hx rfl).symm
  · intro h y hy
    rw [inner_sub_right,h]
    exact sub_nonpos.mpr (support_le K u hy)

private lemma facetIndex (e : (K : Set V) = rowPolyhedron a b)
    (hr : IsIrredundantPresentation (K : Set V) a b) (hu : ∀ i, ‖a i‖ = 1) :
    ∃ f : ι → ↥(unitFacetNormals K), Function.Surjective f ∧
      (∀ i, (f i).val = a i) ∧ ∀ i, bodySupport K (a i) = b i := by
  have hp : IsPolyhedron (K : Set V) := ⟨ι,inferInstance,a,b,e⟩
  have he (i) : bodySupport K (a i) = b i := by
    obtain ⟨x,hx,hi,_⟩ := hr.crossing K.convex K.nonempty i
    exact support_eq _ _ (fun y hy => ((hr.1 y).mp hy).2 i) hx hi
  have hf (i) : a i ∈ unitFacetNormals K := by
    refine ⟨hu i,?_⟩
    have eq : supportFace K (a i) = {x ∈ K | ⟪a i,x⟫ = b i} := by
      ext x
      simp only [supportFace,mem_ofPred_eq,he,real_inner_comm (a i)]
    rw [eq]
    exact hr.row_facet K.convex K.nonempty i
  refine ⟨fun i => ⟨a i,hf i⟩,?_,fun i => rfl,he⟩
  intro u
  obtain ⟨i,_,hi⟩ := (facet_bijection hp K.nonempty hr).2.2 u.property.2
  obtain ⟨x,hx,heq,hs⟩ := hr.crossing K.convex K.nonempty i
  have hx' : x ∈ supportFace K u.val := hi ▸ (show x ∈ {x ∈ K | ⟪a i,x⟫ = b i} from ⟨hx,heq⟩)
  have hn := (normal_iff u.val hx).mpr ((real_inner_comm x u.val).trans hx'.2)
  have act : activeIndices a b x = {i} := by
    ext j
    exact ⟨fun h => by_contra fun ne => (hs j ne).ne h,fun h => by
      obtain rfl := mem_singleton_iff.mp h
      exact heq⟩
  rw [e,cone (e ▸ hx),act,image_singleton] at hn
  obtain ⟨r,hr',er⟩ := PointedCone.mem_hull_singleton.mp hn
  have one := congrArg norm er
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr',hu,mul_one,u.property.1] at one
  rw [one,one_smul] at er
  exact ⟨i,Subtype.ext er⟩

private lemma maxVertex {P : Set V} (h : IsFullPolytope P) (u : V) :
    ∃ x ∈ P.extremePoints ℝ, u ∈ normalCone P x := by
  have eq := polytope_eq_convexHull_vertices h.1 (h.2.mono interior_subset)
  have ne : (P.extremePoints ℝ).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,convexHull_empty] at eq
    exact (h.2.mono interior_subset).ne_empty eq
  obtain ⟨x,hx,hm⟩ := (finite_vertices h.1.1).isCompact.exists_isMaxOn ne
    (show Continuous (fun y => ⟪u,y⟫) from continuous_const.inner continuous_id).continuousOn
  have sub : P ⊆ {y | ⟪u,y⟫ ≤ ⟪u,x⟫} :=
    eq.subset.trans (convexHull_min (fun y hy => hm hy)
      (convex_halfSpace_le (innerₗ V u).isLinear _))
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [inner_sub_right]
  exact sub_nonpos.mpr (sub hy)


private lemma matchCone {P Q : Set V} (h : SameNormalFan P Q)
    (hp : IsPolyhedron P) (hx : x ∈ P.extremePoints ℝ) :
    ∃ y ∈ Q.extremePoints ℝ, normalCone P x ⊆ normalCone Q y := by
  have cv : Convex ℝ (normalCone P x) := by
    obtain ⟨κ,_,v,d,rfl⟩ := hp
    rw [cone hx.1]
    exact PointedCone.convex _
  have hm : normalCone P x ∈ normalFan Q :=
    h.subset ⟨x,hx,cv,IsExtreme.rfl⟩
  obtain ⟨y,hy,hf⟩ := hm
  exact ⟨y,hy,hf.2.subset⟩

omit [FiniteDimensional ℝ V] in
private lemma coneLe {s : Set V} {u v : V}
    (h : ∀ w ∈ s, ⟪w,v⟫ ≤ 0) (hu : u ∈ PointedCone.hull ℝ s) :
    ⟪u,v⟫ ≤ 0 := by
  obtain ⟨c, hs, hc, rfl⟩ := PointedCone.mem_hull_set.mp hu
  rw [Finsupp.sum, sum_inner]
  apply Finset.sum_nonpos
  intro w hw
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (hc w) (h w (hs hw))

/-- Test each defining inequality of L on a maximizing vertex cone of K. -/
private lemma represent (hk : IsFullPolytope (K : Set V))
    (hl : IsFullPolytope (L : Set V)) (fan : SameNormalFan (K : Set V) (L : Set V))
    (e : (K : Set V) = rowPolyhedron a b) :
    (L : Set V) = rowPolyhedron a (fun i => bodySupport L (a i)) := by
  refine subset_antisymm (fun z hz i => support_le L _ hz) ?_
  intro z hz
  obtain ⟨κ,_,v,d,ed⟩ := hl.1.1
  rw [ed]
  intro j
  obtain ⟨x,hx,hu⟩ := maxVertex hk (v j)
  obtain ⟨y,hy,hs⟩ := matchCone fan hk.1.1 hx
  have hy' : y ∈ rowPolyhedron v d := ed ▸ hy.1
  apply le_trans _ (hy' j)
  rw [← sub_nonpos,← inner_sub_right]
  have hx' : x ∈ rowPolyhedron a b := e ▸ hx.1
  rw [e,cone hx'] at hu hs
  refine coneLe ?_ hu
  rintro w ⟨i,hi,rfl⟩
  have hm : a i ∈ normalCone (L : Set V) y :=
    hs (PointedCone.subset_hull (mem_image_of_mem _ hi))
  rw [inner_sub_right,(normal_iff _ hy.1).mp hm]
  exact sub_nonpos.mpr (hz i)

/-- Fan equality bounds the number of active rows above, while extremality bounds it below. -/
private lemma transfer (hk : IsSimplePolytope (K : Set V))
    (hl : IsFullPolytope (L : Set V)) (fan : SameNormalFan (K : Set V) (L : Set V))
    (e : (K : Set V) = rowPolyhedron a b)
    (hr : IsIrredundantPresentation (K : Set V) a b)
    (he : ∀ i, bodySupport K (a i) = b i)
    {d : ι → ℝ} (ed : (L : Set V) = rowPolyhedron a d)
    (hd : ∀ i, bodySupport L (a i) = d i)
    (x) (hx : x ∈ (rowPolyhedron a d).extremePoints ℝ) :
    (activeIndices a d x).ncard = finrank ℝ V := by
  have hl' : IsFullPolytope (rowPolyhedron a d) := ed ▸ hl
  have hx' : x ∈ (L : Set V).extremePoints ℝ := ed.symm ▸ hx
  obtain ⟨y,hy,hs⟩ := matchCone (P := (L : Set V)) (Q := (K : Set V))
    (Eq.symm fan) hl.1.1 hx'
  have sub : activeIndices a d x ⊆ activeIndices a b y := by
    intro i hi
    have hm : a i ∈ normalCone (L : Set V) x :=
      (normal_iff _ hx'.1).mpr ((show ⟪a i,x⟫ = d i from hi).trans (hd i).symm)
    exact ((normal_iff _ hy.1).mp (hs hm)).trans (he i)
  apply le_antisymm
  · rw [e] at hk hr hy
    exact (ncard_le_ncard sub).trans_eq (counts hk hr y hy)
  · rw [← dim]
    exact LinearMap.finrank_le_finrank_of_injective (inj hl' hx)

private lemma realized (hl : IsFullPolytope (L : Set V))
    (ed : (L : Set V) = rowPolyhedron a b) (he : ∀ i, bodySupport L (a i) = b i)
    {c : ι → ℝ} (hc : IsFullPolytope (rowPolyhedron a c))
    (hm : activeIndices a b '' (rowPolyhedron a b).extremePoints ℝ =
        activeIndices a c '' (rowPolyhedron a c).extremePoints ℝ) :
    ∃ M : ConvexBody V, (M : Set V) = rowPolyhedron a c ∧ ∀ i, bodySupport M (a i) = c i := by
  let M : ConvexBody V := ⟨rowPolyhedron a c,hc.1.1.convex,
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc.1.1.isClosed,hc.1.2⟩,hc.2.mono interior_subset⟩
  refine ⟨M,rfl,fun i => ?_⟩
  obtain ⟨x,hx,hn⟩ := maxVertex hl (a i)
  have hi : i ∈ activeIndices a b x := ((normal_iff _ hx.1).mp hn).trans (he i)
  rw [ed] at hx
  obtain ⟨y,hy,ey⟩ := hm.subset (mem_image_of_mem _ hx)
  exact support_eq M _ (fun z hz => (show z ∈ rowPolyhedron a c from hz) i)
    (show y ∈ M from hy.1) (show i ∈ activeIndices a c y by rwa [ey])

theorem actualOpen :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), 2 ≤ Module.finrank ℝ V → IsSimplePolytope (K : Set V) →
      IsOpen (actualSupportVectors K) := by
  intro V _ _ _ K hd hk
  obtain ⟨ι,_,a,b,e,hr,ha,hu⟩ := unitPresentation hk.1
  obtain ⟨f,hf,ef,he⟩ := facetIndex e hr hu
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨_,L,hl,fan,rfl⟩
  let d := fun i => bodySupport L (a i)
  have ed : (L : Set V) = rowPolyhedron a d := represent hk.1 hl fan e
  have hl' : IsFullPolytope (rowPolyhedron a d) := ed ▸ hl
  have ct := transfer hk hl fan e hr he ed (fun i => rfl)
  obtain ⟨R,hR⟩ := (offsetBody a d hd ha hu hl'.1.2 hl'.2).2.1
  let g := fun q : ↥(unitFacetNormals K) → ℝ => fun i => q (f i)
  have tg : Tendsto g (𝓝 (supportCoordinates K L)) (𝓝 d) := by
    have hg : Continuous g := continuous_pi fun i => continuous_apply (f i)
    have eg : g (supportCoordinates K L) = d := by
      funext i
      change bodySupport L (f i).val = _
      rw [ef]
    rw [← eg]
    exact hg.continuousAt
  filter_upwards [tg.eventually hR,tg.eventually (preserve hl' ct)] with q hq hp
  have hfull : IsFullPolytope (rowPolyhedron a (g q)) :=
    ⟨⟨⟨ι,inferInstance,a,g q,rfl⟩,Metric.isBounded_closedBall.subset hq.1⟩,hq.2⟩
  obtain ⟨hs,hm⟩ := hp hfull
  obtain ⟨M,em,heq⟩ := realized hl ed (fun i => rfl) hfull hm
  refine ⟨hk.1,M,em.symm ▸ hfull,?_,?_⟩
  · unfold SameNormalFan at *
    rw [em]
    exact fan.trans (by rw [ed]; exact hs)
  · funext u
    obtain ⟨i,rfl⟩ := hf u
    change q (f i) = bodySupport M (f i).val
    rw [ef,heq]

end A056.Geometry.GFanPerturb

