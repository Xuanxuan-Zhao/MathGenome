import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSumFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolytopeHull
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open scoped RealInnerProductSpace Pointwise
open Module
universe u v
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
omit [FiniteDimensional ℝ V] in
abbrev GSumFacets.normals (K : ConvexBody V) := facetNormals K


theorem supportFace_nonempty (P : ConvexBody V) (w : V) : (supportFace P w).Nonempty := by
  obtain ⟨x,hx,e⟩ := (support_max P w).1
  exact ⟨x,hx,e⟩

theorem supportFace_add (P Q : ConvexBody V) (w : V) :
    supportFace (P + Q) w = supportFace P w + supportFace Q w := by
  ext z
  constructor
  · rintro ⟨hz,e⟩
    change z ∈ (P : Set V) + (Q : Set V) at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    rw [inner_add_left, support_add] at e
    have a := inner_le_bodySupport hx w
    have b := inner_le_bodySupport hy w
    exact ⟨x,⟨hx,by linarith⟩,y,⟨hy,by linarith⟩,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨Set.add_mem_add hx.1 hy.1, by rw [inner_add_left, hx.2, hy.2, support_add]⟩

theorem supportFace_smul (P : ConvexBody V) (w : V) {t : ℝ} (ht : 0 < t) :
    supportFace (t • P) w = t • supportFace P w := by
  ext z
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨hz,e⟩
    change z ∈ t • (P : Set V) at hz
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp hz
    rw [real_inner_smul_left, support_smul P t ht.le] at e
    exact ⟨x,⟨hx,mul_left_cancel₀ ht.ne' e⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨Set.mem_smul_set.mpr ⟨x,hx.1,rfl⟩, ?_⟩
    rw [real_inner_smul_left, support_smul P t ht.le, hx.2]

section
omit [FiniteDimensional ℝ V]
private theorem dir_le {S : Set V} {D : Submodule ℝ V}
    (h : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ D) : affineDirection S ≤ D := by
  rw [affineDirection, direction_affineSpan, vectorSpan_def, Submodule.span_le]
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_vsub.mp hz
  exact h x hx y hy

private theorem diff_dir {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ affineDirection S := by
  rw [affineDirection, direction_affineSpan]
  exact vsub_mem_vectorSpan ℝ hx hy

theorem affineDirection_add {S T : Set V} (hs : S.Nonempty) (ht : T.Nonempty) :
    affineDirection (S + T) = affineDirection S ⊔ affineDirection T := by
  apply le_antisymm
  · apply dir_le
    rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨z,hz,w,hw,rfl⟩
    rw [add_sub_add_comm]
    exact Submodule.add_mem_sup (diff_dir hx hz) (diff_dir hy hw)
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  apply sup_le
  · apply dir_le
    intro a ha b hb
    simpa using diff_dir (Set.add_mem_add ha hy) (Set.add_mem_add hb hy)
  · apply dir_le
    intro a ha b hb
    simpa using diff_dir (Set.add_mem_add hx ha) (Set.add_mem_add hx hb)

theorem affineDirection_smul (S : Set V) {t : ℝ} (ht : t ≠ 0) :
    affineDirection (t • S) = affineDirection S := by
  apply le_antisymm
  · apply dir_le
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Set.mem_smul_set.mp hx
    obtain ⟨b,hb,rfl⟩ := Set.mem_smul_set.mp hy
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (diff_dir ha hb)
  · apply dir_le
    intro x hx y hy
    apply (Submodule.smul_mem_iff _ ht).mp
    rw [smul_sub]
    exact diff_dir (Set.mem_smul_set.mpr ⟨x,hx,rfl⟩) (Set.mem_smul_set.mpr ⟨y,hy,rfl⟩)

private theorem dir_zero : affineDirection ((0 : ConvexBody V) : Set V) = ⊥ := by
  rw [affineDirection, direction_affineSpan]
  exact vectorSpan_singleton ℝ (0 : V)

end
private theorem face_zero (w : V) : supportFace (0 : ConvexBody V) w = (0 : Set V) := by
  obtain ⟨x,hx⟩ := supportFace_nonempty (0 : ConvexBody V) w
  have e : x = 0 := hx.1
  subst x
  exact Set.Subset.antisymm (fun _ h => h.1) (Set.singleton_subset_iff.mpr hx)

private theorem sum_identities {ι : Type v} (s : Finset ι) (P : ι → ConvexBody V)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) (w : V) :
    supportFace (∑ i ∈ s, t i • P i) w = ∑ i ∈ s, t i • supportFace (P i) w ∧
    affineDirection (supportFace (∑ i ∈ s, t i • P i) w) =
      ⨆ i ∈ s, affineDirection (supportFace (P i) w) ∧
    affineDirection ((∑ i ∈ s, t i • P i : ConvexBody V) : Set V) =
      ⨆ i ∈ s, affineDirection (P i : Set V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : affineDirection (0 : Set V) = ⊥ := dir_zero
    simp [face_zero, e]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.iSup_insert,
      supportFace_add, ConvexBody.coe_add]
    rw [affineDirection_add (supportFace_nonempty _ _) (supportFace_nonempty _ _),
      affineDirection_add (ConvexBody.nonempty _) (ConvexBody.nonempty _),
      supportFace_smul _ _ (ht i), ConvexBody.coe_smul, affineDirection_smul _ (ht i).ne',
      affineDirection_smul _ (ht i).ne', ih.2.1, ih.2.2, ih.1]
    exact ⟨rfl,rfl,rfl⟩


theorem supportFace_isFace (P : ConvexBody V) (w : V) :
    IsFace (P : Set V) (supportFace P w) := by
  constructor
  · intro x hx y hy a b ha hb e
    refine ⟨P.convex hx.1 hy.1 ha hb e, ?_⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.2, hy.2,
      ← add_mul, e, one_mul]
  · refine ⟨fun _ h => h.1, ?_⟩
    rintro x hx y hy _ hz ⟨a,b,ha,hb,e,rfl⟩
    refine ⟨hx, (inner_le_bodySupport hx w).eq_or_lt.resolve_right ?_⟩
    intro h
    have l := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
      (mul_le_mul_of_nonneg_left (inner_le_bodySupport hy w) hb.le)
    rw [← add_mul, e, one_mul, ← real_inner_smul_left, ← real_inner_smul_left,
      ← inner_add_left, hz.2] at l
    exact lt_irrefl _ l

private theorem normal_iff (P : ConvexBody V) (w : V) :
    w ∈ facetNormals P ↔ ‖w‖ = 1 ∧
      finrank ℝ (affineDirection (supportFace P w)) + 1 =
      finrank ℝ (affineDirection (P : Set V)) := by
  refine ⟨fun h => ⟨h.1,h.2.2.2.2⟩, fun h =>
    ⟨h.1,supportFace_isFace P w,supportFace_nonempty P w,?_,h.2⟩⟩
  intro e
  have d := h.2
  rw [e] at d
  exact Nat.succ_ne_self _ d

private theorem normals_eq {P Q : ConvexBody V}
    (h : affineDirection (P : Set V) = affineDirection (Q : Set V))
    (f : ∀ w, affineDirection (supportFace P w) = affineDirection (supportFace Q w)) :
    facetNormals P = facetNormals Q := by
  ext w
  rw [normal_iff, normal_iff, f, h]

omit [FiniteDimensional ℝ V] in
private theorem normal_orth (P : ConvexBody V) (w : V) :
    w ∈ (affineDirection (supportFace P w))ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  have h : affineDirection (supportFace P w) ≤ LinearMap.ker (innerSL ℝ w).toLinearMap := by
    apply dir_le
    intro x hx y hy
    change ⟪w, x - y⟫ = 0
    rw [real_inner_comm, inner_sub_left, hx.2, hy.2, sub_self]
  exact fun _ hu => h hu

omit [FiniteDimensional ℝ V] in
private theorem full_dir {P : ConvexBody V} (hi : (interior (P : Set V)).Nonempty) :
    affineDirection (P : Set V) = ⊤ := by
  have h : affineSpan ℝ (P : Set V) = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top hi).symm.le.trans
      (affineSpan_mono ℝ interior_subset))
  rw [affineDirection, h, AffineSubspace.direction_top]

private theorem normals_inj {P : ConvexBody V} (hd : affineDirection (P : Set V) = ⊤) :
    Set.InjOn (supportFace P) (facetNormals P) := by
  intro u hu v hv e
  obtain ⟨nu,du⟩ := (normal_iff P u).mp hu
  rw [hd, finrank_top] at du
  have hsp : ℝ ∙ u = (affineDirection (supportFace P u))ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (normal_orth P u))) ?_
    rw [finrank_span_singleton (show u ≠ 0 from norm_ne_zero_iff.mp (by rw [nu]; norm_num))]
    exact Nat.add_left_cancel (du.trans
      (Submodule.finrank_add_finrank_orthogonal _).symm)
  have hv' : v ∈ ℝ ∙ u := by rw [hsp,e]; exact normal_orth P v
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv'
  have na := hv.1
  rw [norm_smul, nu, mul_one, Real.norm_eq_abs] at na
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp na with rfl | rfl
  · rw [one_smul]
  rw [neg_one_smul] at e
  exfalso
  apply hu.2.2.2.1
  refine Set.Subset.antisymm (fun _ h => h.1) ?_
  intro x hx
  obtain ⟨y,hy⟩ := supportFace_nonempty P u
  have hy' : y ∈ supportFace P (-u) := e ▸ hy
  have l := inner_le_bodySupport hx (-u)
  rw [← hy'.2, inner_neg_right, inner_neg_right, neg_le_neg_iff, hy.2] at l
  exact ⟨hx,le_antisymm (inner_le_bodySupport hx u) l⟩

theorem facetNormals_finite {P : ConvexBody V} (hp : IsPolytope (P : Set V))
    (hd : affineDirection (P : Set V) = ⊤) : (facetNormals P).Finite := by
  obtain ⟨ι,_,a,b,e⟩ := hp.1
  obtain ⟨S,h⟩ := delete_redundant_rows (P := (P : Set V)) (a := a) (b := b)
    (fun x => ⟨fun hx => ⟨subset_affineSpan ℝ _ hx,e ▸ hx⟩, fun hx => e.symm ▸ hx.2⟩)
  apply Set.Finite.of_finite_image _ (normals_inj hd)
  refine (Set.finite_range (fun i : S => {x ∈ (P : Set V) | ⟪a i, x⟫ = b i})).subset ?_
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨i,_,he⟩ := (facet_bijection hp.1 P.nonempty h).surjOn hw.2
  exact ⟨i,he⟩


theorem weighted_sum_facets {ι : Type v} [Fintype ι] [Nonempty ι] (P : ι → ConvexBody V)
    (hp : ∀ i, IsPolytope (P i : Set V))
    (hi : (interior ((∑ i, P i : ConvexBody V) : Set V)).Nonempty)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    (∀ w : V, supportFace (∑ i, t i • P i) w = ∑ i, t i • supportFace (P i) w ∧
      affineDirection (supportFace (∑ i, t i • P i) w) =
        ⨆ i, affineDirection (supportFace (P i) w)) ∧
    facetNormals (∑ i, t i • P i) = facetNormals (∑ i, P i) ∧
    (facetNormals (∑ i, P i)).Finite := by
  have aux (r : ι → ℝ) (hr : ∀ i, 0 < r i) (w : V) :
      supportFace (∑ i, r i • P i) w = ∑ i, r i • supportFace (P i) w ∧
      affineDirection (supportFace (∑ i, r i • P i) w) =
        (⨆ i, affineDirection (supportFace (P i) w)) ∧
      affineDirection ((∑ i, r i • P i : ConvexBody V) : Set V) =
        ⨆ i, affineDirection (P i : Set V) := by
    simpa using sum_identities Finset.univ P r hr w
  have h := aux (fun _ => 1) (fun _ => one_pos)
  simp only [one_smul] at h
  refine ⟨fun w => ⟨(aux t ht w).1,(aux t ht w).2.1⟩,
    normals_eq ((aux t ht 0).2.2.trans (h 0).2.2.symm)
      (fun w => (aux t ht w).2.1.trans (h w).2.1.symm), facetNormals_finite ?_ (full_dir hi)⟩
  have coe (s : Finset ι) : ((∑ i ∈ s, P i : ConvexBody V) : Set V) =
      ∑ i ∈ s, (P i : Set V) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s he ih => rw [Finset.sum_insert he, Finset.sum_insert he, ConvexBody.coe_add, ih]
  rw [coe]
  exact IsPolytope.sum _ _ (fun i _ => hp i)

theorem mem_of_facetNormals {P : ConvexBody V} (hp : IsPolytope (P : Set V))
    (hd : affineDirection (P : Set V) = ⊤) {x : V}
    (hx : ∀ w ∈ facetNormals P, ⟪x,w⟫ ≤ bodySupport P w) : x ∈ P := by
  obtain ⟨ι,_,a,b,e⟩ := hp.1
  obtain ⟨S,h⟩ := delete_redundant_rows (P := (P : Set V)) (a := a) (b := b)
    (fun z => ⟨fun hz => ⟨subset_affineSpan ℝ _ hz,e ▸ hz⟩, fun hz => e.symm ▸ hz.2⟩)
  have top : affineSpan ℝ (P : Set V) = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (P.nonempty.mono (subset_affineSpan ℝ (P : Set V)))).mp hd
  apply (h.1 x).mpr
  refine ⟨by rw [top]; trivial, fun i => ?_⟩
  obtain ⟨y,hy,he,_⟩ := h.crossing P.convex P.nonempty i
  obtain ⟨z,_,hz,_⟩ := h.2 i
  change ⟪a i, y⟫ = b i at he
  change b i < ⟪a i,z⟫ at hz
  have hn : a i ≠ 0 := by
    intro ha
    rw [ha,inner_zero_left] at he hz
    exact hz.ne he.symm
  let r := ‖a i‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
  let w := r • a i
  have nw : ‖w‖ = 1 := by
    rw [show w = r • a i from rfl, norm_smul, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  have dot (v : V) : ⟪v,w⟫ = r * ⟪a i,v⟫ := by
    rw [real_inner_comm w, show w = r • a i from rfl, real_inner_smul_left]
  have val : bodySupport P w = r * b i := by
    obtain ⟨p,hp',ep⟩ := (support_max P w).1
    change ⟪p,w⟫ = _ at ep
    apply le_antisymm
    · rw [← ep, dot]
      exact mul_le_mul_of_nonneg_left (((h.1 p).mp hp').2 i) hr.le
    · simpa only [dot,he] using inner_le_bodySupport hy w
  have face : supportFace P w = {v ∈ (P : Set V) | ⟪a i,v⟫ = b i} := by
    ext v
    simp only [supportFace, Set.mem_ofPred_eq, dot, val, mul_right_inj' hr.ne']
    rfl
  have l := hx w ⟨nw, by rw [face]; exact h.row_facet P.convex P.nonempty i⟩
  rw [dot,val] at l
  exact le_of_mul_le_mul_left l hr


private theorem full_add {P : ConvexBody V} (hd : affineDirection (P : Set V) = ⊤)
    (Q : ConvexBody V) : affineDirection ((P + Q : ConvexBody V) : Set V) = ⊤ := by
  rw [ConvexBody.coe_add, affineDirection_add P.nonempty Q.nonempty, hd, top_sup_eq]

theorem facetNormals_subset_add {P : ConvexBody V} (hd : affineDirection (P : Set V) = ⊤)
    (Q : ConvexBody V) : facetNormals P ⊆ facetNormals (P + Q) := by
  intro w hw
  obtain ⟨hn,he⟩ := (normal_iff P w).mp hw
  apply (normal_iff _ _).mpr
  refine ⟨hn, ?_⟩
  have ha := full_add hd Q
  have hne : supportFace (P + Q) w ≠ ((P + Q : ConvexBody V) : Set V) := by
    intro e
    have h := normal_orth (P + Q) w
    rw [e, ha, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h
    simp [h] at hn
  have lt : finrank ℝ (affineDirection (supportFace (P + Q) w)) <
      finrank ℝ (affineDirection ((P + Q : ConvexBody V) : Set V)) :=
    (supportFace_isFace _ _).dim_lt (P + Q).convex (supportFace_nonempty _ _) hne
  apply le_antisymm (Nat.succ_le_of_lt lt)
  rw [ha, ← hd, ← he]
  apply Nat.add_le_add_right
  apply Submodule.finrank_mono
  rw [supportFace_add, affineDirection_add (supportFace_nonempty _ _) (supportFace_nonempty _ _)]
  exact le_sup_left

theorem facetNormals_add_smul (P Q : ConvexBody V) {t : ℝ} (ht : 0 < t) :
    facetNormals (P + t • Q) = facetNormals (P + Q) := by
  apply normals_eq
  · rw [ConvexBody.coe_add, ConvexBody.coe_add,
      affineDirection_add P.nonempty (t • Q).nonempty,
      affineDirection_add P.nonempty Q.nonempty, ConvexBody.coe_smul,
      affineDirection_smul _ ht.ne']
  intro w
  rw [supportFace_add, supportFace_add,
    affineDirection_add (supportFace_nonempty _ _) (supportFace_nonempty _ _),
    affineDirection_add (supportFace_nonempty _ _) (supportFace_nonempty _ _),
    supportFace_smul _ _ ht, affineDirection_smul _ ht.ne']

theorem pair_sum_facets (P Q : ConvexBody V) (hp : IsPolytope (P : Set V))
    (hq : IsPolytope (Q : Set V)) (hi : (interior (P : Set V)).Nonempty) :
    (facetNormals (P + Q)).Finite ∧ facetNormals P ⊆ facetNormals (P + Q) ∧
    (∀ t : ℝ, 0 < t → facetNormals (P + t • Q) = facetNormals (P + Q)) ∧
    ∀ t : ℝ, 0 ≤ t → ((P + t • Q : ConvexBody V) : Set V) =
      {x | ∀ w ∈ facetNormals (P + Q), ⟪x, w⟫ ≤ bodySupport P w + t * bodySupport Q w} := by
  have hd := full_dir hi
  have sub := facetNormals_subset_add hd Q
  refine ⟨facetNormals_finite (hp.add hq) (full_add hd Q), sub,
    fun _ ht => facetNormals_add_smul P Q ht, ?_⟩
  intro t ht
  ext x
  constructor
  · intro hx w _
    simpa only [support_add, support_smul Q t ht] using inner_le_bodySupport hx w
  intro hx
  rcases ht.eq_or_lt with rfl | ht
  · rw [ConvexBody.coe_add, ConvexBody.coe_smul, Set.zero_smul_set Q.nonempty, add_zero]
    exact mem_of_facetNormals hp hd (fun w hw => by simpa using hx w (sub hw))
  · have htq : IsPolytope ((t • Q : ConvexBody V) : Set V) :=
      hq.affineImage (t • (LinearMap.id : V →ₗ[ℝ] V)).toAffineMap
    apply mem_of_facetNormals (hp.add htq) (full_add hd (t • Q))
    rw [facetNormals_add_smul P Q ht]
    intro w hw
    rw [support_add, support_smul Q t ht.le]
    exact hx w hw

end A056.Geometry

