import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDualEdges
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLowerSubdivision
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped RealInnerProductSpace Topology
open Set Filter
namespace A056.Geometry.Delaunay
open private bis π₁ plane onLift gap distGap member projectHull projectFace unique lowerIsFace from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLowerSubdivision
variable {P : Set (E 2)} {p q x y : E 2}

private lemma perpDim {v : E 2} (hv : v ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ ({v} : Set (E 2)))ᗮ = 1 := by
  have e := (Submodule.span ℝ ({v} : Set (E 2))).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv, finrank_euclideanSpace, Fintype.card_fin] at e
  omega

private lemma tie (hp : p ∈ nearestSites P x) (hq : q ∈ nearestSites P x) :
    ⟪q-p,x⟫ = (‖q‖^2 - ‖p‖^2)/2 := by
  have a := (bis x p q).mp (hp.2 q hq.1)
  have b := (bis x q p).mp (hq.2 p hp.1)
  rw [← neg_sub q p, inner_neg_left] at b
  linarith

private lemma fromDual (h : Admissible P) (hd : DualEdge P p q) :
    segment ℝ p q ∈ subdivision P := by
  obtain ⟨hp,hq,hpq,x,y,hxy,hs⟩ := hd
  let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have hz := hs (show z ∈ segment ℝ x y from ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩)
  have zp : p ∈ nearestSites P z := ⟨hp,hz.1⟩
  have zq : q ∈ nearestSites P z := ⟨hq,hz.2⟩
  have col : Collinear ℝ (nearestSites P z) := by
    apply collinear_iff_finrank_le_one.mpr
    refine le_trans (Submodule.finrank_mono ?_) (perpDim (sub_ne_zero.mpr hxy)).le
    rw [vectorSpan_eq_span_vsub_set_right ℝ zp, Submodule.span_le]
    rintro _ ⟨r,hr,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪x-y,r-p⟫ = 0
    rw [real_inner_comm, inner_sub_right]
    have t := tie zp hr
    unfold z at t
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at t
    linarith [(bis x p r).mp ((hs (left_mem_segment ℝ x y)).1 r hr.1),
      (bis y p r).mp ((hs (right_mem_segment ℝ x y)).1 r hr.1)]
  have e : nearestSites P z = {p,q} := by
    refine Subset.antisymm ?_ (insert_subset zp (singleton_subset_iff.mpr zq))
    intro r hr
    by_contra he
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at he
    exact h.2.2 p hp q hq r hr.1 hpq (Ne.symm he.1) (Ne.symm he.2)
      (col.subset (insert_subset zp (insert_subset zq (singleton_subset_iff.mpr hr))))
  let b := ‖z-p‖^2 - ‖z‖^2
  have sup := plane z ‖z-p‖ (P := P) fun r hr =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (zp.2 r hr)
  have hn : (contact P z b).Nonempty := by
    refine ⟨liftSite p,onLift hp,sub_eq_zero.mp (show gap z b (liftSite p) = 0 from ?_)⟩
    rw [distGap]
    unfold b
    ring
  have hm := member (show LowerFace P (contact P z b) from ⟨hn,z,b,sup,rfl⟩)
  rw [(contacts h z b sup hn).2, e] at hm
  change π₁ '' liftedHull {p,q} ∈ subdivision P at hm
  rwa [projectHull,convexHull_pair] at hm

private lemma direction {S : Set (E 2)} (hpq : p ≠ q)
    (poly : IsPolyhedron S) (edge : IsFace S (segment ℝ p q)) :
    ∃ v : E 2, v ≠ 0 ∧ ∀ a ∈ segment ℝ p q, ∀ r ∈ S, ⟪r-a,v⟫ ≤ 0 := by
  obtain ⟨u,hu⟩ := face_exposed poly edge ⟨p,left_mem_segment ℝ p q⟩
  by_cases hn : u = 0
  · subst u
    have hb : (Submodule.span ℝ ({q-p} : Set (E 2)))ᗮ ≠ ⊥ := by
      intro he
      have hd := perpDim (sub_ne_zero.mpr hpq.symm)
      rw [he] at hd
      simp at hd
    obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have eq := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    rw [inner_sub_left,sub_eq_zero] at eq
    have const (r) (hr : r ∈ S) : ⟪r,v⟫ = ⟪p,v⟫ := by
      have hm : r ∈ segment ℝ p q := by
        rw [hu]
        exact ⟨hr,fun _ _ => by simp⟩
      obtain ⟨a,b,_,_,he,rfl⟩ := hm
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,eq,← add_mul,he,one_mul]
    refine ⟨v,hne,fun a ha r hr => ?_⟩
    rw [inner_sub_left,const r hr,const a (edge.2.subset ha),sub_self]
  · refine ⟨u,hn,fun a ha r hr => ?_⟩
    rw [hu] at ha
    rw [real_inner_comm,inner_sub_right]
    exact sub_nonpos.mpr (ha.2 r hr)

private lemma persist (h : Admissible P) (hp : p ∈ nearestSites P x) (v : E 2)
    (hv : ∀ r ∈ nearestSites P x, ⟪r-p,v⟫ ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ cell P p := by
  change ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r ∈ P, ‖x + t • v - p‖ ≤ ‖x + t • v - r‖
  apply h.1.eventually_all.mpr
  intro r hr
  by_cases hn : r ∈ nearestSites P x
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply (bis _ _ _).mpr
    rw [inner_add_right,real_inner_smul_right,tie hp hn]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (hv r hn))
  · have lt : ‖x-p‖ < ‖x-r‖ :=
      lt_of_not_ge fun he => hn ⟨hr,fun s hs => he.trans (hp.2 s hs)⟩
    have c (a : E 2) : ContinuousAt (fun t : ℝ => ‖x + t • v - a‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm.continuousAt
    exact (((c p).eventually_lt (c r) (by simpa using lt)).filter_mono nhdsWithin_le_nhds).mono
      fun _ ht => ht.le

theorem dualEdges (h : Admissible P) (p : E 2) (hp : p ∈ P) (q : E 2) (hq : q ∈ P)
    (hpq : p ≠ q) : segment ℝ p q ∈ subdivision P ↔ DualEdge P p q := by
  refine ⟨?_,fromDual h⟩
  rintro ⟨F,G,hf,hg,_,he⟩
  have edge : IsFace (π₁ '' F) (segment ℝ p q) := by
    rw [he]
    exact projectFace hf ⟨(lowerIsFace hf).1,IsExtreme.rfl⟩ hg
  obtain ⟨v,hv,hd⟩ := direction hpq ((lowerComplex h).1.2.1 _ (member hf)).1.1 edge
  obtain ⟨hn,x,b,sup,ef⟩ := hf
  have corres (r : E 2) (hr : r ∈ P) : r ∈ nearestSites P x ↔ r ∈ π₁ '' F := by
    rw [← (contacts h x b sup (ef ▸ hn)).1,← ef]
    refine ⟨fun ht => ⟨liftSite r,ht.2,rfl⟩,?_⟩
    rintro ⟨u,hu,eu⟩
    have e : u = liftSite r := unique ⟨hn,x,b,sup,ef⟩ (lowerVertex h r hr).1 hu
      (mem_singleton _) eu
    exact ⟨hr,e ▸ hu⟩
  have near (a) (ha : a ∈ P) (hs : a ∈ segment ℝ p q) :=
    (corres a ha).mpr (edge.2.subset hs)
  have stay (a) (ha : a ∈ P) (hs : a ∈ segment ℝ p q) :=
    persist h (near a ha hs) v fun r hr => hd a hs r ((corres r hr.1).mp hr)
  have lp := left_mem_segment ℝ p q
  have rq := right_mem_segment ℝ p q
  obtain ⟨t,ht,htp,htq⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((stay p hp lp).and (stay q hq rq))).exists
  refine ⟨hp,hq,hpq,x,x + t • v,?_,?_⟩
  · exact fun e => smul_ne_zero ht.ne' hv (add_left_cancel (by rw [add_zero]; exact e.symm))
  · exact (((cells h).1 p hp).2.1.inter ((cells h).1 q hq).2.1).segment_subset
      ⟨(near p hp lp).2,(near q hq rq).2⟩ ⟨htp,htq⟩

end A056.Geometry.Delaunay
