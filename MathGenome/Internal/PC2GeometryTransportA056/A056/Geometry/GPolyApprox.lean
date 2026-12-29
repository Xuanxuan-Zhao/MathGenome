import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyApprox
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolytopeHull

open Filter Topology Metric
open scoped Pointwise RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem smallCube (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ConvexBody V, IsPolytope (C : Set V) ∧ 0 ∈ interior (C : Set V) ∧ dist C 0 ≤ ε := by
  let b := stdOrthonormalBasis ℝ V
  let e := b.toBasis.equivFunL
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (e.symm.continuousAt (x := 0)) ε hε
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let S := e ⁻¹' closedBall 0 r
  have hc : IsCompact S := by
    unfold S
    rw [← e.image_symm_eq_preimage]
    exact (isCompact_closedBall _ _).image e.symm.continuous
  have hi : (0 : V) ∈ interior S := by
    apply interior_maximal (Set.preimage_mono (f := e) ball_subset_closedBall)
      (isOpen_ball.preimage e.continuous)
    simp [hr]
  have hp : IsPolyhedron S := by
    refine ⟨Fin (Module.finrank ℝ V) × Bool, inferInstance,
      fun p => if p.2 then b p.1 else -b p.1, fun _ => r, ?_⟩
    ext x
    change dist (e x) 0 ≤ r ↔ ∀ p : Fin (Module.finrank ℝ V) × Bool,
      ⟪if p.2 then b p.1 else -b p.1, x⟫ ≤ r
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    have he (i) : e x i = ⟪b i, x⟫ := by
      change b.toBasis.equivFun x i = _
      rw [Module.Basis.equivFun_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    simp only [he, Real.norm_eq_abs, abs_le, Prod.forall, Bool.forall_bool, Bool.false_eq_true,
      ↓reduceIte, inner_neg_left, neg_le]
  let C : ConvexBody V := ⟨S, hp.convex, hc, ⟨0, interior_subset hi⟩⟩
  refine ⟨C, ⟨hp,hc.isBounded⟩, hi, ?_⟩
  rw [← ConvexBody.hausdorffDist_coe, ConvexBody.coe_zero, ← Set.singleton_zero]
  apply hausdorffDist_le_of_mem_dist hε.le
  · intro x hx
    change dist (e x) 0 ≤ r at hx
    refine ⟨0, rfl, ?_⟩
    simpa using (hd (hx.trans_lt (half_lt_self hδ))).le
  · rintro x (rfl : x = 0)
    exact ⟨0, interior_subset hi, by simpa using hε.le⟩

private theorem netHull (K : ConvexBody V) {ε : ℝ} (hε : 0 < ε)
    {S : Set V} (hs : S.Finite) (hk : S ⊆ K) (h : (K : Set V) ⊆ ⋃ x ∈ S, ball x ε) :
    ∃ P : ConvexBody V, (P : Set V) = convexHull ℝ S ∧
      IsPolytope (P : Set V) ∧ P ≤ K ∧ dist P K ≤ ε := by
  have near (x : V) (hx : x ∈ K) : ∃ y ∈ S, dist x y < ε := by
    obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (h hx)
    exact ⟨y,hy,hd⟩
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨y,hy,_⟩ := near x hx
  let P : ConvexBody V := ⟨convexHull ℝ S, convex_convexHull _ _, hs.isCompact_convexHull ℝ,
    ⟨y, subset_convexHull ℝ S hy⟩⟩
  have hp : P ≤ K := convexHull_min hk K.convex
  refine ⟨P, rfl, isPolytope_convexHull hs, hp, ?_⟩
  rw [← ConvexBody.hausdorffDist_coe]
  apply hausdorffDist_le_of_mem_dist hε.le
  · exact fun z hz => ⟨z, hp hz, by simpa using hε.le⟩
  · intro z hz
    obtain ⟨w,hw,hd⟩ := near z hz
    exact ⟨w, subset_convexHull ℝ S hw, hd.le⟩

private theorem nestedHulls {K L : ConvexBody V} (h : K ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : ConvexBody V, P ≤ Q ∧ IsPolytope (P : Set V) ∧ P ≤ K ∧ dist P K ≤ ε ∧
      IsPolytope (Q : Set V) ∧ Q ≤ L ∧ dist Q L ≤ ε := by
  obtain ⟨S,hs,fs,cs⟩ := K.isCompact.finite_cover_balls hε
  obtain ⟨T,ht,ft,ct⟩ := L.isCompact.finite_cover_balls hε
  obtain ⟨P,ep,hp⟩ := netHull K hε fs hs cs
  obtain ⟨Q,eq,hq⟩ := netHull L hε (fs.union ft)
    (Set.union_subset (hs.trans h) ht) (ct.trans (Set.biUnion_subset_biUnion_left Set.subset_union_right))
  refine ⟨P,Q,?_,hp.1,hp.2.1,hp.2.2,hq⟩
  rw [← SetLike.coe_subset_coe, ep, eq]
  exact convexHull_mono Set.subset_union_left

omit [FiniteDimensional ℝ V] in
private theorem approx_limit {P : ℕ → ConvexBody V} {K : ConvexBody V}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (h : ∀ i, dist (P i) K ≤ r i) :
    Tendsto P atTop (𝓝 K) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) h hr)

theorem exists_inscribed_polytopes (K : ConvexBody V) : ∃ P : ℕ → ConvexBody V,
    (∀ i, IsPolytope (P i : Set V) ∧ P i ≤ K) ∧ Tendsto P atTop (𝓝 K) := by
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose P Q h using fun i => nestedHulls (le_refl K) (hr i)
  exact ⟨P, fun i => ⟨(h i).2.1,(h i).2.2.1⟩, approx_limit ht fun i => (h i).2.2.2.1⟩

theorem exists_nested_polytopes {K L : ConvexBody V} (h : K ≤ L) :
    ∃ P Q : ℕ → ConvexBody V,
      (∀ i, P i ≤ Q i ∧ IsPolytope (P i : Set V) ∧ (interior (P i : Set V)).Nonempty ∧
        IsPolytope (Q i : Set V) ∧ (interior (Q i : Set V)).Nonempty) ∧
      Tendsto P atTop (𝓝 K) ∧ Tendsto Q atTop (𝓝 L) := by
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose P Q hp using fun i => nestedHulls h (hr i)
  choose C hc using fun i => smallCube V (hr i)
  have tc : Tendsto C atTop (𝓝 0) := approx_limit ht fun i => (hc i).2.2
  have lim (A : ℕ → ConvexBody V) (B : ConvexBody V) (ha : ∀ i, dist (A i) B ≤ r i) :
      Tendsto (fun i => A i + C i) atTop (𝓝 B) := by
    have t := (continuous_body_add.tendsto (B, (0 : ConvexBody V))).comp
      ((approx_limit ht ha).prodMk_nhds tc)
    simpa only [Function.comp_def, add_zero] using t
  refine ⟨fun i => P i + C i, fun i => Q i + C i, ?_,
    lim P K (fun i => (hp i).2.2.2.1), lim Q L (fun i => (hp i).2.2.2.2.2.2)⟩
  intro i
  obtain ⟨hle,hp',_,_,hq',_,_⟩ := hp i
  have hi (A : ConvexBody V) : (interior ((A + C i : ConvexBody V) : Set V)).Nonempty :=
    (A.nonempty.add (show (interior (C i : Set V)).Nonempty from ⟨0,(hc i).2.1⟩)).mono
      subset_interior_add_right
  exact ⟨Set.add_subset_add hle (Set.Subset.refl (C i : Set V)), hp'.add (hc i).1,
    hi _, hq'.add (hc i).1, hi _⟩

theorem exists_polytopes_withInterior (K : ConvexBody V) : ∃ P : ℕ → ConvexBody V,
    (∀ i, IsPolytope (P i : Set V) ∧ (interior (P i : Set V)).Nonempty) ∧
    Tendsto P atTop (𝓝 K) := by
  obtain ⟨P,_,h,t,_⟩ := exists_nested_polytopes (le_refl K)
  exact ⟨P, fun i => ⟨(h i).2.1,(h i).2.2.1⟩, t⟩

end A056.Geometry
