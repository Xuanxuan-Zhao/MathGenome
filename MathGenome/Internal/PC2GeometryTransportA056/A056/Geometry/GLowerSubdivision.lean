import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLowerSubdivision
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolytopeHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped RealInnerProductSpace Topology
open Set Filter
namespace A056.Geometry.Delaunay
variable {P : Set (E 2)} {F G : Set LiftSpace}

private lemma sites (h : Admissible P) : P.Nonempty := by
  by_contra! he
  exact h.2.1 (he.symm ▸ collinear_empty ℝ (E 2))

private lemma bis (x p q : E 2) :
    ‖x-p‖ ≤ ‖x-q‖ ↔ ⟪q-p,x⟫ ≤ (‖q‖^2 - ‖p‖^2)/2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    inner_sub_left, real_inner_comm q x, real_inner_comm p x]
  constructor <;> intro h <;> linarith

theorem cells (h : Admissible P) :
    (∀ p ∈ P, IsPolyhedron (cell P p) ∧ Convex ℝ (cell P p) ∧ p ∈ interior (cell P p)) ∧
    (⋃ p ∈ P, cell P p) = Set.univ ∧
    P.Pairwise (fun p q => Disjoint (interior (cell P p)) (interior (cell P q))) := by
  refine ⟨fun p _ => ?_, eq_univ_of_forall fun x => ?_, ?_⟩
  · have poly : IsPolyhedron (cell P p) := by
      let _ := h.1.fintype
      refine ⟨P, inferInstance, fun q => q.val-p, fun q => (‖q.val‖^2 - ‖p‖^2)/2, ?_⟩
      ext x
      simp only [cell, rowPolyhedron, mem_ofPred_eq, Subtype.forall, bis]
    refine ⟨poly, poly.convex, mem_interior_iff_mem_nhds.mpr ?_⟩
    change ∀ᶠ x in 𝓝 p, ∀ q ∈ P, ‖x-p‖ ≤ ‖x-q‖
    apply h.1.eventually_all.mpr
    intro q _
    by_cases e : p = q
    · subst q
      exact Eventually.of_forall fun _ => le_rfl
    exact (isOpen_lt (continuous_id.sub continuous_const).norm
      (continuous_id.sub continuous_const).norm |>.eventually_mem
        (show ‖p-p‖ < ‖p-q‖ by simpa using norm_pos_iff.mpr (sub_ne_zero.mpr e))).mono
          fun _ he => le_of_lt he
  · obtain ⟨p,hp,hm⟩ := h.1.isCompact.exists_isMinOn (sites h)
      (show Continuous (fun p => ‖x-p‖) from (continuous_const.sub continuous_id).norm).continuousOn
    exact mem_iUnion₂.mpr ⟨p,hp,fun _ hq => hm hq⟩
  · intro p hp q hq ne
    apply disjoint_left.mpr
    intro x hx hy
    have ht : Tendsto (fun t : ℝ => x + t • (q-p)) (𝓝[>] 0) (𝓝 x) := by
      have H : Tendsto (fun t : ℝ => x + t • (q-p)) (𝓝[>] 0) (𝓝 (x + (0 : ℝ) • (q-p))) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds)
      simpa only [zero_smul, add_zero] using H
    obtain ⟨t,ht0,hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
    have H := (bis _ p q).mp (hm q hq)
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at H
    have J := (bis x q p).mp (interior_subset hy p hp)
    rw [← neg_sub q p, inner_neg_left] at J
    linarith [mul_pos (show 0 < t from ht0) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)))]

private def π₁ : LiftSpace →ₗ[ℝ] E 2 where
  toFun u := u.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma hullPoly (h : Admissible P) : IsPolytope (liftedHull P) :=
  isPolytope_convexHull (h.1.image _)

private lemma generated (h : Admissible P) (hf : IsFace (liftedHull P) F)
    (hn : F.Nonempty) : F = convexHull ℝ (liftSite '' {p ∈ P | liftSite p ∈ F}) := by
  have poly := hullPoly h
  refine Subset.antisymm ?_ (convexHull_min (image_subset_iff.mpr fun p hp => hp.2) hf.1)
  have he := polytope_eq_convexHull_vertices
    ⟨face_polyhedral poly.1 hf, poly.2.subset hf.2.subset⟩ hn
  refine he.le.trans (convexHull_mono ?_)
  intro u hu
  obtain ⟨p,hp,rfl⟩ := extremePoints_convexHull_subset (hf.2.extremePoints_subset_extremePoints hu)
  exact ⟨p,⟨hp,extremePoints_subset hu⟩,rfl⟩

private def gap (x : E 2) (b : ℝ) (u : LiftSpace) := u.snd - planeHeight x b u.fst

private lemma mix (x : E 2) (b : ℝ) (u v : LiftSpace) (a c : ℝ) (e : a+c=1) :
    gap x b (a • u + c • v) = a * gap x b u + c * gap x b v := by
  simp only [gap, planeHeight, WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst,
    WithLp.smul_fst, smul_eq_mul, inner_add_right, real_inner_smul_right]
  linarith [congrArg (fun t => t*b) e]

private lemma supportFace {x : E 2} {b : ℝ}
    (hs : ∀ u ∈ liftedHull P, planeHeight x b u.fst ≤ u.snd) :
    IsFace (liftedHull P) (contact P x b) := by
  have hc : Convex ℝ (liftedHull P) := convex_convexHull _ _
  change IsFace _ {u ∈ liftedHull P | u.snd = planeHeight x b u.fst}
  simp only [← sub_eq_zero (a := WithLp.snd _) (b := planeHeight _ _ _)]
  refine ⟨?_, fun _ hu => hu.1, ?_⟩
  · intro u hu v hv a c ha hc' he
    refine ⟨hc hu.1 hv.1 ha hc' he, ?_⟩
    change gap x b _ = 0
    rw [mix _ _ _ _ _ _ he, show gap x b u = 0 from hu.2, show gap x b v = 0 from hv.2]
    simp
  · rintro u hu v hv w hw ⟨a,c,ha,hc',he,rfl⟩
    have hz : gap x b (a • u + c • v) = 0 := hw.2
    rw [mix _ _ _ _ _ _ he] at hz
    have hu' : 0 ≤ gap x b u := sub_nonneg.mpr (hs u hu)
    have hv' : 0 ≤ gap x b v := sub_nonneg.mpr (hs v hv)
    refine ⟨hu, show gap x b u = 0 from ?_⟩
    nlinarith [mul_nonneg hc'.le hv']

private lemma onLift {p : E 2} (hp : p ∈ P) : liftSite p ∈ liftedHull P :=
  subset_convexHull ℝ _ (mem_image_of_mem _ hp)

private lemma distGap (x p : E 2) (b : ℝ) :
    gap x b (liftSite p) = ‖x-p‖^2 - (‖x‖^2+b) := by
  change ‖p‖^2 - (2 * ⟪x,p⟫ + b) = _
  rw [norm_sub_sq_real]
  ring

theorem contacts (h : Admissible P) (x : E 2) (b : ℝ)
    (hs : ∀ u ∈ liftedHull P, planeHeight x b u.fst ≤ u.snd)
    (hn : (contact P x b).Nonempty) :
    {p ∈ P | liftSite p ∈ contact P x b} = nearestSites P x ∧
    contact P x b = convexHull ℝ (liftSite '' nearestSites P x) := by
  have gen := generated h (supportFace hs) hn
  have nt : {p ∈ P | liftSite p ∈ contact P x b}.Nonempty := by
    by_contra! he
    rw [he, image_empty, convexHull_empty] at gen
    exact hn.ne_empty gen
  suffices eq : {p ∈ P | liftSite p ∈ contact P x b} = nearestSites P x by
    exact ⟨eq, by rwa [← eq]⟩
  have pos (p) (hp : p ∈ P) : 0 ≤ gap x b (liftSite p) := sub_nonneg.mpr (hs _ (onLift hp))
  ext p
  constructor
  · rintro ⟨hp,_,he⟩
    have hz : gap x b (liftSite p) = 0 := sub_eq_zero.mpr he
    refine ⟨hp, fun q hq => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
    linarith [distGap x p b, distGap x q b, pos q hq]
  · rintro ⟨hp,hm⟩
    obtain ⟨q,hq,_,he⟩ := nt
    have hz : gap x b (liftSite q) = 0 := sub_eq_zero.mpr he
    refine ⟨hp,onLift hp,sub_eq_zero.mp (show gap x b (liftSite p) = 0 from ?_)⟩
    linarith [distGap x p b, distGap x q b, pos p hp,
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hm q hq)]

private lemma plane (x : E 2) (r : ℝ) (hr : ∀ p ∈ P, r^2 ≤ ‖x-p‖^2) :
    ∀ u ∈ liftedHull P, planeHeight x (r^2-‖x‖^2) u.fst ≤ u.snd := by
  let b := r^2-‖x‖^2
  have hc : Convex ℝ {u | 0 ≤ gap x b u} := by
    intro u hu v hv a c ha hc he
    change 0 ≤ gap x b _
    rw [mix _ _ _ _ _ _ he]
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hc hv)
  intro u hu
  apply sub_nonneg.mp
  refine convexHull_min ?_ hc hu
  rintro _ ⟨p,hp,rfl⟩
  change 0 ≤ gap x b (liftSite p)
  rw [distGap]
  dsimp [b]
  linarith [hr p hp]

private lemma lowerIsFace (hf : LowerFace P F) : IsFace (liftedHull P) F := by
  obtain ⟨_,x,b,hs,rfl⟩ := hf
  exact supportFace hs

theorem lowerVertex (h : Admissible P) (p : E 2) (hp : p ∈ P) :
    LowerFace P {liftSite p} ∧ liftSite p ∈ (liftedHull P).extremePoints ℝ := by
  have hs := plane (P := P) p 0 (fun _ _ => by simp)
  have hn : liftSite p ∈ contact P p (0^2-‖p‖^2) := by
    refine ⟨onLift hp,sub_eq_zero.mp (show gap p _ (liftSite p) = 0 from ?_)⟩
    rw [distGap]
    simp
  have e : nearestSites P p = {p} := by
    ext q
    constructor
    · rintro ⟨_,hm⟩
      have he := hm p hp
      simpa [sub_eq_zero,eq_comm] using he
    · rintro rfl
      exact ⟨hp, fun _ _ => by simp⟩
  have eq := (contacts h p _ hs ⟨_,hn⟩).2
  rw [e, image_singleton, convexHull_singleton] at eq
  have hf : LowerFace P {liftSite p} := ⟨singleton_nonempty _, p, _, hs, eq.symm⟩
  exact ⟨hf,isExtreme_singleton.mp (lowerIsFace hf).2⟩

private lemma projectHull (S : Set (E 2)) :
    π₁ '' liftedHull S = convexHull ℝ S := by
  unfold liftedHull
  rw [LinearMap.image_convexHull, image_image]
  exact congrArg (convexHull ℝ) (image_id' S)

private lemma member (hf : LowerFace P F) : π₁ '' F ∈ subdivision P :=
  ⟨F,F,hf,⟨(lowerIsFace hf).1,IsExtreme.rfl⟩,hf.1,rfl⟩

theorem cocircular (h : Admissible P) (x : E 2) (r : ℝ) (hr : ∀ p ∈ P, ‖x - p‖ = r) :
    LowerFace P (liftedHull P) ∧ convexHull ℝ P ∈ subdivision P := by
  have hs := plane x r (P := P) (fun p hp => by rw [hr p hp])
  have eq : liftedHull P = contact P x (r^2-‖x‖^2) := by
    refine Subset.antisymm (convexHull_min ?_ (supportFace hs).1) (supportFace hs).2.subset
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨onLift hp,sub_eq_zero.mp (show gap x _ (liftSite p) = 0 from ?_)⟩
    rw [distGap, hr p hp]
    ring
  obtain ⟨p,hp⟩ := sites h
  have hf : LowerFace P (liftedHull P) := ⟨⟨_,onLift hp⟩,x,_,hs,eq⟩
  exact ⟨hf, projectHull P ▸ member hf⟩

private lemma bottom (hf : LowerFace P F) {u v : LiftSpace} (hu : u ∈ F)
    (hv : v ∈ liftedHull P) (e : π₁ u = π₁ v) : u.snd ≤ v.snd := by
  obtain ⟨_,x,b,hs,rfl⟩ := hf
  change u.fst = v.fst at e
  rw [hu.2,e]
  exact hs v hv

private lemma unique (hf : LowerFace P F) (hg : LowerFace P G)
    {u v : LiftSpace} (hu : u ∈ F) (hv : v ∈ G) (e : π₁ u = π₁ v) : u = v := by
  have es := le_antisymm (bottom hf hu ((lowerIsFace hg).2.subset hv) e)
    (bottom hg hv ((lowerIsFace hf).2.subset hu) e.symm)
  exact congrArg (WithLp.toLp 2) (Prod.ext (show u.ofLp.1 = v.ofLp.1 from e) es)

private lemma projectFace (hf : LowerFace P F) (hg : IsFace F G)
    {K : Set LiftSpace} (hk : IsFace G K) : IsFace (π₁ '' G) (π₁ '' K) := by
  refine ⟨hk.1.linear_image _,image_mono hk.2.subset,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ ⟨a,b,ha,hb,he,eq⟩
  have e : a • u + b • v = w := unique hf hf
    (hg.2.subset (hg.1 hu hv ha.le hb.le he)) (hg.2.subset (hk.2.subset hw))
      (by rw [map_add,map_smul,map_smul]; exact eq)
  exact mem_image_of_mem _ (hk.2.left_mem_of_mem_openSegment hu hv hw ⟨a,b,ha,hb,he,e⟩)

private lemma subface (hf : LowerFace P F) (hg : IsFace F G)
    {S : Set (E 2)} (hs : IsFace (π₁ '' G) S) (hn : S.Nonempty) : S ∈ subdivision P := by
  let K := G ∩ π₁ ⁻¹' S
  have hk : IsFace G K := by
    refine ⟨hg.1.inter (hs.1.linear_preimage π₁),inter_subset_left,?_⟩
    rintro u hu v hv w hw ⟨a,b,ha,hb,he,rfl⟩
    refine ⟨hu, hs.2.left_mem_of_mem_openSegment (mem_image_of_mem π₁ hu)
      (mem_image_of_mem π₁ hv) hw.2 ⟨a,b,ha,hb,he,?_⟩⟩
    rw [map_add,map_smul,map_smul]
  have eq : S = π₁ '' K := by
    rw [show K = G ∩ π₁ ⁻¹' S from rfl, image_inter_preimage, inter_eq_right.mpr hs.2.subset]
  exact ⟨F,K,hf,face_trans hg hk, image_nonempty.mp (eq ▸ hn),eq⟩

private lemma rowFormula (a u : LiftSpace) :
    ⟪a,u⟫ = ⟪a.fst,u.fst⟫ + a.snd * u.snd := by
  rw [WithLp.prod_inner_apply, Real.inner_apply]
  rfl

private lemma activeBelow (h : Admissible P) (u : LiftSpace) (hu : u ∈ liftedHull P)
    (hm : ∀ v ∈ liftedHull P, v.fst = u.fst → u.snd ≤ v.snd) :
    ∃ a : LiftSpace, a.snd < 0 ∧ ∀ v ∈ liftedHull P, ⟪a,v⟫ ≤ ⟪a,u⟫ := by
  obtain ⟨ι,fin,a,b,eq⟩ := (hullPoly h).1
  have rows : ∀ i, ⟪a i,u⟫ ≤ b i := show u ∈ rowPolyhedron a b from eq ▸ hu
  by_contra! H
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ (univ : Set ι),
      ⟪(a i).fst,u.fst⟫ + (a i).snd * (u.snd-t) ≤ b i := by
    apply (finite_univ.eventually_all).mpr
    intro i _
    have hi := rows i
    rw [rowFormula] at hi
    by_cases hn : (a i).snd < 0
    · obtain ⟨v,hv,lt⟩ := H (a i) hn
      rw [eq] at hv
      have strict := lt.trans_le (hv i)
      rw [rowFormula] at strict
      have hc : Continuous (fun t : ℝ => ⟪(a i).fst,u.fst⟫ + (a i).snd * (u.snd-t)) :=
        continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
      exact ((isOpen_lt hc continuous_const).eventually_mem
        (show ⟪(a i).fst,u.fst⟫ + (a i).snd * (u.snd-(0:ℝ)) < b i by simpa using strict)
        |>.filter_mono nhdsWithin_le_nhds).mono fun _ hlt => le_of_lt hlt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      nlinarith [mul_nonneg (le_of_not_gt hn) (show 0 ≤ t from le_of_lt ht)]
  obtain ⟨t,ht,hrow⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and he).exists
  let v : LiftSpace := WithLp.toLp 2 (u.fst,u.snd-t)
  have hv : v ∈ liftedHull P := by
    rw [eq]
    intro i
    rw [rowFormula]
    exact hrow i trivial
  exact (sub_lt_self _ ht).not_ge (show u.snd ≤ u.snd-t from hm v hv rfl)

private lemma cover (h : Admissible P) {y : E 2} (hy : y ∈ convexHull ℝ P) :
    y ∈ complexSupport (subdivision P) := by
  rw [← projectHull] at hy
  obtain ⟨w,hw,rfl⟩ := hy
  have hp := hullPoly h
  have compact : IsCompact (liftedHull P) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed,hp.2⟩
  have hc := compact.inter_right (isClosed_eq (WithLp.continuous_fst 2 (E 2) ℝ)
    (continuous_const (y := w.fst)))
  obtain ⟨u,⟨hu,eu⟩,hm⟩ := hc.exists_isMinOn ⟨w,hw,rfl⟩
    (WithLp.continuous_snd 2 (E 2) ℝ).continuousOn
  change u.fst = w.fst at eu
  obtain ⟨a,ha,hs⟩ := activeBelow h u hu (fun v hv ev => hm ⟨hv,ev.trans eu⟩)
  let d := -a.snd
  have hd : 0 < d := neg_pos.mpr ha
  let x := (2*d)⁻¹ • a.fst
  let b := -⟪a,u⟫ / d
  have formula (v : LiftSpace) :
      d * gap x b v = ⟪a,u⟫ - ⟪a,v⟫ := by
    unfold gap planeHeight x b
    rw [real_inner_smul_left, rowFormula a v, show a.snd = -d by simp [d]]
    field_simp
    ring
  have hu' : u ∈ contact P x b := by
    refine ⟨hu,sub_eq_zero.mp (show gap x b u = 0 from ?_)⟩
    exact (mul_eq_zero.mp ((formula u).trans (sub_self _))).resolve_left hd.ne'
  have hf : LowerFace P (contact P x b) := by
    refine ⟨⟨_,hu'⟩,x,b,?_,rfl⟩
    intro v hv
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hd
    rw [show d * (v.snd - planeHeight x b v.fst) = _ from formula v]
    exact sub_nonneg.mpr (hs v hv)
  exact mem_sUnion.mpr ⟨_,member hf,u,hu',eu⟩

private lemma planarGenerators (h : Admissible P) {S : Set (E 2)} (hs : S ∈ subdivision P) :
    ∃ T ⊆ P, T.Nonempty ∧ S = convexHull ℝ T := by
  obtain ⟨F,G,hf,hg,hn,rfl⟩ := hs
  let T := {p ∈ P | liftSite p ∈ G}
  have eq : G = liftedHull T := generated h (face_trans (lowerIsFace hf) hg) hn
  have nt : T.Nonempty := by
    by_contra! e
    rw [e, liftedHull, image_empty, convexHull_empty] at eq
    exact hn.ne_empty eq
  exact ⟨T, fun _ hp => hp.1,nt, (congrArg (fun K => π₁ '' K) eq).trans (projectHull T)⟩

private lemma meet {S T : Set (E 2)} (hs : S ∈ subdivision P) (ht : T ∈ subdivision P) :
    IsFace S (S ∩ T) := by
  obtain ⟨F,G,hf,hg,_,rfl⟩ := hs
  obtain ⟨A,B,ha,hb,_,rfl⟩ := ht
  change IsFace (π₁ '' G) ((π₁ '' G) ∩ (π₁ '' B))
  have eq : (π₁ '' G) ∩ (π₁ '' B) = π₁ '' (G ∩ B) := by
    refine Subset.antisymm ?_ (image_inter_subset _ _ _)
    rintro _ ⟨⟨u,hu,rfl⟩,v,hv,e⟩
    have ev := unique ha hf (hb.2.subset hv) (hg.2.subset hu) e
    subst v
    exact ⟨u,⟨hu,hv⟩,rfl⟩
  rw [eq]
  have g := face_trans (lowerIsFace hf) hg
  have b := face_trans (lowerIsFace ha) hb
  exact projectFace hf hg (face_nested g ⟨hg.1.inter hb.1,g.2.inter b.2⟩ inter_subset_left)

theorem lowerComplex (h : Admissible P) :
    IsPolytopeComplex (subdivision P) ∧
    complexSupport (subdivision P) = convexHull ℝ P ∧ complexVertices (subdivision P) = P := by
  refine ⟨⟨?_,?_,?_,?_⟩,Subset.antisymm ?_ (fun _ => cover h),Subset.antisymm ?_ ?_⟩
  · refine (h.1.powerset.image (convexHull ℝ)).subset ?_
    intro S hs
    obtain ⟨T,ht,_,eq⟩ := planarGenerators h hs
    exact ⟨T,ht,eq.symm⟩
  · intro S hs
    obtain ⟨T,ht,hn,rfl⟩ := planarGenerators h hs
    exact ⟨isPolytope_convexHull (h.1.subset ht), hn.mono (subset_convexHull ℝ _)⟩
  · rintro _ ⟨F,G,hf,hg,_,rfl⟩ S hs hn
    exact subface hf hg hs hn
  · intro S hs T ht
    exact Or.inr ⟨meet hs ht,by rw [inter_comm]; exact meet ht hs⟩
  · intro x hx
    obtain ⟨S,hs,hx⟩ := mem_sUnion.mp hx
    obtain ⟨T,ht,_,rfl⟩ := planarGenerators h hs
    exact convexHull_mono ht hx
  · intro x hx
    obtain ⟨T,ht,⟨p,hp⟩,eq⟩ := planarGenerators h (show {x} ∈ subdivision P from hx)
    have e : p ∈ ({x} : Set (E 2)) := eq.symm ▸ subset_convexHull ℝ T hp
    exact (mem_singleton_iff.mp e) ▸ ht hp
  · intro x hx
    have hm := member (lowerVertex h x hx).1
    rw [image_singleton] at hm
    exact hm

end A056.Geometry.Delaunay
