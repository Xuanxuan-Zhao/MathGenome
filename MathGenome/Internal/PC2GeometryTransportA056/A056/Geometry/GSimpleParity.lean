import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDissection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GTriangulateComplex
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyApprox
import Mathlib.Geometry.Euclidean.Incenter.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Pointwise RealInnerProductSpace
open Filter Topology Set Affine
namespace A056.Geometry.GSimpleParity
variable {n : ℕ} {φ : Set (E n) → ℝ}
open private vanishes from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDissection

private def opposite (K : ConvexBody (E n)) : ConvexBody (E n) :=
  ⟨- (K : Set (E n)), K.convex.neg, K.isCompact.neg, K.nonempty.neg⟩

private theorem opp_iso : Isometry (opposite (n := n)) := by
  apply Isometry.of_dist_eq
  intro K L
  change Metric.hausdorffDist (- (K : Set (E n))) (- (L : Set (E n))) = _
  rw [← image_neg_eq_neg, ← image_neg_eq_neg]
  exact Metric.hausdorffDist_image (LinearIsometryEquiv.neg ℝ (E := E n)).isometry

private theorem neg_simple (h : IsSimpleValuation φ) :
    IsSimpleValuation (fun K => φ (-K)) := by
  refine ⟨⟨by simpa using h.1.1, ?_⟩, ?_⟩
  · intro K L hk ck hl cl cu
    simpa using h.1.2 (-K) (-L) hk.neg ck.neg hl.neg cl.neg (by simpa using cu.neg)
  · intro K hk ck hd
    apply vanishes h hk.neg ck.neg
    rintro ⟨x,hx⟩
    have hm : -x ∈ interior K := (Homeomorph.neg (E n)).isOpenMap.interior_preimage_subset_preimage_interior (s := K) hx
    have ht := ck.interior_nonempty_iff_affineSpan_eq_top.mp ⟨_,hm⟩
    rw [affineDim, ht, AffineSubspace.direction_top] at hd
    simp [E] at hd

private theorem dissect (h : IsSimpleValuation φ) {P : Set (E n)} (hp : IsPolytope P)
    {ι : Type} [Fintype ι] (Q : ι → Set (E n)) (hq : ∀ i, IsPolytope (Q i))
    (hu : (⋃ i, Q i) = P) (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))
    (σ : ι ≃ ι) (he : ∀ i, φ (-Q i) = φ (Q (σ i))) : φ (-P) = φ P := by
  exact (GDissection.additive (neg_simple h) hp Q hq hu hd).trans
    ((Finset.sum_congr rfl (fun i _ => he i)).trans
      ((Equiv.sum_comp σ (fun i => φ (Q i))).trans (GDissection.additive h hp Q hq hu hd).symm))


private lemma full {S : Set (E n)} (h : (interior S).Nonempty) : affineDim S = n := by
  have e : affineSpan ℝ S = ⊤ := top_unique (isOpen_interior.affineSpan_eq_top h ▸ affineSpan_mono ℝ (interior_subset : interior S ⊆ S))
  rw [affineDim,e,AffineSubspace.direction_top]
  simp [E]

private lemma small {S : Set (E n)} (hs : S.Finite) (hc : S.ncard ≤ n) :
    ¬ (interior (convexHull ℝ S)).Nonempty := by
  intro h
  have he := full h
  let := hs.fintype
  let : Nonempty S := (convexHull_nonempty_iff.mp (h.mono interior_subset)).to_subtype
  have hl := finrank_vectorSpan_range_add_one_le ℝ (fun x : S => (x : E n))
  rw [affineDim, affineSpan_convexHull, direction_affineSpan] at he
  rw [Subtype.range_coe, he, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hl
  omega

private lemma outside {S : Set (E n)} (hi : AffineIndepOn ℝ id S) {a : E n} (ha : a ∈ S) :
    a ∉ convexHull ℝ (S \ {a}) := by
  have h := hi.notMem_affineSpan_sdiff ha
  rw [image_id] at h
  exact fun e => h (convexHull_subset_affineSpan _ e)

/-- Cone to the facets opposite the active vertices. The center may lie on the
face spanned by those vertices, so this covers both stages of the dissection. -/
private lemma star {ι : Type} [Nonempty ι] {S : Set (E n)} (hs : S.Finite)
    (hc : S.ncard ≤ n + 1) (hi : AffineIndepOn ℝ id S)
    {v : ι → E n} (hin : Function.Injective v) (hv : range v ⊆ S)
    {c : E n} (hm : c ∈ convexHull ℝ (range v))
    (ho : ∀ i, c ∉ convexHull ℝ (S \ {v i})) :
    let Q := fun i => convexHull ℝ (insert c (S \ {v i}))
    (⋃ i, Q i) = convexHull ℝ S ∧
      Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)) := by
  classical
  have hm' := convexHull_mono hv hm
  constructor
  · apply Subset.antisymm
    · exact iUnion_subset fun i => convexHull_min (insert_subset hm'
        (sdiff_subset.trans (subset_convexHull ℝ S))) (convex_convexHull _ _)
    intro x hx
    apply mem_iUnion.mpr
    by_cases e : x = c
    · exact ⟨Classical.arbitrary ι, e.symm ▸ subset_convexHull ℝ _ (mem_insert _ _)⟩
    obtain ⟨y,⟨hy,F,hF,hout,hyF⟩,_⟩ := Pulling.ray (isPolytope_convexHull hs) hm' hx e
    have hmiss : ∃ i, v i ∉ F := by
      by_contra! he
      exact hout (convexHull_min (range_subset_iff.mpr he) hF.1.1 hm)
    obtain ⟨i,hiF⟩ := hmiss
    rw [Pulling.face_hull hs hF.1] at hyF
    refine ⟨i,(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
      (convexHull_mono ?_ hyF) hy.2.1⟩
    exact fun a ha => Or.inr ⟨ha.1, fun eq => hiF ((show a = v i from eq) ▸ ha.2)⟩
  intro i j ne
  have hvi := hv (mem_range_self i)
  have hvj := hv (mem_range_self j)
  have hji : v j ∈ S \ {v i} := ⟨hvj, hin.ne ne.symm⟩
  have hij : v i ∈ S \ {v j} := ⟨hvi, hin.ne ne⟩
  have hcard := ncard_insert_le c ((S \ {v i}) \ {v j})
  rw [ncard_sdiff_singleton_of_mem hji,ncard_sdiff_singleton_of_mem hvi] at hcard
  have hpos := (ncard_pos (hs.sdiff (t := {v i}))).mpr ⟨_,hji⟩
  rw [ncard_sdiff_singleton_of_mem hvi] at hpos
  apply disjoint_iff_forall_ne.mpr
  rintro x hx _ hy rfl
  apply small (hs.sdiff.sdiff.insert c) (show (insert c ((S \ {v i}) \ {v j})).ncard ≤ n by omega)
  refine ⟨_,interior_mono ?_ (show x ∈ interior
    (convexHull ℝ (insert c (S \ {v i})) ∩ convexHull ℝ (insert c (S \ {v j}))) by
      rw [interior_inter]; exact ⟨hx,hy⟩)⟩
  rintro z ⟨hz,hz'⟩
  by_cases e : z = c
  · subst z; exact subset_convexHull ℝ _ (mem_insert _ _)
  rw [convexHull_insert (show (S \ {v i}).Nonempty from ⟨_,hji⟩),convexJoin_singleton_left] at hz
  rw [convexHull_insert (show (S \ {v j}).Nonempty from ⟨_,hij⟩),convexJoin_singleton_left] at hz'
  obtain ⟨a,ha,za⟩ := mem_iUnion₂.mp hz
  obtain ⟨b,hb,zb⟩ := mem_iUnion₂.mp hz'
  have fj := Pulling.simplex_face hs hi (sdiff_subset (t := {v j}))
  have ab := Pulling.last_unique e
    (Pulling.last_face hm' (Pulling.simplex_face hs hi sdiff_subset) (ho i) ha za)
    (Pulling.last_face hm' fj (ho j) hb zb)
  subst b
  have hh := (Pulling.slice hs.sdiff (sdiff_subset.trans (subset_convexHull ℝ S))
    (convex_convexHull _ _) fj).subset ⟨ha,hb⟩
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
    (convexHull_mono (fun a ha => Or.inr ⟨ha.1, by
      rintro rfl; exact outside hi hvj ha.2⟩) hh) za

/-- Triangulation, followed by Hausdorff approximation. -/
private lemma reduce (h : IsContinuousInvariantValuation φ) (hv : IsSimpleValuation φ)
    (hs : ∀ s : Simplex ℝ (E n) n,
      φ (-convexHull ℝ (range s.points)) = φ (convexHull ℝ (range s.points))) :
    IsEvenValuation φ := by
  classical
  have simpCase (P : Set (E n)) (hp : IsSimplex P) : φ (-P) = φ P := by
    obtain ⟨S,hf,hn,hi,rfl⟩ := hp
    by_cases he : (interior (convexHull ℝ S)).Nonempty
    · let := hf.fintype
      have hc : Fintype.card S = n + 1 := by
        have hdim := full he
        rw [affineDim,affineSpan_convexHull,direction_affineSpan] at hdim
        let : Nonempty S := hn.to_subtype
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Fintype.card_ne_zero (α := S))
        have ee := hi.finrank_vectorSpan hm
        rw [Subtype.range_coe,hdim] at ee
        exact ee.symm ▸ hm
      let e := (Fintype.equivFinOfCardEq hc).symm
      let s : Simplex ℝ (E n) n := ⟨_,hi.comp_embedding e.toEmbedding⟩
      have eq : range s.points = S := by
        change range (Subtype.val ∘ e) = S
        rw [e.surjective.range_comp,Subtype.range_coe]
      simpa only [eq] using hs s
    exact (vanishes (neg_simple hv) (hf.isCompact_convexHull ℝ) (convex_convexHull _ _) he).trans
      (vanishes hv (hf.isCompact_convexHull ℝ) (convex_convexHull _ _) he).symm
  have poly (P : Set (E n)) (hp : IsPolytope P) (hn : P.Nonempty) : φ (-P) = φ P := by
    let C := {F | IsFace P F ∧ F.Nonempty}
    have cp : IsPolytopeComplex C := by
      refine ⟨?_, fun F hf => ⟨⟨face_polyhedral hp.1 hf.1,hp.2.subset hf.1.2.subset⟩,hf.2⟩,
        fun F hf G hg hne => ⟨face_trans hf.1 hg,hne⟩, ?_⟩
      · obtain ⟨S,hf,_,he⟩ := nonempty_isPolytope_iff.mp ⟨hn,hp⟩
        apply (hf.powerset.image (convexHull ℝ)).subset
        intro F hF
        exact ⟨S ∩ F, inter_subset_left,(Pulling.face_hull hf (he ▸ hF.1)).symm⟩
      intro F hf G hg
      have hi : IsFace P (F ∩ G) := ⟨hf.1.1.inter hg.1.1,hf.1.2.inter hg.1.2⟩
      exact Or.inr ⟨face_nested hf.1 hi inter_subset_left,face_nested hg.1 hi inter_subset_right⟩
    let o : LinearOrder (E n) := IsWellOrder.linearOrder WellOrderingRel
    have hr : Pulling.Ordered C o.le :=
      ⟨fun x _ y _ => o.le_total x y,fun x _ y _ => o.le_antisymm x y,fun x _ y _ z _ => o.le_trans x y z⟩
    obtain ⟨D,_,_,_,hd⟩ := Pulling.triangulate _ cp hr
    obtain ⟨⟨hc,hi,hu⟩,_⟩ := hd P ⟨⟨hp.1.convex,IsExtreme.rfl⟩,hn⟩
    let := hc.1.fintype
    refine dissect hv hp (fun i : Pulling.cells D P => i.val) (fun i => (hc.2.1 _ i.2).1)
      ?_ ?_ (Equiv.refl _) (fun i => simpCase _ (hi _ i.2))
    · exact sUnion_eq_iUnion.symm.trans hu
    intro i j ne
    rw [Set.disjoint_iff_inter_eq_empty,← interior_inter]
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    have hn' := hne.mono interior_subset
    obtain ⟨fi,fj⟩ := (hc.2.2.2 _ i.2 _ j.2).resolve_left hn'.ne_empty
    have eq {A B : Set (E n)} (hf : IsFace A B) (ha : Convex ℝ A)
        (hb : (interior B).Nonempty) : B = A := by
      by_contra hh
      exact (hf.dim_lt ha (hb.mono interior_subset) hh).ne
        ((full hb).trans (full (hb.mono (interior_mono hf.2.subset))).symm)
    exact ne (Subtype.ext ((eq fi (hc.2.1 _ i.2).1.1.convex hne).symm.trans
      (eq fj (hc.2.1 _ j.2).1.1.convex hne)))
  refine ⟨h.1, fun K hk ck => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl|hn
  · simp
  let B : ConvexBody (E n) := ⟨K,ck,hk,hn⟩
  obtain ⟨P,hp,ht⟩ := exists_inscribed_polytopes B
  have ct := h.2.1
  exact tendsto_nhds_unique ((ct.comp opp_iso.continuous).continuousAt.tendsto.comp ht)
    ((ct.continuousAt.tendsto.comp ht).congr (fun i =>
      (poly _ (hp i).1 (P i).nonempty).symm))

private lemma properNeg (R : O n) (hd : (-1 : ℝ)^n * LinearMap.det R.toLinearMap = 1) :
    (R.trans (LinearIsometryEquiv.neg ℝ)) ∈ SO n := by
  change LinearMap.det (R.trans (LinearIsometryEquiv.neg ℝ)).toLinearMap = 1
  rw [show (R.trans (LinearIsometryEquiv.neg ℝ)).toLinearMap = (-1 : ℝ) • R.toLinearMap by ext x; simp]
  rw [LinearMap.det_smul]
  simpa [E] using hd

/-- Reflection perpendicular to the difference of the contacts fixes the ridge.
Composing with inversion gives an orientation-preserving motion in odd dimension. -/
private lemma reflectPair (h : IsContinuousInvariantValuation φ) (hn : Odd n)
    (z p q : E n) (hne : p ≠ q) (he : ‖p-z‖ = ‖q-z‖)
    (D : Set (E n)) (hf : D.Finite)
    (ho : ∀ x ∈ D, ⟪x-p,p-z⟫ = 0 ∧ ⟪x-q,q-z⟫ = 0) :
    φ (-convexHull ℝ (insert q (insert z D))) = φ (convexHull ℝ (insert p (insert z D))) := by
  let W := (ℝ ∙ ((p-z)-(q-z)))ᗮ
  have hd : (-1 : ℝ)^n * LinearMap.det W.reflection.toLinearMap = 1 := by
    rw [hn.neg_one_pow,Submodule.det_reflection,show Wᗮ = ℝ ∙ ((p-z)-(q-z)) from
      Submodule.orthogonal_orthogonal _,
      finrank_span_singleton (sub_ne_zero.mpr (sub_left_injective.ne hne))]
    norm_num
  let g : SO n := ⟨_,properNeg W.reflection hd⟩
  let a := -z - g.val z
  let f : E n →ᵃ[ℝ] E n := (AffineEquiv.constVAdd ℝ (E n) a).toAffineMap.comp
    g.val.toLinearEquiv.toAffineEquiv.toAffineMap
  have ef (x : E n) : f x = -(W.reflection (x-z) + z) := by
    change -z - (- W.reflection z) + (- W.reflection x) = _
    rw [map_sub]; abel
  have fixD : f '' D = (fun x => -x) '' D := by
    apply image_congr
    intro x hx
    have e : x-z ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left]
      have aux (y : E n) (hy : ⟪x-y,y-z⟫ = 0) : ⟪y-z,x-z⟫ = ‖y-z‖ ^ 2 := by
        rw [real_inner_comm,show x-z = x-y+(y-z) by abel,inner_add_left,hy,zero_add,
          real_inner_self_eq_norm_sq]
      rw [aux p (ho x hx).1,aux q (ho x hx).2,he,sub_self]
    rw [ef,Submodule.reflection_mem_subspace_eq_self e,sub_add_cancel]
  have eimg : f '' insert p (insert z D) = (fun x => -x) '' insert q (insert z D) := by
    rw [image_insert_eq,image_insert_eq,ef,ef,show W.reflection (p-z) = q-z from
      Submodule.reflection_sub he,sub_add_cancel,sub_self,map_zero,zero_add,fixD,
      image_insert_eq,image_insert_eq]
  let K := convexHull ℝ (insert p (insert z D))
  have hk : IsCompact K := ((hf.insert z).insert p).isCompact_convexHull ℝ
  have ck : Convex ℝ K := convex_convexHull _ _
  have eK : f '' K = -convexHull ℝ (insert q (insert z D)) := by
    rw [show K = _ from rfl,AffineMap.image_convexHull,eimg,← image_neg_eq_neg]
    exact ((LinearIsometryEquiv.neg ℝ (E := E n)).toLinearEquiv.toAffineEquiv.toAffineMap.image_convexHull _).symm
  rw [← eK]
  have im : f '' K = (fun x => a + x) '' (g.val '' K) := by rw [image_image]; rfl
  rw [im,h.2.2.1 _ (hk.image g.val.continuous) (ck.linear_image g.val.toLinearMap) a,
    h.2.2.2 _ hk ck g]

/-- Index each piece by an ordered pair of distinct facets. In dimension one
the contacts are endpoints and the second subdivision leaves each half intact. -/
private lemma oddSimplex [NeZero n] (h : IsContinuousInvariantValuation φ)
    (hv : IsSimpleValuation φ) (hn : Odd n) (s : Simplex ℝ (E n) n) :
    φ (-convexHull ℝ (range s.points)) = φ (convexHull ℝ (range s.points)) := by
  classical
  let S := range s.points
  let z := s.incenter
  let p := s.touchpoint ∅
  let F := fun i => S \ {s.points i}
  let T := fun i => insert z (F i)
  let J := fun i : Fin (n+1) => {j : Fin (n+1) // j ≠ i}
  let Q := fun i (j : J i) => convexHull ℝ (insert (p i) (T i \ {s.points j.val}))
  have hf : S.Finite := finite_range _
  have hi : AffineIndepOn ℝ id S := s.independent.range
  have inj := s.independent.injective
  have hc : S.ncard = n+1 := by simp [S,ncard_range_of_injective inj]
  have ef (i) : range (s.faceOpposite i).points = F i := by
    rw [s.range_faceOpposite_points]
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨mem_range_self _,inj.ne (show j ≠ i from hj)⟩
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,fun e => hj (congrArg s.points (show j = i from e)),rfl⟩
  have ez (i) : z ∉ affineSpan ℝ (F i) := ef i ▸ s.incenter_notMem_affineSpan_faceOpposite i
  have hz (i) : z ∉ convexHull ℝ (F i) := fun hh => ez i (convexHull_subset_affineSpan _ hh)
  have hm : z ∈ convexHull ℝ S := by
    rw [show S = range s.points from rfl,s.convexHull_eq_closedInterior]
    exact s.interior_subset_closedInterior s.incenter_mem_interior
  have hp (i) : p i ∈ convexHull ℝ (F i) := by
    by_cases hn2 : 2 ≤ n
    · let : n.AtLeastTwo := ⟨hn2⟩
      rw [← ef,(s.faceOpposite i).convexHull_eq_closedInterior]
      exact (s.faceOpposite i).interior_subset_closedInterior
        (s.touchpoint_empty_mem_interior_faceOpposite i)
    have en : n = 1 := by have := NeZero.ne n; omega
    subst n
    change s.touchpoint ∅ i ∈ _
    rw [s.touchpoint_eq_point_rev]
    exact subset_convexHull ℝ _ ⟨mem_range_self _,inj.ne (by fin_cases i <;> decide)⟩
  have ft (i) : (T i).Finite := hf.sdiff.insert _
  have split (ψ : Set (E n) → ℝ) (hψ : IsSimpleValuation ψ) :
      ψ (convexHull ℝ S) = ∑ i, ∑ j : J i, ψ (Q i j) := by
    have a := star hf hc.le hi inj (Subset.rfl : range s.points ⊆ S) hm hz
    rw [GDissection.additive hψ (isPolytope_convexHull hf)
      (fun i => convexHull ℝ (T i)) (fun i => isPolytope_convexHull (ft i)) a.1 a.2]
    apply Finset.sum_congr rfl
    intro i _
    let v := fun j : J i => s.points j.val
    have ev : range v = F i := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨mem_range_self _,inj.ne j.property⟩
      · rintro ⟨⟨j,rfl⟩,hj⟩
        exact ⟨⟨j,fun e => hj (congrArg s.points e)⟩,rfl⟩
    obtain ⟨k,hk⟩ := exists_ne i
    let : Nonempty (J i) := ⟨⟨k,hk⟩⟩
    have ht : (T i).ncard ≤ n+1 := by
      apply (ncard_insert_le _ _).trans
      unfold F
      rw [ncard_sdiff_singleton_of_mem (mem_range_self i),hc]
      omega
    have it : AffineIndepOn ℝ id (T i) := (hi.mono sdiff_subset).id_insert (ez i)
    have htF : IsFace (convexHull ℝ (T i)) (convexHull ℝ (F i)) :=
      Pulling.simplex_face (ft i) it (subset_insert _ _)
    have ho (j : J i) : p i ∉ convexHull ℝ (T i \ {v j}) := by
      intro hh
      have hx := (Pulling.slice (ft i).sdiff (sdiff_subset.trans (subset_convexHull ℝ (T i)))
        (convex_convexHull _ _) htF).subset ⟨hh,hp i⟩
      apply s.touchpoint_empty_notMem_affineSpan_of_ne j.property.symm
      rw [ef]
      apply convexHull_subset_affineSpan _
      refine convexHull_mono ?_ hx
      rintro x ⟨⟨he,ne⟩,hx⟩
      exact ⟨(he.resolve_left (fun e => hz i (e ▸ hx))).1,ne⟩
    have b := star (ft i) ht it (show Function.Injective v from inj.comp Subtype.val_injective)
      (ev.symm ▸ subset_insert z (F i) : range v ⊆ T i) (ev.symm ▸ hp i) ho
    exact GDissection.additive hψ (isPolytope_convexHull (ft i)) (Q i)
      (fun j => isPolytope_convexHull ((ft i).sdiff.insert _)) b.1 b.2
  let sw : (Σ i, J i) → (Σ i, J i) := fun a => ⟨a.2.val,a.1,a.2.property.symm⟩
  let σ : (Σ i, J i) ≃ (Σ i, J i) := ⟨sw,sw,fun _ => rfl,fun _ => rfl⟩
  refine (split _ (neg_simple hv)).trans (Eq.trans ?_ (split _ hv).symm)
  rw [← Fintype.sum_sigma',← Fintype.sum_sigma']
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp σ (fun a => φ (Q a.1 a.2)))
  rintro ⟨i,⟨j,hji⟩⟩ _
  change φ (-convexHull ℝ (insert (p i) (T i \ {s.points j}))) =
    φ (convexHull ℝ (insert (p j) (T j \ {s.points i})))
  have et (a b) : T a \ {s.points b} = insert z (F a ∩ F b) := by
    have e : z ≠ s.points b := s.incenter_ne_point b
    unfold T F
    grind
  rw [et,et,inter_comm (F j)]
  apply reflectPair h hn z _ _ (s.touchpoint_empty_injective.ne hji) _
    _ (hf.sdiff.inter_of_left _)
  · intro x hx
    exact ⟨(s.isTangentAt_insphere_touchpoint j).inner_left_eq_zero_of_mem
      (subset_affineSpan ℝ _ ((ef j).symm ▸ hx.2)),
      (s.isTangentAt_insphere_touchpoint i).inner_left_eq_zero_of_mem
      (subset_affineSpan ℝ _ ((ef i).symm ▸ hx.1))⟩
  · rw [← dist_eq_norm,← dist_eq_norm,dist_comm _ z,dist_comm (p i) z]
    exact (s.dist_incenter j).trans (s.dist_incenter i).symm

/-- Simple continuous motion-invariant valuations are invariant under inversion. -/
theorem even {n : ℕ} (hn : 1 ≤ n) {φ : Set (E n) → ℝ} (h : IsContinuousInvariantValuation φ)
    (hv : IsSimpleValuation φ) : IsEvenValuation φ := by
  let : NeZero n := ⟨by omega⟩
  rcases Nat.even_or_odd n with he|ho
  · refine ⟨h.1,fun K hk ck => ?_⟩
    let R := LinearIsometryEquiv.refl ℝ (E n)
    have hd : (-1 : ℝ)^n * LinearMap.det R.toLinearMap = 1 := by
      rw [he.neg_one_pow,one_mul]
      exact LinearMap.det_id
    rw [← image_neg_eq_neg]
    exact h.2.2.2 K hk ck ⟨_,properNeg R hd⟩
  exact reduce h hv (oddSimplex h hv ho)

end A056.Geometry.GSimpleParity
