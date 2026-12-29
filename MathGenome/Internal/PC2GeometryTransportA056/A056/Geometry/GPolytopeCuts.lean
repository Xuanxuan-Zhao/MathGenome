import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolytopeCuts
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import Mathlib.Data.Set.Finite.Powerset

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GPolytopeCuts
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {C : Set (Set V)} {P Q F G : Set V} {H S T : Set (V × ℝ)}

omit [FiniteDimensional ℝ V] in
theorem piece_polytope (hp : IsPolytope P) (hf : H.Finite) (S : Set (V × ℝ)) :
    IsPolytope (piece P H S) := by
  classical
  refine ⟨?_, hp.2.subset (fun _ hx => hx.1)⟩
  obtain ⟨ι, _, a, b, rfl⟩ := hp.1
  let := hf.fintype
  let e := (Fintype.equivFin H).symm
  let r := fun i => (e i).val
  refine ⟨ι ⊕ Fin (Fintype.card H), inferInstance,
    Sum.elim a (fun i => if r i ∈ S then (r i).1 else -(r i).1),
    Sum.elim b (fun i => if r i ∈ S then (r i).2 else -(r i).2), ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hh⟩ (i | i)
    · exact hx i
    · have h := hh (r i) (e i).property
      by_cases hi : r i ∈ S
      · simpa [hi] using h.1 hi
      · simpa [hi, inner_neg_left] using h.2 hi
  · intro hx
    refine ⟨fun i => hx (.inl i), fun h hh => ?_⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨h, hh⟩
    have he : r i = h := congrArg Subtype.val hi
    constructor <;> intro hs <;> simpa [he, hs, inner_neg_left] using hx (.inr i)


private theorem finiteFaces (hp : IsPolyhedron P) :
    {F | IsFace P F ∧ F.Nonempty}.Finite := by
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  let f := fun I : Set ι => {y ∈ rowPolyhedron a b | ∀ i ∈ I, ⟪a i, y⟫ = b i}
  apply (Set.finite_range f).subset
  rintro F ⟨hF, hn⟩
  obtain ⟨x,hx⟩ := relativeInterior_nonempty F hF.1 hn
  exact ⟨activeIndices a b x, (face_eq_activeFace hF hx).symm⟩

private theorem finiteSubdivision (hc : C.Finite) (hp : ∀ P ∈ C, IsPolytope P)
    (hf : H.Finite) : (subdivision C H).Finite := by
  have h : (⋃ P ∈ C, ⋃ S ∈ 𝒫 H, {F | IsFace (piece P H S) F ∧ F.Nonempty}).Finite :=
    hc.biUnion fun P hP => hf.powerset.biUnion fun S _ =>
      finiteFaces (piece_polytope (hp P hP) hf S).1
  apply h.subset
  rintro F ⟨P,hP,S,hS,hf,hn⟩
  exact Set.mem_biUnion hP (Set.mem_biUnion (Set.mem_powerset hS) ⟨hf,hn⟩)

omit [FiniteDimensional ℝ V] in
private theorem side {x y z : V} (hx : x ∈ piece P H S) (hy : y ∈ piece P H S)
    (hs : z ∈ openSegment ℝ x y) (h : V × ℝ) (hh : h ∈ H) :
    (⟪h.1, z⟫ ≤ h.2 → ⟪h.1, x⟫ ≤ h.2) ∧
    (h.2 ≤ ⟪h.1, z⟫ → h.2 ≤ ⟪h.1, x⟫) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hs
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  by_cases hi : h ∈ S
  · refine ⟨fun _ => (hx.2 h hh).1 hi, fun hz => le_of_not_gt fun ht => ?_⟩
    have he := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht ha)
      (mul_le_mul_of_nonneg_left ((hy.2 h hh).1 hi) hb.le)
    rw [← add_mul, hab, one_mul] at he
    exact he.not_ge hz
  · refine ⟨fun hz => le_of_not_gt fun ht => ?_, fun _ => (hx.2 h hh).2 hi⟩
    have he := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht ha)
      (mul_le_mul_of_nonneg_left ((hy.2 h hh).2 hi) hb.le)
    rw [← add_mul, hab, one_mul] at he
    exact he.not_ge hz

private def Compatible (C : Set (Set V)) (H : Set (V × ℝ)) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C, ∀ S : Set (V × ℝ), ∀ x ∈ piece P H S, ∀ y ∈ piece P H S,
    ∀ z ∈ Q, z ∈ openSegment ℝ x y → x ∈ Q

omit [FiniteDimensional ℝ V] in
private theorem compatibleFaces (hc : Compatible C H) (hp : P ∈ C) (hq : Q ∈ C)
    (hf : IsFace (piece P H S) F) (hg : IsFace (piece Q H T) G) :
    IsFace F (F ∩ G) := by
  refine ⟨hf.1.inter hg.1, Set.inter_subset_left, ?_⟩
  rintro x hx y hy z hz hs
  have hz' := hg.2.subset hz.2
  have step : ∀ u ∈ F, ∀ v ∈ F, z ∈ openSegment ℝ u v → u ∈ piece Q H T := by
    intro u hu v hv huv
    have hu' := hf.2.subset hu
    have hv' := hf.2.subset hv
    refine ⟨hc P hp Q hq S u hu' v hv' z hz'.1 huv, fun h hh => ?_⟩
    have k := side hu' hv' huv h hh
    exact ⟨fun ht => k.1 ((hz'.2 h hh).1 ht), fun ht => k.2 ((hz'.2 h hh).2 ht)⟩
  exact ⟨hx, hg.2.left_mem_of_mem_openSegment (step x hx y hy hs)
    (step y hy x hx (by rw [openSegment_symm]; exact hs)) hz.2 hs⟩

private theorem mkComplex (hc : C.Finite) (hp : ∀ P ∈ C, IsPolytope P)
    (hf : H.Finite) (ha : Compatible C H) : IsPolytopeComplex (subdivision C H) := by
  refine ⟨finiteSubdivision hc hp hf, ?_, ?_, ?_⟩
  · rintro F ⟨P,hP,S,_,hF,hn⟩
    have h := piece_polytope (hp P hP) hf S
    exact ⟨⟨face_polyhedral h.1 hF, h.2.subset hF.2.subset⟩, hn⟩
  · rintro F ⟨P,hP,S,hS,hF,_⟩ G hG hn
    exact ⟨P,hP,S,hS,face_trans hF hG,hn⟩
  · rintro F ⟨P,hP,S,_,hF,_⟩ G ⟨Q,hQ,T,_,hG,_⟩
    exact Or.inr ⟨compatibleFaces ha hP hQ hF hG,
      Set.inter_comm G F ▸ compatibleFaces ha hQ hP hG hF⟩

omit [FiniteDimensional ℝ V] in
private theorem coverFace (hp : IsPolytope P) (hP : P ∈ C) (hf : H.Finite)
    (hF : IsFace P F) {x : V} (hx : x ∈ F) :
    ∃ G ∈ subdivision C H, G ⊆ F ∧ x ∈ G := by
  let S := {h ∈ H | ⟪h.1, x⟫ ≤ h.2}
  have hx' : x ∈ piece P H S := ⟨hF.2.subset hx,
    fun h hh => ⟨fun hs => hs.2, fun hs => le_of_not_ge fun he => hs ⟨hh,he⟩⟩⟩
  refine ⟨piece P H S ∩ F, ⟨P,hP,S,fun _ h => h.1,?_,⟨x,hx',hx⟩⟩,
    Set.inter_subset_right,hx',hx⟩
  refine ⟨(piece_polytope hp hf S).1.convex.inter hF.1, Set.inter_subset_left, ?_⟩
  intro y hy z hz w hw hw'
  exact ⟨hy, hF.2.left_mem_of_mem_openSegment hy.1 hz.1 hw.2 hw'⟩

private theorem mkRefinement (hc : C.Finite) (hp : ∀ P ∈ C, IsPolytope P)
    (hf : H.Finite) (ha : Compatible C H) : refines C H := by
  have hd := mkComplex hc hp hf ha
  refine ⟨hd, Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro x ⟨F,⟨P,hP,S,_,hF,_⟩,hx⟩
    exact ⟨P,hP,(hF.2.subset hx).1⟩
  · rintro x ⟨P,hP,hx⟩
    obtain ⟨G,hG,_,hxG⟩ := coverFace (hp P hP) hP hf
      ⟨(hp P hP).1.convex, IsExtreme.rfl⟩ hx
    exact ⟨G,hG,hxG⟩
  · intro P hP F hF
    let D := {G ∈ subdivision C H | G ⊆ F}
    have sub : D ⊆ subdivision C H := fun _ h => h.1
    refine ⟨D, ⟨⟨hd.1.subset sub, fun G hG => hd.2.1 G hG.1, ?_, ?_⟩,hd,sub⟩,
      Set.Subset.antisymm ?_ ?_⟩
    · intro G hG K hK hn
      exact ⟨hd.2.2.1 G hG.1 K hK hn, hK.2.subset.trans hG.2⟩
    · exact fun G hG K hK => hd.2.2.2 G hG.1 K hK.1
    · rintro x ⟨G,hG,hx⟩
      exact hG.2 hx
    · intro x hx
      obtain ⟨G,hG,s,hxG⟩ := coverFace (hp P hP) hP hf hF hx
      exact ⟨G,⟨hG,s⟩,hxG⟩

theorem single (hp : IsPolytope P) (hf : H.Finite) : refines {P} H := by
  apply mkRefinement (Set.finite_singleton P) (by simpa) hf
  rintro Q (rfl : Q = P) R (rfl : R = Q) S x hx y hy z hz hs
  exact hx.1

theorem complex (hc : IsPolytopeComplex C) (hf : H.Finite) : refines C H := by
  apply mkRefinement hc.1 (fun P hP => (hc.2.1 P hP).1) hf
  intro P hP Q hQ S x hx y hy z hz hs
  have hm : z ∈ P ∩ Q := ⟨(hc.2.1 P hP).1.1.convex.openSegment_subset hx.1 hy.1 hs,hz⟩
  have h := (hc.2.2.2 P hP Q hQ).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨z,hm⟩)
  exact (h.1.2.left_mem_of_mem_openSegment hx.1 hy.1 hm hs).2

omit [FiniteDimensional ℝ V] in
private theorem rows (hp : IsPolyhedron P) :
    ∃ R : Set (V × ℝ), R.Finite ∧ ∀ x, x ∈ P ↔ ∀ h ∈ R, ⟪h.1, x⟫ ≤ h.2 := by
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  refine ⟨Set.range (fun i => (a i,b i)), Set.finite_range _, fun x => ⟨?_,?_⟩⟩
  · rintro hx _ ⟨i,rfl⟩
    exact hx i
  · exact fun hx i => hx _ ⟨i,rfl⟩

theorem of_presentations (hc : C.Finite) (hp : ∀ P ∈ C, IsPolytope P)
    (hf : H.Finite) (hr : ∀ P ∈ C, presents H P) : refines C H := by
  apply mkRefinement hc hp hf
  intro P hP Q hQ S x hx y hy z hz hs
  obtain ⟨R,sub,hR⟩ := hr Q hQ
  exact (hR x).mpr fun h hh => (side hx hy hs h (sub hh)).1 ((hR z).mp hz h hh)

theorem common (hc : C.Finite) (hp : ∀ P ∈ C, IsPolytope P) :
    ∃ H : Set (V × ℝ), H.Finite ∧ (∀ P ∈ C, presents H P) ∧ refines C H := by
  choose R hR he using fun P : C => rows (hp P P.property).1
  have := hc.to_subtype
  let H := ⋃ P : C, R P
  have hf : H.Finite := Set.finite_iUnion hR
  have hr : ∀ P ∈ C, presents H P := fun P hP =>
    ⟨R ⟨P,hP⟩, Set.subset_iUnion R ⟨P,hP⟩, he ⟨P,hP⟩⟩
  exact ⟨H,hf,hr,of_presentations hc hp hf hr⟩

end A056.Geometry.GPolytopeCuts
