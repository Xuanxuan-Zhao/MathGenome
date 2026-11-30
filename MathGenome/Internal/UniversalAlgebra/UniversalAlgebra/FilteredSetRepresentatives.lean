import Mathlib.CategoryTheory.Limits.Types.Filtered

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.FilteredSetRepresentatives

universe u v w a b

/-- Each element of the colimit comes from some stage. -/
theorem representative_exists {J : Type v} [Category.{w} J] [IsFiltered J]
    {D : J ⥤ Type u} {c : Cocone D} (hc : IsColimit c) (x : c.pt) :
    ∃ (j : J) (y : D.obj j), c.ι.app j y = x :=
  Types.jointly_surjective_of_isColimit hc x

private theorem ι_map_apply {J : Type v} [Category.{w} J] {D : J ⥤ Type u}
    {c : Cocone D} {i j : J} (f : i ⟶ j) (x : D.obj i) :
    c.ι.app j (D.map f x) = c.ι.app i x :=
  ConcreteCategory.congr_hom (c.w f) x

variable {J : Type v} [Category.{w} J] [IsFiltered J]
  {D : J ⥤ Type u} {c : Cocone D}

/-- Two representatives agree in the colimit if and only if they agree at a common stage. -/
theorem representative_eq_iff (hc : IsColimit c) {i j : J} (x : D.obj i) (y : D.obj j) :
    c.ι.app i x = c.ι.app j y ↔
      ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), D.map f x = D.map g y :=
  Types.FilteredColimit.isColimit_eq_iff D hc

/-- When the representatives start at the same stage, one arrow suffices. -/
theorem same_stage_eq_iff (hc : IsColimit c) {i : J} (x y : D.obj i) :
    c.ι.app i x = c.ι.app i y ↔ ∃ (k : J) (f : i ⟶ k), D.map f x = D.map f y :=
  Types.FilteredColimit.isColimit_eq_iff' hc x y

private theorem common_stage {A : Type a} [Finite A] (stage : A → J) :
    ∃ (k : J), Nonempty (∀ j ∈ Set.range stage, j ⟶ k) := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image stage)
  refine ⟨k, ⟨fun j hj => (hk ?_).some⟩⟩
  obtain ⟨i, rfl⟩ := hj
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem same_stage_eq_family (hc : IsColimit c) {i : J}
    {E : Type b} [Finite E] (x y : E → D.obj i)
    (h : ∀ e, c.ι.app i (x e) = c.ι.app i (y e)) :
    ∃ (k : J) (f : i ⟶ k), ∀ e, D.map f (x e) = D.map f (y e) := by
  classical
  let := Fintype.ofFinite E
  have hfinite (S : Finset E) :
      ∃ (k : J) (f : i ⟶ k), ∀ e ∈ S, D.map f (x e) = D.map f (y e) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨i, 𝟙 i, by simp⟩
    | @insert e S _ ih =>
      obtain ⟨k, f, hf⟩ := ih
      -- Postcompose to enforce the new equality while preserving the earlier ones.
      have he : c.ι.app k (D.map f (x e)) = c.ι.app k (D.map f (y e)) := by
        simpa only [ι_map_apply] using h e
      obtain ⟨l, g, hg⟩ := (same_stage_eq_iff hc _ _).mp he
      refine ⟨l, f ≫ g, ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simpa only [Functor.map_comp, types_comp_apply] using hg
      · simp only [Functor.map_comp, types_comp_apply, hf p hp]
  obtain ⟨k, f, hf⟩ := hfinite Finset.univ
  exact ⟨k, f, fun e => hf e (Finset.mem_univ e)⟩

/-- A single stage realizes all the specified equalities, with one arrow per source object. -/
theorem simultaneous_representatives (hc : IsColimit c) {A : Type a} {E : Type b}
    [Finite A] [Finite E] (stage : A → J) (x : ∀ i, D.obj (stage i)) (left right : E → A)
    (h : ∀ e, c.ι.app (stage (left e)) (x (left e)) =
      c.ι.app (stage (right e)) (x (right e))) :
    ∃ (k : J) (arrow : ∀ j ∈ Set.range stage, j ⟶ k),
      ∀ e, D.map (arrow _ (Set.mem_range_self (left e))) (x (left e)) =
        D.map (arrow _ (Set.mem_range_self (right e))) (x (right e)) := by
  obtain ⟨k, ⟨f⟩⟩ := common_stage stage
  let atStage (i : A) : D.obj k := D.map (f _ (Set.mem_range_self i)) (x i)
  have h' : ∀ e, c.ι.app k (atStage (left e)) = c.ι.app k (atStage (right e)) := by
    simpa only [atStage, ι_map_apply] using h
  obtain ⟨l, g, hg⟩ :=
    same_stage_eq_family hc (fun e => atStage (left e)) (fun e => atStage (right e)) h'
  exact ⟨l, fun j hj => f j hj ≫ g,
    fun e => by simpa only [Functor.map_comp, types_comp_apply, atStage] using hg e⟩

/-- A finite tuple of colimit elements has a lift at a single stage. -/
theorem tuple_lift (hc : IsColimit c) {A : Type a} [Finite A] (x : A → c.pt) :
    ∃ (j : J) (y : A → D.obj j), ∀ i, c.ι.app j (y i) = x i := by
  choose stage y hy using fun i => representative_exists hc (x i)
  obtain ⟨k, ⟨f⟩⟩ := common_stage stage
  exact ⟨k, fun i => D.map (f _ (Set.mem_range_self i)) (y i),
    fun i => by simpa only [ι_map_apply] using hy i⟩

/-- Two finite tuple lifts agree in the colimit exactly when their images agree
coordinatewise along one pair of transition arrows. -/
theorem tuple_lift_eq_iff (hc : IsColimit c) {A : Type a} [Finite A]
    {i j : J} (x : A → D.obj i) (y : A → D.obj j) :
    (∀ p, c.ι.app i (x p) = c.ι.app j (y p)) ↔
      ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), ∀ p, D.map f (x p) = D.map g (y p) := by
  constructor
  · intro h
    obtain ⟨k, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs i j
    have h' : ∀ p, c.ι.app k (D.map f (x p)) = c.ι.app k (D.map g (y p)) := by
      simpa only [ι_map_apply] using h
    obtain ⟨l, a, ha⟩ := same_stage_eq_family hc (fun p => D.map f (x p)) (fun p => D.map g (y p)) h'
    exact ⟨l, f ≫ a, g ≫ a, fun p => by
      simpa only [Functor.map_comp, types_comp_apply] using ha p⟩
  · rintro ⟨k, f, g, h⟩ p
    exact (representative_eq_iff hc (x p) (y p)).mpr ⟨k, f, g, h p⟩

end UniversalAlgebra.FilteredSetRepresentatives
