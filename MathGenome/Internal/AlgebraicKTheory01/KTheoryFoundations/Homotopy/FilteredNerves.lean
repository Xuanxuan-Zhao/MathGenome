import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.FilteredNerves
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Filtered.Final
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory Opposite Set
open scoped Simplicial Topology unitInterval

universe u v

namespace KTheoryFoundations.FilteredNerves

open TopologyModelSpec FilteredNervesSpec

noncomputable section

theorem finiteSimplicialData : FilteredNervesSpec.finiteSimplicialData.{u} := by
  intro J _ _ F c hc A _
  exact ⟨isColimitOfPreserves (coyoneda.obj (op A)) hc⟩

private theorem finiteGeneratedSubcomplex {X : SSet.{u}} {ι : Type v} [Finite ι]
    (n : ι → ℕ) (a : ∀ i, X _⦋n i⦌) :
    SSet.Finite ((⨆ i, SSet.Subcomplex.ofSimplex (a i) : X.Subcomplex) : SSet) := by
  refine (SSet.finite_iSup_iff _).mpr fun i ↦ ?_
  change SSet.Finite (Subfunctor.ofSection (a i))
  rw [Subfunctor.ofSection_eq_range']
  exact SSet.finite_range (SSet.yonedaEquiv.symm (a i))

private theorem compactSubsetSimplicialSupport (X : SSet.{u}) (K : Set (realization.obj X))
    (hK : IsCompact K) : ∃ (A : X.Subcomplex), SSet.Finite (A : SSet) ∧
      K ⊆ range (realization.map A.ι) := by
  let := Topology.realizationCWStructure X
  obtain ⟨B, hBfin, hB⟩ := P202.Topology.compactContainedInFiniteSubcomplex K hK
  let ι := {p : Σ n, X.nonDegenerate n // p.2 ∈ B.cells p.1}
  let : Finite ι := hBfin.to_subtype
  let S (p : ι) : X.Subcomplex := SSet.Subcomplex.ofSimplex p.val.2.val
  let A := ⨆ p, S p
  refine ⟨A, finiteGeneratedSubcomplex (fun p : ι ↦ p.val.1) (fun p ↦ p.val.2.val), ?_⟩
  rw [← Topology.realizationCWSubcomplex_carrier A]
  apply hB.trans
  intro z hz
  obtain ⟨n, ⟨b, hb⟩, hzb⟩ := mem_iUnion₂.mp hz
  refine mem_iUnion₂.mpr ⟨n, ⟨b, ?_⟩, hzb⟩
  change b.val ∈ A.obj _
  exact (le_iSup S (⟨⟨n, b⟩, hb⟩ : ι)) _ (SSet.Subcomplex.mem_ofSimplex_obj b.val)

private def liftToSupport {X : SSet.{u}} {T : Type v} [TopologicalSpace T]
    (f : C(T, realization.obj X)) (A : X.Subcomplex)
    (h : range f ⊆ range (realization.map A.ι)) :
    {g : C(T, realization.obj (A : SSet)) // (realization.map A.ι).hom.comp g = f} := by
  let e := (Topology.realizationSubcomplexClosedEmbedding A).isEmbedding.toHomeomorph
  let f' : C(T, range (realization.map A.ι)) :=
    ⟨fun t ↦ ⟨f t, h (mem_range_self t)⟩, f.continuous.subtype_mk _⟩
  let g := (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp f'
  refine ⟨g, ?_⟩
  ext t
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f t, h (mem_range_self t)⟩)

theorem compactSimplicialSupport : FilteredNervesSpec.compactSimplicialSupport.{u,v} := by
  intro X T _ _ f
  obtain ⟨A, hA, h⟩ := compactSubsetSimplicialSupport X (range f) (isCompact_range f.continuous)
  exact ⟨A, hA, (liftToSupport f A h).val, (liftToSupport f A h).property⟩

variable {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ SSet.{u}} {c : Cocone F}

private theorem realizedPostcomp {A B D : SSet.{u}} {T : Type v} [TopologicalSpace T]
    (f : A ⟶ B) (g : B ⟶ D) (p : C(T, realization.obj A)) :
    (realization.map g).hom.comp ((realization.map f).hom.comp p) =
      (realization.map (f ≫ g)).hom.comp p := by
  rw [Functor.map_comp]
  rfl

private theorem compactMaps_lift (hc : IsColimit c) {T : Type v} [TopologicalSpace T]
    [CompactSpace T] (f : C(T, realization.obj c.pt)) :
    ∃ (i : J) (g : C(T, realization.obj (F.obj i))),
      (realization.map (c.ι.app i)).hom.comp g = f := by
  obtain ⟨A, hA, g, hg⟩ := compactSimplicialSupport c.pt f
  let : SSet.Finite (A : SSet) := hA
  obtain ⟨i, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc A.ι
  exact ⟨i, (realization.map p).hom.comp g, by rwa [realizedPostcomp, hp]⟩

private theorem compactMaps_eventualEq (hc : IsColimit c) {T : Type v} [TopologicalSpace T]
    [CompactSpace T] {i : J} (f g : C(T, realization.obj (F.obj i)))
    (h : (realization.map (c.ι.app i)).hom.comp f = (realization.map (c.ι.app i)).hom.comp g) :
    ∃ (k : J) (d : i ⟶ k), (realization.map (F.map d)).hom.comp f =
      (realization.map (F.map d)).hom.comp g := by
  obtain ⟨A, hA, hcover⟩ := compactSubsetSimplicialSupport (F.obj i) (range f ∪ range g)
    ((isCompact_range f.continuous).union (isCompact_range g.continuous))
  let : SSet.Finite (A : SSet) := hA
  obtain ⟨f', hf'⟩ := liftToSupport f A (subset_union_left.trans hcover)
  obtain ⟨g', hg'⟩ := liftToSupport g A (subset_union_right.trans hcover)
  let p := A.ι ≫ c.ι.app i
  let B := SSet.Subcomplex.range p
  let q : (A : SSet) ⟶ (B : SSet) := SSet.Subcomplex.toRange p
  have hq : q ≫ B.ι = p := rfl
  have heq : (realization.map q).hom.comp f' = (realization.map q).hom.comp g' := by
    ext t
    apply (Topology.realizationSubcomplexClosedEmbedding B).injective
    have ht := congrArg (fun (l : C(T, realization.obj c.pt)) ↦ l t) h
    rw [← hf', ← hg', realizedPostcomp, realizedPostcomp] at ht
    change ((realization.map p).hom.comp f') t = ((realization.map p).hom.comp g') t at ht
    simp only [← hq, ← realizedPostcomp] at ht
    exact ht
  obtain ⟨j, s, hs⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc B.ι
  obtain ⟨k, d, e, hde⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc A.ι (q ≫ s)
    (by rw [Category.assoc, hs, hq])
  refine ⟨k, d, ?_⟩
  rw [← hf', ← hg', realizedPostcomp, realizedPostcomp, hde]
  simp only [← realizedPostcomp, heq]

theorem compactMapsColimit : FilteredNervesSpec.compactMapsColimit.{u,v} := by
  intro J _ _ F c hc T _ _
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun f ↦ ?_) (fun _ f g h ↦ ?_)⟩
  · obtain ⟨i, g, hg⟩ := compactMaps_lift hc f
    exact ⟨i, g, hg.symm⟩
  · exact compactMaps_eventualEq hc f g h

/-- A prescribed compact restriction can be imposed at a common later stage. -/
private theorem compactMap_lift_relative (hc : IsColimit c)
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {T : Type*} [TopologicalSpace T] [CompactSpace T] {i : J}
    (q : C(S, T)) (f : C(T, realization.obj c.pt)) (a : C(S, realization.obj (F.obj i)))
    (h : f.comp q = (realization.map (c.ι.app i)).hom.comp a) :
    ∃ (k : J) (d : i ⟶ k) (g : C(T, realization.obj (F.obj k))),
      (realization.map (c.ι.app k)).hom.comp g = f ∧
      g.comp q = (realization.map (F.map d)).hom.comp a := by
  obtain ⟨j, b, hb⟩ := compactMaps_lift hc f
  let M := (realization ⋙ continuousMaps S).mapCocone c
  have call : M.ι.app j (b.comp q) = M.ι.app i a := by
    change ((realization.map (c.ι.app j)).hom.comp b).comp q =
      (realization.map (c.ι.app i)).hom.comp a
    rwa [hb]
  obtain ⟨k, e, d, hed⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (compactMapsColimit hc S).some).mp call
  refine ⟨k, d, (realization.map (F.map e)).hom.comp b, ?_, hed⟩
  rwa [realizedPostcomp, c.w]

private def sumMaps {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] (f : C(A, Y)) (g : C(B, Y)) : C(A ⊕ B, Y) :=
  ⟨Sum.elim f g, continuous_sum_dom.mpr ⟨f.continuous, g.continuous⟩⟩

theorem componentColimit : FilteredNervesSpec.componentColimit.{u} := by
  intro J _ _ F c hc
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩
  · intro a
    refine ZerothHomotopy.rec (fun x ↦ ?_) a
    obtain ⟨i, p, hp⟩ := compactMaps_lift hc (ContinuousMap.const PUnit.{1} x)
    exact ⟨i, ZerothHomotopy.mk (p PUnit.unit),
      (congrArg (fun (g : C(PUnit.{1}, realization.obj c.pt)) ↦ ZerothHomotopy.mk (g PUnit.unit))
        hp).symm⟩
  · intro i a b
    refine ZerothHomotopy.rec (fun x ↦ ?_) a
    refine ZerothHomotopy.rec (fun y h ↦ ?_) b
    change ZerothHomotopy.mk (realization.map (c.ι.app i) x) =
      ZerothHomotopy.mk (realization.map (c.ι.app i) y) at h
    obtain ⟨p⟩ := (Quotient.exact h : Joined _ _)
    let q : C(PUnit.{1} ⊕ PUnit.{1}, I) := sumMaps (.const _ 0) (.const _ 1)
    let a : C(PUnit.{1} ⊕ PUnit.{1}, realization.obj (F.obj i)) := sumMaps (.const _ x) (.const _ y)
    have he : p.toContinuousMap.comp q = (realization.map (c.ι.app i)).hom.comp a := by
      ext (t | t)
      · exact p.source
      · exact p.target
    obtain ⟨k, d, g, _, hg⟩ := compactMap_lift_relative hc q p.toContinuousMap a he
    refine ⟨k, d, ZerothHomotopy.sound ⟨g, ?_, ?_⟩⟩
    · exact DFunLike.congr_fun hg (Sum.inl PUnit.unit)
    · exact DFunLike.congr_fun hg (Sum.inr PUnit.unit)

private theorem isClosed_cubeBoundary (m : ℕ) : IsClosed (Cube.boundary (Fin m)) := by
  let S (i : Fin m) : Set (I^(Fin m)) := (fun t ↦ t i) ⁻¹' ({0, 1} : Set I)
  have h : Cube.boundary (Fin m) = ⋃ i, S i := by
    ext t
    simp [Cube.boundary, S]
  rw [h]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

private theorem groupCocone_surjective (hc : IsColimit c) {i : J}
    (x : realization.obj (F.obj i)) (n : ℕ)
    (a : PiSucc n (realization.map (c.ι.app i) x)) :
    ∃ (j : Under i) (b : PiSucc n (laterPoint F x j)), (groupCocone c x n).ι.app j b = a := by
  refine Quotient.inductionOn a fun p ↦ ?_
  let S := Cube.boundary (Fin (n + 1))
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isClosed_cubeBoundary (n + 1)).isCompact
  let q : C(S, I^(Fin (n + 1))) := ⟨Subtype.val, continuous_subtype_val⟩
  have h : p.val.comp q = (realization.map (c.ι.app i)).hom.comp (.const _ x) := by
    ext t
    exact p.property t.val t.property
  obtain ⟨k, d, g, hg, hbd⟩ := compactMap_lift_relative hc q p.val (.const _ x) h
  let r : GenLoop (Fin (n + 1)) (realization.obj (F.obj k)) (laterPoint F x (Under.mk d)) :=
    ⟨g, fun t ht ↦ DFunLike.congr_fun hbd ⟨t, ht⟩⟩
  refine ⟨Under.mk d, Quotient.mk _ r, ?_⟩
  change Quotient.mk _ (P202Specs.Topology.cubeMap (pointedLeg c x (Under.mk d)) r) =
    Quotient.mk _ p
  congr 1
  exact Subtype.ext hg

private theorem groupCocone_eventualEq (hc : IsColimit c) {i : J}
    (x : realization.obj (F.obj i)) (n : ℕ) (j : Under i)
    (a b : PiSucc n (laterPoint F x j))
    (h : (groupCocone c x n).ι.app j a = (groupCocone c x n).ι.app j b) :
    ∃ (k : Under i) (f : j ⟶ k), (laterGroups F x n).map f a = (laterGroups F x n).map f b := by
  revert h
  refine Quotient.inductionOn₂ a b fun p q h ↦ ?_
  let P := P202Specs.Topology.cubeMap (pointedLeg c x j) p
  let Q := P202Specs.Topology.cubeMap (pointedLeg c x j) q
  change Quotient.mk _ P = Quotient.mk _ Q at h
  obtain ⟨H⟩ := (Quotient.exact h : GenLoop.Homotopic P Q)
  let T := I^(Fin (n + 1))
  let B := Cube.boundary (Fin (n + 1))
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isClosed_cubeBoundary (n + 1)).isCompact
  let q₀ : C(T, I × T) := (ContinuousMap.const T (0 : I)).prodMk (ContinuousMap.id T)
  let q₁ : C(T, I × T) := (ContinuousMap.const T (1 : I)).prodMk (ContinuousMap.id T)
  let qB : C(I × B, I × T) := .prodMk .fst ⟨fun z ↦ z.2.val,
    continuous_subtype_val.comp continuous_snd⟩
  -- The two ends and the entire boundary cylinder must agree at the same stage.
  let qEnds := sumMaps (sumMaps q₀ q₁) qB
  let values := sumMaps (sumMaps p.val q.val) (.const (I × B) (laterPoint F x j))
  have he : H.toHomotopy.toContinuousMap.comp qEnds =
      (realization.map (c.ι.app j.right)).hom.comp values := by
    ext ((t | t) | t)
    · exact H.apply_zero t
    · exact H.apply_one t
    · exact (H.eq_fst t.1 t.2.property).trans
        ((GenLoop.boundary P _ t.2.property).trans (pointedLeg c x j).point.symm)
  obtain ⟨k, d, g, _, hg⟩ :=
    compactMap_lift_relative hc qEnds H.toHomotopy.toContinuousMap values he
  let k' := Under.mk (j.hom ≫ d)
  let f : j ⟶ k' := Under.homMk d rfl
  refine ⟨k', f, ?_⟩
  change Quotient.mk _ (P202Specs.Topology.cubeMap (laterMap F x f) p) =
    Quotient.mk _ (P202Specs.Topology.cubeMap (laterMap F x f) q)
  apply Quotient.sound
  refine ⟨⟨⟨g, ?_, ?_⟩, ?_⟩⟩
  · intro t
    exact DFunLike.congr_fun hg (Sum.inl (Sum.inl t))
  · intro t
    exact DFunLike.congr_fun hg (Sum.inl (Sum.inr t))
  · intro s t ht
    exact (DFunLike.congr_fun hg (Sum.inr (s, (⟨t, ht⟩ : B)))).trans
      (((laterMap F x f).point).trans
        ((P202Specs.Topology.cubeMap (laterMap F x f) p).property t ht).symm)

theorem homotopyGroupColimit : FilteredNervesSpec.homotopyGroupColimit.{u} := by
  intro J _ _ F c hc i x n
  let : HasColimit (laterGroups F x n) :=
    ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit _⟩
  let : ReflectsColimit (laterGroups F x n) (forget GrpCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  refine ⟨isColimitOfReflects (forget GrpCat.{u})
    (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
  · intro a
    obtain ⟨j, b, hb⟩ := groupCocone_surjective hc x n a
    exact ⟨j, b, hb.symm⟩
  · exact groupCocone_eventualEq hc x n

private theorem bijectiveColimitLeg {D : J ⥤ Type u} {t : Cocone D} (ht : IsColimit t)
    (h : ∀ {i j : J} (f : i ⟶ j), Function.Bijective (D.map f)) (i : J) :
    Function.Bijective (t.ι.app i) := by
  constructor
  · intro a b hab
    obtain ⟨j, f, hEq⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht a b).mp hab
    exact (h f).1 hEq
  · intro a
    obtain ⟨j, b, rfl⟩ := Types.jointly_surjective_of_isColimit ht a
    let l := IsFiltered.leftToMax i j
    let r := IsFiltered.rightToMax i j
    obtain ⟨d, hd⟩ := (h l).2 (D.map r b)
    exact ⟨d, (congr_hom (t.w l) d).symm.trans
      ((congrArg (t.ι.app _) hd).trans (congr_hom (t.w r) b))⟩

private theorem pointedWeakBijective {A B : TopCat.{u}} {x : A} {y : B}
    (f : BasedMap x y) (hf : IsWeakEquivalence f.map) (n : ℕ) :
    Function.Bijective (piSuccMap n f) := by
  obtain ⟨f, rfl⟩ := f
  exact hf.2 n x

theorem realizedStagesWeak : FilteredNervesSpec.realizedStagesWeak.{u} := by
  intro J _ _ F c hc hw i
  constructor
  · exact bijectiveColimitLeg (componentColimit hc).some (fun f ↦ (hw f).1) i
  · intro n x
    let j : Under i := Under.mk (𝟙 i)
    have hj : laterPoint F x j = x := by simp [laterPoint, j]
    have h := bijectiveColimitLeg (isColimitOfPreserves (forget GrpCat.{u})
      (homotopyGroupColimit hc i x n).some)
      (fun {_ _} f ↦ pointedWeakBijective (laterMap F x f) (hw f.right) n) j
    change Function.Bijective (piSuccMap n (pointedLeg c x j)) at h
    have H (a : realization.obj (F.obj i)) (ha : a = x) :
        Function.Bijective (piSuccMap n (⟨(realization.map (c.ι.app i)).hom,
          congrArg (realization.map (c.ι.app i)) ha⟩ : BasedMap a
            (realization.map (c.ι.app i) x))) =
        Function.Bijective (piSuccMap n (⟨(realization.map (c.ι.app i)).hom,
          rfl⟩ : BasedMap x (realization.map (c.ι.app i) x))) := by
      subst a
      rfl
    rw [← H _ hj]
    exact h

section SimplicialColimit

private abbrev evaluateSimplices (d : SimplexCategoryᵒᵖ) : SSet.{u} ⥤ Type u :=
  (evaluation _ _).obj d

private theorem finiteEquationsAtStage {ι : Type v} [Finite ι] (hc : IsColimit c)
    {i : J} (d : ι → SimplexCategoryᵒᵖ) (a b : ∀ l, (F.obj i).obj (d l))
    (he : ∀ l, (c.ι.app i).app (d l) (a l) = (c.ι.app i).app (d l) (b l)) :
    ∃ (j : J) (g : i ⟶ j), ∀ l, (F.map g).app (d l) (a l) = (F.map g).app (d l) (b l) := by
  classical
  have h (l : ι) : ∃ (j : J) (g : i ⟶ j),
      (F.map g).app (d l) (a l) = (F.map g).app (d l) (b l) :=
    (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (evaluateSimplices (d l)) hc) (a l) (b l)).mp (he l)
  choose j g hg using h
  obtain ⟨q, f, t, ht⟩ := IsFiltered.wideSpan g
  refine ⟨q, f, fun l ↦ ?_⟩
  rw [← ht l, Functor.map_comp]
  change (F.map (t l)).app (d l) ((F.map (g l)).app (d l) (a l)) =
    (F.map (t l)).app (d l) ((F.map (g l)).app (d l) (b l))
  rw [hg]

private theorem spine_map {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} (a : X _⦋n⦌) :
    (X.spine n a).map f = Y.spine n (f.app _ a) := by
  apply SSet.Path.ext <;> funext j
  · simp only [SSet.Path.map_vertex, SSet.spine_vertex]
    exact congr_hom (f.naturality _) a
  · simp only [SSet.Path.map_arrow, SSet.spine_arrow]
    exact congr_hom (f.naturality _) a

private theorem path_lift (hc : IsColimit c) {n : ℕ} (p : c.pt.Path n) :
    ∃ (i : J) (q : (F.obj i).Path n), q.map (c.ι.app i) = p := by
  let ι := Fin (n + 1) ⊕ Fin n
  let d : ι → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let a (i : ι) : c.pt _⦋d i⦌ := match i with
    | .inl k => p.vertex k
    | .inr k => p.arrow k
  let S (i : ι) := SSet.Subcomplex.ofSimplex (a i)
  let A := ⨆ i, S i
  let : SSet.Finite (A : SSet) := finiteGeneratedSubcomplex d a
  have hmem (i : ι) : a i ∈ A.obj _ :=
    (le_iSup S i) _ (SSet.Subcomplex.mem_ofSimplex_obj _)
  let p' := A.liftPath p (fun k ↦ hmem (.inl k)) (fun k ↦ hmem (.inr k))
  obtain ⟨i, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc A.ι
  refine ⟨i, p'.map f, ?_⟩
  apply SSet.Path.ext <;> funext k
  · exact congr_hom (congrArg (fun g : (A : SSet) ⟶ c.pt ↦ g.app (op ⦋0⦌)) hf)
      (p'.vertex k)
  · exact congr_hom (congrArg (fun g : (A : SSet) ⟶ c.pt ↦ g.app (op ⦋1⦌)) hf)
      (p'.arrow k)

/-- A path has finitely many vertices and edges, and the spine detects all of them. -/
private theorem colimit_strictSegal (hc : IsColimit c) (h : ∀ i, (F.obj i).IsStrictSegal) :
    c.pt.IsStrictSegal := by
  constructor
  intro n
  constructor
  · intro a b hab
    obtain ⟨i, a', b', ha', hb'⟩ :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂
        (isColimitOfPreserves (evaluateSimplices (op ⦋n⦌)) hc) a b
    change (c.ι.app i).app _ a' = a at ha'
    change (c.ι.app i).app _ b' = b at hb'
    rw [← ha', ← hb', ← spine_map, ← spine_map] at hab
    let P := (F.obj i).spine n a'
    let Q := (F.obj i).spine n b'
    let ι := Fin (n + 1) ⊕ Fin n
    let d : ι → SimplexCategoryᵒᵖ := Sum.elim (fun _ ↦ op ⦋0⦌) (fun _ ↦ op ⦋1⦌)
    let p (l : ι) : (F.obj i).obj (d l) := match l with
      | .inl k => P.vertex k
      | .inr k => P.arrow k
    let q (l : ι) : (F.obj i).obj (d l) := match l with
      | .inl k => Q.vertex k
      | .inr k => Q.arrow k
    have he (l : ι) : (c.ι.app i).app (d l) (p l) = (c.ι.app i).app (d l) (q l) := by
      rcases l with k | k
      · exact SSet.Path.congr_vertex hab k
      · exact SSet.Path.congr_arrow hab k
    obtain ⟨j, f, hf⟩ := finiteEquationsAtStage hc d p q he
    have hspine : P.map (F.map f) = Q.map (F.map f) :=
      SSet.Path.ext (funext fun k ↦ hf (.inl k)) (funext fun k ↦ hf (.inr k))
    unfold P Q at hspine
    rw [spine_map, spine_map] at hspine
    have eq := ((h j).segal n).1 hspine
    have hf' := congrArg (fun g : F.obj i ⟶ c.pt ↦ g.app (op ⦋n⦌)) (c.w f)
    rw [← ha', ← hb', ← hf']
    exact congrArg ((c.ι.app j).app _) eq
  · intro p
    obtain ⟨i, q, hq⟩ := path_lift hc p
    obtain ⟨a, rfl⟩ := ((h i).segal n).2 q
    exact ⟨(c.ι.app i).app _ a, (spine_map _ _).symm.trans hq⟩

end SimplicialColimit

section NerveComposition

open SSet

private def pairPath {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌}
    (a : X.Edge x₀ x₁) (b : X.Edge x₁ x₂) : X.Path 2 where
  vertex := ![x₀, x₁, x₂]
  arrow := ![a.edge, b.edge]
  arrow_src j := by fin_cases j; exacts [a.src_eq, b.src_eq]
  arrow_tgt j := by fin_cases j; exacts [a.tgt_eq, b.tgt_eq]

private def triplePath {X : SSet.{u}} {x₀ x₁ x₂ x₃ : X _⦋0⦌}
    (a : X.Edge x₀ x₁) (b : X.Edge x₁ x₂) (d : X.Edge x₂ x₃) : X.Path 3 where
  vertex := ![x₀, x₁, x₂, x₃]
  arrow := ![a.edge, b.edge, d.edge]
  arrow_src j := by fin_cases j; exacts [a.src_eq, b.src_eq, d.src_eq]
  arrow_tgt j := by fin_cases j; exacts [a.tgt_eq, b.tgt_eq, d.tgt_eq]

private theorem compStruct_exists_unique {X : SSet.{u}} (s : X.StrictSegal)
    {x₀ x₁ x₂ : X _⦋0⦌} (a : X.Edge x₀ x₁) (b : X.Edge x₁ x₂) :
    ∃! d : X.Edge x₀ x₂, Nonempty (SSet.Edge.CompStruct a b d) := by
  let t := s.spineToSimplex (pairPath a b)
  have h₂ : X.δ 2 t = a.edge :=
    by
      have e := s.spineToSimplex_arrow (0 : Fin 2) (pairPath a b)
      rw [SimplexCategory.mkOfSucc_zero_eq_δ] at e
      exact e
  have h₀ : X.δ 0 t = b.edge :=
    by
      have e := s.spineToSimplex_arrow (1 : Fin 2) (pairPath a b)
      rw [SimplexCategory.mkOfSucc_one_eq_δ] at e
      exact e
  let d : X.Edge x₀ x₂ := SSet.Edge.mk (X.δ 1 t)
    (by
      rw [← a.src_eq, ← h₂]
      exact congr_hom (X.δ_comp_δ_self (n := 0) (i := 1)) t)
    (by
      rw [← b.tgt_eq, ← h₀]
      exact (congr_hom (X.δ_comp_δ_self (n := 0) (i := 0)) t).symm)
  refine ⟨d, ⟨SSet.Edge.CompStruct.mk t h₂ h₀ rfl⟩, ?_⟩
  intro e he
  obtain ⟨he⟩ := he
  have ht : he.simplex = t := by
    apply s.spineInjective
    change X.spine 2 he.simplex = X.spine 2 t
    apply SSet.Path.ext'
    intro j
    fin_cases j
    · change (X.spine 2 he.simplex).arrow 0 = (X.spine 2 t).arrow 0
      rw [SSet.spine_arrow, SSet.spine_arrow, SimplexCategory.mkOfSucc_zero_eq_δ]
      exact he.d₂.trans h₂.symm
    · change (X.spine 2 he.simplex).arrow 1 = (X.spine 2 t).arrow 1
      rw [SSet.spine_arrow, SSet.spine_arrow, SimplexCategory.mkOfSucc_one_eq_δ]
      exact he.d₀.trans h₀.symm
  apply SSet.Edge.ext
  exact he.d₁.symm.trans (congrArg (X.δ 1) ht)

private def composeEdge {X : SSet.{u}} (s : X.StrictSegal) {x₀ x₁ x₂ : X _⦋0⦌}
    (a : X.Edge x₀ x₁) (b : X.Edge x₁ x₂) : X.Edge x₀ x₂ :=
  (compStruct_exists_unique s a b).choose

private theorem composeEdge_spec {X : SSet.{u}} (s : X.StrictSegal) {x₀ x₁ x₂ : X _⦋0⦌}
    (a : X.Edge x₀ x₁) (b : X.Edge x₁ x₂) :
    Nonempty (SSet.Edge.CompStruct a b (composeEdge s a b)) :=
  (compStruct_exists_unique s a b).choose_spec.1

private theorem composeEdge_eq {X : SSet.{u}} (s : X.StrictSegal) {x₀ x₁ x₂ : X _⦋0⦌}
    {a : X.Edge x₀ x₁} {b : X.Edge x₁ x₂} {d : X.Edge x₀ x₂}
    (h : SSet.Edge.CompStruct a b d) : composeEdge s a b = d :=
  ((compStruct_exists_unique s a b).choose_spec.2 d ⟨h⟩).symm

private theorem nerveCompStruct {C : Type u} [SmallCategory C] {x₀ x₁ x₂ : (nerve C) _⦋0⦌}
    {a : (nerve C).Edge x₀ x₁} {b : (nerve C).Edge x₁ x₂} {d : (nerve C).Edge x₀ x₂}
    (h : nerve.homEquiv a ≫ nerve.homEquiv b = nerve.homEquiv d) :
    Nonempty (SSet.Edge.CompStruct a b d) := by
  obtain ⟨x₀, rfl⟩ := nerveEquiv.symm.surjective x₀
  obtain ⟨x₁, rfl⟩ := nerveEquiv.symm.surjective x₁
  obtain ⟨x₂, rfl⟩ := nerveEquiv.symm.surjective x₂
  obtain ⟨a, rfl⟩ := nerve.edgeMk_surjective a
  obtain ⟨b, rfl⟩ := nerve.edgeMk_surjective b
  obtain ⟨d, rfl⟩ := nerve.edgeMk_surjective d
  simp only [nerve.homEquiv_edgeMk] at h
  exact (nerve.nonempty_compStruct_iff a b d).mpr h

variable {D : J ⥤ Cat.{u,u}} {cN : Cocone (D ⋙ nerveFunctor)}

private theorem composeEdge_assoc (hc : IsColimit cN) (s : cN.pt.StrictSegal)
    {x₀ x₁ x₂ x₃ : cN.pt _⦋0⦌} (a : cN.pt.Edge x₀ x₁)
    (b : cN.pt.Edge x₁ x₂) (d : cN.pt.Edge x₂ x₃) :
    composeEdge s (composeEdge s a b) d = composeEdge s a (composeEdge s b d) := by
  -- Compute both bracketings in one stage, where the three arrows compose in a category.
  obtain ⟨i, p, hp⟩ := path_lift hc (triplePath a b d)
  let f := cN.ι.app i
  let e (j : Fin 3) : (nerve (D.obj i)).Edge (p.vertex j.castSucc) (p.vertex j.succ) :=
    SSet.Edge.mk (p.arrow j) (p.arrow_src j) (p.arrow_tgt j)
  let eab := nerve.homEquiv.symm (nerve.homEquiv (e 0) ≫ nerve.homEquiv (e 1))
  let ebd := nerve.homEquiv.symm (nerve.homEquiv (e 1) ≫ nerve.homEquiv (e 2))
  let eabd := nerve.homEquiv.symm ((nerve.homEquiv (e 0) ≫ nerve.homEquiv (e 1)) ≫
    nerve.homEquiv (e 2))
  have h₀ : f.app _ (p.vertex 0) = x₀ := SSet.Path.congr_vertex hp 0
  have h₁ : f.app _ (p.vertex 1) = x₁ := SSet.Path.congr_vertex hp 1
  have h₂ : f.app _ (p.vertex 2) = x₂ := SSet.Path.congr_vertex hp 2
  have h₃ : f.app _ (p.vertex 3) = x₃ := SSet.Path.congr_vertex hp 3
  have ha : ((e 0).map f).edge = a.edge := SSet.Path.congr_arrow hp 0
  have hb : ((e 1).map f).edge = b.edge := SSet.Path.congr_arrow hp 1
  have hd : ((e 2).map f).edge = d.edge := SSet.Path.congr_arrow hp 2
  let ab := (eab.map f).ofEq h₀ h₂
  let bd := (ebd.map f).ofEq h₁ h₃
  let abd := (eabd.map f).ofEq h₀ h₃
  obtain ⟨h_ab⟩ := nerveCompStruct (a := e 0) (b := e 1) (d := eab) (by simp [eab])
  obtain ⟨h_bd⟩ := nerveCompStruct (a := e 1) (b := e 2) (d := ebd) (by simp [ebd])
  obtain ⟨h_abd⟩ := nerveCompStruct (a := eab) (b := e 2) (d := eabd) (by simp [eab, eabd])
  obtain ⟨h_a_bd⟩ := nerveCompStruct (a := e 0) (b := ebd) (d := eabd)
    (by simp [ebd, eabd, Category.assoc])
  have hab : SSet.Edge.CompStruct a b ab := (h_ab.map f).ofEq ha hb rfl
  have hbd : SSet.Edge.CompStruct b d bd := (h_bd.map f).ofEq hb hd rfl
  have habd : SSet.Edge.CompStruct ab d abd := (h_abd.map f).ofEq rfl hd rfl
  have habd' : SSet.Edge.CompStruct a bd abd := (h_a_bd.map f).ofEq ha rfl rfl
  rw [composeEdge_eq s hab, composeEdge_eq s hbd, composeEdge_eq s habd, composeEdge_eq s habd']

private def VertexType (X : SSet.{u}) : Type u := X _⦋0⦌

@[instance_reducible] private def categoryOfNerveColimit (hc : IsColimit cN) (s : cN.pt.StrictSegal) :
    SmallCategory (VertexType cN.pt) where
  Hom x y := cN.pt.Edge x y
  id := SSet.Edge.id
  comp := composeEdge s
  id_comp a := composeEdge_eq s (SSet.Edge.CompStruct.idComp a)
  comp_id a := composeEdge_eq s (SSet.Edge.CompStruct.compId a)
  assoc a b d := composeEdge_assoc hc s a b d

end NerveComposition

section CategoricalColimit

open SSet

variable {D : J ⥤ Cat.{u,u}} {cN : Cocone (D ⋙ nerveFunctor)}

private def nerveColimitCat (hc : IsColimit cN) (s : cN.pt.StrictSegal) : Cat.{u,u} :=
  @Cat.of (VertexType cN.pt) (categoryOfNerveColimit hc s)

private def nerveStageFunctor (hc : IsColimit cN) (s : cN.pt.StrictSegal) {C : Cat.{u,u}}
    (f : nerve C ⟶ cN.pt) : C ⥤ nerveColimitCat hc s where
  obj x := f.app _ (nerveEquiv.symm x)
  map g := (nerve.edgeMk g).map f
  map_id x := by
    change (nerve.edgeMk (𝟙 x)).map f = SSet.Edge.id _
    rw [nerve.edgeMk_id]
    exact SSet.Edge.map_id _ f
  map_comp g h := by
    change (nerve.edgeMk (g ≫ h)).map f =
      composeEdge s ((nerve.edgeMk g).map f) ((nerve.edgeMk h).map f)
    obtain ⟨e⟩ := (nerve.nonempty_compStruct_iff g h (g ≫ h)).mpr rfl
    exact (composeEdge_eq s (e.map f)).symm

private theorem edge_heq_of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    {a : X.Edge x y} {b : X.Edge x' y'} (h : a.edge = b.edge) : HEq a b := by
  have hx : x = x' := a.src_eq.symm.trans ((congrArg (X.δ 1) h).trans b.src_eq)
  have hy : y = y' := a.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans b.tgt_eq)
  subst x'
  subst y'
  exact heq_of_eq (SSet.Edge.ext h)

private theorem nerveStageFunctor_comp (hc : IsColimit cN) (s : cN.pt.StrictSegal)
    {C E : Cat.{u,u}} (g : C ⥤ E) (f : nerve E ⟶ cN.pt) :
    nerveStageFunctor hc s (nerveMap g ≫ f) = g ⋙ nerveStageFunctor hc s f := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) (fun x y a ↦ ?_)
  · exact congrArg (f.app (op ⦋0⦌)) (nerveMap_app_mk₀ g x)
  · change HEq ((nerve.edgeMk a).map (nerveMap g ≫ f)) ((nerve.edgeMk (g.map a)).map f)
    exact edge_heq_of_edge_eq (congrArg (f.app (op ⦋1⦌)) (nerveMap_app_mk₁ g a))

private def categoricalCocone (hc : IsColimit cN) (s : cN.pt.StrictSegal) : Cocone D where
  pt := nerveColimitCat hc s
  ι.app i := (nerveStageFunctor hc s (cN.ι.app i)).toCatHom
  ι.naturality i j g := by
    apply Cat.Hom.ext
    change (D.map g).toFunctor ⋙ nerveStageFunctor hc s (cN.ι.app j) =
      nerveStageFunctor hc s (cN.ι.app i)
    exact (nerveStageFunctor_comp hc s (D.map g).toFunctor (cN.ι.app j)).symm.trans
      (congrArg (nerveStageFunctor hc s) (cN.w g))

private theorem bijectiveOfStrictSegal {X Y : SSet.{u}} (sx : X.StrictSegal) (sy : Y.StrictSegal)
    (f : X ⟶ Y) (h₀ : Function.Bijective (f.app (op ⦋0⦌)))
    (h₁ : Function.Bijective (f.app (op ⦋1⦌))) (n : ℕ) :
    Function.Bijective (f.app (op ⦋n⦌)) := by
  constructor
  · intro a b hab
    apply sx.spineInjective
    change X.spine n a = X.spine n b
    have e : (X.spine n a).map f = (X.spine n b).map f := by
      rw [spine_map, spine_map, hab]
    exact SSet.Path.ext (funext fun j ↦ h₀.1 (SSet.Path.congr_vertex e j))
      (funext fun j ↦ h₁.1 (SSet.Path.congr_arrow e j))
  · intro b
    let p := Y.spine n b
    let e₀ := Equiv.ofBijective _ h₀
    let e₁ := Equiv.ofBijective _ h₁
    let q : X.Path n :=
      { vertex := fun j ↦ e₀.symm (p.vertex j)
        arrow := fun j ↦ e₁.symm (p.arrow j)
        arrow_src j := by
          apply e₀.injective
          change f.app _ (X.δ 1 (e₁.symm (p.arrow j))) = e₀ (e₀.symm (p.vertex j.castSucc))
          rw [Equiv.apply_symm_apply]
          exact (congr_hom (SimplicialObject.δ_naturality f 1) _).trans
            ((congrArg (Y.δ 1) (e₁.apply_symm_apply _)).trans (p.arrow_src j))
        arrow_tgt j := by
          apply e₀.injective
          change f.app _ (X.δ 0 (e₁.symm (p.arrow j))) = e₀ (e₀.symm (p.vertex j.succ))
          rw [Equiv.apply_symm_apply]
          exact (congr_hom (SimplicialObject.δ_naturality f 0) _).trans
            ((congrArg (Y.δ 0) (e₁.apply_symm_apply _)).trans (p.arrow_tgt j)) }
    refine ⟨sx.spineToSimplex q, sy.spineInjective ?_⟩
    change Y.spine n (f.app _ (sx.spineToSimplex q)) = p
    rw [← spine_map, sx.spine_spineToSimplex_apply]
    exact SSet.Path.ext (funext fun j ↦ e₀.apply_symm_apply (p.vertex j))
      (funext fun j ↦ e₁.apply_symm_apply (p.arrow j))

private theorem underlyingEdge_injective (hc : IsColimit cN) (s : cN.pt.StrictSegal) :
    Function.Injective (fun p : (nerve (nerveColimitCat hc s)) _⦋1⦌ ↦
      (show cN.pt.Edge _ _ from p.hom).edge) := by
  intro p q h
  obtain ⟨x, y, a, rfl⟩ := ComposableArrows.mk₁_surjective p
  obtain ⟨x', y', b, rfl⟩ := ComposableArrows.mk₁_surjective q
  change (show cN.pt.Edge x y from a).edge = (show cN.pt.Edge x' y' from b).edge at h
  have hx : x = x' := (SSet.Edge.src_eq a).symm.trans
    ((congrArg (cN.pt.δ 1) h).trans (SSet.Edge.src_eq b))
  have hy : y = y' := (SSet.Edge.tgt_eq a).symm.trans
    ((congrArg (cN.pt.δ 0) h).trans (SSet.Edge.tgt_eq b))
  subst x'
  subst y'
  exact congrArg ComposableArrows.mk₁ (SSet.Edge.ext h)

private theorem nerveComparison_isIso (hc : IsColimit cN) (s : cN.pt.StrictSegal) :
    IsIso (hc.desc (nerveFunctor.mapCocone (categoricalCocone hc s))) := by
  let C := nerveColimitCat hc s
  let f := hc.desc (nerveFunctor.mapCocone (categoricalCocone hc s))
  have fac (i : J) : cN.ι.app i ≫ f = nerveMap (nerveStageFunctor hc s (cN.ι.app i)) :=
    hc.fac _ i
  have h₀ (x : cN.pt _⦋0⦌) : f.app _ x = nerveEquiv.symm (show C from x) := by
    obtain ⟨i, p, hp⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (evaluateSimplices (op ⦋0⦌)) hc) x
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective p
    have h := congr_hom (NatTrans.congr_app (fac i) (op ⦋0⦌)) (nerveEquiv.symm a)
    change f.app _ ((cN.ι.app i).app (op ⦋0⦌) (nerveEquiv.symm a)) =
      (nerveMap (nerveStageFunctor hc s (cN.ι.app i))).app (op ⦋0⦌) (ComposableArrows.mk₀ a) at h
    rw [nerveMap_app_mk₀] at h
    change (cN.ι.app i).app (op ⦋0⦌) (nerveEquiv.symm a) = x at hp
    exact (congrArg (f.app (op ⦋0⦌)) hp.symm).trans
      (h.trans (congrArg (nerveEquiv (C := C)).symm hp))
  let getEdge (p : (nerve C) _⦋1⦌) : cN.pt _⦋1⦌ :=
    (show cN.pt.Edge _ _ from p.hom).edge
  have h₁ (x : cN.pt _⦋1⦌) : getEdge (f.app _ x) = x := by
    obtain ⟨i, p, hp⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (evaluateSimplices (op ⦋1⦌)) hc) x
    obtain ⟨a, b, h, rfl⟩ := ComposableArrows.mk₁_surjective p
    have hh := congr_hom (NatTrans.congr_app (fac i) (op ⦋1⦌)) (ComposableArrows.mk₁ h)
    change f.app _ ((cN.ι.app i).app (op ⦋1⦌) (ComposableArrows.mk₁ h)) =
      (nerveMap (nerveStageFunctor hc s (cN.ι.app i))).app (op ⦋1⦌) (ComposableArrows.mk₁ h) at hh
    rw [nerveMap_app_mk₁] at hh
    exact (congrArg (fun z ↦ getEdge (f.app (op ⦋1⦌) z)) hp.symm).trans
      ((congrArg getEdge hh).trans hp)
  have e₀ : Function.Bijective (f.app (op ⦋0⦌)) := by
    rw [funext h₀]
    exact (nerveEquiv (C := C)).symm.bijective
  have e₁ : Function.Bijective (f.app (op ⦋1⦌)) :=
    ⟨(show Function.LeftInverse getEdge (f.app (op ⦋1⦌)) from h₁).injective,
      fun p ↦ ⟨getEdge p, underlyingEdge_injective hc s (h₁ (getEdge p))⟩⟩
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro k
  obtain ⟨k⟩ := k
  induction k using SimplexCategory.rec with | _ n
  exact (CategoryTheory.isIso_iff_bijective _).mpr (bijectiveOfStrictSegal s (Nerve.strictSegal C) f e₀ e₁ n)

end CategoricalColimit

theorem nerveColimit : FilteredNervesSpec.nerveColimit.{u} := by
  intro J _ _ D t ht
  let hc := colimit.isColimit (D ⋙ nerveFunctor)
  let : (colimit (D ⋙ nerveFunctor)).IsStrictSegal :=
    colimit_strictSegal hc (fun i ↦ CategoryTheory.Nerve.isStrictSegal (D.obj i))
  let s := SSet.StrictSegal.ofIsStrictSegal (colimit (D ⋙ nerveFunctor))
  let T := categoricalCocone hc s
  let d := hc.desc (nerveFunctor.mapCocone T)
  let : IsIso d := nerveComparison_isIso hc s
  let hT : IsColimit (nerveFunctor.mapCocone T) :=
    IsColimit.ofIsoColimit hc (Cocone.ext (asIso d) (hc.fac _))
  -- Full faithfulness identifies this categorical cocone with the given colimit.
  let hTC : IsColimit T := isColimitOfReflects nerveFunctor hT
  let : PreservesColimit D nerveFunctor := preservesColimit_of_preserves_colimit_cocone hTC hT
  exact ⟨isColimitOfPreserves nerveFunctor ht⟩

theorem classifyingStagesWeak : FilteredNervesSpec.classifyingStagesWeak.{u} := by
  intro J _ _ D c hc hw i
  exact realizedStagesWeak (nerveColimit hc).some (fun f ↦ hw f) i

theorem classifyingUnionWeak : FilteredNervesSpec.classifyingUnionWeak.{u} := by
  intro J _ _ D c hmono hsurj hw i
  let t := nerveFunctor.mapCocone c
  have ht : IsColimit t := by
    apply evaluationJointlyReflectsColimits
    intro n
    refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
    · intro x
      obtain ⟨j, a, ha⟩ := hsurj n x
      exact ⟨j, a, ha.symm⟩
    · intro j a b h
      have : Mono (t.ι.app j) := hmono j
      have hm : Mono ((t.ι.app j).app n) := (NatTrans.mono_iff_mono_app _).mp inferInstance n
      have e : a = b := (mono_iff_injective _).mp hm h
      exact ⟨j, 𝟙 j, by rw [e]⟩
  exact realizedStagesWeak ht (fun f ↦ hw f) i

end

end KTheoryFoundations.FilteredNerves
