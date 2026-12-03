import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Adhesive.Basic
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension

noncomputable section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite
  Topology Convexity
open scoped CategoryTheory CategoryTheory.Prod Simplicial Topology unitInterval

universe u v

namespace KTheoryFoundations.Topology

open TopologyBisimplicialSpec (rows transpose realizedRows iteratedRealization iteratedChart)

private abbrev row (X : BisimplicialSet.{u}) (n : SimplexCategory) :=
  (rows.obj X).obj (op n)

private lemma simplexMap_operator_apply {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (x : X.obj (op n)) (t : SimplexCategory.toTop.{u}.obj m) :
    simplexMap (X.map f.op x) t = simplexMap x (SimplexCategory.toTop.map f t) :=
  (congrArg (fun k : _ ⟶ realization.obj X ↦ k t) (simplexOperators f x)).symm

private lemma simplexMap_naturality_apply {X Y : SSet.{u}} (f : X ⟶ Y)
    {n : SimplexCategory} (x : X.obj (op n)) (t : SimplexCategory.toTop.{u}.obj n) :
    realization.map f (simplexMap x t) = simplexMap (f.app _ x) t :=
  congrArg (fun k : _ ⟶ realization.obj Y ↦ k t) (simplexMapNaturality f x)

private lemma iteratedChart_operator (X : BisimplicialSet.{u}) {m n : SimplexCategory}
    (a : m ⟶ n) (x : realization.obj (row X n)) (t : SimplexCategory.toTop.{u}.obj m) :
    iteratedChart X m ((realizedRows.obj X).map a.op x, t) =
      iteratedChart X n (x, SimplexCategory.toTop.map a t) := by
  have h := CategoryTheory.congr_fun (coend.condition
    (Functor.curry.obj ((realizedRows.obj X).prod SimplexCategory.toTop ⋙
      TopologyBisimplicialSpec.topologicalProduct)) a) (x, t)
  change iteratedChart X m ((realizedRows.obj X).map a.op x,
      SimplexCategory.toTop.map (𝟙 m) t) =
    iteratedChart X n ((realizedRows.obj X).map (𝟙 (op n)) x,
      SimplexCategory.toTop.map a t) at h
  erw [CategoryTheory.Functor.map_id SimplexCategory.toTop m, CategoryTheory.Functor.map_id (realizedRows.obj X) (op n)] at h
  exact h

private lemma iteratedChart_map {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (n : SimplexCategory) (x : realization.obj (row X n)) (t : SimplexCategory.toTop.{u}.obj n) :
    iteratedRealization.map f (iteratedChart X n (x, t)) =
      iteratedChart Y n ((realizedRows.map f).app (op n) x, t) := by
  exact CategoryTheory.congr_fun (coend.ι_map
    (Functor.curry.map (Functor.whiskerRight
      (NatTrans.prod (realizedRows.map f) (𝟙 SimplexCategory.toTop))
      TopologyBisimplicialSpec.topologicalProduct)) n) (x, t)

open private realizationLift realizationLift_chart realizationChart
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def diagonalToIteratedFn (X : BisimplicialSet.{u}) :
    bisimplicialRealization.obj X → iteratedRealization.obj X :=
  realizationLift (bisimplicialDiagonal.obj X)
    (fun {n} x t ↦ iteratedChart X n (simplexMap (X := row X n) x (ULift.up t), ULift.up t))
    (by
      intro n m a x t
      change X.obj (op n, op n) at x
      have h :
          X.map (a.op ×ₘ a.op) x =
            X.map (a.op ×ₘ 𝟙 (op m)) (X.map (𝟙 (op n) ×ₘ a.op) x) := by
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
        simp
      change iteratedChart X m (simplexMap (X := row X m) (X.map (a.op ×ₘ a.op) x)
          (ULift.up t), ULift.up t) = _
      rw [h]
      change iteratedChart X m (simplexMap (X := row X m)
        (((rows.obj X).map a.op).app (op m) ((row X n).map a.op x)) (ULift.up t), ULift.up t) = _
      erw [← simplexMap_naturality_apply ((rows.obj X).map a.op)
        ((row X n).map a.op x) (ULift.up t), iteratedChart_operator]
      erw [simplexMap_operator_apply (X := row X n) a x (ULift.up t)]
      rfl)

private lemma diagonalToIteratedFn_chart (X : BisimplicialSet.{u}) (n : SimplexCategory)
    (x : X.obj (op n, op n)) (t : SimplexCategory.toTop.{u}.obj n) :
    diagonalToIteratedFn X (simplexMap (X := bisimplicialDiagonal.obj X) x t) =
      iteratedChart X n (simplexMap (X := row X n) x t, t) := by
  obtain ⟨t⟩ := t
  exact realizationLift_chart (X := bisimplicialDiagonal.obj X) _ _ x t

private def diagonalToIterated (X : BisimplicialSet.{u}) :
    bisimplicialRealization.obj X ⟶ iteratedRealization.obj X :=
  TopCat.ofHom ⟨diagonalToIteratedFn X, (realization_continuous_iff _ _).mpr (fun n x ↦ by
    change Continuous (fun t ↦ diagonalToIteratedFn X (simplexMap x t))
    simp only [diagonalToIteratedFn_chart X n x]
    exact (iteratedChart X n).hom.continuous.comp
      ((simplexMap (X := row X n) x).hom.continuous.prodMk continuous_id))⟩

private lemma diagonalToIterated_natural {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    bisimplicialRealization.map f ≫ diagonalToIterated Y =
      diagonalToIterated X ≫ iteratedRealization.map f := by
  ext z : 1
  obtain ⟨n, x, t, rfl⟩ := exists_simplexMap_eq (bisimplicialDiagonal.obj X) z
  change diagonalToIteratedFn Y
      (realization.map (bisimplicialDiagonal.map f) (simplexMap x t)) =
    iteratedRealization.map f (diagonalToIteratedFn X (simplexMap x t))
  change X.obj (op n, op n) at x
  erw [simplexMap_naturality_apply, diagonalToIteratedFn_chart Y n (f.app _ x),
    diagonalToIteratedFn_chart X n x, iteratedChart_map]
  congr 2
  exact (simplexMap_naturality_apply ((rows.map f).app (op n)) x t).symm

private def rectangleSimplex {X : BisimplicialSet.{u}} {m n : SimplexCategory}
    (x : X.obj (op m, op n)) :
    (SSet.stdSimplex.{u}.obj m ⊗ SSet.stdSimplex.{u}.obj n) ⟶ bisimplicialDiagonal.obj X where
  app k := ↾fun (p : (SSet.stdSimplex.{u}.obj m).obj k × (SSet.stdSimplex.{u}.obj n).obj k) ↦
    X.map ((SSet.stdSimplex.objEquiv p.1).op ×ₘ (SSet.stdSimplex.objEquiv p.2).op) x
  naturality {k l} a := by
    ext p
    rcases p with ⟨p, q⟩
    change X.map
        ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj m).map a p)).op ×ₘ
          (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj n).map a q)).op) x =
      X.map (a ×ₘ a) (X.map ((SSet.stdSimplex.objEquiv p).op ×ₘ
        (SSet.stdSimplex.objEquiv q).op) x)
    obtain ⟨p, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective p
    obtain ⟨q, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective q
    rw [SSet.stdSimplex.map_objEquiv_symm, SSet.stdSimplex.map_objEquiv_symm]
    simp [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, op_comp]

open private standardProductHomeomorph standardProductMap standardProductHomeomorph_apply
  standardSimplex_chart realizationChart_naturality from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def rectangleChart {X : BisimplicialSet.{u}} {m n : SimplexCategory}
    (x : X.obj (op m, op n)) (s : SimplexCategory.toTop.{u}.obj m)
    (t : SimplexCategory.toTop.{u}.obj n) : bisimplicialRealization.obj X :=
  realization.map (rectangleSimplex x) ((standardProductHomeomorph m.len n.len).symm (s.down, t.down))

private lemma rectangleChart_continuous {X : BisimplicialSet.{u}} {m n : SimplexCategory}
    (x : X.obj (op m, op n)) :
    Continuous (fun p : SimplexCategory.toTop.{u}.obj m × SimplexCategory.toTop.{u}.obj n ↦
      rectangleChart x p.1 p.2) :=
  (realization.map (rectangleSimplex x)).hom.continuous.comp
    ((standardProductHomeomorph m.len n.len).symm.continuous.comp
      ((continuous_uliftDown.comp continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd)))

private lemma standardProduct_chart {k m n : SimplexCategory}
    (a : k ⟶ m) (b : k ⟶ n) (t : SimplexCategory.toTop.{u}.obj k) :
    standardProductHomeomorph m.len n.len
      (simplexMap (X := SSet.stdSimplex.{u}.obj m ⊗ SSet.stdSimplex.{u}.obj n)
        (SSet.stdSimplex.objEquiv.symm a, SSet.stdSimplex.objEquiv.symm b) t) =
      ((SimplexCategory.toTop.map a t).down, (SimplexCategory.toTop.map b t).down) := by
  obtain ⟨k⟩ := k
  obtain ⟨m⟩ := m
  obtain ⟨n⟩ := n
  obtain ⟨t⟩ := t
  rw [standardProductHomeomorph_apply]
  apply Prod.ext
  · change SimplexCategory.toTopHomeo ⦋m⦌ (realization.map (fst Δ[m] Δ[n])
      (realizationChart (SSet.stdSimplex.objEquiv.symm a, SSet.stdSimplex.objEquiv.symm b) t)) =
      t.map a
    erw [realizationChart_naturality]
    change SimplexCategory.toTopHomeo ⦋m⦌
      (realizationChart (SSet.stdSimplex.objEquiv.symm a) t) = _
    rw [standardSimplex_chart, Equiv.apply_symm_apply]
  · change SimplexCategory.toTopHomeo ⦋n⦌ (realization.map (snd Δ[m] Δ[n])
      (realizationChart (SSet.stdSimplex.objEquiv.symm a, SSet.stdSimplex.objEquiv.symm b) t)) =
      t.map b
    erw [realizationChart_naturality]
    change SimplexCategory.toTopHomeo ⦋n⦌
      (realizationChart (SSet.stdSimplex.objEquiv.symm b) t) = _
    rw [standardSimplex_chart, Equiv.apply_symm_apply]

private lemma rectangleChart_simplex {X : BisimplicialSet.{u}} {k m n : SimplexCategory}
    (x : X.obj (op m, op n)) (a : k ⟶ m) (b : k ⟶ n)
    (t : SimplexCategory.toTop.{u}.obj k) :
    rectangleChart x (SimplexCategory.toTop.map a t) (SimplexCategory.toTop.map b t) =
      simplexMap (X := bisimplicialDiagonal.obj X) (X.map (a.op ×ₘ b.op) x) t := by
  rw [rectangleChart, ← standardProduct_chart a b t, Homeomorph.symm_apply_apply]
  erw [simplexMap_naturality_apply (rectangleSimplex x)]
  rfl

private lemma rectangleChart_rep {m n : SimplexCategory}
    (s : SimplexCategory.toTop.{u}.obj m) (t : SimplexCategory.toTop.{u}.obj n) :
    ∃ (k : SimplexCategory) (a : k ⟶ m) (b : k ⟶ n) (w : SimplexCategory.toTop.{u}.obj k),
      s = SimplexCategory.toTop.map a w ∧ t = SimplexCategory.toTop.map b w := by
  let e := standardProductHomeomorph.{u} m.len n.len
  obtain ⟨k, ⟨p, q⟩, w, h⟩ := exists_simplexMap_eq
    (SSet.stdSimplex.{u}.obj m ⊗ SSet.stdSimplex.{u}.obj n) (e.symm (s.down, t.down))
  have he := standardProduct_chart (SSet.stdSimplex.objEquiv p) (SSet.stdSimplex.objEquiv q) w
  simp only [Equiv.symm_apply_apply] at he
  change e (simplexMap (X := SSet.stdSimplex.{u}.obj m ⊗ SSet.stdSimplex.{u}.obj n) (p, q) w) =
    _ at he
  rw [h, Homeomorph.apply_symm_apply] at he
  exact ⟨k, SSet.stdSimplex.objEquiv p, SSet.stdSimplex.objEquiv q, w,
    ULift.ext (congrArg Prod.fst he), ULift.ext (congrArg Prod.snd he)⟩

private lemma rectangleChart_operator {X : BisimplicialSet.{u}} {m n m' n' : SimplexCategory}
    (x : X.obj (op m', op n')) (a : m ⟶ m') (b : n ⟶ n')
    (s : SimplexCategory.toTop.{u}.obj m) (t : SimplexCategory.toTop.{u}.obj n) :
    rectangleChart (X := X) (X.map (a.op ×ₘ b.op) x) s t =
      rectangleChart x (SimplexCategory.toTop.map a s) (SimplexCategory.toTop.map b t) := by
  obtain ⟨k, c, d, w, rfl, rfl⟩ := rectangleChart_rep s t
  rw [rectangleChart_simplex]
  simp only [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
  rw [rectangleChart_simplex]
  simp [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, op_comp]

private def rowRectangleFn (X : BisimplicialSet.{u}) (m : SimplexCategory)
    (s : SimplexCategory.toTop.{u}.obj m) :
    realization.obj (row X m) → bisimplicialRealization.obj X :=
  realizationLift (row X m) (fun x t ↦ rectangleChart x s (ULift.up t))
    (by
      intro n k a x t
      have h := rectangleChart_operator (X := X) x (𝟙 m) a s (ULift.up t)
      erw [op_id, CategoryTheory.Functor.map_id SimplexCategory.toTop m] at h
      exact h)

private lemma rowRectangleFn_chart (X : BisimplicialSet.{u}) (m : SimplexCategory)
    {n : SimplexCategory} (x : X.obj (op m, op n))
    (s : SimplexCategory.toTop.{u}.obj m) (t : SimplexCategory.toTop.{u}.obj n) :
    rowRectangleFn X m s (simplexMap (X := row X m) x t) = rectangleChart x s t := by
  obtain ⟨t⟩ := t
  exact realizationLift_chart (X := row X m) _ _ x t

private lemma rowRectangle_continuous (X : BisimplicialSet.{u}) (m : SimplexCategory) :
    Continuous (fun p : realization.obj (row X m) × SimplexCategory.toTop.{u}.obj m ↦
      rowRectangleFn X m p.2 p.1) := by
  let T := SimplexCategory.toTop.{u}.obj m
  let Z := bisimplicialRealization.obj X
  have hpoint (r : realization.obj (row X m)) : Continuous (fun s : T ↦ rowRectangleFn X m s r) := by
    obtain ⟨n, x, t, rfl⟩ := exists_simplexMap_eq (row X m) r
    simp only [rowRectangleFn_chart X m (n := n) x]
    exact (rectangleChart_continuous (X := X) x).comp (continuous_id.prodMk continuous_const)
  let F (r : realization.obj (row X m)) : C(T, Z) := ⟨_, hpoint r⟩
  have hF : Continuous F := (realization_continuous_iff (row X m) F).mpr (fun n x ↦ by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SimplexCategory.toTop.{u}.obj n × T ↦
      rowRectangleFn X m p.2 (simplexMap (X := row X m) x p.1))
    simp only [rowRectangleFn_chart X m (n := n) x]
    exact (rectangleChart_continuous (X := X) x).comp continuous_swap)
  let : T2Space (StdSimplex ℝ (Fin (m.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let e : T ≃ₜ StdSimplex ℝ (Fin (m.len + 1)) := Homeomorph.ulift
  let : T2Space T := e.isEmbedding.t2Space
  let : CompactSpace T := e.symm.compactSpace
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩

private abbrev iteratedDiagram (X : BisimplicialSet.{u}) :=
  Functor.curry.obj ((realizedRows.obj X).prod SimplexCategory.toTop ⋙
    TopologyBisimplicialSpec.topologicalProduct)

private def rowRectangle (X : BisimplicialSet.{u}) (m : SimplexCategory) :
    ((iteratedDiagram X).obj (op m)).obj m ⟶ bisimplicialRealization.obj X :=
  TopCat.ofHom ⟨fun p ↦ rowRectangleFn X m p.2 p.1, rowRectangle_continuous X m⟩

private lemma rowRectangle_condition (X : BisimplicialSet.{u}) {m n : SimplexCategory}
    (a : m ⟶ n) :
    ((iteratedDiagram X).map a.op).app m ≫ rowRectangle X m =
      ((iteratedDiagram X).obj (op n)).map a ≫ rowRectangle X n := by
  ext p : 1
  obtain ⟨y, s⟩ := p
  change rowRectangleFn X m (SimplexCategory.toTop.map (𝟙 m) s)
      ((realizedRows.obj X).map a.op y) =
    rowRectangleFn X n (SimplexCategory.toTop.map a s)
      ((realizedRows.obj X).map (𝟙 (op n)) y)
  erw [CategoryTheory.Functor.map_id SimplexCategory.toTop m, CategoryTheory.Functor.map_id (realizedRows.obj X) (op n)]
  obtain ⟨k, x, t, rfl⟩ := exists_simplexMap_eq (row X n) y
  change rowRectangleFn X m s
      (realization.map ((rows.obj X).map a.op) (simplexMap (X := row X n) x t)) =
    rowRectangleFn X n (SimplexCategory.toTop.map a s) (simplexMap (X := row X n) x t)
  erw [simplexMap_naturality_apply, rowRectangleFn_chart, rowRectangleFn_chart]
  have h := rectangleChart_operator (X := X) x a (𝟙 k) s t
  erw [op_id, CategoryTheory.Functor.map_id SimplexCategory.toTop k] at h
  exact h

private def iteratedToDiagonal (X : BisimplicialSet.{u}) :
    iteratedRealization.obj X ⟶ bisimplicialRealization.obj X :=
  coend.desc (F := iteratedDiagram X) (rowRectangle X)
    (fun {_ _} a ↦ rowRectangle_condition X a)

private lemma iteratedToDiagonal_chart (X : BisimplicialSet.{u}) (m : SimplexCategory)
    (y : realization.obj (row X m)) (s : SimplexCategory.toTop.{u}.obj m) :
    iteratedToDiagonal X (iteratedChart X m (y, s)) = rowRectangleFn X m s y :=
  CategoryTheory.congr_fun (coend.ι_desc (F := iteratedDiagram X) (rowRectangle X)
    (fun {_ _} a ↦ rowRectangle_condition X a) m) (y, s)

private lemma diagonalToIterated_inv (X : BisimplicialSet.{u}) :
    diagonalToIterated X ≫ iteratedToDiagonal X = 𝟙 _ := by
  ext z : 1
  obtain ⟨n, x, t, rfl⟩ := exists_simplexMap_eq (bisimplicialDiagonal.obj X) z
  change iteratedToDiagonal X (diagonalToIteratedFn X (simplexMap x t)) = simplexMap x t
  change X.obj (op n, op n) at x
  erw [diagonalToIteratedFn_chart X n x, iteratedToDiagonal_chart, rowRectangleFn_chart]
  have h := rectangleChart_simplex (X := X) x (𝟙 n) (𝟙 n) t
  erw [CategoryTheory.Functor.map_id SimplexCategory.toTop n, op_id, ← prod_id,
    CategoryTheory.Functor.map_id X (op n, op n)] at h
  exact h

private lemma iteratedToDiagonal_inv (X : BisimplicialSet.{u}) :
    iteratedToDiagonal X ≫ diagonalToIterated X = 𝟙 _ := by
  apply coend.hom_ext
  intro m
  ext z : 1
  obtain ⟨y, s⟩ := z
  change diagonalToIteratedFn X (iteratedToDiagonal X (iteratedChart X m (y, s))) =
    iteratedChart X m (y, s)
  obtain ⟨n, x, t, rfl⟩ := exists_simplexMap_eq (row X m) y
  erw [iteratedToDiagonal_chart, rowRectangleFn_chart]
  obtain ⟨k, a, b, w, rfl, rfl⟩ := rectangleChart_rep s t
  erw [rectangleChart_simplex, diagonalToIteratedFn_chart]
  rw [← iteratedChart_operator]
  change iteratedChart X k (simplexMap (X := row X k) (X.map (a.op ×ₘ b.op) x) w, w) =
    iteratedChart X k (realization.map ((rows.obj X).map a.op)
      (simplexMap (X := row X m) x (SimplexCategory.toTop.map b w)), w)
  erw [← simplexMap_operator_apply (X := row X m) b x w, simplexMap_naturality_apply]
  have h : X.map (a.op ×ₘ b.op) x =
      X.map (a.op ×ₘ 𝟙 (op k)) (X.map (𝟙 (op m) ×ₘ b.op) x) := by
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
    simp
  exact congrArg (fun z ↦ iteratedChart X k (simplexMap (X := row X k) z w, w)) h

theorem diagonalIteratedComparison : TopologyBisimplicialSpec.diagonalIteratedComparison.{u} :=
  ⟨NatIso.ofComponents (fun X ↦
    ⟨diagonalToIterated X, iteratedToDiagonal X, diagonalToIterated_inv X,
      iteratedToDiagonal_inv X⟩) (fun _ ↦ diagonalToIterated_natural _),
    diagonalToIteratedFn_chart⟩

theorem diagonalTransposedComparison :
    TopologyBisimplicialSpec.diagonalTransposedComparison.{u} := by
  obtain ⟨e, he⟩ := diagonalIteratedComparison.{u}
  let d : bisimplicialRealization.{u} ≅ transpose.{u} ⋙ bisimplicialRealization.{u} :=
    NatIso.ofComponents (fun X ↦ Iso.refl _) (by
      intro X Y f
      erw [Category.comp_id])
  exact ⟨d ≪≫ Functor.isoWhiskerLeft _ e, fun X n x t ↦ he (transpose.obj X) n x t⟩

section HomotopyExtension

open P202.Cellular
open P202Specs.Topology.HomotopyExtension (subcomplexInclusion)

/-- A simplicial monomorphism identifies its realized source with the corresponding
CW subcomplex of the realized target. -/
private def realizationMonoHomeomorph {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    letI := realizationCWStructure B
    realization.obj A ≃ₜ realizationCWSubcomplex (SSet.Subcomplex.range i) :=
  let R := SSet.Subcomplex.range i
  let e := TopCat.homeoOfIso (realization.mapIso (asIso (SSet.Subcomplex.toRange i)))
  e.trans ((realizationSubcomplexClosedEmbedding R).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (realizationCWSubcomplex_carrier R).symm))

private lemma realizationMonoHomeomorph_apply {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (a : realization.obj A) :
    (realizationMonoHomeomorph i a).val = realization.map i a := by
  change realization.map (SSet.Subcomplex.range i).ι
    (realization.map (SSet.Subcomplex.toRange i) a) = _
  erw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp,
    SSet.Subcomplex.toRange_ι]

theorem realizationMonoHomotopyExtension :
    TopologyBisimplicialSpec.realizationMonoHomotopyExtension.{u,v} := by
  intro A B i hi T f g H
  let := realizationCWStructure B
  let R := realizationCWSubcomplex (SSet.Subcomplex.range i)
  let e := realizationMonoHomeomorph i
  have h : (realization.map i).hom.comp (e.symm : C(R, realization.obj A)) =
      subcomplexInclusion R := by
    ext z
    change realization.map i (e.symm z) = z.val
    rw [← realizationMonoHomeomorph_apply, show realizationMonoHomeomorph i = e from rfl,
      Homeomorph.apply_symm_apply]
  let H' := (H.compContinuousMap (e.symm : C(R, realization.obj A))).cast
    (by rw [ContinuousMap.comp_assoc, h]) rfl
  obtain ⟨F, K, hk⟩ := P202.Topology.cwHomotopyExtension (realization.obj B) T R f
    (g.comp (e.symm : C(R, realization.obj A))) H'
  refine ⟨F, K, fun t a ↦ ?_⟩
  rw [← realizationMonoHomeomorph_apply]
  refine (hk t (e a)).trans ?_
  change H (t, e.symm (e a)) = H (t, a)
  rw [Homeomorph.symm_apply_apply]

end HomotopyExtension

/-- A simplicial pushout with a monomorphic leg is preserved by arbitrary base change. -/
theorem simplicialPushoutPullback {A B C D X : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {i : C ⟶ D} [Mono f] (H : IsPushout f g h i) (p : X ⟶ D) :
    IsPushout
      (pullback.map (f ≫ h) p h p f (𝟙 X) (𝟙 D) (by simp) (by simp))
      (pullback.map (f ≫ h) p i p g (𝟙 X) (𝟙 D) (by simpa using H.w) (by simp))
      (pullback.snd h p) (pullback.snd i p) := by
  have hb : IsPullback (pullback.snd h p) (pullback.fst h p) p h :=
    (IsPullback.of_hasPullback h p).flip
  have hc : IsPullback (pullback.snd i p) (pullback.fst i p) p i :=
    (IsPullback.of_hasPullback i p).flip
  let l := pullback.map (f ≫ h) p h p f (𝟙 X) (𝟙 D) (by simp) (by simp)
  let r := pullback.map (f ≫ h) p i p g (𝟙 X) (𝟙 D) (by simpa using H.w) (by simp)
  have hl : l ≫ pullback.snd h p = pullback.snd (f ≫ h) p := by simp [l]
  have hr : r ≫ pullback.snd i p = pullback.snd (f ≫ h) p := by simp [r]
  have hlf : IsPullback l (pullback.fst (f ≫ h) p) (pullback.fst h p) f := by
    refine IsPullback.of_right (h₁₁ := l) ?_ (by simp [l]) hb
    rw [hl]
    exact (IsPullback.of_hasPullback (f ≫ h) p).flip
  have hrg : IsPullback r (pullback.fst (f ≫ h) p) (pullback.fst i p) g := by
    refine IsPullback.of_right (h₁₁ := r) ?_ (by simp [r]) hc
    rw [hr]
    rw [← H.w]
    exact (IsPullback.of_hasPullback (f ≫ h) p).flip
  exact ((Adhesive.van_kampen H) l r _ _ _ _ _ _ hlf hrg
    hb.toCommSq hc.toCommSq ⟨hl.trans hr.symm⟩).mpr ⟨hb, hc⟩

/-- To glue parameterized maps out of a pushout, glue the adjoints into the
compact-open mapping space and then evaluate. -/
private def pushoutParameterizedMap {A B C P T : TopCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P} (H : IsPushout f g i j)
    (L : C(B × unitInterval, T)) (R : C(C × unitInterval, T))
    (w : ∀ a t, L (f a, t) = R (g a, t)) :
    C(P × unitInterval, T) := by
  let L' : B ⟶ TopCat.of C(unitInterval, T) := TopCat.ofHom L.curry
  let R' : C ⟶ TopCat.of C(unitInterval, T) := TopCat.ofHom R.curry
  let d := H.desc L' R' (by
    ext a : 1
    apply ContinuousMap.ext
    intro t
    exact w a t)
  exact ⟨fun p ↦ d p.1 p.2, ContinuousMap.continuous_uncurry_of_continuous d.hom⟩

private lemma pushoutParameterizedMap_inl {A B C P T : TopCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P} (H : IsPushout f g i j)
    (L : C(B × unitInterval, T)) (R : C(C × unitInterval, T)) (w)
    (b : B) (t : unitInterval) :
    pushoutParameterizedMap H L R w (i b, t) = L (b, t) :=
  DFunLike.congr_fun (CategoryTheory.congr_fun
    (H.inl_desc (TopCat.ofHom L.curry) (TopCat.ofHom R.curry) _) b) t

private lemma pushoutParameterizedMap_inr {A B C P T : TopCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P} (H : IsPushout f g i j)
    (L : C(B × unitInterval, T)) (R : C(C × unitInterval, T)) (w)
    (c : C) (t : unitInterval) :
    pushoutParameterizedMap H L R w (j c, t) = R (c, t) :=
  DFunLike.congr_fun (CategoryTheory.congr_fun
    (H.inr_desc (TopCat.ofHom L.curry) (TopCat.ofHom R.curry) _) c) t

/-- A realized weak equivalence which is a simplicial monomorphism has a
deformation retraction fixing the source throughout. -/
private theorem realizationMono_deformation {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : IsWeakEquivalence (realization.map i).hom) :
    ∃ (r : C(realization.obj B, realization.obj A))
      (H : C(realization.obj B × unitInterval, realization.obj B)),
      (∀ a, r (realization.map i a) = a) ∧
      (∀ b, H (b, 0) = b) ∧
      (∀ b, H (b, 1) = realization.map i (r b)) ∧
      (∀ a t, H (realization.map i a, t) = realization.map i a) := by
  let := realizationCWStructure B
  let R := realizationCWSubcomplex (SSet.Subcomplex.range i)
  let e := realizationMonoHomeomorph i
  let j := P202Specs.Topology.subspaceInclusion R.carrier
  have he (a : realization.obj A) : (e a).val = realization.map i a :=
    realizationMonoHomeomorph_apply i a
  have hj : P202Specs.Topology.IsWeakHomotopyEquivalenceInclusion R.carrier := by
    change P202Specs.Topology.IsWeakHomotopyEquivalence j
    have hj' : j = (realization.map i).hom.comp (e.symm : C(R, realization.obj A)) := by
      ext z
      change z.val = realization.map i (e.symm z)
      rw [← he, Homeomorph.apply_symm_apply]
    rw [hj']
    exact P202.Topology.weakHomotopyEquivalence_comp _ _
      (P202.Topology.homeomorph_weakHomotopyEquivalence e.symm)
      ((whiteheadCompatibility _).mp hi)
  obtain ⟨r, H, hr, h₀, h₁, hst⟩ := P202.Topology.whiteheadSubcomplexRetraction R hj
  refine ⟨(e.symm : C(R, realization.obj A)).comp r, H, ?_, h₀, ?_, ?_⟩
  · intro a
    change e.symm (r (realization.map i a)) = a
    rw [← he, hr, Homeomorph.symm_apply_apply]
  · intro b
    change H (b, 1) = realization.map i (e.symm (r b))
    rw [h₁, ← he, Homeomorph.apply_symm_apply]
  · intro a t
    rw [← he]
    exact hst (e a) t

/-- A cobase change of a simplicial monomorphism that realizes to a weak equivalence
again realizes to a weak equivalence. The map along which it is pushed out is arbitrary. -/
theorem realizationWeakEquivalenceOfPushoutMono {A B C D : SSet.{u}} {f : A ⟶ B}
    {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D} [Mono f] (Q : IsPushout f g i j)
    (hf : IsWeakEquivalence (realization.map f).hom) :
    IsWeakEquivalence (realization.map j).hom := by
  let a := realization.map f
  let b := realization.map g
  let l := realization.map i
  let r := realization.map j
  let S : IsPushout a b l r := realization.map_isPushout Q
  obtain ⟨k, H, hk, H₀, H₁, Hfix⟩ := realizationMono_deformation f hf
  have hlr (x : realization.obj A) : l (a x) = r (b x) :=
    CategoryTheory.congr_fun S.w x
  let q : realization.obj D ⟶ realization.obj C :=
    S.desc (TopCat.ofHom (b.hom.comp k)) (𝟙 _) (by
      ext x : 1
      change b (k (a x)) = b x
      rw [hk])
  have hql (y : realization.obj B) : q (l y) = b (k y) :=
    CategoryTheory.congr_fun (S.inl_desc _ _ _) y
  have hqr (z : realization.obj C) : q (r z) = z :=
    CategoryTheory.congr_fun (S.inr_desc _ _ _) z
  let L : C(realization.obj B × unitInterval, realization.obj D) := l.hom.comp H
  let R : C(realization.obj C × unitInterval, realization.obj D) :=
    r.hom.comp ContinuousMap.fst
  have w (x : realization.obj A) (t : unitInterval) : L (a x, t) = R (b x, t) := by
    change l (H (a x, t)) = r (b x)
    rw [Hfix]
    exact hlr x
  let J := pushoutParameterizedMap S L R w
  let jt (t : unitInterval) : realization.obj D ⟶ realization.obj D :=
    TopCat.ofHom (J.comp (ContinuousMap.prodMk (ContinuousMap.id _) (ContinuousMap.const _ t)))
  have J₀ : jt 0 = 𝟙 _ := by
    apply S.hom_ext
    · ext y : 1
      change J (l y, 0) = l y
      rw [show J (l y, 0) = L (y, 0) from pushoutParameterizedMap_inl S L R w y 0]
      exact congrArg l (H₀ y)
    · ext z : 1
      change J (r z, 0) = r z
      exact pushoutParameterizedMap_inr S L R w z 0
  have J₁ : jt 1 = q ≫ r := by
    apply S.hom_ext
    · ext y : 1
      change J (l y, 1) = r (q (l y))
      rw [show J (l y, 1) = L (y, 1) from pushoutParameterizedMap_inl S L R w y 1, hql]
      change l (H (y, 1)) = r (b (k y))
      rw [H₁]
      exact hlr (k y)
    · ext z : 1
      change J (r z, 1) = r (q (r z))
      rw [hqr]
      exact pushoutParameterizedMap_inr S L R w z 1
  let K : (ContinuousMap.id (realization.obj D)).Homotopy (r.hom.comp q.hom) :=
    { toFun := fun p ↦ J (p.2, p.1)
      continuous_toFun := J.continuous.comp continuous_swap
      map_zero_left := fun x ↦ CategoryTheory.congr_fun J₀ x
      map_one_left := fun x ↦ CategoryTheory.congr_fun J₁ x }
  apply (whiteheadCompatibility _).mpr
  apply P202.Topology.weakHomotopyEquivalence_of_comp r.hom q.hom
    (P202.Topology.weakHomotopyEquivalence_of_deformation q.hom r.hom hqr K)
  have he : q.hom.comp r.hom = ContinuousMap.id (realization.obj C) :=
    ContinuousMap.ext hqr
  rw [he]
  exact P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl _)

section CompactSupport

open P202.Cellular

open private mem_realizationSubcomplex_iff from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- Every compact subset in a realization lies in one stage of an increasing exhaustive
sequence of simplicial subcomplexes. -/
theorem compactSubsetOfRealization_in_stage {X : SSet.{u}} (A : ℕ → X.Subcomplex)
    (hA : Monotone A) (hcover : ∀ (n : ℕ) (x : X _⦋n⦌), ∃ k, x ∈ (A k).obj _)
    (S : Set (realization.obj X)) (hS : IsCompact S) :
    ∃ k, S ⊆ Set.range (realization.map (A k).ι) := by
  classical
  let := realizationCWStructure X
  obtain ⟨B, hB, hSB⟩ := P202.Topology.compactContainedInFiniteSubcomplex S hS
  let labels : Set (Σ n, X.nonDegenerate n) := {b | b.2 ∈ B.cells b.1}
  have hlabels : labels.Finite := hB
  let stage (b : Σ n, X.nonDegenerate n) := (hcover b.1 b.2.val).choose
  let k := hlabels.toFinset.sup stage
  refine ⟨k, fun z hz ↦ ?_⟩
  obtain ⟨n, b, hzb⟩ := Set.mem_iUnion₂.mp (hSB hz)
  have hlabel : (⟨n, b.val⟩ : Σ n, X.nonDegenerate n) ∈ hlabels.toFinset :=
    hlabels.mem_toFinset.mpr b.property
  refine (mem_realizationSubcomplex_iff (A k) z).mpr ⟨n, b.val, ?_, hzb⟩
  exact hA (Finset.le_sup (f := stage) hlabel) _ ((hcover n b.val.val).choose_spec)

end CompactSupport

section IncreasingUnion

open scoped Topology.Homotopy
open P202Specs.Topology (cubeMap)

private def restrictedMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) : C(A, B) :=
  ⟨fun x ↦ ⟨f x, h x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def restrictCube {X : Type u} [TopologicalSpace X] {A : Set X} {x : A} {n : ℕ}
    (a : Ω^ (Fin n) X x.val) (ha : Set.range a ⊆ A) : Ω^ (Fin n) A x :=
  ⟨⟨fun t ↦ ⟨a t, ha (Set.mem_range_self _)⟩, a.val.continuous.subtype_mk _⟩,
    fun t ht ↦ Subtype.ext (a.property t ht)⟩

private def restrictPath {X : Type u} [TopologicalSpace X] {A : Set X} {x y : A}
    (p : Path x.val y.val) (hp : Set.range p ⊆ A) : Path x y where
  toFun t := ⟨p t, hp (Set.mem_range_self _)⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private lemma path_stage_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : ℕ → Set X) (B : ℕ → Set Y) (h : ∀ n, Set.MapsTo f (A n) (B n))
    (hs : ∀ (S : Set X) (T : Set Y), IsCompact S → IsCompact T →
      ∃ n, S ⊆ A n ∧ T ⊆ B n)
    (hw : ∀ n, Function.Bijective (piZeroMap (restrictedMap f (h n)))) :
    Function.Bijective (piZeroMap f) := by
  constructor
  · intro a b he
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨p⟩ : Joined (f x) (f y) := Quotient.exact he
    obtain ⟨n, hn, hm⟩ := hs ({x, y} : Set X) (Set.range p)
      ((isCompact_singleton : IsCompact {y}).insert x) (isCompact_range p.continuous)
    let x' : A n := ⟨x, hn (by simp)⟩
    let y' : A n := ⟨y, hn (by simp)⟩
    let fn := restrictedMap f (h n)
    have hp : Joined (fn x') (fn y') := ⟨restrictPath p hm⟩
    have he' : ZerothHomotopy.mk x' = ZerothHomotopy.mk y' := (hw n).injective (Quotient.sound hp)
    obtain ⟨p'⟩ : Joined x' y' := Quotient.exact he'
    exact Quotient.sound (show Joined x y from ⟨p'.map continuous_subtype_val⟩)
  · intro a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨n, _, hy⟩ := hs ∅ {y} isCompact_empty isCompact_singleton
    let y' : B n := ⟨y, hy (by simp)⟩
    obtain ⟨a, ha⟩ := (hw n).surjective (ZerothHomotopy.mk y')
    obtain ⟨x', rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨p⟩ : Joined (restrictedMap f (h n) x') y' := Quotient.exact ha
    exact ⟨ZerothHomotopy.mk x'.val,
      Quotient.sound (show Joined (f x'.val) y from ⟨p.map continuous_subtype_val⟩)⟩

private lemma cube_stage_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : ℕ → Set X) (B : ℕ → Set Y) (h : ∀ n, Set.MapsTo f (A n) (B n))
    (hs : ∀ (S : Set X) (T : Set Y), IsCompact S → IsCompact T →
      ∃ n, S ⊆ A n ∧ T ⊆ B n)
    (hw : ∀ n, IsWeakEquivalence (restrictedMap f (h n))) (d : ℕ) (x : X) :
    Function.Bijective (piSuccMap d (⟨f, rfl⟩ : BasedMap x (f x))) := by
  constructor
  · intro a b he
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    let F : BasedMap x (f x) := ⟨f, rfl⟩
    obtain ⟨H⟩ : GenLoop.Homotopic (cubeMap F a) (cubeMap F b) := Quotient.exact he
    obtain ⟨n, hS, hT⟩ := hs (insert x (Set.range a ∪ Set.range b))
      (Set.range H.toContinuousMap)
      (((isCompact_range a.val.continuous).union (isCompact_range b.val.continuous)).insert x)
      (isCompact_range H.continuous)
    let x' : A n := ⟨x, hS (Set.mem_insert _ _)⟩
    let a' := restrictCube (x := x') a (fun _ hz ↦ hS (Set.mem_insert_of_mem _ (Or.inl hz)))
    let b' := restrictCube (x := x') b (fun _ hz ↦ hS (Set.mem_insert_of_mem _ (Or.inr hz)))
    let f' := restrictedMap f (h n)
    let F' : BasedMap x' (f' x') := ⟨f', rfl⟩
    have hh : GenLoop.Homotopic (cubeMap F' a') (cubeMap F' b') := by
      refine ⟨{ toFun := fun p ↦ ⟨H p, hT (Set.mem_range_self _)⟩
                continuous_toFun := H.continuous.subtype_mk _
                map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · intro t
        exact Subtype.ext (H.map_zero_left t)
      · intro t
        exact Subtype.ext (H.map_one_left t)
      · intro s t ht
        exact Subtype.ext (H.prop s t ht)
    have e' : (⟦a'⟧ : PiSucc d x') = ⟦b'⟧ :=
      ((hw n).2 d x').injective (Quotient.sound hh)
    obtain ⟨K⟩ : GenLoop.Homotopic a' b' := Quotient.exact e'
    exact Quotient.sound (show GenLoop.Homotopic a b from
      ⟨K.compContinuousMap ⟨Subtype.val, continuous_subtype_val⟩⟩)
  · intro b
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    obtain ⟨n, hx, hb⟩ := hs {x} (Set.range b) isCompact_singleton
      (isCompact_range b.val.continuous)
    let x' : A n := ⟨x, hx (by simp)⟩
    let f' := restrictedMap f (h n)
    let F' : BasedMap x' (f' x') := ⟨f', rfl⟩
    let b' := restrictCube (x := f' x') b hb
    obtain ⟨a', ha'⟩ := ((hw n).2 d x').surjective ⟦b'⟧
    obtain ⟨a', rfl⟩ := Quotient.exists_rep a'
    obtain ⟨K⟩ : GenLoop.Homotopic (cubeMap F' a') b' := Quotient.exact ha'
    let p : BasedMap x' x := ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩
    refine ⟨⟦cubeMap p a'⟧, Quotient.sound ?_⟩
    exact ⟨K.compContinuousMap ⟨Subtype.val, continuous_subtype_val⟩⟩

/-- Weak equivalences on the restrictions to compatible subspaces give a weak equivalence
when each pair of compact subsets lies in a common stage. -/
private theorem weakEquivalenceOfCompactStages {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : ℕ → Set X) (B : ℕ → Set Y) (h : ∀ n, Set.MapsTo f (A n) (B n))
    (hs : ∀ (S : Set X) (T : Set Y), IsCompact S → IsCompact T →
      ∃ n, S ⊆ A n ∧ T ⊆ B n)
    (hw : ∀ n, IsWeakEquivalence (restrictedMap f (h n))) : IsWeakEquivalence f :=
  ⟨path_stage_map f A B h hs (fun n ↦ (hw n).1), cube_stage_map f A B h hs hw⟩

/-- A map of simplicial sets is a weak equivalence on realization if it is a weak
equivalence on each stage of compatible exhaustive subcomplex filtrations. -/
theorem realizationWeakEquivalenceOfStages {X Y : SSet.{u}} (f : X ⟶ Y)
    (A : ℕ → X.Subcomplex) (B : ℕ → Y.Subcomplex) (hA : Monotone A) (hB : Monotone B)
    (hAc : ∀ (n : ℕ) (x : X _⦋n⦌), ∃ k, x ∈ (A k).obj _)
    (hBc : ∀ (n : ℕ) (y : Y _⦋n⦌), ∃ k, y ∈ (B k).obj _)
    (g : ∀ n, (A n : SSet.{u}) ⟶ (B n : SSet.{u}))
    (hg : ∀ n, (A n).ι ≫ f = g n ≫ (B n).ι)
    (hw : ∀ n, IsWeakEquivalence (realization.map (g n)).hom) :
    IsWeakEquivalence (realization.map f).hom := by
  let S (n : ℕ) := Set.range (realization.map (A n).ι)
  let T (n : ℕ) := Set.range (realization.map (B n).ι)
  have w (n) (x : realization.obj (A n)) :
      realization.map f (realization.map (A n).ι x) =
        realization.map (B n).ι (realization.map (g n) x) := by
    simpa only [CategoryTheory.Functor.map_comp, TopCat.comp_app] using
      CategoryTheory.congr_fun (congrArg realization.map (hg n)) x
  have h (n) : Set.MapsTo (realization.map f).hom (S n) (T n) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨realization.map (g n) x, (w n x).symm⟩
  apply weakEquivalenceOfCompactStages _ S T h
  · intro U V hU hV
    obtain ⟨m, hm⟩ := compactSubsetOfRealization_in_stage A hA hAc U hU
    obtain ⟨n, hn⟩ := compactSubsetOfRealization_in_stage B hB hBc V hV
    refine ⟨max m n, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, rfl⟩ := hm hx
      refine ⟨realization.map (SSet.Subcomplex.homOfLE (hA (le_max_left m n))) a, ?_⟩
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
    · intro y hy
      obtain ⟨b, rfl⟩ := hn hy
      refine ⟨realization.map (SSet.Subcomplex.homOfLE (hB (le_max_right m n))) b, ?_⟩
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
  · intro n
    let eS : realization.obj (A n) ≃ₜ S n :=
      (realizationSubcomplexClosedEmbedding (A n)).isEmbedding.toHomeomorph
    let eT : realization.obj (B n) ≃ₜ T n :=
      (realizationSubcomplexClosedEmbedding (B n)).isEmbedding.toHomeomorph
    have he : restrictedMap (realization.map f).hom (h n) =
        (eT : C(realization.obj (B n), T n)).comp
          ((realization.map (g n)).hom.comp (eS.symm : C(S n, realization.obj (A n)))) := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      have hs : realization.map (A n).ι (eS.symm z) = z.val :=
        congrArg Subtype.val (eS.apply_symm_apply z)
      change realization.map f z.val = realization.map (B n).ι (realization.map (g n) (eS.symm z))
      rw [← hs]
      exact w n (eS.symm z)
    rw [he]
    apply (whiteheadCompatibility _).mpr
    exact P202.Topology.weakHomotopyEquivalence_comp _ _
      (P202.Topology.weakHomotopyEquivalence_comp _ _
        (P202.Topology.homeomorph_weakHomotopyEquivalence eS.symm)
        ((whiteheadCompatibility _).mp (hw n)))
      (P202.Topology.homeomorph_weakHomotopyEquivalence eT)

end IncreasingUnion

/-- Ordinary product with a compact Hausdorff factor preserves compact generation.
This applies to every simplex factor in the outer realization coend. -/
private theorem compactlyGenerated_prod_of_compact {X K : Type u}
    [TopologicalSpace X] [TopologicalSpace K] [CompactlyGeneratedSpace X]
    [CompactSpace K] [T2Space K] : CompactlyGeneratedSpace (X × K) := by
  apply compactlyGeneratedSpace_of_continuous_maps
  intro Y _ f hf
  let F (x : X) : C(K, Y) :=
    ⟨fun k ↦ f (x, k), hf K (fun k ↦ (x, k)) (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := by
    apply continuous_from_compactlyGeneratedSpace
    intro L _ _ _ g hg
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hf (L × K) (fun p ↦ (g p.1, p.2)) ((hg.comp continuous_fst).prodMk continuous_snd)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩

/-- The products in the outer realization are already compactly generated. -/
theorem iteratedChartProductCompactlyGenerated (X : BisimplicialSet.{u}) (n : SimplexCategory) :
    CompactlyGeneratedSpace (realization.obj (row X n) × SimplexCategory.toTop.{u}.obj n) := by
  let := compactlyGeneratedRealization (row X n)
  let B := StdSimplex ℝ (Fin (n.len + 1))
  let : T2Space B := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let e : SimplexCategory.toTop.{u}.obj n ≃ₜ B := Homeomorph.ulift
  let : T2Space (SimplexCategory.toTop.{u}.obj n) := e.isEmbedding.t2Space
  let : CompactSpace (SimplexCategory.toTop.{u}.obj n) := e.symm.compactSpace
  exact compactlyGenerated_prod_of_compact

private theorem weakEquivalence_of_homotopyInverse {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : P202Specs.Topology.HasHomotopyInverse f) : IsWeakEquivalence f := by
  obtain ⟨g, hgf, hfg⟩ := hf
  have h₀ : P202Specs.Topology.IsWeakHomotopyEquivalence (ContinuousMap.id X) :=
    P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl X)
  have h₁ : P202Specs.Topology.IsWeakHomotopyEquivalence (ContinuousMap.id Y) :=
    P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl Y)
  have hgf' := P202.Topology.weakHomotopyEquivalence_of_homotopic hgf.symm h₀
  have hfg' := P202.Topology.weakHomotopyEquivalence_of_homotopic hfg.symm h₁
  apply (whiteheadCompatibility f).mpr
  refine ⟨⟨?_, ?_⟩, fun d x ↦ ?_⟩
  · exact (by
      simpa only [P202.Topology.componentMap_comp] using hgf'.1.injective :
      Function.Injective (P202Specs.Topology.componentMap g ∘ P202Specs.Topology.componentMap f)
      ).of_comp
  · exact (by
      simpa only [P202.Topology.componentMap_comp] using hfg'.1.surjective :
      Function.Surjective (P202Specs.Topology.componentMap f ∘ P202Specs.Topology.componentMap g)
      ).of_comp
  · let f' : BasedMap x (f x) := ⟨f, rfl⟩
    let g' : BasedMap (f x) (g (f x)) := ⟨g, rfl⟩
    let f'' : BasedMap (g (f x)) (f (g (f x))) := ⟨f, rfl⟩
    open P202Specs.Topology in
    have A : Function.Bijective (higherInduced d g' ∘ higherInduced d f') := by
      have hg' : Function.Bijective (higherInduced d (g'.comp f')) := hgf'.2 d x
      rwa [P202.Topology.higherInduced_comp, MonoidHom.coe_comp] at hg'
    open P202Specs.Topology in
    have B : Function.Bijective (higherInduced d f'' ∘ higherInduced d g') := by
      have hf' : Function.Bijective (higherInduced d (f''.comp g')) := hfg'.2 d (f x)
      rwa [P202.Topology.higherInduced_comp, MonoidHom.coe_comp] at hf'
    exact ⟨A.injective.of_comp, A.surjective.of_comp_left B.injective.of_comp⟩

private def compactProductMap {A B D E : TopCat.{u}} (f : C(A, D)) (g : C(B, E)) :
    C(compactlyGeneratedProduct A B, compactlyGeneratedProduct D E) := by
  let P := compactlyGeneratedProduct A B
  have hi : Continuous (X := P) (Y := TopCat.of (A × B)) (id : P → A × B) :=
    (kificationContinuity P (TopCat.of (A × B)) id).mp continuous_id
  exact ⟨fun x ↦ (f x.1, g x.2),
    (compactlyGeneratedProductContinuity P D E _).mpr
      ⟨f.continuous.comp (continuous_fst.comp hi), g.continuous.comp (continuous_snd.comp hi)⟩⟩

private def compactProductHomotopy {A B D E : TopCat.{u}} {f₀ f₁ : C(A, D)}
    {g₀ g₁ : C(B, E)} (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) :
    (compactProductMap f₀ g₀).Homotopy (compactProductMap f₁ g₁) := by
  let P := compactlyGeneratedProduct A B
  let Q := TopCat.of (unitInterval × P)
  let : CompactlyGeneratedSpace (P × ULift.{u} unitInterval) :=
    compactlyGenerated_prod_of_compact
  let e : Q ≃ₜ (P × ULift.{u} unitInterval) :=
    (Homeomorph.prodComm unitInterval P).trans
      ((Homeomorph.refl P).prodCongr Homeomorph.ulift.symm)
  let : CompactlyGeneratedSpace Q :=
    uCompactlyGeneratedSpace_of_coinduced e.symm.continuous e.symm.isQuotientMap.eq_coinduced
  have hi : Continuous (X := P) (Y := TopCat.of (A × B)) (id : P → A × B) :=
    (kificationContinuity P (TopCat.of (A × B)) id).mp continuous_id
  refine { toFun := fun p ↦ (F (p.1, p.2.1), G (p.1, p.2.2))
           continuous_toFun := (compactlyGeneratedProductContinuity Q D E _).mpr ?_
           map_zero_left := fun p ↦ Prod.ext (F.map_zero_left _) (G.map_zero_left _)
           map_one_left := fun p ↦ Prod.ext (F.map_one_left _) (G.map_one_left _) }
  exact ⟨F.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (hi.comp continuous_snd))),
    G.continuous.comp (continuous_fst.prodMk
      (continuous_snd.comp (hi.comp continuous_snd)))⟩

/-- The product of two realized weak equivalences is a weak equivalence on the
realization of the simplicial product. -/
theorem realizationWeakEquivalenceOfProduct {A B D E : SSet.{u}} (f : A ⟶ D) (g : B ⟶ E)
    (hf : IsWeakEquivalence (realization.map f).hom)
    (hg : IsWeakEquivalence (realization.map g).hom) :
    IsWeakEquivalence (realization.map (f ⊗ₘ g)).hom := by
  obtain ⟨i, hi, hi'⟩ := realizationWhitehead (realization.map f).hom hf
  obtain ⟨j, hj, hj'⟩ := realizationWhitehead (realization.map g).hom hg
  let k := compactProductMap (realization.map f).hom (realization.map g).hom
  let ki := compactProductMap i j
  have wk : IsWeakEquivalence k := by
    apply weakEquivalence_of_homotopyInverse
    obtain ⟨Fi⟩ := hi
    obtain ⟨Gj⟩ := hj
    obtain ⟨Fi'⟩ := hi'
    obtain ⟨Gj'⟩ := hj'
    exact ⟨ki, ⟨compactProductHomotopy Fi Gj⟩, ⟨compactProductHomotopy Fi' Gj'⟩⟩
  obtain ⟨s, hs⟩ := realizationProduct A B
  obtain ⟨t, ht⟩ := realizationProduct D E
  have H : (realization.map (f ⊗ₘ g)).hom =
      t.inv.hom.comp (k.comp s.hom.hom) := by
    apply ContinuousMap.ext
    intro x
    apply (TopCat.homeoOfIso t).injective
    change t.hom (realization.map (f ⊗ₘ g) x) = t.hom (t.inv (k (s.hom x)))
    rw [t.inv_hom_id_apply, ht, hs]
    apply Prod.ext
    · change realization.map (fst D E) (realization.map (f ⊗ₘ g) x) =
        realization.map f (realization.map (fst A B) x)
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, tensorHom_fst,
        CategoryTheory.Functor.map_comp, TopCat.comp_app]
    · change realization.map (snd D E) (realization.map (f ⊗ₘ g) x) =
        realization.map g (realization.map (snd A B) x)
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, tensorHom_snd,
        CategoryTheory.Functor.map_comp, TopCat.comp_app]
  rw [H]
  apply (whiteheadCompatibility _).mpr
  exact P202.Topology.weakHomotopyEquivalence_comp _ _
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      (P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso s))
      ((whiteheadCompatibility _).mp wk))
    (P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso t.symm))

section MappingCylinder

def topologicalCylinderEnd (A : TopCat.{u}) (t : unitInterval) :
    A ⟶ TopCat.of (A × unitInterval) :=
  TopCat.ofHom ⟨fun a ↦ (a, t), continuous_id.prodMk continuous_const⟩

/-- For a realized simplicial monomorphism, its mapping-cylinder projection
is a homotopy equivalence under the realized domain, included at the free end. -/
theorem realizationMonoCylinderCollapse {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {M : TopCat.{u}} {c : TopCat.of (realization.obj A × unitInterval) ⟶ M}
    {j : realization.obj B ⟶ M}
    (Q : IsPushout (topologicalCylinderEnd (realization.obj A) 0) (realization.map i) c j) :
    let a := realization.map i
    let e := topologicalCylinderEnd (realization.obj A) 1 ≫ c
    ∃ (r : M ⟶ realization.obj B) (s : realization.obj B ⟶ M),
      e ≫ r = a ∧ a ≫ s = e ∧
      (∀ x t, r (c (x, t)) = a x) ∧ (∀ y, r (j y) = y) ∧
      (∃ H : (ContinuousMap.id M).Homotopy (r ≫ s).hom,
        ∀ t x, H (t, e x) = e x) ∧
      (∃ K : (ContinuousMap.id (realization.obj B)).Homotopy (s ≫ r).hom,
        ∀ t x, K (t, a x) = a x) := by
  dsimp only
  let X := realization.obj A
  let Y := realization.obj B
  let a : X ⟶ Y := realization.map i
  let e : X ⟶ M := topologicalCylinderEnd X 1 ≫ c
  have h0 (x : X) : c (x, 0) = j (a x) := CategoryTheory.congr_fun Q.w x
  let r : M ⟶ Y := Q.desc (TopCat.ofHom (a.hom.comp ContinuousMap.fst)) (𝟙 Y) (by
    ext x : 1
    rfl)
  have hr (x : X) (t : unitInterval) : r (c (x, t)) = a x :=
    CategoryTheory.congr_fun (Q.inl_desc _ _ _) (x, t)
  have hrj (y : Y) : r (j y) = y := CategoryTheory.congr_fun (Q.inr_desc _ _ _) y
  let slide : (j.hom.comp a.hom).Homotopy e.hom :=
    { toFun := fun p ↦ c (p.2, p.1)
      continuous_toFun := c.hom.continuous.comp continuous_swap
      map_zero_left := h0
      map_one_left := fun _ ↦ rfl }
  obtain ⟨s', K, hK⟩ := realizationMonoHomotopyExtension i M j.hom e.hom slide
  let s : Y ⟶ M := TopCat.ofHom s'
  have hK' (t : unitInterval) (x : X) : K (t, a x) = c (x, t) := hK t x
  have hs (x : X) : s (a x) = e x := (K.map_one_left _).symm.trans (hK' 1 x)
  let L : C((X × unitInterval) × unitInterval, M) :=
    ⟨fun p ↦ c (p.1.1, p.1.2 ⊔ p.2),
      c.hom.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).sup continuous_snd))⟩
  let R : C(Y × unitInterval, M) := ⟨fun p ↦ K (p.2, p.1), K.continuous.comp continuous_swap⟩
  have w (x : X) (t : unitInterval) : L (topologicalCylinderEnd X 0 x, t) = R (a x, t) := by
    change c (x, (0 : unitInterval) ⊔ t) = K (t, a x)
    rw [hK', show (0 : unitInterval) = ⊥ from rfl, bot_sup_eq]
  let N := pushoutParameterizedMap Q L R w
  let Nt (t : unitInterval) : M ⟶ M :=
    TopCat.ofHom (N.comp (ContinuousMap.prodMk (ContinuousMap.id _) (ContinuousMap.const _ t)))
  have N₀ : Nt 0 = 𝟙 _ := by
    apply Q.hom_ext
    · ext p : 1
      change N (c p, 0) = c p
      rw [show N (c p, 0) = L (p, 0) from pushoutParameterizedMap_inl Q L R w p 0]
      change c (p.1, p.2 ⊔ 0) = c p
      rw [show (0 : unitInterval) = ⊥ from rfl, sup_bot_eq]
    · ext y : 1
      change N (j y, 0) = j y
      exact (pushoutParameterizedMap_inr Q L R w y 0).trans (K.map_zero_left y)
  have N₁ : Nt 1 = r ≫ s := by
    apply Q.hom_ext
    · ext p : 1
      change N (c p, 1) = s (r (c p))
      rw [show N (c p, 1) = L (p, 1) from pushoutParameterizedMap_inl Q L R w p 1]
      obtain ⟨x, t⟩ := p
      change c (x, t ⊔ 1) = s (r (c (x, t)))
      rw [hr, hs, show (1 : unitInterval) = ⊤ from rfl, sup_top_eq]
      rfl
    · ext y : 1
      change N (j y, 1) = s (r (j y))
      rw [hrj]
      exact (pushoutParameterizedMap_inr Q L R w y 1).trans (K.map_one_left y)
  let H : (ContinuousMap.id M).Homotopy (r ≫ s).hom :=
    { toFun := fun p ↦ N (p.2, p.1)
      continuous_toFun := N.continuous.comp continuous_swap
      map_zero_left := fun m ↦ CategoryTheory.congr_fun N₀ m
      map_one_left := fun m ↦ CategoryTheory.congr_fun N₁ m }
  let J : (ContinuousMap.id Y).Homotopy (s ≫ r).hom :=
    { toFun := fun p ↦ r (K p)
      continuous_toFun := r.hom.continuous.comp K.continuous
      map_zero_left := fun y ↦ (congrArg r (K.map_zero_left y)).trans (hrj y)
      map_one_left := fun y ↦ congrArg r (K.map_one_left y) }
  refine ⟨r, s, ?_, ?_, hr, hrj, ⟨H, ?_⟩, ⟨J, ?_⟩⟩
  · ext x : 1
    exact hr x 1
  · ext x : 1
    exact hs x
  · intro t x
    change N (c (x, 1), t) = c (x, 1)
    rw [show N (c (x, 1), t) = L ((x, 1), t) from pushoutParameterizedMap_inl Q L R w (x, 1) t]
    change c (x, (1 : unitInterval) ⊔ t) = c (x, 1)
    rw [show (1 : unitInterval) = ⊤ from rfl, top_sup_eq]
  · intro t x
    change r (K (t, a x)) = a x
    rw [hK', hr]

private def pushoutHomotopy {A B C P T : TopCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P} (Q : IsPushout f g i j)
    {d₀ d₁ : P ⟶ T}
    (L : (i ≫ d₀).hom.Homotopy (i ≫ d₁).hom)
    (R : (j ≫ d₀).hom.Homotopy (j ≫ d₁).hom)
    (hw : ∀ (t : unitInterval) (a : A), L (t, f a) = R (t, g a)) :
    d₀.hom.Homotopy d₁.hom := by
  let L' : C(B × unitInterval, T) := ⟨fun p ↦ L (p.2, p.1), L.continuous.comp continuous_swap⟩
  let R' : C(C × unitInterval, T) := ⟨fun p ↦ R (p.2, p.1), R.continuous.comp continuous_swap⟩
  let N := pushoutParameterizedMap Q L' R' (fun a t ↦ hw t a)
  let Nt (t : unitInterval) : P ⟶ T :=
    TopCat.ofHom (N.comp (ContinuousMap.prodMk (ContinuousMap.id _) (ContinuousMap.const _ t)))
  have N₀ : Nt 0 = d₀ := Q.hom_ext
    (by ext x : 1
        exact (pushoutParameterizedMap_inl Q L' R' (fun a t ↦ hw t a) x 0).trans (L.map_zero_left x))
    (by ext x : 1
        exact (pushoutParameterizedMap_inr Q L' R' (fun a t ↦ hw t a) x 0).trans (R.map_zero_left x))
  have N₁ : Nt 1 = d₁ := Q.hom_ext
    (by ext x : 1
        exact (pushoutParameterizedMap_inl Q L' R' (fun a t ↦ hw t a) x 1).trans (L.map_one_left x))
    (by ext x : 1
        exact (pushoutParameterizedMap_inr Q L' R' (fun a t ↦ hw t a) x 1).trans (R.map_one_left x))
  exact { toFun := fun p ↦ N (p.2, p.1)
          continuous_toFun := N.continuous.comp continuous_swap
          map_zero_left := fun x ↦ CategoryTheory.congr_fun N₀ x
          map_one_left := fun x ↦ CategoryTheory.congr_fun N₁ x }

private theorem pushoutOfPairHomotopyEquiv {A M B C P P' : TopCat.{u}}
    {a : A ⟶ B} {e : A ⟶ M} {b : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}
    {i' : M ⟶ P'} {j' : C ⟶ P'} (Q : IsPushout a b i j) (Q' : IsPushout e b i' j')
    (r : M ⟶ B) (s : B ⟶ M) (hr : e ≫ r = a) (hs : a ≫ s = e)
    (H : (ContinuousMap.id M).Homotopy (r ≫ s).hom)
    (K : (ContinuousMap.id B).Homotopy (s ≫ r).hom)
    (hH : ∀ t x, H (t, e x) = e x) (hK : ∀ t x, K (t, a x) = a x) :
    P202Specs.Topology.HasHomotopyInverse
      (Q'.desc (r ≫ i) j (by rw [← Category.assoc, hr, Q.w])).hom := by
  let f := Q'.desc (r ≫ i) j (by rw [← Category.assoc, hr, Q.w])
  let g := Q.desc (s ≫ i') j' (by rw [← Category.assoc, hs, Q'.w])
  have hfi : i' ≫ f = r ≫ i := Q'.inl_desc _ _ _
  have hfj : j' ≫ f = j := Q'.inr_desc _ _ _
  have hgi : i ≫ g = s ≫ i' := Q.inl_desc _ _ _
  have hgj : j ≫ g = j' := Q.inr_desc _ _ _
  refine ⟨g.hom, ?_, ?_⟩
  · have hL : ((r ≫ s) ≫ i').hom = (i' ≫ f ≫ g).hom := by
      simp only [Category.assoc, reassoc_of% hfi, hgi]
    have hR : j'.hom = (j' ≫ f ≫ g).hom := by rw [← Category.assoc, hfj, hgj]
    let L : (i' ≫ 𝟙 _).hom.Homotopy (i' ≫ f ≫ g).hom :=
      ((ContinuousMap.Homotopy.refl i'.hom).comp H).cast
        (by rw [Category.comp_id, ContinuousMap.comp_id]) hL
    let R : (j' ≫ 𝟙 _).hom.Homotopy (j' ≫ f ≫ g).hom :=
      (ContinuousMap.Homotopy.refl j'.hom).cast (by rw [Category.comp_id]) hR
    have hh : ∀ (t : unitInterval) (x : A), L (t, e x) = R (t, b x) := by
      intro t x
      change i' (H (t, e x)) = j' (b x)
      rw [hH]
      exact CategoryTheory.congr_fun Q'.w x
    exact ⟨(pushoutHomotopy Q' L R hh).symm⟩
  · have hL : ((s ≫ r) ≫ i).hom = (i ≫ g ≫ f).hom := by
      simp only [Category.assoc, reassoc_of% hgi, hfi]
    have hR : j.hom = (j ≫ g ≫ f).hom := by rw [← Category.assoc, hgj, hfj]
    let L : (i ≫ 𝟙 _).hom.Homotopy (i ≫ g ≫ f).hom :=
      ((ContinuousMap.Homotopy.refl i.hom).comp K).cast
        (by rw [Category.comp_id, ContinuousMap.comp_id]) hL
    let R : (j ≫ 𝟙 _).hom.Homotopy (j ≫ g ≫ f).hom :=
      (ContinuousMap.Homotopy.refl j.hom).cast (by rw [Category.comp_id]) hR
    have hh : ∀ (t : unitInterval) (x : A), L (t, a x) = R (t, b x) := by
      intro t x
      change i (K (t, a x)) = j (b x)
      rw [hK]
      exact CategoryTheory.congr_fun Q.w x
    exact ⟨(pushoutHomotopy Q L R hh).symm⟩

/-- Collapsing the cylinder in the double mapping cylinder for a simplicial
span with a monomorphic left leg gives a homotopy equivalence to the ordinary
realized pushout. The right leg is arbitrary. -/
theorem realizationDoubleCylinderCollapse {A B C P : SSet.{u}} {a : A ⟶ B}
    [Mono a] {b : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P} (Q : IsPushout a b i j)
    {M D : TopCat.{u}}
    {c : TopCat.of (realization.obj A × unitInterval) ⟶ M} {k : realization.obj B ⟶ M}
    {l : M ⟶ D} {m : realization.obj C ⟶ D}
    (S : IsPushout (topologicalCylinderEnd (realization.obj A) 0) (realization.map a) c k)
    (T : IsPushout (topologicalCylinderEnd (realization.obj A) 1 ≫ c) (realization.map b) l m) :
    ∃ (r : M ⟶ realization.obj B),
      ∃ h : topologicalCylinderEnd (realization.obj A) 1 ≫ c ≫ r = realization.map a,
      (∀ x t, r (c (x, t)) = realization.map a x) ∧ (∀ y, r (k y) = y) ∧
      P202Specs.Topology.HasHomotopyInverse
        (T.desc (r ≫ realization.map i) (realization.map j)
          (by
            rw [← Category.assoc, Category.assoc (topologicalCylinderEnd _ 1) c r, h]
            exact (realization.map_isPushout Q).w)).hom := by
  obtain ⟨r, s, hr, hs, hc, hk, ⟨H, hH⟩, K, hK⟩ := realizationMonoCylinderCollapse a S
  exact ⟨r, by simpa only [Category.assoc] using hr, hc, hk,
    pushoutOfPairHomotopyEquiv (realization.map_isPushout Q) T r s hr hs H K hH hK⟩

end MappingCylinder

section Gluing

private abbrev Weak {X Y : SSet.{u}} (f : X ⟶ Y) :=
  IsWeakEquivalence (realization.map f).hom

private lemma weakTop_comp {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsWeakEquivalence f.hom) (hg : IsWeakEquivalence g.hom) :
    IsWeakEquivalence (f ≫ g).hom :=
  (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp _ _
    ((whiteheadCompatibility _).mp hf) ((whiteheadCompatibility _).mp hg))

private lemma weakTop_cancel_right {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsWeakEquivalence g.hom) (hfg : IsWeakEquivalence (f ≫ g).hom) :
    IsWeakEquivalence f.hom :=
  (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_of_comp _ _
    ((whiteheadCompatibility _).mp hg) ((whiteheadCompatibility _).mp hfg))

private lemma weakTop_iso {X Y : TopCat.{u}} (e : X ≅ Y) :
    IsWeakEquivalence e.hom.hom :=
  (whiteheadCompatibility _).mpr
    (P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso e))

private lemma weak_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Weak f) (hg : Weak g) : Weak (f ≫ g) := by
  dsimp only [Weak]
  rw [CategoryTheory.Functor.map_comp]
  exact weakTop_comp hf hg

private lemma weak_cancel_right {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : Weak g) (hfg : Weak (f ≫ g)) : Weak f := by
  dsimp only [Weak] at hfg
  rw [CategoryTheory.Functor.map_comp] at hfg
  exact weakTop_cancel_right hg hfg

private lemma weak_cancel_left {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Weak f) (hfg : Weak (f ≫ g)) : Weak g := by
  obtain ⟨r, hr, hs⟩ := realizationWhitehead (realization.map f).hom hf
  let q := TopCat.ofHom r
  let a := realization.map f
  let b := realization.map g
  have hqa : (q ≫ a).hom.Homotopic (ContinuousMap.id (realization.obj Y)) := hs
  have h : IsWeakEquivalence (q ≫ a).hom :=
    (whiteheadCompatibility _).mpr
      (P202.Topology.weakHomotopyEquivalence_of_homotopic hqa.symm
        ((whiteheadCompatibility _).mp (weakTop_iso (Iso.refl _))))
  have hq : IsWeakEquivalence q.hom := weakTop_cancel_right hf h
  have hw : IsWeakEquivalence (a ≫ b).hom := by
    simpa only [Weak, CategoryTheory.Functor.map_comp] using hfg
  have hhom : (q ≫ a ≫ b).hom.Homotopic b.hom := by
    obtain ⟨H⟩ := hqa
    exact ⟨((ContinuousMap.Homotopy.refl b.hom).comp H).cast rfl
      (ContinuousMap.comp_id _)⟩
  exact (whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_of_homotopic hhom
      ((whiteheadCompatibility _).mp (weakTop_comp hq hw)))

private lemma weak_iso {X Y : SSet.{u}} (e : X ≅ Y) : Weak e.hom :=
  weakTop_iso (realization.mapIso e)

private lemma weak_id (X : SSet.{u}) : Weak (𝟙 X) := weak_iso (Iso.refl X)

open private realizationMap_const intervalVertex_zero intervalVertex_one
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem exists_realizationCylinderIso (X : SSet.{u}) :
    ∃ e : realization.obj (X ⊗ Δ[1]) ≅ TopCat.of (realization.obj X × unitInterval),
      realization.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) ≫ e.hom =
        topologicalCylinderEnd (realization.obj X) 0 ∧
      realization.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) ≫ e.hom =
        topologicalCylinderEnd (realization.obj X) 1 ∧
      e.hom ≫ TopCat.ofHom ContinuousMap.fst = realization.map (fst X Δ[1]) := by
  obtain ⟨p, hp⟩ := realizationProduct X Δ[1]
  let U := realization.obj X
  let V := realization.obj (Δ[1] : SSet.{u})
  let T := TopCat.of (U × V)
  let eI : V ≃ₜ unitInterval :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).trans Homeomorph.ulift
  let : T2Space V := eI.isEmbedding.t2Space
  let : CompactSpace V := eI.symm.compactSpace
  let : CompactlyGeneratedSpace T := compactlyGenerated_prod_of_compact
  have hc : Continuous[(kification T).str, T.str] (id : T → T) :=
    (kificationContinuity (kification T) T id).mp
      (@continuous_id _ (kification T).str)
  have hd : Continuous[T.str, (kification T).str] (id : T → T) :=
    (kificationContinuity T T id).mpr (@continuous_id _ T.str)
  let c : kification T ⟶ T :=
    @TopCat.ofHom T T (kification T).str T.str
      (@ContinuousMap.mk T T (kification T).str T.str id hc)
  let d : T ⟶ kification T :=
    @TopCat.ofHom T T T.str (kification T).str
      (@ContinuousMap.mk T T T.str (kification T).str id hd)
  let eT : kification T ≅ T := ⟨c, d, by ext x : 1; rfl, by ext x : 1; rfl⟩
  let eP : T ≅ TopCat.of (U × unitInterval) :=
    TopCat.isoOfHomeo ((Homeomorph.refl U).prodCongr eI)
  let e : realization.obj (X ⊗ Δ[1]) ≅ TopCat.of (U × unitInterval) := p ≪≫ eT ≪≫ eP
  have he (z : realization.obj (X ⊗ Δ[1])) :
      e.hom z = (realization.map (fst X Δ[1]) z, eI (realization.map (snd X Δ[1]) z)) := by
    change Prod.map id eI (p.hom z) = _
    rw [hp]
    rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · ext x : 1
    change e.hom (realization.map SSet.ι₀ x) = (x, 0)
    rw [he]
    apply Prod.ext
    · rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, SSet.ι₀_fst]
      simp
    · change eI (realization.map (snd X Δ[1]) (realization.map SSet.ι₀ x)) = 0
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, SSet.ι₀_snd,
        realizationMap_const, intervalVertex_zero]
      exact congrArg ULift.down (SSet.stdSimplex.toTopObjIsoI.inv_hom_id_apply _)
  · ext x : 1
    change e.hom (realization.map SSet.ι₁ x) = (x, 1)
    rw [he]
    apply Prod.ext
    · rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, SSet.ι₁_fst]
      simp
    · change eI (realization.map (snd X Δ[1]) (realization.map SSet.ι₁ x)) = 1
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, SSet.ι₁_snd,
        realizationMap_const, intervalVertex_one]
      exact congrArg ULift.down (SSet.stdSimplex.toTopObjIsoI.inv_hom_id_apply _)
  · ext z : 1
    exact congrArg Prod.fst (he z)

private abbrev cylinder {X Y : SSet.{u}} (f : X ⟶ Y) :=
  pushout (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) f

private abbrev cylinderBody {X Y : SSet.{u}} (f : X ⟶ Y) : X ⊗ Δ[1] ⟶ cylinder f :=
  pushout.inl _ _

private abbrev cylinderTarget {X Y : SSet.{u}} (f : X ⟶ Y) : Y ⟶ cylinder f :=
  pushout.inr _ _

private abbrev cylinderSource {X Y : SSet.{u}} (f : X ⟶ Y) : X ⟶ cylinder f :=
  SSet.ι₀ ≫ cylinderBody f

private def cylinderProjection {X Y : SSet.{u}} (f : X ⟶ Y) : cylinder f ⟶ Y :=
  pushout.desc (fst X Δ[1] ≫ f) (𝟙 Y) (by simp)

@[reassoc (attr := simp)]
private lemma cylinderBody_projection {X Y : SSet.{u}} (f : X ⟶ Y) :
    cylinderBody f ≫ cylinderProjection f = fst X Δ[1] ≫ f :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
private lemma cylinderTarget_projection {X Y : SSet.{u}} (f : X ⟶ Y) :
    cylinderTarget f ≫ cylinderProjection f = 𝟙 Y :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
private lemma cylinderSource_projection {X Y : SSet.{u}} (f : X ⟶ Y) :
    cylinderSource f ≫ cylinderProjection f = f := by simp

private lemma cylinderSource_mono {X Y : SSet.{u}} (f : X ⟶ Y) : Mono (cylinderSource f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  obtain ⟨⟨k⟩, rfl⟩ := Opposite.op_surjective n
  let n := op ⦋k⦌
  let a : (X ⊗ Δ[1]).obj n ⟶ Option (X.obj n) :=
    ↾fun z ↦ if z.2 (0 : Fin (k + 1)) = 0 then some z.1 else none
  let b : Y.obj n ⟶ Option (X.obj n) := ↾fun _ ↦ none
  have h : (SSet.ι₁ : X ⟶ X ⊗ Δ[1]).app n ≫ a = f.app n ≫ b := by
    apply ConcreteCategory.hom_ext
    intro x
    change (if (1 : Fin 2) = 0 then some x else none) = none
    rfl
  let Q := (((evaluation _ _).obj n).map_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) f))
  let d := Q.desc a b h
  have hleft (p : (X ⊗ Δ[1]).obj n) :
      d ((cylinderBody f).app n p) = a p := CategoryTheory.congr_fun (Q.inl_desc a b h) p
  intro x y hxy
  have hh (z : X.obj n) : d ((cylinderSource f).app n z) = some z := by
    change d ((cylinderBody f).app n (SSet.ι₀.app n z)) = some z
    rw [hleft]
    change (if (0 : Fin 2) = 0 then some z else none) = some z
    rfl
  exact Option.some.inj ((hh x).symm.trans ((congrArg d hxy).trans (hh y)))

open P202.Topology.MappingCylinder in
private theorem topMappingCylinder_isPushout {X Y : TopCat.{u}} (f : X ⟶ Y) :
    IsPushout (topologicalCylinderEnd X 1) f
      (TopCat.ofHom (P202.Topology.MappingCylinder.cylinder f.hom)) (TopCat.ofHom (top f.hom)) := by
  refine IsPushout.of_isColimit'
    ⟨by ext x : 1; exact cylinder_one f.hom x⟩ ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦ TopCat.ofHom (descend f.hom s.inl.hom s.inr.hom
      (CategoryTheory.congr_fun s.condition))) ?_ ?_ ?_
  · intro s
    ext x : 1
    rfl
  · intro s
    ext y : 1
    rfl
  · intro s g h₁ h₂
    ext p : 1
    induction p using Quot.ind with
    | _ p =>
      cases p with
      | inl x => exact CategoryTheory.congr_fun h₁ x
      | inr y => exact CategoryTheory.congr_fun h₂ y

private theorem realizationCylinder_isPushout {X Y : SSet.{u}} (f : X ⟶ Y)
    {e : realization.obj (X ⊗ Δ[1]) ≅ TopCat.of (realization.obj X × unitInterval)}
    (he : realization.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) ≫ e.hom =
      topologicalCylinderEnd (realization.obj X) 1) :
    IsPushout (topologicalCylinderEnd (realization.obj X) 1) (realization.map f)
      (e.inv ≫ realization.map (cylinderBody f)) (realization.map (cylinderTarget f)) := by
  apply (realization.map_isPushout (IsPushout.of_hasPushout _ f)).of_iso
    (Iso.refl _) e (Iso.refl _) (Iso.refl _)
  · simpa using he
  · simp
  · simp
  · simp

private theorem cylinderProjection_weak {X Y : SSet.{u}} (f : X ⟶ Y) :
    Weak (cylinderProjection f) := by
  obtain ⟨e, he₀, he₁, hef⟩ := exists_realizationCylinderIso X
  let Q := realizationCylinder_isPushout f he₁
  let Q' := topMappingCylinder_isPushout (realization.map f)
  let E := Q.isoIsPushout _ _ Q'
  have hh : realization.map (cylinderProjection f) = E.hom ≫
      TopCat.ofHom (P202.Topology.MappingCylinder.retract (realization.map f).hom) := by
    apply Q.hom_ext
    · rw [Q.inl_isoIsPushout_hom_assoc]
      have hf : e.inv ≫ realization.map (fst X Δ[1]) = TopCat.ofHom ContinuousMap.fst := by
        rw [← hef, Iso.inv_hom_id_assoc]
      rw [Category.assoc, ← realization.map_comp (cylinderBody f) (cylinderProjection f),
        cylinderBody_projection, realization.map_comp, ← Category.assoc, hf]
      ext p : 1
      exact (P202.Topology.MappingCylinder.retract_cylinder _ p).symm
    · rw [Q.inr_isoIsPushout_hom_assoc, ← realization.map_comp, cylinderTarget_projection,
        CategoryTheory.Functor.map_id realization Y]
      ext y : 1
      exact (P202.Topology.MappingCylinder.retract_top (realization.map f).hom y).symm
  dsimp only [Weak]
  rw [hh]
  exact weakTop_comp (weakTop_iso E) ((whiteheadCompatibility _).mpr
    (P202.Topology.MappingCylinder.retract_weakHomotopyEquivalence (realization.map f).hom))

/-- Pushing out the free end of the mapping cylinder instead of the map
gives the same homotopy type when the other leg is monomorphic. -/
private theorem cylinderPushoutCollapse_weak
    {A B C P D : SSet.{u}} {a : A ⟶ B} [Mono a] {f : A ⟶ C}
    {i : B ⟶ P} {j : C ⟶ P} (Q : IsPushout a f i j)
    {i' : B ⟶ D} {j' : cylinder f ⟶ D} (Q' : IsPushout a (cylinderSource f) i' j') :
    Weak (Q'.desc i (cylinderProjection f ≫ j) (by rw [← Category.assoc, cylinderSource_projection, Q.w])) := by
  obtain ⟨e, he₀, he₁, hef⟩ := exists_realizationCylinderIso A
  let A' := realization.obj A
  let B' := realization.obj B
  let V := TopCat.of (A' × unitInterval)
  let i₀ := topologicalCylinderEnd A' 0
  let i₁ := topologicalCylinderEnd A' 1
  let b := realization.map a
  let c := e.inv ≫ realization.map (cylinderBody f)
  let t := realization.map (cylinderTarget f)
  let b' := realization.map i'
  let q := realization.map j'
  let S := IsPushout.of_hasPushout i₀ b
  have h : i₀ ≫ c = realization.map (cylinderSource f) := by
    change topologicalCylinderEnd A' 0 ≫ e.inv ≫ realization.map (cylinderBody f) = _
    rw [← he₀, Category.assoc, Iso.hom_inv_id_assoc, ← realization.map_comp]
  let N : pushout i₀ b ⟶ realization.obj D :=
    S.desc (c ≫ q) b' (by rw [← Category.assoc, h, ← (realization.map_isPushout Q').w])
  have hn₁ : pushout.inl i₀ b ≫ N = c ≫ q := S.inl_desc _ _ _
  have hn₂ : pushout.inr i₀ b ≫ N = b' := S.inr_desc _ _ _
  have H : IsPushout (pushout.inl i₀ b) c N q := by
    refine IsPushout.of_top ?_ hn₁ S.flip
    rw [h, hn₂]
    exact realization.map_isPushout Q'
  have T : IsPushout (i₁ ≫ pushout.inl i₀ b) (realization.map f) N (t ≫ q) :=
    (realizationCylinder_isPushout f he₁).paste_horiz H
  obtain ⟨r, hr, hrc, hrt, hweak⟩ := realizationDoubleCylinderCollapse Q S T
  let g := T.desc (r ≫ realization.map i) (realization.map j)
    (by rw [← Category.assoc, Category.assoc i₁, hr]; exact (realization.map_isPushout Q).w)
  have hg₁ : N ≫ g = r ≫ realization.map i := T.inl_desc _ _ _
  have hg₂ : (t ≫ q) ≫ g = realization.map j := T.inr_desc _ _ _
  have hg₃ : b' ≫ g = realization.map i := by
    rw [← hn₂, Category.assoc, hg₁, ← Category.assoc]
    have hri : pushout.inr i₀ b ≫ r = 𝟙 B' := by
      ext y : 1
      exact hrt y
    rw [hri, Category.id_comp]
  have hcg : q ≫ g = realization.map (cylinderProjection f) ≫ realization.map j := by
    apply (realizationCylinder_isPushout f he₁).hom_ext
    · change c ≫ (q ≫ g) = c ≫ _
      rw [← Category.assoc c q g, ← hn₁, Category.assoc, hg₁]
      have hπ : e.inv ≫ realization.map (fst A Δ[1]) = TopCat.ofHom ContinuousMap.fst := by
        rw [← hef, Iso.inv_hom_id_assoc]
      change _ = (e.inv ≫ realization.map (cylinderBody f)) ≫ _
      rw [Category.assoc e.inv, ← Category.assoc (realization.map (cylinderBody f)),
        ← realization.map_comp, cylinderBody_projection, realization.map_comp, Category.assoc,
        ← Category.assoc e.inv, hπ]
      ext p : 1
      exact (congrArg (realization.map i) (hrc p.1 p.2)).trans
        (CategoryTheory.congr_fun (realization.map_isPushout Q).w p.1)
    · change t ≫ (q ≫ g) = t ≫ _
      rw [← Category.assoc t q g, hg₂, ← Category.assoc t]
      change _ = (realization.map (cylinderTarget f) ≫ realization.map (cylinderProjection f)) ≫ _
      rw [← realization.map_comp, cylinderTarget_projection, realization.map_id, Category.id_comp]
  have heq : realization.map
      (Q'.desc i (cylinderProjection f ≫ j) (by rw [← Category.assoc, cylinderSource_projection, Q.w])) = g := by
    apply (realization.map_isPushout Q').hom_ext
    · rw [← realization.map_comp, Q'.inl_desc]
      exact hg₃.symm
    · rw [← realization.map_comp, Q'.inr_desc, realization.map_comp]
      exact hcg.symm
  dsimp only [Weak]
  rw [heq]
  exact weakEquivalence_of_homotopyInverse _ hweak

/-- Cobase change of a realized weak equivalence along a simplicial monomorphism. -/
theorem realizationWeakEquivalenceAlongMono
    {A B C P : SSet.{u}} {a : A ⟶ B} [Mono a] {f : A ⟶ C}
    {i : B ⟶ P} {j : C ⟶ P} (Q : IsPushout a f i j)
    (hf : IsWeakEquivalence (realization.map f).hom) :
    IsWeakEquivalence (realization.map i).hom := by
  let Q' := IsPushout.of_hasPushout a (cylinderSource f)
  have : Mono (cylinderSource f) := cylinderSource_mono f
  have hb : Weak (cylinderSource f) :=
    weak_cancel_right (cylinderProjection_weak f) (by rwa [cylinderSource_projection])
  have hi := realizationWeakEquivalenceOfPushoutMono Q'.flip hb
  have hq := cylinderPushoutCollapse_weak Q Q'
  have hh := weak_comp hi hq
  rwa [Q'.inl_desc] at hh

/-- A map of pushouts with monomorphisms on both arms is a weak equivalence
if it is a weak equivalence on all three objects of the span. -/
private theorem pushoutGluing_bothMono
    {A B C P A' B' C' P' : SSet.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}
    {a' : A' ⟶ B'} {b' : A' ⟶ C'} {i' : B' ⟶ P'} {j' : C' ⟶ P'}
    [Mono a] [Mono b] [Mono a'] (Q : IsPushout a b i j) (Q' : IsPushout a' b' i' j')
    (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (δ : P ⟶ P')
    (ha : a ≫ β = α ≫ a') (hb : b ≫ γ = α ≫ b')
    (hi : i ≫ δ = β ≫ i') (hj : j ≫ δ = γ ≫ j')
    (hα : Weak α) (hβ : Weak β) (hγ : Weak γ) : Weak δ := by
  let QA := IsPushout.of_hasPushout a α
  let QB := IsPushout.of_hasPushout b α
  let ba := pushout.inl a α
  let ca := pushout.inl b α
  let aa := pushout.inr a α
  let ab := pushout.inr b α
  let p := pushout.inl (a ≫ i) α
  let q := pushout.inr (a ≫ i) α
  let QR := IsPushout.of_hasPushout (a ≫ i) α
  have hpa : a ≫ i ≫ p = α ≫ q := by
    rw [← Category.assoc]
    exact QR.w
  have hpb : b ≫ j ≫ p = α ≫ q := by rw [← Q.w_assoc, hpa]
  let l := QA.desc (i ≫ p) q hpa
  let r := QB.desc (j ≫ p) q hpb
  have hl₁ : ba ≫ l = i ≫ p := QA.inl_desc _ _ _
  have hr₁ : ca ≫ r = j ≫ p := QB.inl_desc _ _ _
  have hl₂ : aa ≫ l = q := QA.inr_desc _ _ _
  have hr₂ : ab ≫ r = q := QB.inr_desc _ _ _
  have QS : IsPushout i ba p l := by
    apply IsPushout.of_left _ hl₁.symm QA
    rw [hl₂]
    exact QR
  have QT : IsPushout aa ab l r := by
    apply IsPushout.flip
    apply IsPushout.of_top _ (hr₂.trans hl₂.symm) QB
    erw [← QA.w, hr₁]
    exact Q.flip.paste_vert QS
  let β₁ := QA.desc β a' ha
  let γ₁ := QB.desc γ b' hb
  have hba : ba ≫ β₁ = β := QA.inl_desc _ _ _
  have hca : ca ≫ γ₁ = γ := QB.inl_desc _ _ _
  have haa : aa ≫ β₁ = a' := QA.inr_desc _ _ _
  have hab : ab ≫ γ₁ = b' := QB.inr_desc _ _ _
  have wβ₁ : Weak β₁ :=
    weak_cancel_left (realizationWeakEquivalenceAlongMono QA hα) (hba.symm ▸ hβ)
  have wγ₁ : Weak γ₁ :=
    weak_cancel_left (realizationWeakEquivalenceAlongMono QB hα) (hca.symm ▸ hγ)
  have : Mono i := Adhesive.mono_of_isPushout_of_mono_right Q
  have wp : Weak p := realizationWeakEquivalenceAlongMono QR hα
  have : Mono ab := Adhesive.mono_of_isPushout_of_mono_left QB
  have : Mono l := Adhesive.mono_of_isPushout_of_mono_right QT
  let l' := pushout.inl a' ab
  let r' := pushout.inr a' ab
  let QU := IsPushout.of_hasPushout a' ab
  let s := QT.desc (β₁ ≫ l') r' (by rw [← Category.assoc, haa, QU.w])
  have hsl : l ≫ s = β₁ ≫ l' := QT.inl_desc _ _ _
  have hsr : r ≫ s = r' := QT.inr_desc _ _ _
  have Qs : IsPushout l β₁ s l' := by
    apply IsPushout.flip
    apply IsPushout.of_left _ hsl.symm QT
    rw [haa, hsr]
    exact QU
  have ws : Weak s := realizationWeakEquivalenceAlongMono Qs wβ₁
  have : Mono r' := Adhesive.mono_of_isPushout_of_mono_left QU
  let t := QU.desc i' (γ₁ ≫ j') (by rw [← Category.assoc, hab, Q'.w])
  have htl : l' ≫ t = i' := QU.inl_desc _ _ _
  have htr : r' ≫ t = γ₁ ≫ j' := QU.inr_desc _ _ _
  have Qt : IsPushout r' γ₁ t j' := by
    apply IsPushout.flip
    apply IsPushout.of_left _ htr.symm QU.flip
    rw [hab, htl]
    exact Q'.flip
  have wt : Weak t := realizationWeakEquivalenceAlongMono Qt wγ₁
  have he : δ = p ≫ s ≫ t := Q.hom_ext
    (by rw [hi, ← Category.assoc i, ← hl₁, Category.assoc, ← Category.assoc l,
      hsl, Category.assoc, htl, ← Category.assoc, hba])
    (by rw [hj, ← Category.assoc j, ← hr₁, Category.assoc, ← Category.assoc r,
      hsr, htr, ← Category.assoc, hca])
  rw [he]
  exact weak_comp wp (weak_comp ws wt)

private def cylinderMap {A C A' C' : SSet.{u}} {b : A ⟶ C} {b' : A' ⟶ C'}
    (α : A ⟶ A') (γ : C ⟶ C') (h : b ≫ γ = α ≫ b') : cylinder b ⟶ cylinder b' :=
  pushout.desc ((α ▷ Δ[1]) ≫ cylinderBody b') (γ ≫ cylinderTarget b') (by
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, pushout.condition,
      ← Category.assoc α, ← h, Category.assoc])

@[reassoc (attr := simp)]
private lemma cylinderBody_map {A C A' C' : SSet.{u}} {b : A ⟶ C} {b' : A' ⟶ C'}
    (α : A ⟶ A') (γ : C ⟶ C') (h : b ≫ γ = α ≫ b') :
    cylinderBody b ≫ cylinderMap α γ h = (α ▷ Δ[1]) ≫ cylinderBody b' :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
private lemma cylinderTarget_map {A C A' C' : SSet.{u}} {b : A ⟶ C} {b' : A' ⟶ C'}
    (α : A ⟶ A') (γ : C ⟶ C') (h : b ≫ γ = α ≫ b') :
    cylinderTarget b ≫ cylinderMap α γ h = γ ≫ cylinderTarget b' :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
private lemma cylinderSource_map {A C A' C' : SSet.{u}} {b : A ⟶ C} {b' : A' ⟶ C'}
    (α : A ⟶ A') (γ : C ⟶ C') (h : b ≫ γ = α ≫ b') :
    cylinderSource b ≫ cylinderMap α γ h = α ≫ cylinderSource b' := by
  rw [Category.assoc, cylinderBody_map, ← Category.assoc, SSet.ι₀_comp, Category.assoc]

@[reassoc (attr := simp)]
private lemma cylinderMap_projection {A C A' C' : SSet.{u}} {b : A ⟶ C} {b' : A' ⟶ C'}
    (α : A ⟶ A') (γ : C ⟶ C') (h : b ≫ γ = α ≫ b') :
    cylinderMap α γ h ≫ cylinderProjection b' = cylinderProjection b ≫ γ := by
  apply (IsPushout.of_hasPushout SSet.ι₁ b).hom_ext
  · change cylinderBody b ≫ cylinderMap α γ h ≫ cylinderProjection b' =
      cylinderBody b ≫ cylinderProjection b ≫ γ
    rw [← Category.assoc (cylinderBody b), cylinderBody_map, Category.assoc,
      cylinderBody_projection, ← Category.assoc (α ▷ Δ[1]), whiskerRight_fst]
    rw [Category.assoc, ← Category.assoc (cylinderBody b), cylinderBody_projection,
      Category.assoc, h]
  · change cylinderTarget b ≫ cylinderMap α γ h ≫ cylinderProjection b' =
      cylinderTarget b ≫ cylinderProjection b ≫ γ
    rw [← Category.assoc (cylinderTarget b), cylinderTarget_map, Category.assoc,
      cylinderTarget_projection, Category.comp_id, ← Category.assoc, cylinderTarget_projection,
      Category.id_comp]

/-- Compare two simplicial pushouts by comparing their three input objects.
Each span has one specified monomorphic leg. -/
theorem realizationWeakEquivalenceOfPushout
    {A B C P A' B' C' P' : SSet.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}
    {a' : A' ⟶ B'} {b' : A' ⟶ C'} {i' : B' ⟶ P'} {j' : C' ⟶ P'}
    [Mono a] [Mono a'] (Q : IsPushout a b i j) (Q' : IsPushout a' b' i' j')
    (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (δ : P ⟶ P')
    (ha : a ≫ β = α ≫ a') (hb : b ≫ γ = α ≫ b')
    (hi : i ≫ δ = β ≫ i') (hj : j ≫ δ = γ ≫ j')
    (hα : IsWeakEquivalence (realization.map α).hom)
    (hβ : IsWeakEquivalence (realization.map β).hom)
    (hγ : IsWeakEquivalence (realization.map γ).hom) : IsWeakEquivalence (realization.map δ).hom := by
  let S := IsPushout.of_hasPushout a (cylinderSource b)
  let T := IsPushout.of_hasPushout a' (cylinderSource b')
  let k := pushout.inl a (cylinderSource b)
  let l := pushout.inr a (cylinderSource b)
  let k' := pushout.inl a' (cylinderSource b')
  let l' := pushout.inr a' (cylinderSource b')
  let d := cylinderMap α γ hb
  have hd : cylinderSource b ≫ d = α ≫ cylinderSource b' := cylinderSource_map α γ hb
  let e := S.desc (β ≫ k') (d ≫ l') (by
    rw [← Category.assoc a, ha, ← Category.assoc (cylinderSource b), hd,
      Category.assoc, Category.assoc, show a' ≫ k' = cylinderSource b' ≫ l' from T.w])
  have hke : k ≫ e = β ≫ k' := S.inl_desc _ _ _
  have hle : l ≫ e = d ≫ l' := S.inr_desc _ _ _
  have wd : Weak d := weak_cancel_right (cylinderProjection_weak b') (by
    rw [cylinderMap_projection]
    exact weak_comp (cylinderProjection_weak b) hγ)
  have : Mono (cylinderSource b) := cylinderSource_mono b
  have we : Weak e := pushoutGluing_bothMono S T α β d e ha hd hke hle hα hβ wd
  let p := S.desc i (cylinderProjection b ≫ j) (by rw [← Category.assoc, cylinderSource_projection, Q.w])
  let p' := T.desc i' (cylinderProjection b' ≫ j') (by rw [← Category.assoc, cylinderSource_projection, Q'.w])
  have hkp : k ≫ p = i := S.inl_desc _ _ _
  have hlp : l ≫ p = cylinderProjection b ≫ j := S.inr_desc _ _ _
  have hkp' : k' ≫ p' = i' := T.inl_desc _ _ _
  have hlp' : l' ≫ p' = cylinderProjection b' ≫ j' := T.inr_desc _ _ _
  have w : p ≫ δ = e ≫ p' := S.hom_ext
    (by
      change k ≫ p ≫ δ = k ≫ e ≫ p'
      rw [← Category.assoc k p, hkp, hi, ← Category.assoc k e, hke,
        Category.assoc β, hkp'])
    (by
      change l ≫ p ≫ δ = l ≫ e ≫ p'
      rw [← Category.assoc l p, hlp, ← Category.assoc l e, hle, Category.assoc d,
        hlp', Category.assoc (cylinderProjection b), hj]
      exact (cylinderMap_projection_assoc α γ hb j').symm)
  exact weak_cancel_left (cylinderPushoutCollapse_weak Q S)
    (w.symm ▸ weak_comp we (cylinderPushoutCollapse_weak Q' T))

theorem realizationPushoutGluing : TopologyBisimplicialSpec.realizationPushoutGluing.{u} := by
  intro F G f hF hG hw
  exact realizationWeakEquivalenceOfPushout
    (IsPushout.of_isColimit_cocone (colimit.isColimit F))
    (IsPushout.of_isColimit_cocone (colimit.isColimit G))
    (f.app WalkingSpan.zero) (f.app WalkingSpan.left) (f.app WalkingSpan.right) (colim.map f)
    (f.naturality _) (f.naturality _) (colimit.ι_map _ _) (colimit.ι_map _ _)
    (hw _) (hw _) (hw _)

end Gluing

section Coproducts

private def sigmaContinuous {J : Type u} {X Y : J → TopCat.{u}}
    (f : ∀ j, C(X j, Y j)) : C((Σ j, X j), (Σ j, Y j)) :=
  ⟨fun x ↦ ⟨x.1, f x.1 x.2⟩,
    continuous_sigma (fun j ↦ continuous_sigmaMk.comp (f j).continuous)⟩

private def sigmaHomotopy {J : Type u} {X Y : J → TopCat.{u}}
    {f g : ∀ j, C(X j, Y j)} (H : ∀ j, (f j).Homotopy (g j)) :
    (sigmaContinuous f).Homotopy (sigmaContinuous g) where
  toFun p := ⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩
  continuous_toFun := by
    let E : unitInterval × (Σ j, X j) ≃ₜ Σ j, X j × unitInterval :=
      (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
    have h : Continuous (fun x : Σ j, X j × unitInterval ↦
        (⟨x.1, H x.1 (x.2.2, x.2.1)⟩ : Σ j, Y j)) := by
      apply continuous_sigma
      intro j
      have hj : Continuous (@Sigma.mk J (fun j ↦ (Y j : Type u)) j) :=
        @continuous_sigmaMk J (fun j ↦ (Y j : Type u)) _ j
      exact hj.comp ((H j).continuous.comp continuous_swap)
    exact h.comp E.continuous
  map_zero_left p := congrArg (Sigma.mk p.1) ((H p.1).map_zero_left p.2)
  map_one_left p := congrArg (Sigma.mk p.1) ((H p.1).map_one_left p.2)

private def realizationSigmaIso {J : Type u} (X : J → SSet.{u}) :
    realization.obj (∐ X) ≅ TopCat.of (Σ j, realization.obj (X j)) :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit realization X _ (coproductIsCoproduct X))
    (TopCat.sigmaCofanIsColimit _)

@[reassoc]
private lemma realizationSigmaIso_ι {J : Type u} (X : J → SSet.{u}) (j : J) :
    realization.map (Sigma.ι X j) ≫ (realizationSigmaIso X).hom =
      TopCat.sigmaι (fun j ↦ realization.obj (X j)) j :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit realization X _ (coproductIsCoproduct X))
    (TopCat.sigmaCofanIsColimit _) ⟨j⟩

/-- A coproduct of simplicial maps realizes to a weak equivalence if each summand does. -/
theorem realizationWeakEquivalenceOfCoproduct {J : Type u} {X Y : J → SSet.{u}}
    (f : ∀ j, X j ⟶ Y j) (hw : ∀ j, IsWeakEquivalence (realization.map (f j)).hom) :
    IsWeakEquivalence (realization.map (Limits.Sigma.map f)).hom := by
  let c (j : J) := (realization.map (f j)).hom
  have hInv (j : J) := realizationWhitehead (c j) (hw j)
  choose d hL hR using hInv
  let L j := (hL j).some
  let R j := (hR j).some
  let g : TopCat.of (Σ j, realization.obj (X j)) ⟶ TopCat.of (Σ j, realization.obj (Y j)) :=
    TopCat.ofHom (sigmaContinuous c)
  have hg : IsWeakEquivalence g.hom :=
    weakEquivalence_of_homotopyInverse _ ⟨sigmaContinuous d, ⟨sigmaHomotopy L⟩, ⟨sigmaHomotopy R⟩⟩
  have h : realization.map (Limits.Sigma.map f) ≫ (realizationSigmaIso Y).hom =
      (realizationSigmaIso X).hom ≫ g := by
    apply Cofan.IsColimit.hom_ext
      (isColimitCofanMkObjOfIsColimit realization X _ (coproductIsCoproduct X))
    intro j
    change realization.map (Sigma.ι X j) ≫ (realization.map (Limits.Sigma.map f) ≫ (realizationSigmaIso Y).hom) =
      realization.map (Sigma.ι X j) ≫ ((realizationSigmaIso X).hom ≫ g)
    rw [← Category.assoc (realization.map (Sigma.ι X j)), ← realization.map_comp,
      Limits.Sigma.ι_map, realization.map_comp, Category.assoc, realizationSigmaIso_ι,
      realizationSigmaIso_ι_assoc]
    rfl
  exact weakTop_cancel_right (weakTop_iso (realizationSigmaIso Y))
    (h.symm ▸ weakTop_comp (weakTop_iso (realizationSigmaIso X)) hg)

private def pullbackCofan {J : Type u} {U : J → SSet.{u}} {X S : SSet.{u}}
    (p : X ⟶ S) (a : (∐ U) ⟶ S) :
    Cofan (fun j ↦ pullback p (Sigma.ι U j ≫ a)) :=
  Cofan.mk (pullback p a) fun j ↦
    pullback.map p (Sigma.ι U j ≫ a) p a (𝟙 _) (Sigma.ι U j) (𝟙 _) (by simp) (by simp)

private def pullbackCofan_isColimit {J : Type u} {U : J → SSet.{u}} {X S : SSet.{u}}
    (p : X ⟶ S) (a : (∐ U) ⟶ S) : IsColimit (pullbackCofan p a) := by
  apply evaluationJointlyReflectsColimits
  intro n
  let e := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  let C := Cofan.mk ((pullback p a).obj n) (fun j ↦ (pullbackCofan p a).inj j |>.app n)
  have hC : IsColimit C := by
    apply Nonempty.some
    apply (Cofan.nonempty_isColimit_iff_bijective_fromSigma C).mpr
    let Uc := isColimitCofanMkObjOfIsColimit e U _ (coproductIsCoproduct U)
    let p₁ := (pullback.fst p a).app n
    let p₂ := (pullback.snd p a).app n
    let Q : IsPullback p₁ p₂ (p.app n) (a.app n) :=
      (IsPullback.of_hasPullback p a).map e
    let Qj (j : J) := (IsPullback.of_hasPullback p (Sigma.ι U j ≫ a)).map e
    have h₁ (j : J) (z : (pullback p (Sigma.ι U j ≫ a)).obj n) :
        p₁ (C.inj j z) = (pullback.fst p (Sigma.ι U j ≫ a)).app n z := by
      have h : (pullbackCofan p a).inj j ≫ pullback.fst p a =
          pullback.fst p (Sigma.ι U j ≫ a) := by
        simp [pullbackCofan]
      exact CategoryTheory.congr_fun (congrArg (fun f ↦ NatTrans.app f n) h) z
    have h₂ (j : J) (z : (pullback p (Sigma.ι U j ≫ a)).obj n) :
        p₂ (C.inj j z) = (Sigma.ι U j).app n ((pullback.snd p (Sigma.ι U j ≫ a)).app n z) := by
      have h : (pullbackCofan p a).inj j ≫ pullback.snd p a =
          pullback.snd p (Sigma.ι U j ≫ a) ≫ Sigma.ι U j := by
        simp [pullbackCofan]
      exact CategoryTheory.congr_fun (congrArg (fun f ↦ NatTrans.app f n) h) z
    constructor
    · rintro ⟨j, z⟩ ⟨k, w⟩ he
      change C.inj j z = C.inj k w at he
      have he₂ := congrArg p₂ he
      rw [h₂, h₂] at he₂
      have hjk : j = k := Cofan.eq_of_inj_apply_eq_of_isColimit Uc _ _ he₂
      subst k
      have hsnd := Cofan.inj_injective_of_isColimit Uc j he₂
      have hfst := congrArg p₁ he
      rw [h₁, h₁] at hfst
      exact congrArg (Sigma.mk j) (((Types.isPullback_iff _ _ _ _).mp (Qj j)).2.1 _ _ ⟨hfst, hsnd⟩)
    · intro z
      change (pullback p a).obj n at z
      obtain ⟨j, w, hw⟩ := Cofan.inj_jointly_surjective_of_isColimit Uc (p₂ z)
      change (Sigma.ι U j).app n w = p₂ z at hw
      have he : p.app n (p₁ z) = (Sigma.ι U j ≫ a).app n w := by
        change p.app n (p₁ z) = a.app n ((Sigma.ι U j).app n w)
        rw [hw]
        exact CategoryTheory.congr_fun Q.w z
      obtain ⟨x, hfst, hsnd⟩ := ((Types.isPullback_iff _ _ _ _).mp (Qj j)).2.2 (p₁ z) w he
      refine ⟨⟨j, x⟩, ?_⟩
      change C.inj j x = z
      apply ((Types.isPullback_iff _ _ _ _).mp Q).2.1
      exact ⟨(h₁ j x).trans hfst, (h₂ j x).trans ((congrArg ((Sigma.ι U j).app n) hsnd).trans hw)⟩
  exact (isColimitMapCoconeCofanMkEquiv e _ _).symm hC

end Coproducts

section Simplexwise

private abbrev baseChangeMap {X Y S U : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (h : f ≫ q = p) (a : U ⟶ S) :
    pullback p a ⟶ pullback q a :=
  pullback.map p a q a f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp)

private abbrev changeBase {X S U V : SSet.{u}} (p : X ⟶ S) {a : U ⟶ S} {b : V ⟶ S}
    (k : U ⟶ V) (hk : k ≫ b = a) : pullback p a ⟶ pullback p b :=
  pullback.map p a p b (𝟙 _) k (𝟙 _) (by simp) (by simpa using hk.symm)

private lemma baseChangeMap_natural {X Y S U V : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (h : f ≫ q = p) {a : U ⟶ S} {b : V ⟶ S} (k : U ⟶ V) (hk : k ≫ b = a) :
    changeBase p k hk ≫ baseChangeMap f h b = baseChangeMap f h a ≫ changeBase q k hk := by
  apply pullback.hom_ext <;> simp [changeBase, baseChangeMap]

private lemma changeBase_isPullback {X S U V : SSet.{u}} (p : X ⟶ S) {a : U ⟶ S} {b : V ⟶ S}
    (k : U ⟶ V) (hk : k ≫ b = a) :
    IsPullback (changeBase p k hk) (pullback.snd p a) (pullback.snd p b) k := by
  refine IsPullback.of_right (h₁₂ := pullback.fst p b) ?_ (by simp [changeBase])
    (IsPullback.of_hasPullback p b)
  rw [show changeBase p k hk ≫ pullback.fst p b = pullback.fst p a by simp [changeBase], hk]
  exact IsPullback.of_hasPullback p a

private lemma changeBase_isPushout
    {X S A B C D : SSet.{u}} (p : X ⟶ S) (s : D ⟶ S)
    {a : A ⟶ B} [Mono a] {b : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (Q : IsPushout a b i j) :
    IsPushout
      (changeBase p a (a := (a ≫ i) ≫ s) (b := i ≫ s) (by simp))
      (changeBase p b (a := (a ≫ i) ≫ s) (b := j ≫ s) (by rw [← Q.w_assoc, Category.assoc]))
      (changeBase p i (a := i ≫ s) (b := s) rfl)
      (changeBase p j (a := j ≫ s) (b := s) rfl) := by
  let a' := changeBase p a (a := (a ≫ i) ≫ s) (b := i ≫ s) (by simp)
  let b' := changeBase p b (a := (a ≫ i) ≫ s) (b := j ≫ s) (by rw [← Q.w_assoc, Category.assoc])
  let i' := changeBase p i (a := i ≫ s) (b := s) rfl
  let j' := changeBase p j (a := j ≫ s) (b := s) rfl
  have ha := changeBase_isPullback p a (a := (a ≫ i) ≫ s) (b := i ≫ s) (by simp)
  have hb := changeBase_isPullback p b (a := (a ≫ i) ≫ s) (b := j ≫ s)
    (by rw [← Q.w_assoc, Category.assoc])
  have hi := changeBase_isPullback p i (a := i ≫ s) (b := s) rfl
  have hj := changeBase_isPullback p j (a := j ≫ s) (b := s) rfl
  refine ((Adhesive.van_kampen Q) a' b' i' j' _ _ _ _ ha hb hi.toCommSq hj.toCommSq
    ⟨?_⟩).mpr ⟨hi, hj⟩
  apply pullback.hom_ext
  · simp [a', b', i', j', changeBase]
  · simp [a', b', i', j', changeBase]
    exact congrArg (fun v ↦ pullback.snd p ((a ≫ i) ≫ s) ≫ v) Q.w

private lemma weak_baseChange_pushout
    {X Y S A B C D : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p) (s : D ⟶ S)
    {a : A ⟶ B} [Mono a] {b : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (Q : IsPushout a b i j)
    (ha : Weak (baseChangeMap f hf ((a ≫ i) ≫ s)))
    (hi : Weak (baseChangeMap f hf (i ≫ s)))
    (hj : Weak (baseChangeMap f hf (j ≫ s))) :
    Weak (baseChangeMap f hf s) := by
  have := (changeBase_isPullback p a (a := (a ≫ i) ≫ s) (b := i ≫ s) (by simp)).mono_fst_of_mono
  have := (changeBase_isPullback q a (a := (a ≫ i) ≫ s) (b := i ≫ s) (by simp)).mono_fst_of_mono
  exact realizationWeakEquivalenceOfPushout
    (changeBase_isPushout p s Q) (changeBase_isPushout q s Q) _ _ _ _
    (baseChangeMap_natural f hf a _) (baseChangeMap_natural f hf b _)
    (baseChangeMap_natural f hf i _) (baseChangeMap_natural f hf j _) ha hi hj

private lemma weak_baseChange_coproduct {J : Type u} {U : J → SSet.{u}} {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (hf : f ≫ q = p) (a : (∐ U) ⟶ S)
    (hw : ∀ j, Weak (baseChangeMap f hf (Sigma.ι U j ≫ a))) :
    Weak (baseChangeMap f hf a) := by
  let Px := pullbackCofan_isColimit p a
  let Py := pullbackCofan_isColimit q a
  let ex : (∐ fun j ↦ pullback p (Sigma.ι U j ≫ a)) ≅ pullback p a :=
    (coproductIsCoproduct _).coconePointUniqueUpToIso Px
  let ey : (∐ fun j ↦ pullback q (Sigma.ι U j ≫ a)) ≅ pullback q a :=
    (coproductIsCoproduct _).coconePointUniqueUpToIso Py
  let b (j : J) := baseChangeMap f hf (Sigma.ι U j ≫ a)
  have w : ex.hom ≫ baseChangeMap f hf a = Limits.Sigma.map b ≫ ey.hom := by
    apply Sigma.hom_ext
    intro j
    erw [← Category.assoc, show Sigma.ι _ j ≫ ex.hom = (pullbackCofan p a).inj j from
      IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) Px ⟨j⟩,
      ← Category.assoc (Sigma.ι _ j), Limits.Sigma.ι_map, Category.assoc,
      show Sigma.ι _ j ≫ ey.hom = (pullbackCofan q a).inj j from
      IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) Py ⟨j⟩]
    exact baseChangeMap_natural f hf (Sigma.ι U j) rfl
  exact weak_cancel_left (weak_iso ex)
    (w.symm ▸ weak_comp (realizationWeakEquivalenceOfCoproduct b hw) (weak_iso ey))

private lemma weak_baseChange_of_iso {X Y S U V : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p) {a : U ⟶ S} {b : V ⟶ S} (i : U ⟶ V) [IsIso i]
    (hi : i ≫ b = a) (h : Weak (baseChangeMap f hf a)) : Weak (baseChangeMap f hf b) := by
  have : IsIso (changeBase p i hi) := inferInstanceAs
    (IsIso (pullback.map p a p b (𝟙 _) i (𝟙 _) _ _))
  have : IsIso (changeBase q i hi) := inferInstanceAs
    (IsIso (pullback.map q a q b (𝟙 _) i (𝟙 _) _ _))
  exact weak_cancel_left (weak_iso (asIso (changeBase p i hi)))
    ((baseChangeMap_natural f hf i hi).symm ▸ weak_comp h (weak_iso (asIso (changeBase q i hi))))

private lemma dimension_skeleton_eq_top (X : SSet.{u}) (n : ℕ) [X.HasDimensionLT n] :
    X.skeleton n = ⊤ :=
  (SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ n).mpr
    (fun _ hd x _ ↦ X.mem_skeleton x hd)

private lemma bottomSkeleton_eq (Z : SSet.{u}) (n : ℕ) :
    SSet.skeletonOfMono (⊥ : Z.Subcomplex).ι n = Z.skeleton n := by
  change SSet.Subcomplex.range (⊥ : Z.Subcomplex).ι ⊔ Z.skeleton n = _
  simp

private lemma weak_baseChange_bottom {X Y S Z : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p) (a : Z ⟶ S) :
    Weak (baseChangeMap f hf ((⊥ : Z.Subcomplex).ι ≫ a)) := by
  let b := (⊥ : Z.Subcomplex).ι ≫ a
  let g := baseChangeMap f hf b
  have h : IsIso g := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    have empty (x : (⊥ : Z.Subcomplex).toSSet.obj n) : False := x.property
    constructor
    · intro x
      exact (empty ((pullback.snd p b).app n x)).elim
    · intro y
      exact (empty ((pullback.snd q b).app n y)).elim
  exact weak_iso (asIso g)

open SSet.relativeCellComplexOfMono in
private theorem weak_baseChange_skeleton
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p)
    (hw : ∀ (d : ℕ) (a : (Δ[d] : SSet.{u}) ⟶ S), Weak (baseChangeMap f hf a))
    (n : ℕ) (Z : SSet.{u}) (a : Z ⟶ S) :
    Weak (baseChangeMap f hf ((Z.skeleton n).ι ≫ a)) := by
  induction n generalizing Z a with
  | zero =>
    rw [SSet.skeleton_zero]
    exact weak_baseChange_bottom f hf a
  | succ n ih =>
    let k := (⊥ : Z.Subcomplex).ι
    let an := (SSet.skeletonOfMono k (n + 1)).ι ≫ a
    let R := isPushout k n
    have H : Weak (baseChangeMap f hf an) := by
      apply weak_baseChange_pushout f hf an R.flip
      · apply weak_baseChange_coproduct f hf
        intro c
        let d : (∂Δ[n] : SSet.{u}) ⟶ S :=
          c.ιSigmaBoundary ≫ (l k n ≫ b k n) ≫ an
        have h : Weak (baseChangeMap f hf (((∂Δ[n] : SSet.{u}).skeleton n).ι ≫ d)) :=
          ih _ d
        have hi : IsIso (((∂Δ[n] : SSet.{u}).skeleton n).ι) :=
          (Subfunctor.eq_top_iff_isIso _).mp (dimension_skeleton_eq_top _ n)
        exact weak_baseChange_of_iso f hf _ rfl h
      · exact weak_baseChange_coproduct f hf (b k n ≫ an) (fun c ↦ hw n _)
      · have hh : r k n ≫ an = (SSet.skeletonOfMono k n).ι ≫ a := by
          rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι]
        rw [hh, bottomSkeleton_eq]
        exact ih _ _
    change Weak (baseChangeMap f hf ((SSet.skeletonOfMono (⊥ : Z.Subcomplex).ι (n + 1)).ι ≫ a)) at H
    rwa [bottomSkeleton_eq Z] at H

private def preimageRestriction {X S : SSet.{u}} (p : X ⟶ S) (B : S.Subcomplex) :
    (B.preimage p : SSet.{u}) ⟶ B :=
  SSet.Subcomplex.lift ((B.preimage p).ι ≫ p) (by
    intro n y
    rintro ⟨x, rfl⟩
    exact x.property)

private lemma preimageRestriction_isPullback {X S : SSet.{u}} (p : X ⟶ S) (B : S.Subcomplex) :
    IsPullback (B.preimage p).ι (preimageRestriction p B) p B.ι := by
  apply IsPullback.of_isLimit (c := PullbackCone.mk (B.preimage p).ι
    (preimageRestriction p B) rfl)
  refine PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_
  · intro c
    exact SSet.Subcomplex.lift c.fst (by
        intro n y
        rintro ⟨x, rfl⟩
        have h : p.app n (c.fst.app n x) = (c.snd.app n x).val :=
          CategoryTheory.congr_fun (congrArg (fun f ↦ NatTrans.app f n) c.condition) x
        change p.app n (c.fst.app n x) ∈ B.obj n
        rw [h]
        exact (c.snd.app n x).property)
  · intro c
    rfl
  · intro c
    apply (cancel_mono B.ι).mp
    rw [Category.assoc, show preimageRestriction p B ≫ B.ι = (B.preimage p).ι ≫ p from rfl,
      ← Category.assoc]
    exact c.condition
  · intro c g h₁ _
    apply (cancel_mono (B.preimage p).ι).mp
    exact h₁

private lemma weak_preimageRestriction {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q = p) (B : S.Subcomplex)
    (g : (B.preimage p : SSet.{u}) ⟶ B.preimage q)
    (hg : g ≫ (B.preimage q).ι = (B.preimage p).ι ≫ f)
    (h : Weak (baseChangeMap f hf B.ι)) : Weak g := by
  let Qx := preimageRestriction_isPullback p B
  let Qy := preimageRestriction_isPullback q B
  let ex := Qx.isoIsPullback _ _ (IsPullback.of_hasPullback p B.ι)
  let ey := Qy.isoIsPullback _ _ (IsPullback.of_hasPullback q B.ι)
  have w : g ≫ ey.hom = ex.hom ≫ baseChangeMap f hf B.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, hg]
      simp only [Category.assoc, baseChangeMap, pullback.lift_fst]
      rw [← Category.assoc, IsPullback.isoIsPullback_hom_fst]
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd]
      simp only [Category.assoc, baseChangeMap, pullback.lift_snd, Category.comp_id]
      rw [IsPullback.isoIsPullback_hom_snd]
      apply (cancel_mono B.ι).mp
      rw [Category.assoc, show preimageRestriction q B ≫ B.ι = (B.preimage q).ι ≫ q from rfl,
        ← Category.assoc, hg, Category.assoc, hf]
      rfl
  exact weak_cancel_right (weak_iso ey) (w.symm ▸ weak_comp (weak_iso ex) h)

theorem simplexwiseWeakEquivalence : TopologyBisimplicialSpec.simplexwiseWeakEquivalence.{u} := by
  intro X Y S p q f hf h
  let A : ℕ → X.Subcomplex := fun n ↦ (S.skeleton n).preimage p
  let B : ℕ → Y.Subcomplex := fun n ↦ (S.skeleton n).preimage q
  let g (n : ℕ) : (A n : SSet.{u}) ⟶ B n := SSet.Subcomplex.lift ((A n).ι ≫ f) (by
      intro k y
      rintro ⟨x, rfl⟩
      have heq : q.app k (f.app k x.val) = p.app k x.val :=
        CategoryTheory.congr_fun (congrArg (fun f ↦ NatTrans.app f k) hf) x.val
      change q.app k (f.app k x.val) ∈ (S.skeleton n).obj k
      rw [heq]
      exact x.property)
  refine realizationWeakEquivalenceOfStages f A B
    ((SSet.Subcomplex.preimage_monotone p).comp (S.skeleton.monotone))
    ((SSet.Subcomplex.preimage_monotone q).comp (S.skeleton.monotone))
    (fun n x ↦ ⟨n + 1, S.mem_skeleton (p.app _ x) (Nat.lt_succ_self n)⟩)
    (fun n y ↦ ⟨n + 1, S.mem_skeleton (q.app _ y) (Nat.lt_succ_self n)⟩)
    g (fun _ ↦ rfl) (fun n ↦ ?_)
  apply weak_preimageRestriction f hf (S.skeleton n) (g n) rfl
  exact (Category.comp_id (S.skeleton n).ι) ▸
    weak_baseChange_skeleton f hf h n S (𝟙 S)

end Simplexwise

section Latching

private def mapSubcomplex {X Y : SSet.{u}} (f : X ⟶ Y) {A : X.Subcomplex} {B : Y.Subcomplex}
    (h : A ≤ B.preimage f) : (A : SSet.{u}) ⟶ B :=
  SSet.Subcomplex.lift (A.ι ≫ f) (by
    rw [← SSet.Subcomplex.image_eq_range]
    exact (SSet.Subcomplex.image_le_iff _ _ _).mpr h)

@[reassoc (attr := simp)]
private lemma mapSubcomplex_ι {X Y : SSet.{u}} (f : X ⟶ Y)
    {A : X.Subcomplex} {B : Y.Subcomplex} (h : A ≤ B.preimage f) :
    mapSubcomplex f h ≫ B.ι = A.ι ≫ f := rfl

private lemma mapSubcomplex_comp_homOfLE {X Y : SSet.{u}} (f : X ⟶ Y)
    {A₁ A₂ : X.Subcomplex} {B₁ B₂ : Y.Subcomplex}
    (h₁ : A₁ ≤ B₁.preimage f) (h₂ : A₂ ≤ B₂.preimage f) (a : A₁ ≤ A₂) (b : B₁ ≤ B₂) :
    SSet.Subcomplex.homOfLE a ≫ mapSubcomplex f h₂ =
      mapSubcomplex f h₁ ≫ SSet.Subcomplex.homOfLE b := by
  apply (cancel_mono B₂.ι).mp
  rw [Category.assoc, mapSubcomplex_ι, ← Category.assoc (SSet.Subcomplex.homOfLE a),
    SSet.Subcomplex.homOfLE_ι, Category.assoc (mapSubcomplex f h₁),
    SSet.Subcomplex.homOfLE_ι, mapSubcomplex_ι]

private lemma weak_map_empty {X Y : SSet.{u}} (f : X ⟶ Y)
    (hx : ∀ n, IsEmpty (X.obj n)) (hy : ∀ n, IsEmpty (Y.obj n)) : Weak f := by
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    exact ⟨fun x ↦ (hx n).false x |>.elim, fun y ↦ (hy n).false y |>.elim⟩
  exact weak_iso (asIso f)

private lemma weak_mapSubcomplex_sup {X Y : SSet.{u}} (f : X ⟶ Y)
    {A B : X.Subcomplex} {C D : Y.Subcomplex}
    (hA : A ≤ C.preimage f) (hB : B ≤ D.preimage f)
    (hI : A ⊓ B ≤ (C ⊓ D).preimage f) (hS : A ⊔ B ≤ (C ⊔ D).preimage f)
    (wA : Weak (mapSubcomplex f hA)) (wB : Weak (mapSubcomplex f hB))
    (wI : Weak (mapSubcomplex f hI)) : Weak (mapSubcomplex f hS) := by
  have Q : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  have Q' : SSet.Subcomplex.BicartSq (C ⊓ D) C D (C ⊔ D) := ⟨rfl, rfl⟩
  exact realizationWeakEquivalenceOfPushout Q.isPushout Q'.isPushout _ _ _ _
    (mapSubcomplex_comp_homOfLE f _ _ _ _) (mapSubcomplex_comp_homOfLE f _ _ _ _)
    (mapSubcomplex_comp_homOfLE f _ _ _ _) (mapSubcomplex_comp_homOfLE f _ _ _ _) wI wA wB

private abbrev SimplicialRows := SimplicialObject SSet.{u}

private def partialDegeneracies (Z : SimplicialRows.{u}) (n k : ℕ) :
    (Z.obj (op ⦋n⦌)).Subcomplex :=
  match n with
  | 0 => ⊥
  | n + 1 => ⨆ (i : Fin (n + 1)) (_ : i.val < k), SSet.Subcomplex.range (Z.σ i)

private lemma mem_partialDegeneracies {Z : SimplicialRows.{u}} {n k : ℕ}
    {m : SimplexCategoryᵒᵖ} (x : (Z.obj (op ⦋n + 1⦌)).obj m) :
    x ∈ (partialDegeneracies Z (n + 1) k).obj m ↔
      ∃ (i : Fin (n + 1)), i.val < k ∧ ∃ y, (Z.σ i).app m y = x := by
  simp [partialDegeneracies, Subfunctor.iSup_obj, SSet.Subcomplex.range, Subfunctor.range_obj]

private lemma partialDegeneracies_zero (Z : SimplicialRows.{u}) (n : ℕ) :
    partialDegeneracies Z n 0 = ⊥ := by
  cases n <;> simp [partialDegeneracies]

private lemma partialDegeneracies_succ (Z : SimplicialRows.{u}) {n k : ℕ} (hk : k < n + 1) :
    partialDegeneracies Z (n + 1) (k + 1) =
      partialDegeneracies Z (n + 1) k ⊔ SSet.Subcomplex.range (Z.σ ⟨k, hk⟩) := by
  ext m x
  rw [mem_partialDegeneracies]
  change _ ↔ x ∈ (partialDegeneracies Z (n + 1) k).obj m ∨
    x ∈ Set.range ((Z.σ ⟨k, hk⟩).app m)
  rw [mem_partialDegeneracies]
  constructor
  · rintro ⟨i, hi, y, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
    · exact Or.inl ⟨i, hi', y, rfl⟩
    · have e : i = ⟨k, hk⟩ := Fin.ext hi'
      subst i
      exact Or.inr ⟨y, rfl⟩
  · rintro (⟨i, hi, y, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨i, Nat.lt_succ_of_lt hi, y, rfl⟩
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, y, rfl⟩

private lemma partialDegeneracies_map {Z Z' : SimplicialRows.{u}} (f : Z ⟶ Z') (n k : ℕ) :
    partialDegeneracies Z n k ≤ (partialDegeneracies Z' n k).preimage (f.app _) := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    intro m x
    rw [mem_partialDegeneracies]
    change _ → (f.app (op ⦋n+1⦌)).app m x ∈ (partialDegeneracies Z' (n + 1) k).obj m
    rw [mem_partialDegeneracies]
    rintro ⟨i, hi, y, rfl⟩
    exact ⟨i, hi, (f.app _).app m y,
      (CategoryTheory.congr_fun (congrArg (fun g ↦ NatTrans.app g m)
        (SimplicialObject.σ_naturality f i)) y).symm⟩

private lemma mono_rowDegeneracy (Z : SimplicialRows.{u}) {n : ℕ} (i : Fin (n + 1)) :
    Mono (Z.σ i) := mono_of_mono_fac (Z.δ_comp_σ_succ (i := i))

private lemma rangeDegeneracy_inf (Z : SimplicialRows.{u}) {n k : ℕ} (hk : k < n + 1) :
    partialDegeneracies Z (n + 1) k ⊓ SSet.Subcomplex.range (Z.σ ⟨k, hk⟩) =
      (partialDegeneracies Z n k).image (Z.σ ⟨k, hk⟩) := by
  cases n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp only [partialDegeneracies, Nat.not_lt_zero, iSup_of_empty, iSup_bot, bot_inf_eq]
    ext m x
    change x ∈ (∅ : Set _) ↔ x ∈ Set.image _ ∅
    rw [Set.image_empty]
  | succ n =>
    let j : Fin (n + 2) := ⟨k, hk⟩
    ext m x
    change (_ ∧ x ∈ Set.range ((Z.σ j).app m)) ↔
      x ∈ Set.image ((Z.σ j).app m) ((partialDegeneracies Z (n + 1) k).obj m)
    rw [mem_partialDegeneracies]
    constructor
    · rintro ⟨⟨i, hi, z, hz⟩, y, rfl⟩
      let i₀ : Fin (n + 1) := ⟨i.val, by omega⟩
      have hcast : i₀.castSucc = i := Fin.ext rfl
      have hlt : i₀.castSucc < j := hi
      have hcomp := Z.δ_comp_σ_of_gt hlt
      rw [hcast] at hcomp
      have h₁ := CategoryTheory.congr_fun (congrArg (fun g ↦ NatTrans.app g m) hcomp) z
      have h₂ := CategoryTheory.congr_fun (congrArg (fun g ↦ NatTrans.app g m)
        (Z.δ_comp_σ_succ (i := j))) y
      change (Z.δ j.succ).app m ((Z.σ i).app m z) =
        (Z.σ i₀).app m ((Z.δ j).app m z) at h₁
      change (Z.δ j.succ).app m ((Z.σ j).app m y) = y at h₂
      rw [hz, h₂] at h₁
      exact ⟨y, (mem_partialDegeneracies y).mpr ⟨i₀, hi, _, h₁.symm⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi, z, rfl⟩ := (mem_partialDegeneracies y).mp hy
      let j₀ : Fin (n + 1) := ⟨k - 1, by omega⟩
      have hj : j₀.succ = j := Fin.ext (by change k - 1 + 1 = k; omega)
      have hij : i ≤ j₀ := by change i.val ≤ k - 1; omega
      have hcomp := Z.σ_comp_σ hij
      rw [hj] at hcomp
      exact ⟨⟨i.castSucc, hi, (Z.σ j₀).app m z,
        CategoryTheory.congr_fun (congrArg (fun g ↦ NatTrans.app g m) hcomp) z⟩, _, rfl⟩

private lemma weak_of_image_comparison
    {A B A' B' : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'} [Mono i] [Mono i']
    (f : A ⟶ A') (g : B ⟶ B') (h : i ≫ g = f ≫ i')
    {U : A.Subcomplex} {U' : A'.Subcomplex} (hu : U ≤ U'.preimage f)
    (hv : U.image i ≤ (U'.image i').preimage g)
    (hw : Weak (mapSubcomplex f hu)) : Weak (mapSubcomplex g hv) := by
  have hi : IsIso (U.toImage i) := by
    have : Mono (U.toImage i) := mono_of_mono_fac (SSet.Subcomplex.toImage_ι U i)
    exact isIso_of_mono_of_epi _
  have hi' : IsIso (U'.toImage i') := by
    have : Mono (U'.toImage i') := mono_of_mono_fac (SSet.Subcomplex.toImage_ι U' i')
    exact isIso_of_mono_of_epi _
  have w : U.toImage i ≫ mapSubcomplex g hv = mapSubcomplex f hu ≫ U'.toImage i' := by
    apply (cancel_mono (U'.image i').ι).mp
    simp only [Category.assoc, mapSubcomplex_ι, SSet.Subcomplex.toImage_ι]
    rw [← Category.assoc (U.toImage i), SSet.Subcomplex.toImage_ι, Category.assoc, h,
      ← Category.assoc (mapSubcomplex f hu), mapSubcomplex_ι, Category.assoc]
  exact weak_cancel_left (weak_iso (asIso (U.toImage i)))
    (w.symm ▸ weak_comp hw (weak_iso (asIso (U'.toImage i'))))

private lemma weak_of_range_comparison
    {A B A' B' : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'} [Mono i] [Mono i']
    (f : A ⟶ A') (g : B ⟶ B') (h : i ≫ g = f ≫ i')
    (hv : SSet.Subcomplex.range i ≤ (SSet.Subcomplex.range i').preimage g)
    (hw : Weak f) : Weak (mapSubcomplex g hv) := by
  have w : SSet.Subcomplex.toRange i ≫ mapSubcomplex g hv = f ≫ SSet.Subcomplex.toRange i' := by
    apply (cancel_mono (SSet.Subcomplex.range i').ι).mp
    simp only [Category.assoc, mapSubcomplex_ι, SSet.Subcomplex.toRange_ι]
    rwa [← Category.assoc (SSet.Subcomplex.toRange i), SSet.Subcomplex.toRange_ι]
  exact weak_cancel_left (weak_iso (asIso (SSet.Subcomplex.toRange i)))
    (w.symm ▸ weak_comp hw (weak_iso (asIso (SSet.Subcomplex.toRange i'))))

private lemma weak_partialDegeneracies {Z Z' : SimplicialRows.{u}} (f : Z ⟶ Z')
    (hw : ∀ n, Weak (f.app n)) (n k : ℕ) (hk : k ≤ n) :
    Weak (mapSubcomplex (f.app _) (partialDegeneracies_map f n k)) := by
  induction n generalizing k with
  | zero =>
    exact weak_map_empty _ (fun n ↦ ⟨fun x ↦ x.property⟩) (fun n ↦ ⟨fun x ↦ x.property⟩)
  | succ n ih =>
    induction k with
    | zero =>
      suffices h : ∀ e : partialDegeneracies Z (n + 1) 0 ≤
          (partialDegeneracies Z' (n + 1) 0).preimage (f.app _), Weak (mapSubcomplex _ e) from h _
      rw [partialDegeneracies_zero Z, partialDegeneracies_zero Z']
      intro e
      exact weak_map_empty _ (fun n ↦ ⟨fun x ↦ x.property⟩) (fun n ↦ ⟨fun x ↦ x.property⟩)
    | succ k ik =>
      have hk' : k < n + 1 := hk
      let j : Fin (n + 1) := ⟨k, hk'⟩
      have := mono_rowDegeneracy Z j
      have := mono_rowDegeneracy Z' j
      have wA := ik (Nat.le_of_lt hk')
      have hB : SSet.Subcomplex.range (Z.σ j) ≤
          (SSet.Subcomplex.range (Z'.σ j)).preimage (f.app _) := by
        intro m x
        rintro ⟨y, rfl⟩
        exact ⟨(f.app _).app m y, (CategoryTheory.congr_fun
          (congrArg (fun g ↦ NatTrans.app g m) (SimplicialObject.σ_naturality f j)) y).symm⟩
      have wB := weak_of_range_comparison _ _ (SimplicialObject.σ_naturality f j) hB (hw _)
      have hI : partialDegeneracies Z (n + 1) k ⊓ SSet.Subcomplex.range (Z.σ j) ≤
          (partialDegeneracies Z' (n + 1) k ⊓ SSet.Subcomplex.range (Z'.σ j)).preimage (f.app _) := by
        rw [SSet.Subcomplex.preimage_min]
        exact inf_le_inf (partialDegeneracies_map f _ _) hB
      have wI : Weak (mapSubcomplex _ hI) := by
        revert hI
        rw [rangeDegeneracy_inf Z hk', rangeDegeneracy_inf Z' hk']
        intro e
        exact weak_of_image_comparison _ _ (SimplicialObject.σ_naturality f j)
          (partialDegeneracies_map f _ _) e (ih k (Nat.le_of_lt_succ hk'))
      suffices h : ∀ e : partialDegeneracies Z (n + 1) (k + 1) ≤
          (partialDegeneracies Z' (n + 1) (k + 1)).preimage (f.app _),
          Weak (mapSubcomplex _ e) from h _
      rw [partialDegeneracies_succ Z hk', partialDegeneracies_succ Z' hk']
      intro e
      exact weak_mapSubcomplex_sup _ (partialDegeneracies_map f _ _) hB hI e wA wB wI

end Latching

section DiagonalSkeleton

private abbrev column (X : BisimplicialSet.{u}) (m : SimplexCategoryᵒᵖ) :=
  (rows.obj (transpose.obj X)).obj m

private abbrev diagSet (X : BisimplicialSet.{u}) := bisimplicialDiagonal.obj X

/-- Insert the row in degree n crossed with its outer standard simplex. -/
private def diagonalChart (X : BisimplicialSet.{u}) (n : ℕ) :
    row X ⦋n⦌ ⊗ Δ[n] ⟶ diagSet X where
  app m := ↾fun z : X.obj (op ⦋n⦌, m) × (Δ[n] : SSet.{u}).obj m ↦
    X.map ((SSet.stdSimplex.objEquiv z.2).op ×ₘ 𝟙 m) z.1
  naturality {m m'} v := by
    ext z
    obtain ⟨x, t⟩ := z
    obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    change X.map ((SSet.stdSimplex.objEquiv
      ((Δ[n] : SSet.{u}).map v (SSet.stdSimplex.objEquiv.symm g))).op ×ₘ 𝟙 m')
      (X.map (𝟙 (op ⦋n⦌) ×ₘ v) x) = X.map (v ×ₘ v) (X.map (g.op ×ₘ 𝟙 m) x)
    rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply]
    have h : (𝟙 (op ⦋n⦌) ×ₘ v) ≫ ((v.unop ≫ g).op ×ₘ 𝟙 m') =
        (g.op ×ₘ 𝟙 m) ≫ (v ×ₘ v) := by simp [op_comp]
    simp only [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, h]

private lemma diagonalChart_app (X : BisimplicialSet.{u}) (n : ℕ)
    {m : SimplexCategoryᵒᵖ} (x : X.obj (op ⦋n⦌, m)) (a : m.unop ⟶ ⦋n⦌) :
    (diagonalChart X n).app m (x, SSet.stdSimplex.objEquiv.symm a) =
      (column X m).map a.op x := by
  change X.map ((SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.symm a)).op ×ₘ 𝟙 m) x =
    X.map (a.op ×ₘ 𝟙 m) x
  rw [Equiv.apply_symm_apply]

private lemma diagonalChart_natural {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    diagonalChart X n ≫ bisimplicialDiagonal.map f =
      ((rows.map f).app (op ⦋n⦌) ▷ Δ[n]) ≫ diagonalChart Y n := by
  ext m z
  obtain ⟨x, y⟩ := z
  exact (CategoryTheory.congr_fun
    (f.naturality ((SSet.stdSimplex.objEquiv y).op ×ₘ 𝟙 m)) x)

private def diagonalSkeleton (X : BisimplicialSet.{u}) (n : ℕ) : (diagSet X).Subcomplex :=
  ⨆ (k : Fin n), SSet.Subcomplex.range (diagonalChart X k.val)

private lemma diagonalSkeleton_mono (X : BisimplicialSet.{u}) : Monotone (diagonalSkeleton X) := by
  intro n m h
  apply iSup_le
  intro i
  exact le_iSup (fun k : Fin m ↦ SSet.Subcomplex.range (diagonalChart X k.val))
    ⟨i.val, i.isLt.trans_le h⟩

private lemma mem_diagonalSkeleton_iff (X : BisimplicialSet.{u}) (n : ℕ)
    {m : SimplexCategoryᵒᵖ} (x : (diagSet X).obj m) :
    x ∈ (diagonalSkeleton X n).obj m ↔ x ∈ ((column X m).skeleton n).obj m := by
  simp only [diagonalSkeleton, Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj]
  change (∃ k : Fin n, ∃ a, (diagonalChart X k).app m a = x) ↔ _
  constructor
  · rintro ⟨k, ⟨y, a⟩, rfl⟩
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
    rw [diagonalChart_app]
    exact ((column X m).skeleton n).map a.op ((column X m).mem_skeleton y k.isLt)
  · change (x ∈ (⨆ (k : Fin n) (y : (column X m).nonDegenerate k),
        SSet.Subcomplex.ofSimplex y.val).obj m) → _
    intro h
    rw [Subfunctor.iSup_obj] at h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    rw [Subfunctor.iSup_obj] at hk
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hk
    obtain ⟨a, ha⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff y.val x).mp hy
    exact ⟨k, (y.val, SSet.stdSimplex.objEquiv.symm a), (diagonalChart_app X k y.val a).trans ha⟩

private lemma diagonalSkeleton_map {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    diagonalSkeleton X n ≤ (diagonalSkeleton Y n).preimage (bisimplicialDiagonal.map f) := by
  apply iSup_le
  intro k m x
  rintro ⟨z, rfl⟩
  apply le_iSup (fun k : Fin n ↦ SSet.Subcomplex.range (diagonalChart Y k.val)) k m
  refine ⟨(((rows.map f).app (op ⦋k.val⦌) ▷ Δ[k.val])).app m z, ?_⟩
  exact (CategoryTheory.congr_fun
    (congrArg (fun g ↦ NatTrans.app g m) (diagonalChart_natural f k.val)) z).symm

private abbrev latching (X : BisimplicialSet.{u}) (n : ℕ) :=
  partialDegeneracies (rows.obj X) n n

private lemma mem_latching_iff (X : BisimplicialSet.{u}) (n : ℕ) (m : SimplexCategoryᵒᵖ)
    (x : X.obj (op ⦋n⦌, m)) :
    x ∈ (latching X n).obj m ↔ x ∈ (column X m).degenerate n := by
  cases n with
  | zero => simp [latching, partialDegeneracies, SSet.degenerate_zero]
  | succ n =>
    rw [mem_partialDegeneracies, SSet.mem_degenerate_iff]
    constructor
    · rintro ⟨i, hi, y, rfl⟩
      exact ⟨n, Nat.lt_succ_self n, SimplexCategory.σ i, inferInstance, y, rfl⟩
    · rintro ⟨k, hk, a, ha, y, rfl⟩
      have h : ¬Function.Injective a.toOrderHom := by
        intro h
        have := Fintype.card_le_of_injective _ h
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨i, a', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective a h
      refine ⟨i, i.isLt, (column X m).map a'.op y, ?_⟩
      rw [op_comp, (column X m).map_comp]
      rfl

private lemma diagonalChart_preimage (X : BisimplicialSet.{u}) (n : ℕ) :
    (diagonalSkeleton X n).preimage (diagonalChart X n) =
      (latching X n).unionProd ∂Δ[n] := by
  ext m z
  obtain ⟨y, t⟩ := z
  obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  change (diagonalChart X n).app m (y, SSet.stdSimplex.objEquiv.symm a) ∈
      (diagonalSkeleton X n).obj m ↔ _
  erw [mem_diagonalSkeleton_iff, diagonalChart_app, SSet.Subcomplex.mem_unionProd_iff]
  change (column X m).map a.op y ∈ ((column X m).skeleton n).obj m ↔
    (¬Function.Surjective a.toOrderHom) ∨ y ∈ (latching X n).obj m
  rw [mem_latching_iff, ← SimplexCategory.epi_iff_surjective]
  constructor
  · intro hy
    by_cases h : Epi a
    · right
      have := isSplitEpi_of_epi a
      have hmem := ((column X m).skeleton n).map (section_ a).op hy
      change (column X m).map (section_ a).op ((column X m).map a.op y) ∈
        ((column X m).skeleton n).obj (op ⦋n⦌) at hmem
      rw [← (column X m).map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
        (column X m).map_id] at hmem
      rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
      intro hnd
      exact (Nat.lt_irrefl n) (((column X m).mem_skeleton_obj_iff_of_nonDegenerate
        ⟨y, hnd⟩ n).mp hmem)
    · exact Or.inl h
  · rintro (ha | hy)
    · let b := image.ι a
      let c := factorThruImage a
      have hb : (image a).len < n := by
        apply SimplexCategory.len_lt_of_mono b
        intro h
        have : IsIso b := (SimplexCategory.isIso_iff_of_mono b).mpr (congrArg SimplexCategory.len h.symm)
        exact ha (by rw [← image.fac a]; infer_instance)
      have hh (e : SimplexCategory) (x : (column X m).obj (op e)) (he : e.len < n) :
          x ∈ ((column X m).skeleton n).obj (op e) := by
        obtain ⟨k⟩ := e
        exact (column X m).mem_skeleton x he
      rw [← image.fac a, op_comp, (column X m).map_comp]
      exact ((column X m).skeleton n).map c.op (hh _ ((column X m).map b.op y) hb)
    · obtain ⟨k, hk, b, _, z, rfl⟩ := ((column X m).mem_degenerate_iff y).mp hy
      exact ((column X m).skeleton n).map a.op
        (((column X m).skeleton n).map b.op ((column X m).mem_skeleton z hk))

private abbrev diagonalLayerBoundary (X : BisimplicialSet.{u}) (n : ℕ) :=
  (diagonalSkeleton X n).preimage (diagonalChart X n)

private def diagonalAttachment (X : BisimplicialSet.{u}) (n : ℕ) :
    row X ⦋n⦌ ⊗ Δ[n] ⟶ diagonalSkeleton X (n + 1) :=
  SSet.Subcomplex.lift (diagonalChart X n)
    (le_iSup (fun k : Fin (n + 1) ↦ SSet.Subcomplex.range (diagonalChart X k.val))
      ⟨n, Nat.lt_succ_self n⟩)

private abbrev diagonalStageInclusion (X : BisimplicialSet.{u}) (n : ℕ) :
    (diagonalSkeleton X n : SSet.{u}) ⟶ diagonalSkeleton X (n + 1) :=
  SSet.Subcomplex.homOfLE (diagonalSkeleton_mono X (Nat.le_succ n))

private lemma diagonalAttachment_isPushout (X : BisimplicialSet.{u}) (n : ℕ) :
    IsPushout (preimageRestriction (diagonalChart X n) (diagonalSkeleton X n))
      (diagonalLayerBoundary X n).ι (diagonalStageInclusion X n) (diagonalAttachment X n) := by
  refine IsPushout.of_isColimit' (w := ⟨rfl⟩) ?_
  apply evaluationJointlyReflectsColimits
  intro m
  apply (PushoutCocone.isColimitMapCoconeEquiv _ _).2
  apply IsPushout.isColimit
  let t := (preimageRestriction (diagonalChart X n) (diagonalSkeleton X n)).app m
  let l := (diagonalLayerBoundary X n).ι.app m
  let r := (diagonalStageInclusion X n).app m
  let b := (diagonalAttachment X n).app m
  have Q : IsPullback t l r b := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl, fun x₁ x₂ h ↦ Subtype.ext h.2, ?_⟩
    intro x y h
    have h' : x.val = (diagonalChart X n).app m y :=
      congrArg Subtype.val h
    have hy : y ∈ (diagonalLayerBoundary X n).obj m := by
      change (diagonalChart X n).app m y ∈ (diagonalSkeleton X n).obj m
      rw [← h']
      exact x.property
    exact ⟨⟨y, hy⟩, Subtype.ext h'.symm, rfl⟩
  have hMono : Mono r :=
    inferInstanceAs (Mono ((diagonalStageInclusion X n).app m))
  apply Types.isPushout_of_isPullback_of_mono' Q
  · apply Set.eq_univ_of_forall
    intro x
    have hx : ∃ k : Fin (n + 1), ∃ z, (diagonalChart X k.val).app m z = x.val := by
      simpa only [diagonalSkeleton, Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range]
        using x.property
    obtain ⟨k, z, hz⟩ := hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk | hk
    · have hm : x.val ∈ (diagonalSkeleton X n).obj m := by
        apply le_iSup (fun j : Fin n ↦ SSet.Subcomplex.range (diagonalChart X j.val)) ⟨k.val, hk⟩ m
        exact ⟨z, hz⟩
      exact Or.inl ⟨⟨x.val, hm⟩, Subtype.ext rfl⟩
    · revert hz z
      rw [hk]
      intro z hz
      exact Or.inr ⟨z, Subtype.ext hz⟩
  · classical
    intro x y hx hy heq
    obtain ⟨⟨d⟩, rfl⟩ := Opposite.op_surjective m
    obtain ⟨x, a⟩ := x
    obtain ⟨y, b⟩ := y
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    have H (x : X.obj (op ⦋n⦌, op ⦋d⦌)) (a : ⦋d⦌ ⟶ ⦋n⦌)
        (hx : (x, SSet.stdSimplex.objEquiv.symm a) ∉ Set.range ((diagonalLayerBoundary X n).ι.app (op ⦋d⦌))) :
        x ∈ (column X (op ⦋d⦌)).nonDegenerate n ∧ Epi a := by
      have hh : (x, SSet.stdSimplex.objEquiv.symm a) ∉ (diagonalLayerBoundary X n).obj (op ⦋d⦌) :=
        fun hx' ↦ hx ⟨⟨_, hx'⟩, rfl⟩
      change (x, SSet.stdSimplex.objEquiv.symm a) ∉
        ((diagonalSkeleton X n).preimage (diagonalChart X n)).obj (op ⦋d⦌) at hh
      erw [diagonalChart_preimage, SSet.Subcomplex.mem_unionProd_iff] at hh
      change ¬((¬Function.Surjective a.toOrderHom) ∨ x ∈ (latching X n).obj (op ⦋d⦌)) at hh
      rw [← SimplexCategory.epi_iff_surjective, mem_latching_iff, not_or] at hh
      exact ⟨hh.2, not_not.mp hh.1⟩
    obtain ⟨hx', ha⟩ := H x a hx
    obtain ⟨hy', hb⟩ := H y b hy
    have h : (column X (op ⦋d⦌)).map a.op x = (column X (op ⦋d⦌)).map b.op y := by
      have h' := congrArg Subtype.val heq
      change (diagonalChart X n).app _ (x, SSet.stdSimplex.objEquiv.symm a) =
        (diagonalChart X n).app _ (y, SSet.stdSimplex.objEquiv.symm b) at h'
      erw [diagonalChart_app X n x a, diagonalChart_app X n y b] at h'
      exact h'
    have hxy := (column X (op ⦋d⦌)).unique_nonDegenerate_simplex _ a ⟨x, hx'⟩ rfl b ⟨y, hy'⟩ h
    have hab := (column X (op ⦋d⦌)).unique_nonDegenerate_map _ a ⟨x, hx'⟩ rfl b ⟨y, hy'⟩ h
    obtain rfl := congrArg Subtype.val hxy
    subst b
    rfl

private lemma weak_whiskerRight {X Y : SSet.{u}} {f : X ⟶ Y} (h : Weak f) (T : SSet.{u}) :
    Weak (f ▷ T) := by
  simpa only [tensorHom_id] using (realizationWeakEquivalenceOfProduct f (𝟙 T) h (weak_id T))

private lemma mono_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (T : SSet.{u}) :
    Mono (f ▷ T) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  rintro ⟨x, t⟩ ⟨y, s⟩ h
  change (f.app m x, t) = (f.app m y, s) at h
  exact Prod.ext (injective_of_mono (f.app m) (congrArg Prod.fst h)) (congrArg (fun p : Y.obj m × T.obj m ↦ p.2) h)

private lemma weak_unionProd {X Y T : SSet.{u}} (f : X ⟶ Y)
    {A : X.Subcomplex} {B : Y.Subcomplex} (U : T.Subcomplex) (h : A ≤ B.preimage f)
    (h' : A.unionProd U ≤ (B.unionProd U).preimage (f ▷ T))
    (hf : Weak f) (hAB : Weak (mapSubcomplex f h)) : Weak (mapSubcomplex (f ▷ T) h') := by
  have := mono_whiskerRight A.ι (U : SSet.{u})
  have := mono_whiskerRight B.ι (U : SSet.{u})
  open SSet.Subcomplex.unionProd in
  refine realizationWeakEquivalenceOfPushout (isPushout A U) (isPushout B U)
    (mapSubcomplex f h ▷ (U : SSet.{u})) (f ▷ (U : SSet.{u})) (mapSubcomplex f h ▷ T)
    (mapSubcomplex (f ▷ T) h') ?_ ?_ ?_ ?_
    (weak_whiskerRight hAB _) (weak_whiskerRight hf _) (weak_whiskerRight hAB _)
  · rw [← comp_whiskerRight, ← comp_whiskerRight, mapSubcomplex_ι]
  · exact whisker_exchange (mapSubcomplex f h) U.ι
  · exact rfl
  · exact rfl

private lemma diagonalBoundary_map {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    diagonalLayerBoundary X n ≤
      (diagonalLayerBoundary Y n).preimage (((rows.map f).app (op ⦋n⦌)) ▷ Δ[n]) := by
  intro m x hx
  have hm := diagonalSkeleton_map f n m hx
  change (diagonalChart Y n).app m
    (((rows.map f).app (op ⦋n⦌) ▷ Δ[n]).app m x) ∈ (diagonalSkeleton Y n).obj m
  have w := CategoryTheory.congr_fun
    (congrArg (fun g ↦ NatTrans.app g m) (diagonalChart_natural f n)) x
  exact w ▸ hm

private lemma weak_diagonalBoundary {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (hw : ∀ n, Weak ((rows.map f).app n)) (n : ℕ) :
    Weak (mapSubcomplex _ (diagonalBoundary_map f n)) := by
  suffices H : ∀ (h : diagonalLayerBoundary X n ≤
      (diagonalLayerBoundary Y n).preimage (((rows.map f).app (op ⦋n⦌)) ▷ Δ[n])),
      Weak (mapSubcomplex _ h) from H _
  change ∀ (h : (diagonalSkeleton X n).preimage (diagonalChart X n) ≤
      ((diagonalSkeleton Y n).preimage (diagonalChart Y n)).preimage
        (((rows.map f).app (op ⦋n⦌)) ▷ Δ[n])), Weak (mapSubcomplex _ h)
  rw [diagonalChart_preimage, diagonalChart_preimage]
  intro h
  exact weak_unionProd _ ∂Δ[n] (partialDegeneracies_map (rows.map f) n n) h
    (hw _) (weak_partialDegeneracies (rows.map f) hw n n le_rfl)

private lemma weak_diagonalSkeleton {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (hw : ∀ n, Weak ((rows.map f).app n)) (n : ℕ) :
    Weak (mapSubcomplex _ (diagonalSkeleton_map f n)) := by
  induction n with
  | zero =>
    apply weak_map_empty
    all_goals
      intro m
      refine ⟨fun t ↦ ?_⟩
      have h := t.property
      simp [diagonalSkeleton] at h
  | succ n ih =>
    let F := bisimplicialDiagonal.map f
    let lX := preimageRestriction (diagonalChart X n) (diagonalSkeleton X n)
    let lY := preimageRestriction (diagonalChart Y n) (diagonalSkeleton Y n)
    let b := ((rows.map f).app (op ⦋n⦌)) ▷ Δ[n]
    let g := mapSubcomplex b (diagonalBoundary_map f n)
    let g₁ := mapSubcomplex F (diagonalSkeleton_map f n)
    let g₂ := mapSubcomplex F (diagonalSkeleton_map f (n + 1))
    refine realizationWeakEquivalenceOfPushout (diagonalAttachment_isPushout X n).flip
      (diagonalAttachment_isPushout Y n).flip g b g₁ g₂ ?_ ?_ ?_ ?_
      (weak_diagonalBoundary f hw n) (weak_whiskerRight (hw _) _) ih
    · exact rfl
    · change lX ≫ g₁ = g ≫ lY
      apply (cancel_mono (diagonalSkeleton Y n).ι).mp
      rw [Category.assoc, mapSubcomplex_ι, ← Category.assoc lX,
        show lX ≫ (diagonalSkeleton X n).ι = (diagonalLayerBoundary X n).ι ≫ diagonalChart X n from rfl,
        Category.assoc, diagonalChart_natural]
      rw [Category.assoc g, show lY ≫ (diagonalSkeleton Y n).ι =
        (diagonalLayerBoundary Y n).ι ≫ diagonalChart Y n from rfl,
        ← Category.assoc g, mapSubcomplex_ι, Category.assoc]
    · apply (cancel_mono (diagonalSkeleton Y (n + 1)).ι).mp
      change (diagonalAttachment X n ≫ g₂) ≫ (diagonalSkeleton Y (n+1)).ι =
        (b ≫ diagonalAttachment Y n) ≫ (diagonalSkeleton Y (n+1)).ι
      rw [Category.assoc, mapSubcomplex_ι, ← Category.assoc (diagonalAttachment X n),
        show diagonalAttachment X n ≫ (diagonalSkeleton X (n+1)).ι = diagonalChart X n from rfl,
        Category.assoc b, show diagonalAttachment Y n ≫ (diagonalSkeleton Y (n+1)).ι =
          diagonalChart Y n from rfl]
      exact diagonalChart_natural f n
    · exact mapSubcomplex_comp_homOfLE F _ _ _ _

private theorem weak_of_rows {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (hw : ∀ n, Weak ((rows.map f).app n)) : Weak (bisimplicialDiagonal.map f) := by
  have cover (Z : BisimplicialSet.{u}) (n : ℕ) (x : (diagSet Z) _⦋n⦌) :
      ∃ k, x ∈ (diagonalSkeleton Z k).obj _ := by
    exact ⟨n + 1, (mem_diagonalSkeleton_iff Z (n + 1) x).mpr
      ((column Z (op ⦋n⦌)).mem_skeleton x (Nat.lt_succ_self n))⟩
  exact realizationWeakEquivalenceOfStages (bisimplicialDiagonal.map f)
    (diagonalSkeleton X) (diagonalSkeleton Y) (diagonalSkeleton_mono X) (diagonalSkeleton_mono Y)
    (cover X) (cover Y) (fun n ↦ mapSubcomplex _ (diagonalSkeleton_map f n)) (fun _ ↦ rfl)
    (weak_diagonalSkeleton f hw)

theorem bisimplicialWeakEquivalence : TopologyBisimplicialSpec.bisimplicialWeakEquivalence.{u} := by
  intro X Y f h
  rcases h with h | h
  · exact weak_of_rows f h
  · exact weak_of_rows (transpose.map f) h

end DiagonalSkeleton

end KTheoryFoundations.Topology
