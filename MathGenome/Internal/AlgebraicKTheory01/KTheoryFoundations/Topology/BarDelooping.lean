import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CartesianDiagramFibers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BarDelooping
import Batteries.Tactic.OpenPrivate

/-! The regular bar contracts by duplicating its final vertex. For a
group-like Segal bar, its augmentation has cartesian transitions, so
SC09 identifies its realized fiber with the degree-zero row. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.Topology

open TopologyModelSpec
open private appendLastVertex includeBeforeLast_natural from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar
open private simplexInterpolation simplexInterpolation_map simplexInterpolation_continuous
  everyCoendRealizationPoint from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

set_option allowUnsafeReducibility true in
attribute [local reducible] appendLastVertex ReducedBarSpec.regularCoherentLeftModule

section RegularBar

/-- The ordinary realization of the rows of the regular bar. -/
private abbrev regularRows (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :=
  (ReducedBarSpec.regularCoherentLeftModule X).rows ⋙ TopologyModelSpec.realization

private abbrev ordinaryRows (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :=
  X.rows ⋙ TopologyModelSpec.realization

private def lastVertex (n : SimplexCategory) : ⦋0⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.const _ _ (Fin.last (n.len + 1))

private theorem lastVertex_natural {m n : SimplexCategory} (f : m ⟶ n) :
    lastVertex m ≫ appendLastVertex.map f = lastVertex n := by
  ext i : 3
  exact ReducedBarSpec.appendLastMap_last f

private def terminalEdge (n : SimplexCategory) : ⦋1⦌ ⟶ ⦋n.len + 1⦌ :=
  ReducedBarSpec.appendLastMap (SimplexCategory.const ⦋0⦌ n (Fin.last n.len))

private def conePoint (n : SimplexCategory) (t : I)
    (p : SimplexCategory.toTop.{u}.obj n) :
    SimplexCategory.toTop.{u}.obj ⦋n.len + 1⦌ :=
  simplexInterpolation t (SimplexCategory.toTop.map (ReducedBarSpec.includeBeforeLast n) p)
    (SimplexCategory.toTop.map (lastVertex n) default)

private theorem conePoint_continuous (n : SimplexCategory) :
    Continuous (fun p : I × SimplexCategory.toTop.{u}.obj n ↦ conePoint n p.1 p.2) := by
  let D := SimplexCategory.toTop.{u}.obj n
  let E := SimplexCategory.toTop.{u}.obj ⦋n.len + 1⦌
  let f : D ⟶ E := SimplexCategory.toTop.map (ReducedBarSpec.includeBeforeLast n)
  let q : E := SimplexCategory.toTop.map (lastVertex n) default
  let g : I × D → I × (E × E) := fun p ↦ (p.1, f p.2, q)
  have hg : Continuous g :=
    continuous_fst.prodMk ((f.hom.continuous.comp continuous_snd).prodMk continuous_const)
  change Continuous (fun p : I × D ↦ simplexInterpolation.{u} p.1 (f p.2) q)
  exact Continuous.comp (f := g) (g := fun p : I × (E × E) ↦
    simplexInterpolation.{u} p.1 p.2.1 p.2.2)
    (simplexInterpolation_continuous.{u} ⦋n.len + 1⦌) hg

private theorem conePoint_natural {m n : SimplexCategory} (f : m ⟶ n)
    (t : I) (p : SimplexCategory.toTop.{u}.obj m) :
    SimplexCategory.toTop.map (appendLastVertex.map f) (conePoint m t p) =
      conePoint n t (SimplexCategory.toTop.map f p) := by
  rw [conePoint, simplexInterpolation_map, conePoint]
  congr 1
  · let F := SimplexCategory.toTop.{u}
    have h := ((F.map_comp (ReducedBarSpec.includeBeforeLast m) (appendLastVertex.map f)).symm.trans
      ((congrArg F.map (includeBeforeLast_natural f).symm).trans
        (F.map_comp f (ReducedBarSpec.includeBeforeLast n))))
    exact ConcreteCategory.congr_hom h p
  · let F := SimplexCategory.toTop.{u}
    exact ConcreteCategory.congr_hom ((F.map_comp (lastVertex m) (appendLastVertex.map f)).symm.trans
      (congrArg F.map (lastVertex_natural f))) default

private theorem conePoint_zero (n : SimplexCategory) (p : SimplexCategory.toTop.{u}.obj n) :
    conePoint n 0 p = SimplexCategory.toTop.map (ReducedBarSpec.includeBeforeLast n) p := by
  simp [conePoint, simplexInterpolation]
  rfl

private theorem conePoint_one (n : SimplexCategory) (p : SimplexCategory.toTop.{u}.obj n) :
    conePoint n 1 p = SimplexCategory.toTop.map (lastVertex n) default := by
  simp [conePoint, simplexInterpolation]
  rfl

private abbrev ordinaryRealization := HomotopyColimitSpec.realizeSimplicialSpace.{u}

private abbrev duplicateFinal (n : SimplexCategory) :
    ⦋n.len + 1 + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.σ (Fin.last (n.len + 1))

private def regularChartPath (X : ReducedBarSpec.ReducedSimplicialBar.{u}) (n : SimplexCategory) :
    TopCat.of ((regularRows X).obj (op n) × SimplexCategory.toTop.{u}.obj n) ⟶
      TopCat.of C(I, ordinaryRealization.obj (regularRows X)) := by
  let A := (regularRows X).obj (op n)
  let D := SimplexCategory.toTop.{u}.obj n
  let d : A ⟶ (regularRows X).obj (op ⦋n.len + 1⦌) :=
    (ordinaryRows X).map (duplicateFinal n).op
  let h : C((A × D) × I, (regularRows X).obj (op ⦋n.len + 1⦌) ×
      SimplexCategory.toTop.{u}.obj ⦋n.len + 1⦌) :=
    ⟨fun p ↦ (d p.1.1, conePoint n p.2 p.1.2),
      by
        let pr : (A × D) × I → I × D := fun p ↦ (p.2, p.1.2)
        have hp : Continuous pr := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
        have hc : Continuous (fun p : (A × D) × I ↦ conePoint n (pr p).1 (pr p).2) :=
          Continuous.comp (f := pr) (conePoint_continuous n) hp
        exact (d.hom.continuous.comp (continuous_fst.comp continuous_fst)).prodMk hc⟩
  exact TopCat.ofHom (((HomotopyColimitSpec.realizationInclusion (regularRows X)
    ⦋n.len + 1⦌).hom.comp h).curry)

private theorem duplicateFinal_natural {m n : SimplexCategory} (f : m ⟶ n) :
    appendLastVertex.map (appendLastVertex.map f) ≫ duplicateFinal n =
      duplicateFinal m ≫ appendLastVertex.map f := by
  ext i : 3
  cases i using Fin.lastCases with
  | last =>
    change (Fin.last (n.len + 1)).predAbove
        ((ReducedBarSpec.appendLastMap (ReducedBarSpec.appendLastMap f)).toOrderHom
          (Fin.last (m.len + 2))) =
      (ReducedBarSpec.appendLastMap f).toOrderHom
        ((Fin.last (m.len + 1)).predAbove (Fin.last (m.len + 2)))
    simp [Fin.predAbove_right_last]
  | cast i =>
    change (Fin.last (n.len + 1)).predAbove
        ((ReducedBarSpec.appendLastMap (ReducedBarSpec.appendLastMap f)).toOrderHom i.castSucc) =
      (ReducedBarSpec.appendLastMap f).toOrderHom
        ((Fin.last (m.len + 1)).predAbove i.castSucc)
    simp

private theorem ordinaryChart_relation (A : SimplicialObject TopCat.{u})
    {m n : SimplexCategory} (f : m ⟶ n)
    (x : A.obj (op n)) (p : SimplexCategory.toTop.{u}.obj m) :
    HomotopyColimitSpec.realizationInclusion A m (A.map f.op x, p) =
      HomotopyColimitSpec.realizationInclusion A n (x, SimplexCategory.toTop.map f p) :=
  ConcreteCategory.congr_hom (coend.condition (HomotopyColimitSpec.realizationIntegrand A) f) (x, p)

/-- The extra degeneracy extends each chart by a final vertex. The affine
path to that vertex respects the coend identifications. -/
private def regularContraction (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    ordinaryRealization.obj (regularRows X) ⟶
      TopCat.of C(I, ordinaryRealization.obj (regularRows X)) := by
  refine coend.desc (F := HomotopyColimitSpec.realizationIntegrand (regularRows X))
    (regularChartPath X) ?_
  intro m n f
  ext p : 1
  apply ContinuousMap.ext
  intro t
  change HomotopyColimitSpec.realizationInclusion (regularRows X) ⦋m.len + 1⦌
      ((ordinaryRows X).map (duplicateFinal m).op
        ((ordinaryRows X).map (appendLastVertex.map f).op p.1), conePoint m t p.2) =
    HomotopyColimitSpec.realizationInclusion (regularRows X) ⦋n.len + 1⦌
      ((ordinaryRows X).map (duplicateFinal n).op p.1,
        conePoint n t (SimplexCategory.toTop.map f p.2))
  rw [← conePoint_natural f]
  rw [← ordinaryChart_relation (regularRows X) (appendLastVertex.map f)]
  refine congrArg (fun z => HomotopyColimitSpec.realizationInclusion
    (regularRows X) ⦋m.len + 1⦌ (z, conePoint m t p.2)) ?_
  change (ordinaryRows X).map (duplicateFinal m).op
      ((ordinaryRows X).map (appendLastVertex.map f).op p.1) =
    (ordinaryRows X).map (appendLastVertex.map (appendLastVertex.map f)).op
      ((ordinaryRows X).map (duplicateFinal n).op p.1)
  simp only [← TopCat.comp_app, ← Functor.map_comp, ← op_comp]
  exact congrArg (fun k ↦ (ordinaryRows X).map k.op p.1) (duplicateFinal_natural f).symm

private theorem regularContraction_apply (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (n : SimplexCategory) (x : (regularRows X).obj (op n))
    (p : SimplexCategory.toTop.{u}.obj n) (t : I) :
    regularContraction X (HomotopyColimitSpec.realizationInclusion (regularRows X) n (x, p)) t =
      HomotopyColimitSpec.realizationInclusion (regularRows X) ⦋n.len + 1⦌
        ((ordinaryRows X).map (duplicateFinal n).op x, conePoint n t p) :=
  by
    change (HomotopyColimitSpec.realizationInclusion (regularRows X) n ≫ regularContraction X)
      (x, p) t = regularChartPath X n (x, p) t
    have hh : HomotopyColimitSpec.realizationInclusion (regularRows X) n ≫
        regularContraction X = regularChartPath X n := coend.ι_desc _ _ n
    rw [hh]

private theorem includeBeforeLast_duplicateFinal (n : SimplexCategory) :
    appendLastVertex.map (ReducedBarSpec.includeBeforeLast n) ≫ duplicateFinal n =
      𝟙 (appendLastVertex.obj n) := by
  ext i : 3
  cases i using Fin.lastCases with
  | last =>
    change (Fin.last (n.len + 1)).predAbove
      ((ReducedBarSpec.appendLastMap (ReducedBarSpec.includeBeforeLast n)).toOrderHom
        (Fin.last (n.len + 1))) = Fin.last (n.len + 1)
    simp [Fin.predAbove_right_last]
  | cast i =>
    change (Fin.last (n.len + 1)).predAbove
      ((ReducedBarSpec.appendLastMap (ReducedBarSpec.includeBeforeLast n)).toOrderHom i.castSucc) =
      i.castSucc
    rw [ReducedBarSpec.appendLastMap_castSucc, Fin.predAbove_last_castSucc]
    rfl

private theorem lastVertex_duplicateFinal (n : SimplexCategory) :
    appendLastVertex.map (lastVertex n) ≫ duplicateFinal n =
      SimplexCategory.σ 0 ≫ lastVertex n := by
  ext i : 3
  change (Fin.last (n.len + 1)).predAbove
    ((ReducedBarSpec.appendLastMap (lastVertex n)).toOrderHom i) = Fin.last (n.len + 1)
  cases i using Fin.lastCases with
  | last =>
    change (Fin.last (n.len + 1)).predAbove
      ((ReducedBarSpec.appendLastMap (lastVertex n)).toOrderHom (Fin.last (0 + 1))) = _
    rw [ReducedBarSpec.appendLastMap_last, Fin.predAbove_right_last]
  | cast i =>
    rw [ReducedBarSpec.appendLastMap_castSucc, Fin.predAbove_last_castSucc]
    rfl

private def regularUnit (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    (regularRows X).obj (op ⦋0⦌) :=
  (ReducedBarSpec.monoidalUnit (ReducedBarSpec.realizedRows X))

private def regularBasepoint (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    ordinaryRealization.obj (regularRows X) :=
  HomotopyColimitSpec.realizedStageInclusion (regularRows X) ⦋0⦌ (regularUnit X)

private theorem regularContraction_zero (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (z : ordinaryRealization.obj (regularRows X)) : regularContraction X z 0 = z := by
  obtain ⟨n, ⟨x, p⟩, rfl⟩ := everyCoendRealizationPoint (regularRows X) z
  rw [regularContraction_apply, conePoint_zero]
  rw [← ordinaryChart_relation (regularRows X) (ReducedBarSpec.includeBeforeLast n)]
  refine congrArg (fun z => HomotopyColimitSpec.realizationInclusion (regularRows X) n (z, p)) ?_
  change (ordinaryRows X).map (appendLastVertex.map (ReducedBarSpec.includeBeforeLast n)).op
    ((ordinaryRows X).map (duplicateFinal n).op x) = x
  rw [← TopCat.comp_app, ← Functor.map_comp, ← op_comp, includeBeforeLast_duplicateFinal]
  simp

private theorem regularContraction_one (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (z : ordinaryRealization.obj (regularRows X)) :
    regularContraction X z 1 = regularBasepoint X := by
  obtain ⟨n, ⟨x, p⟩, rfl⟩ := everyCoendRealizationPoint (regularRows X) z
  rw [regularContraction_apply, conePoint_one]
  rw [← ordinaryChart_relation (regularRows X) (lastVertex n)]
  change HomotopyColimitSpec.realizationInclusion (regularRows X) ⦋0⦌
    ((ordinaryRows X).map (appendLastVertex.map (lastVertex n)).op
      ((ordinaryRows X).map (duplicateFinal n).op x), default) =
    HomotopyColimitSpec.realizationInclusion (regularRows X) ⦋0⦌
      (regularUnit X, HomotopyColimitSpec.simplexFirstVertex ⦋0⦌)
  congr 1
  apply Prod.ext
  · change (ordinaryRows X).map (appendLastVertex.map (lastVertex n)).op
        ((ordinaryRows X).map (duplicateFinal n).op x) = regularUnit X
    rw [← TopCat.comp_app, ← Functor.map_comp, ← op_comp, lastVertex_duplicateFinal,
      op_comp, Functor.map_comp, TopCat.comp_app]
    exact congrArg ((ordinaryRows X).map (SimplexCategory.σ 0).op)
      ((ReducedBarSpec.realizedRows X).eq_zero ((ordinaryRows X).map (lastVertex n).op x))
  · exact Subsingleton.elim _ _

private def regularBarContraction (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    (ContinuousMap.id (ordinaryRealization.obj (regularRows X))).Homotopy
      (ContinuousMap.const _ (regularBasepoint X)) where
  toContinuousMap := (regularContraction X).hom.uncurry.comp ContinuousMap.prodSwap
  map_zero_left := regularContraction_zero X
  map_one_left := regularContraction_one X

end RegularBar

section PathFibers

open P202Specs.Topology (UnitCube CubeBoundary)
open private continuous_kification_of_small_compact cubeBoundary_closed
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback

private def forgetKification (A : TopCat.{u}) : C(kification A, A) :=
  @ContinuousMap.mk _ _ (kification A).str A.str id
    (ReducedBarSpec.continuous_from_kification (A := A) (B := A) continuous_id)

private theorem forgetKification_weakEquivalence (A : TopCat.{u}) :
    IsWeakEquivalence (forgetKification A) := by
  apply (RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mpr
  intro n b v hb
  let w : C(UnitCube n, kification A) :=
    @ContinuousMap.mk _ _ _ (kification A).str v (continuous_kification_of_small_compact v)
  refine ⟨w, fun x ↦ hb x |>.symm, ?_⟩
  have h : (forgetKification A).comp w = v := by ext x; rfl
  rw [h]
  exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩

open private weakHomotopyEquivalence_of_precomp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open P202.Topology (weakHomotopyEquivalence_comp)

private theorem compareKification {A B : TopCat.{u}} (f : C(A, B))
    (fk : C(kification A, kification B))
    (h : (forgetKification B).comp fk = f.comp (forgetKification A))
    (hf : IsWeakEquivalence fk) : IsWeakEquivalence f := by
  apply (whiteheadCompatibility f).mpr
  apply weakHomotopyEquivalence_of_precomp (forgetKification A) f
    ((whiteheadCompatibility _).mp (forgetKification_weakEquivalence A))
  rw [← h]
  exact weakHomotopyEquivalence_comp _ _ ((whiteheadCompatibility _).mp hf)
    ((whiteheadCompatibility _).mp (forgetKification_weakEquivalence B))

private def constPoint (B : TopCat.{u}) (y : B) : TopCat.of PUnit.{u + 1} ⟶ B :=
  TopCat.ofHom (ContinuousMap.const _ y)

private def fiberPullbackHomeo {A B : TopCat.{u}} (f : A ⟶ B) (y : B) :
    HomotopyFiber f.hom y ≃ₜ PathPullbackSpec.subspace f (constPoint B y) where
  toFun p := ⟨(p.val.1, PUnit.unit, p.val.2), p.property⟩
  invFun p := ⟨(p.val.1, p.val.2.2), p.property⟩
  left_inv p := rfl
  right_inv := by rintro ⟨⟨x, ⟨⟩, p⟩, hp⟩; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).comp continuous_subtype_val

/-- A weak equivalence of the total and base spaces induces a weak
equivalence of the actual path fibers in a commuting square. -/
private theorem fiberMap_weakEquivalence {A B A' B' : TopCat.{u}}
    {f : A ⟶ B} {g : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    (h : f ≫ b = a ≫ g) (y : B) (ha : IsWeakEquivalence a.hom)
    (hb : IsWeakEquivalence b.hom) :
    IsWeakEquivalence (TopologyModelSpec.fiberMap a.hom b.hom (congrArg TopCat.Hom.hom h) y) := by
  let Q := PathPullbackSpec.subspace f (constPoint B y)
  let Q' := PathPullbackSpec.subspace g (constPoint B' (b y))
  let e := fiberPullbackHomeo f y
  let e' := fiberPullbackHomeo g (b y)
  let F := TopologyModelSpec.fiberMap a.hom b.hom (congrArg TopCat.Hom.hom h) y
  let F' : C(Q, Q') := (e' : C(_, _)).comp (F.comp (e.symm : C(_, _)))
  let k := PathPullbackSpec.map (f := f) (f' := g)
    (g := constPoint B y) (g' := constPoint B' (b y)) a (𝟙 _) b h (by ext; rfl)
  have hk : IsWeakEquivalence k.hom := by
    apply (RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mpr
    exact PathPullback.map_hasRelativeCubeLifting a _ b h _
      ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp ha)
      ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp
        ((whiteheadCompatibility _).mpr
          (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl PUnit))))
      ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp hb)
  have hF' : IsWeakEquivalence F' := compareKification F' k.hom (by ext p <;> rfl) hk
  have hh : (e'.symm : C(_, _)).comp (F'.comp (e : C(_, _))) = F := by
    ext p
    change e'.symm (e' (F (e.symm (e p)))) = F p
    simp
  change IsWeakEquivalence F
  rw [← hh]
  apply (whiteheadCompatibility _).mpr
  exact weakHomotopyEquivalence_comp _ _
    (weakHomotopyEquivalence_comp _ _
      (P202.Topology.homeomorph_weakHomotopyEquivalence e) ((whiteheadCompatibility _).mp hF'))
    (P202.Topology.homeomorph_weakHomotopyEquivalence e'.symm)

end PathFibers

section RealizationComparison

open private compactlyGenerated_prod_of_compact
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private def kificationHomeo (A : TopCat.{u}) [CompactlyGeneratedSpace A] :
    A ≃ₜ kification A where
  toEquiv := Equiv.refl A
  continuous_toFun := ReducedBarSpec.continuous_into_kification (A := A) (B := A) continuous_id
  continuous_invFun := (forgetKification A).continuous

private def chartHomeo (A : TopCat.{u}) [CompactlyGeneratedSpace A] (n : SimplexCategory) :
    (A × SimplexCategory.toTop.{u}.obj n) ≃ₜ
      ReducedBarSpec.kProd (kification A) (SimplexCategory.toTop.{u}.obj n) := by
  let D := SimplexCategory.toTop.{u}.obj n
  let : CompactlyGeneratedSpace (kification A) := ReducedBarSpec.kification_cg A
  let e : D ≃ₜ StdSimplex ℝ (Fin (n.len + 1)) := Homeomorph.ulift
  let : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space D := e.isEmbedding.t2Space
  let : CompactSpace D := e.symm.compactSpace
  let : CompactlyGeneratedSpace (kification A × D) := compactlyGenerated_prod_of_compact
  exact ((kificationHomeo A).prodCongr (Homeomorph.refl D)).trans
    (kificationHomeo (TopCat.of (kification A × D)))

private def barIntegrandIso (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    HomotopyColimitSpec.realizationIntegrand (ordinaryRows X) ≅
      ReducedBarSpec.realizationDiagram (ReducedBarSpec.realizedRows X).space := by
  letI (n : SimplexCategoryᵒᵖ) : CompactlyGeneratedSpace ((ordinaryRows X).obj n) :=
    compactlyGeneratedRealization _
  exact NatIso.ofComponents
    (fun n ↦ NatIso.ofComponents (fun m ↦ TopCat.isoOfHomeo (chartHomeo ((ordinaryRows X).obj n) m))
      (by intro m m' f; ext p : 1; rfl))
    (by intro n n' f; ext m p : 2; rfl)

private def ordinaryToBar (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    ordinaryRealization.obj (ordinaryRows X) ≅
      ReducedBarSpec.realize (ReducedBarSpec.realizedRows X).space :=
  (coendFunctor _ _).mapIso (barIntegrandIso X)

private theorem ordinaryToBar_apply (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (n : SimplexCategory) (x : (ordinaryRows X).obj (op n))
    (p : SimplexCategory.toTop.{u}.obj n) :
    (ordinaryToBar X).hom (HomotopyColimitSpec.realizationInclusion (ordinaryRows X) n (x, p)) =
      ReducedBarSpec.characteristic (ReducedBarSpec.realizedRows X).space n (x, p) :=
  ConcreteCategory.congr_hom (coend.ι_map (barIntegrandIso X).hom n) (x, p)

private abbrev regularProjection (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    regularRows X ⟶ ordinaryRows X :=
  Functor.whiskerRight (ReducedBarSpec.regularCoherentLeftModule X).augmentation
    TopologyModelSpec.realization

private abbrev regularProjectionRealized (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :=
  ordinaryRealization.map (regularProjection X)

private def regularAugmentationBased (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    BasedMap (regularBasepoint X) (ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X)) where
  map := ((regularProjectionRealized X) ≫ (ordinaryToBar X).hom).hom
  point := by
    have h := ConcreteCategory.congr_hom (HomotopyColimitSpec.realizedStageInclusion_naturality
      (regularProjection X) ⦋0⦌) (regularUnit X)
    change (ordinaryToBar X).hom (regularProjectionRealized X
      (HomotopyColimitSpec.realizedStageInclusion (regularRows X) ⦋0⦌ (regularUnit X))) = _
    rw [show regularProjectionRealized X
        (HomotopyColimitSpec.realizedStageInclusion (regularRows X) ⦋0⦌ (regularUnit X)) =
        HomotopyColimitSpec.realizedStageInclusion (ordinaryRows X) ⦋0⦌
          ((regularProjection X).app (op ⦋0⦌) (regularUnit X)) from h]
    change (ordinaryToBar X).hom
      (HomotopyColimitSpec.realizationInclusion (ordinaryRows X) ⦋0⦌
        ((regularProjection X).app (op ⦋0⦌) (regularUnit X),
          HomotopyColimitSpec.simplexFirstVertex ⦋0⦌)) = _
    rw [ordinaryToBar_apply]
    exact congrArg (fun z ↦ ReducedBarSpec.characteristic (ReducedBarSpec.realizedRows X).space
      ⦋0⦌ (z, HomotopyColimitSpec.simplexFirstVertex ⦋0⦌))
      ((ReducedBarSpec.realizedRows X).eq_zero _)

end RealizationComparison

section ContractibleSource

open P202.Topology (weakHomotopyEquivalence_comp weakHomotopyEquivalence_of_comp
  homeomorph_weakHomotopyEquivalence weakHomotopyEquivalence_of_deformation)

private theorem weakEquivalence_of_comp {A B D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    (f : C(A, B)) (g : C(B, D)) (hg : IsWeakEquivalence g)
    (hgf : IsWeakEquivalence (g.comp f)) : IsWeakEquivalence f :=
  (whiteheadCompatibility _).mpr
    (weakHomotopyEquivalence_of_comp f g
      ((whiteheadCompatibility _).mp hg) ((whiteheadCompatibility _).mp hgf))

private theorem composeWeakEquivalences {A B D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    (f : C(A, B)) (g : C(B, D)) (hf : IsWeakEquivalence f)
    (hg : IsWeakEquivalence g) : IsWeakEquivalence (g.comp f) :=
  (whiteheadCompatibility _).mpr
    (weakHomotopyEquivalence_comp f g ((whiteheadCompatibility _).mp hf)
      ((whiteheadCompatibility _).mp hg))

private theorem homeomorphWeakEquivalence {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    IsWeakEquivalence (e : C(A, B)) :=
  (whiteheadCompatibility _).mpr (homeomorph_weakHomotopyEquivalence e)

private def pointFiberLoops (B : TopCat.{u}) (y : B) :
    Loops y ≃ₜ HomotopyFiber (constPoint B y).hom y where
  toFun p := ⟨(PUnit.unit, p.toContinuousMap), p.source, p.target⟩
  invFun p := ⟨p.val.2, p.property.1, p.property.2⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟨⟩, p⟩, hp⟩; rfl
  continuous_toFun :=
    (continuous_const.prodMk continuous_induced_dom).subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_snd.comp continuous_subtype_val)

private theorem pointInclusion_weakEquivalence {A : TopCat.{u}} (x : A)
    (H : (ContinuousMap.id A).Homotopy (ContinuousMap.const _ x)) :
    IsWeakEquivalence (constPoint A x).hom := by
  let r : C(A, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit
  let j := (constPoint A x).hom
  have hjr : j.comp r = ContinuousMap.const _ x := rfl
  have hr : IsWeakEquivalence r := (whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_of_deformation r j (fun _ ↦ rfl) (by simpa only [hjr] using H))
  apply weakEquivalence_of_comp j r hr
  exact homeomorphWeakEquivalence (Homeomorph.refl (TopCat.of PUnit.{u + 1}))

private theorem loopsToFiber_weakEquivalence {A B : TopCat.{u}}
    {x : A} {y : B} (f : BasedMap x y)
    (H : (ContinuousMap.id A).Homotopy (ContinuousMap.const _ x)) :
    IsWeakEquivalence (loopsToFiber f).map := by
  let g : A ⟶ B := TopCat.ofHom f.map
  have h : constPoint B y ≫ 𝟙 B = constPoint A x ≫ g := by
    ext p
    exact f.point.symm
  let m := TopologyModelSpec.fiberMap (constPoint A x).hom (TopCat.Hom.hom (𝟙 B))
    (congrArg TopCat.Hom.hom h) y
  have hm : IsWeakEquivalence m := fiberMap_weakEquivalence (constPoint A x) (𝟙 B)
    h y (pointInclusion_weakEquivalence x H) (homeomorphWeakEquivalence (Homeomorph.refl B))
  have hcomp : m.comp (pointFiberLoops B y : C(_, _)) = (loopsToFiber f).map := by
    ext p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      rfl
  rw [← hcomp]
  exact composeWeakEquivalences _ _ (homeomorphWeakEquivalence (pointFiberLoops B y)) hm

private def reverseLoops {B : Type*} [TopologicalSpace B] (y : B) : Loops y ≃ₜ Loops y where
  toFun := Path.symm
  invFun := Path.symm
  left_inv := Path.symm_symm
  right_inv := Path.symm_symm
  continuous_toFun := Path.continuous_symm
  continuous_invFun := Path.continuous_symm

end ContractibleSource

section EdgeComparison

open private weakHomotopyEquivalence_of_precomp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

local instance realizedFirstRowCompactlyGenerated (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    CompactlyGeneratedSpace ((ReducedBarSpec.realizedRows X).space.obj (op ⦋1⦌)) :=
  ReducedBarSpec.kification_cg _

private abbrev barStage (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :=
  HomotopyColimitSpec.realizedStageInclusion (regularRows X) ⦋0⦌

private theorem initialEdgeCoords (t : I) :
    conePoint.{u} (⦋0⦌) t (HomotopyColimitSpec.simplexFirstVertex ⦋0⦌) =
      (ULift.up (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up t))) := by
  apply ULift.ext
  apply StdSimplex.homeomorphI.injective
  apply Subtype.ext
  change (StdSimplex.homeomorphI (conePoint (⦋0⦌) t
    (HomotopyColimitSpec.simplexFirstVertex ⦋0⦌)).down : ℝ) =
    (StdSimplex.homeomorphI (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up t)) : ℝ)
  have h : StdSimplex.homeomorphI (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up t)) = t := by
    change StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t) = t
    exact StdSimplex.homeomorphI.apply_symm_apply t
  rw [h, StdSimplex.homeomorphI_apply_coe]
  change (convexCombPair (R := ℝ) (unitInterval.symm t) t _ _ _
      ((StdSimplex.single 0).map (ReducedBarSpec.includeBeforeLast ⦋0⦌).toOrderHom)
      ((default : SimplexCategory.toTop.{u}.obj ⦋0⦌).down.map
        (lastVertex ⦋0⦌).toOrderHom)).weights (1 : Fin 2) = (t : ℝ)
  have he : (default : SimplexCategory.toTop.{u}.obj ⦋0⦌).down = StdSimplex.single 0 :=
    Subsingleton.elim _ _
  rw [he, StdSimplex.map_single, StdSimplex.map_single]
  change (convexCombPair (R := ℝ) (unitInterval.symm t) t _ _ _
    (StdSimplex.single (0 : Fin 2)) (StdSimplex.single (1 : Fin 2))).weights 1 = (t : ℝ)
  simp [StdSimplex.weights_convexCombPair, StdSimplex.weights_single]

private theorem duplicateFinal_aug_zero :
    ReducedBarSpec.includeBeforeLast ⦋1⦌ ≫ duplicateFinal ⦋0⦌ = 𝟙 ⦋1⦌ := by
  ext i : 3
  exact Fin.predAbove_last_castSucc

private theorem projectedContraction_apply (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (x : (regularRows X).obj (op ⦋0⦌)) (t : I) :
    (regularAugmentationBased X).map (regularContraction X (barStage X x) t) =
      ReducedBarSpec.edge (ReducedBarSpec.realizedRows X) x t := by
  change (ordinaryToBar X).hom (regularProjectionRealized X
    (regularContraction X
      (HomotopyColimitSpec.realizationInclusion (regularRows X) ⦋0⦌
        (x, HomotopyColimitSpec.simplexFirstVertex ⦋0⦌)) t)) = _
  rw [regularContraction_apply]
  let q := conePoint (⦋0⦌) t (HomotopyColimitSpec.simplexFirstVertex ⦋0⦌)
  let z := (ordinaryRows X).map (duplicateFinal ⦋0⦌).op x
  have h := ConcreteCategory.congr_hom (HomotopyColimitSpec.realizationInclusion_naturality
    (regularProjection X) ⦋1⦌) (z, q)
  change regularProjectionRealized X
      (HomotopyColimitSpec.realizationInclusion (regularRows X) ⦋1⦌ (z, q)) =
    HomotopyColimitSpec.realizationInclusion (ordinaryRows X) ⦋1⦌
      ((ordinaryRows X).map (ReducedBarSpec.includeBeforeLast ⦋1⦌).op z, q) at h
  rw [h, ordinaryToBar_apply]
  have hx : (ordinaryRows X).map (ReducedBarSpec.includeBeforeLast ⦋1⦌).op z = x := by
    dsimp only [z]
    rw [← TopCat.comp_app, ← Functor.map_comp, ← op_comp, duplicateFinal_aug_zero]
    simp
  rw [hx]
  exact congrArg (fun p ↦ ReducedBarSpec.characteristic (ReducedBarSpec.realizedRows X).space
    ⦋1⦌ (x, p)) (initialEdgeCoords.{u} t)

private def stageHomotopyFiber (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    (regularRows X).obj (op ⦋0⦌) ≃ₜ
      HomotopyFiber ((regularProjection X).app (op ⦋0⦌)).hom
        (ReducedBarSpec.realizedRows X).zero where
  toFun x := ⟨(x, ContinuousMap.const _ (ReducedBarSpec.realizedRows X).zero),
    ((ReducedBarSpec.realizedRows X).eq_zero _).symm, rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      exact ((ReducedBarSpec.realizedRows X).eq_zero _).symm
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

private abbrev ordinaryBarBasepoint (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :=
  HomotopyColimitSpec.realizedStageInclusion (ordinaryRows X) ⦋0⦌ (ReducedBarSpec.realizedRows X).zero

private theorem ordinaryBarBasepoint_apply (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    (ordinaryToBar X).hom (ordinaryBarBasepoint X) =
      ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X) :=
  ordinaryToBar_apply X ⦋0⦌ _ _

private abbrev regularBarAugmentation (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :=
  regularProjectionRealized X ≫ (ordinaryToBar X).hom

private def mapFiberAt {A B A' B' : TopCat.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g) (y : B) (y' : B') (hy : b y = y') :
    C(HomotopyFiber f.hom y, HomotopyFiber g.hom y') where
  toFun p := ⟨(a p.val.1, b.hom.comp p.val.2),
    (congrArg b p.property.1).trans (ConcreteCategory.congr_hom h p.val.1),
    (congrArg b p.property.2).trans hy⟩
  continuous_toFun :=
    (((a.hom.continuous.comp continuous_fst).prodMk
      ((ContinuousMap.continuous_postcomp b.hom).comp continuous_snd)).comp
     continuous_subtype_val).subtype_mk _

private theorem mapFiberAt_weakEquivalence {A B A' B' : TopCat.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ g) (y : B) (y' : B') (hy : b y = y')
    (ha : IsWeakEquivalence a.hom) (hb : IsWeakEquivalence b.hom) :
    IsWeakEquivalence (mapFiberAt a b h y y' hy) := by
  subst y'
  exact fiberMap_weakEquivalence a b h y ha hb

private def realizedFiberToBar (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    C(HomotopyFiber (regularProjectionRealized X).hom (ordinaryBarBasepoint X),
      HomotopyFiber (regularAugmentationBased X).map
        (ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X))) :=
  mapFiberAt (f := regularProjectionRealized X) (g := regularBarAugmentation X)
    (𝟙 _) (ordinaryToBar X).hom (by simp) _ _ (ordinaryBarBasepoint_apply X)

private theorem realizedFiberToBar_weakEquivalence (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    IsWeakEquivalence (realizedFiberToBar X) :=
  mapFiberAt_weakEquivalence (𝟙 _) _ _ _ _ _
    (homeomorphWeakEquivalence (Homeomorph.refl _))
    (homeomorphWeakEquivalence (TopCat.homeoOfIso (ordinaryToBar X)))

private abbrev degreeZeroFiberComparison (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    C((regularRows X).obj (op ⦋0⦌), HomotopyFiber (regularAugmentationBased X).map
      (ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X))) :=
  (realizedFiberToBar X).comp ((HomotopyColimitSpec.realizedStageFiberMap
    (regularProjection X) ⦋0⦌ (ReducedBarSpec.realizedRows X).zero).comp
      (stageHomotopyFiber X : C((regularRows X).obj (op ⦋0⦌), _)))

private theorem degreeZeroFiberComparison_weakEquivalence
    (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (h : CartesianDiagramFibersSpec.HasCartesianTransitions.{u,0,0} (regularProjection X)) :
    IsWeakEquivalence (degreeZeroFiberComparison X) := by
  have hc := realizedFiberComparison.{u} (ReducedBarSpec.regularCoherentLeftModule X).augmentation h
    ⦋0⦌ (ReducedBarSpec.realizedRows X).zero
  exact composeWeakEquivalences _ _
    (composeWeakEquivalences _ _ (homeomorphWeakEquivalence (stageHomotopyFiber X)) hc)
    (realizedFiberToBar_weakEquivalence X)

private theorem degreeZeroFiberComparison_apply (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (x : (regularRows X).obj (op ⦋0⦌)) :
    (degreeZeroFiberComparison X x).val =
      (barStage X x, ContinuousMap.const _ (ReducedBarSpec.basepoint
        (ReducedBarSpec.realizedRows X))) := by
  apply Prod.ext
  · rfl
  · ext t
    exact ordinaryBarBasepoint_apply X

private def stageEdgeLoop (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    C((regularRows X).obj (op ⦋0⦌),
      ReducedBarSpec.groupCompletion (ReducedBarSpec.realizedRows X)) := by
  let A := (regularRows X).obj (op ⦋0⦌)
  let : CompactlyGeneratedSpace A := compactlyGeneratedRealization _
  exact (ReducedBarSpec.completionUnit (ReducedBarSpec.realizedRows X)).comp
    (kificationHomeo A : C(A, kification A))

/-- Moving a degree-zero point along the contraction leaves a path back to
the basepoint. At the end this is the reversed edge loop. -/
private def stageFiberHomotopy (X : ReducedBarSpec.ReducedSimplicialBar.{u}) :
    (degreeZeroFiberComparison X).Homotopy
      ((loopsToFiber (regularAugmentationBased X)).map.comp
        ((reverseLoops (ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X)) :
          C(Loops (ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X)),
            Loops (ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X)))).comp
          (stageEdgeLoop X))) := by
  let A := (regularRows X).obj (op ⦋0⦌)
  let Y := ReducedBarSpec.realize (ReducedBarSpec.realizedRows X).space
  let f := (regularAugmentationBased X).map
  let y := ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X)
  let v : C(I × A, ordinaryRealization.obj (regularRows X)) :=
    (regularBarContraction X).toContinuousMap.comp
      ((ContinuousMap.id I).prodMap (barStage X).hom)
  let r : C(I × A, C(I, Y)) := ContinuousMap.curry
    ⟨fun p : (I × A) × I ↦ f (v (p.1.1 * unitInterval.symm p.2, p.1.2)),
      f.continuous.comp (v.continuous.comp
        (((continuous_fst.comp continuous_fst).mul
          (unitInterval.continuous_symm.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)))⟩
  have hr (s : I) (x : A) (t : I) :
      r (s, x) t = ReducedBarSpec.edge (ReducedBarSpec.realizedRows X) x
        (s * unitInterval.symm t) :=
    projectedContraction_apply X x _
  refine {
    toContinuousMap := ⟨fun p ↦ ⟨(v p, r p), ?_, ?_⟩,
      (v.continuous.prodMk r.continuous).subtype_mk _⟩
    map_zero_left := ?_
    map_one_left := ?_ }
  · change f (v (p.1 * unitInterval.symm 0, p.2)) = f (v p)
    simp
  · change r (p.1, p.2) 1 = y
    rw [hr, unitInterval.symm_one, mul_zero]
    exact (ReducedBarSpec.edge_endpoints _ _).1
  · intro x
    apply Subtype.ext
    rw [degreeZeroFiberComparison_apply]
    apply Prod.ext
    · exact regularContraction_zero X (barStage X x)
    · ext t
      rw [ContinuousMap.const_apply, hr, zero_mul]
      exact (ReducedBarSpec.edge_endpoints _ _).1
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · exact regularContraction_one X (barStage X x)
    · ext t
      change r (1, x) t = ReducedBarSpec.edge (ReducedBarSpec.realizedRows X) x
        (unitInterval.symm t)
      rw [hr, one_mul]

private theorem edgeLoop_weakEquivalence_of_cartesian
    (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (h : CartesianDiagramFibersSpec.HasCartesianTransitions.{u,0,0} (regularProjection X)) :
    IsWeakEquivalence (ReducedBarSpec.completionUnit (ReducedBarSpec.realizedRows X)) := by
  let f := stageEdgeLoop X
  let y := ReducedBarSpec.basepoint (ReducedBarSpec.realizedRows X)
  let r : C(Loops y, Loops y) := reverseLoops y
  let g := (loopsToFiber (regularAugmentationBased X)).map
  have hgrf : IsWeakEquivalence (g.comp (r.comp f)) :=
    (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_of_homotopic
      ⟨stageFiberHomotopy X⟩ ((whiteheadCompatibility (degreeZeroFiberComparison X)).mp
        (degreeZeroFiberComparison_weakEquivalence X h)))
  have hf := weakEquivalence_of_comp f r (homeomorphWeakEquivalence (reverseLoops _))
    (weakEquivalence_of_comp (r.comp f) g
      (loopsToFiber_weakEquivalence (regularAugmentationBased X) (regularBarContraction X)) hgrf)
  let A := (regularRows X).obj (op ⦋0⦌)
  let : CompactlyGeneratedSpace A := compactlyGeneratedRealization _
  apply (whiteheadCompatibility _).mpr
  exact weakHomotopyEquivalence_of_precomp (kificationHomeo A : C(A, kification A)) _
      ((whiteheadCompatibility _).mp (homeomorphWeakEquivalence (kificationHomeo A)))
      ((whiteheadCompatibility _).mp hf)

end EdgeComparison

section TerminalTransition

open CartesianMonoidalCategory MonoidalCategory
open private weakHomotopyEquivalence_of_precomp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private theorem weakEquivalence_of_precomp {A B D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    (f : C(A, B)) (g : C(B, D)) (hf : IsWeakEquivalence f)
    (hgf : IsWeakEquivalence (g.comp f)) : IsWeakEquivalence g :=
  (whiteheadCompatibility _).mpr
    (weakHomotopyEquivalence_of_precomp f g
      ((whiteheadCompatibility _).mp hf) ((whiteheadCompatibility _).mp hgf))

private def terminalChart (X : ReducedBarSpec.ReducedSimplicialBar.{u}) (n : ℕ) :
    X.rows.obj (op ⦋n + 1⦌) ⟶ X.rows.obj (op ⦋n⦌) ⊗ X.rows.obj (op ⦋1⦌) :=
  lift (X.rows.map (ReducedBarSpec.includeBeforeLast ⦋n⦌).op)
    (X.rows.map (terminalEdge ⦋n⦌).op)

private theorem terminalEdge_eq (n : ℕ) :
    terminalEdge ⦋n⦌ = SimplexCategory.mkOfSucc (Fin.last n) := by
  ext i : 3
  fin_cases i
  · exact ReducedBarSpec.appendLastMap_castSucc (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) 0
  · exact ReducedBarSpec.appendLastMap_last (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

private theorem includeBeforeLast_spine {n : ℕ} (i : Fin n) :
    SimplexCategory.mkOfSucc i ≫ ReducedBarSpec.includeBeforeLast ⦋n⦌ =
      SimplexCategory.mkOfSucc i.castSucc := by
  ext j : 3
  fin_cases j <;> rfl

private theorem terminalChart_overSegal (X : ReducedBarSpec.ReducedSimplicialBar.{u}) (n : ℕ) :
    terminalChart X n ≫ (ReducedBarSpec.segalMap X n ⊗ₘ 𝟙 _) =
      ReducedBarSpec.segalMap X (n + 1) ≫ (ReducedBarSpec.splitFinalBarEdge X n).hom := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · funext i
    change (X.rows.map (SimplexCategory.mkOfSucc i).op).app k
        ((X.rows.map (ReducedBarSpec.includeBeforeLast ⦋n⦌).op).app k x) =
      (X.rows.map (SimplexCategory.mkOfSucc i.castSucc).op).app k x
    rw [← includeBeforeLast_spine i, op_comp, X.rows.map_comp, NatTrans.comp_app]
    rfl
  · change (X.rows.map (terminalEdge ⦋n⦌).op).app k x =
      (X.rows.map (SimplexCategory.mkOfSucc (Fin.last n)).op).app k x
    rw [terminalEdge_eq]

private theorem terminalChart_weakEquivalence (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) (n : ℕ) :
    IsWeakEquivalence (TopologyModelSpec.realization.map (terminalChart X n)).hom := by
  let R := TopologyModelSpec.realization.{u}
  let f := terminalChart X n
  let g := ReducedBarSpec.segalMap X n ⊗ₘ 𝟙 (X.rows.obj (op ⦋1⦌))
  have hg : IsWeakEquivalence (R.map g).hom :=
    realizationWeakEquivalenceOfProduct _ _ (hX n)
      (by rw [R.map_id]; exact homeomorphWeakEquivalence (Homeomorph.refl _))
  apply weakEquivalence_of_comp (R.map f).hom (R.map g).hom hg
  change IsWeakEquivalence ((R.map f ≫ R.map g).hom)
  rw [← R.map_comp, terminalChart_overSegal, R.map_comp]
  exact composeWeakEquivalences _ _ (hX (n + 1))
    (homeomorphWeakEquivalence
      (TopCat.homeoOfIso (R.mapIso (ReducedBarSpec.splitFinalBarEdge X n))))

private abbrev rowPair (X : ReducedBarSpec.ReducedSimplicialBar.{u}) (n : ℕ) :=
  TopCat.of ((ordinaryRows X).obj (op ⦋n⦌) × (regularRows X).obj (op ⦋0⦌))

private def realizedTerminalChart (X : ReducedBarSpec.ReducedSimplicialBar.{u}) (n : ℕ) :
    (regularRows X).obj (op ⦋n⦌) ⟶ rowPair X n :=
  TopCat.ofHom (((regularProjection X).app (op ⦋n⦌)).hom.prodMk
    ((ordinaryRows X).map (terminalEdge ⦋n⦌).op).hom)

private theorem realizedTerminalChart_weakEquivalence
    (X : ReducedBarSpec.ReducedSimplicialBar.{u}) (hX : ReducedBarSpec.IsSegal X) (n : ℕ) :
    IsWeakEquivalence (realizedTerminalChart X n).hom := by
  let A := X.rows.obj (op ⦋n⦌)
  let B := X.rows.obj (op ⦋1⦌)
  let R := TopologyModelSpec.realization.{u}
  obtain ⟨e, he⟩ := realizationProduct A B
  let q := forgetKification (rowPair X n)
  let c := R.map (terminalChart X n)
  have hc : (realizedTerminalChart X n).hom = q.comp (e.hom.hom.comp c.hom) := by
    apply ContinuousMap.ext
    intro x
    change ((regularProjection X).app (op ⦋n⦌) x,
      (ordinaryRows X).map (terminalEdge ⦋n⦌).op x) = e.hom (c x)
    rw [he]
    apply Prod.ext
    · change R.map (X.rows.map (ReducedBarSpec.includeBeforeLast ⦋n⦌).op) x =
        R.map (fst A B) (R.map (terminalChart X n) x)
      rw [← TopCat.comp_app, ← R.map_comp, terminalChart, lift_fst]
    · change R.map (X.rows.map (terminalEdge ⦋n⦌).op) x =
        R.map (snd A B) (R.map (terminalChart X n) x)
      rw [← TopCat.comp_app, ← R.map_comp, terminalChart, lift_snd]
  rw [hc]
  exact composeWeakEquivalences _ _
    (composeWeakEquivalences _ _ (terminalChart_weakEquivalence X hX n)
      (homeomorphWeakEquivalence (TopCat.homeoOfIso e)))
    (forgetKification_weakEquivalence _)

end TerminalTransition

section TransitionMaps

private def productFiberProjection {A B : TopCat.{u}} (a : A) :
    C(HomotopyFiber (ContinuousMap.fst : C(A × B, A)) a, B) :=
  ⟨fun p ↦ p.val.1.2, continuous_snd.comp (continuous_fst.comp continuous_subtype_val)⟩

private theorem productFiberProjection_weakEquivalence {A B : TopCat.{u}} (a : A) :
    IsWeakEquivalence (productFiberProjection (B := B) a) := by
  let F := HomotopyFiber (ContinuousMap.fst : C(A × B, A)) a
  let r := productFiberProjection (B := B) a
  let j : C(B, F) :=
    ⟨fun b ↦ ⟨((a, b), ContinuousMap.const _ a), rfl, rfl⟩,
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).subtype_mk _⟩
  let coord (s t : I) := unitInterval.symm (unitInterval.symm s * unitInterval.symm t)
  have coord_zero (s : I) : coord s 0 = s := by simp [coord]
  have coord_one (s : I) : coord s 1 = 1 := by simp [coord]
  have zero_coord (t : I) : coord 0 t = t := by simp [coord]
  have one_coord (t : I) : coord 1 t = 1 := by simp [coord]
  let path : C(I × F, C(I, A)) := ContinuousMap.curry
    ⟨fun p : (I × F) × I ↦ p.1.2.val.2 (coord p.1.1 p.2),
      ContinuousEval.continuous_eval.comp
        (((continuous_snd.comp continuous_subtype_val).comp (continuous_snd.comp continuous_fst)).prodMk
         (unitInterval.continuous_symm.comp
           ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).mul
             (unitInterval.continuous_symm.comp continuous_snd))))⟩
  let H : (ContinuousMap.id F).Homotopy (j.comp r) :=
    { toFun := fun p ↦ ⟨((path p 0, r p.2), path p), rfl, by
        change p.2.val.2 (coord p.1 1) = a
        rw [coord_one, p.2.property.2]⟩
      continuous_toFun := (((continuous_eval_const (0 : I)).comp path.continuous).prodMk
        (r.continuous.comp continuous_snd) |>.prodMk path.continuous).subtype_mk _
      map_zero_left p := by
        apply Subtype.ext
        apply Prod.ext
        · exact Prod.ext ((congrArg p.val.2 (zero_coord 0)).trans p.property.1) rfl
        · ext t
          exact congrArg p.val.2 (zero_coord t)
      map_one_left p := by
        apply Subtype.ext
        apply Prod.ext
        · exact Prod.ext ((congrArg p.val.2 (one_coord 0)).trans p.property.2) rfl
        · ext t
          exact (congrArg p.val.2 (one_coord t)).trans p.property.2 }
  exact (whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_of_deformation r j (fun _ ↦ rfl) H)

private abbrev RegularFiber (X : ReducedBarSpec.ReducedSimplicialBar.{u}) {n : SimplexCategory}
    (y : (ordinaryRows X).obj (op n)) :=
  HomotopyFiber ((regularProjection X).app (op n)).hom y

private abbrev restrictFiber (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    {m n : SimplexCategory} (f : m ⟶ n) (y : (ordinaryRows X).obj (op n)) :
    C(RegularFiber X y, RegularFiber X ((ordinaryRows X).map f.op y)) :=
  CartesianDiagramFibersSpec.transitionFiberMap.{u,0,0} (regularProjection X) f.op y

private def regularFiberVertex (X : ReducedBarSpec.ReducedSimplicialBar.{u}) {n : SimplexCategory}
    (i : Fin (n.len + 1)) (y : (ordinaryRows X).obj (op n)) :
    C(RegularFiber X y, (regularRows X).obj (op ⦋0⦌)) :=
  (fiberProjection _ _).comp (restrictFiber X (SimplexCategory.const ⦋0⦌ n i) y)

private theorem regularFiberVertex_natural (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1))
    (y : (ordinaryRows X).obj (op n)) :
    (regularFiberVertex X i ((ordinaryRows X).map f.op y)).comp (restrictFiber X f y) =
      regularFiberVertex X (f.toOrderHom i) y := by
  ext p
  change (regularRows X).map (SimplexCategory.const ⦋0⦌ m i).op
      ((regularRows X).map f.op p.val.1) =
    (regularRows X).map (SimplexCategory.const ⦋0⦌ n (f.toOrderHom i)).op p.val.1
  rw [← TopCat.comp_app, ← Functor.map_comp, ← op_comp]
  rfl

private theorem regularFiberVertex_last (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) (n : ℕ) (y : (ordinaryRows X).obj (op ⦋n⦌)) :
    IsWeakEquivalence (regularFiberVertex X (Fin.last n) y) := by
  let A := (ordinaryRows X).obj (op ⦋n⦌)
  let B := (regularRows X).obj (op ⦋0⦌)
  let π : rowPair X n ⟶ A := TopCat.ofHom ContinuousMap.fst
  let c := realizedTerminalChart X n
  have hc : (regularProjection X).app (op ⦋n⦌) ≫ 𝟙 A = c ≫ π := by
    rw [Category.comp_id]
    rfl
  let k := mapFiberAt c (𝟙 A) hc y y rfl
  have hk : IsWeakEquivalence k :=
    mapFiberAt_weakEquivalence _ _ _ _ _ _
      (realizedTerminalChart_weakEquivalence X hX n)
      (homeomorphWeakEquivalence (Homeomorph.refl _))
  have h : (productFiberProjection (B := B) y).comp k =
      regularFiberVertex X (Fin.last n) y := by ext p; rfl
  rw [← h]
  exact composeWeakEquivalences _ _ hk (productFiberProjection_weakEquivalence y)

end TransitionMaps

section TransitionComponent

open private continuous_kification_of_small_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback

private theorem regularFiberVertex_weak_iff (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (y : (ordinaryRows X).obj (op ⦋n⦌)) :
    IsWeakEquivalence (restrictFiber X f y) ↔
      IsWeakEquivalence (regularFiberVertex X (f.toOrderHom (Fin.last m)) y) := by
  rw [← regularFiberVertex_natural X f (Fin.last m) y]
  have hg := regularFiberVertex_last X hX m ((ordinaryRows X).map f.op y)
  exact ⟨fun h ↦ composeWeakEquivalences _ _ h hg, fun h ↦ weakEquivalence_of_comp _ _ hg h⟩

private theorem constInterval_weakEquivalence (t : I) :
    IsWeakEquivalence (constPoint (TopCat.of (ULift.{u} I)) (ULift.up t)).hom := by
  let H : (ContinuousMap.id I).Homotopy (ContinuousMap.const I t) :=
    { toFun := fun (s, x) ↦ Set.Icc.convexComb x t s
      continuous_toFun := Set.Icc.continuous_convexComb_prod.comp
        (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
      map_zero_left := fun x ↦ Set.Icc.convexComb_zero x t
      map_one_left := fun x ↦ Set.Icc.convexComb_one x t }
  let B := TopCat.of (ULift.{u} I)
  let G : (ContinuousMap.id B).Homotopy (ContinuousMap.const B (ULift.up t)) :=
    { toFun := fun (s, z) ↦ ULift.up (H (s, z.down))
      continuous_toFun := continuous_uliftUp.comp
        (H.continuous.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
      map_zero_left := by intro x; exact congrArg ULift.up (H.apply_zero x.down)
      map_one_left := by intro x; exact congrArg ULift.up (H.apply_one x.down) }
  exact pointInclusion_weakEquivalence (A := B) (ULift.up t) G

private theorem regularFiberVertex_joined (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    {n : SimplexCategory} (i : Fin (n.len + 1)) {y y' : (ordinaryRows X).obj (op n)}
    (h : Joined y y') :
    IsWeakEquivalence (regularFiberVertex X i y) ↔ IsWeakEquivalence (regularFiberVertex X i y') := by
  let B := (ordinaryRows X).obj (op n)
  let A := (regularRows X).obj (op n)
  let p := (regularProjection X).app (op n)
  let J : TopCat.{u} := TopCat.of (ULift.{u} I)
  let γ := h.somePath
  let γ' : J ⟶ B := TopCat.ofHom ⟨fun s => γ s.down, γ.continuous.comp continuous_uliftDown⟩
  let Q := PathPullbackSpec.subspace p γ'
  let v (t : I) : C(RegularFiber X (γ t), Q) :=
    ⟨fun q ↦ ⟨(q.val.1, ULift.up t, q.val.2), q.property.1, q.property.2⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  have hv (t : I) : IsWeakEquivalence (v t) := by
    let Q₀ := PathPullbackSpec.subspace p (constPoint B (γ t))
    let e := fiberPullbackHomeo p (γ t)
    let a := constPoint J (ULift.up t)
    have e1 : p ≫ 𝟙 B = (𝟙 A) ≫ p := (Category.comp_id p).trans (Category.id_comp p).symm
    have e2 : constPoint B (γ t) ≫ 𝟙 B = a ≫ γ' := by ext x; rfl
    let g := PathPullbackSpec.map (f := p) (f' := p) (g := constPoint B (γ t))
      (g' := γ') (𝟙 A) a (𝟙 B) e1 e2
    have hg : IsWeakEquivalence g.hom := by
      apply (RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mpr
      exact PathPullback.map_hasRelativeCubeLifting _ a _ e1 e2
        ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp
          (homeomorphWeakEquivalence (Homeomorph.refl A)))
        ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp
          (constInterval_weakEquivalence t))
        ((RelativeCubeLifting.weakEquivalence_iff_hasRelativeCubeLifting _).mp
          (homeomorphWeakEquivalence (Homeomorph.refl B)))
    let v' : C(Q₀, Q) := (v t).comp (e.symm : C(Q₀, _))
    have hv' := compareKification v' g.hom (by ext q <;> rfl) hg
    have he : v'.comp (e : C(_, Q₀)) = v t := by
      apply ContinuousMap.ext
      intro q
      change v t (e.symm (e q)) = v t q
      rw [e.symm_apply_apply]
    rw [← he]
    exact composeWeakEquivalences _ _ (homeomorphWeakEquivalence e) hv'
  let r : C(Q, (regularRows X).obj (op ⦋0⦌)) :=
    ((regularRows X).map (SimplexCategory.const ⦋0⦌ n i).op).hom.comp
      ⟨fun q ↦ q.val.1, continuous_fst.comp continuous_subtype_val⟩
  have e (t : I) : r.comp (v t) = regularFiberVertex X i (γ t) := rfl
  let P (a : B) := IsWeakEquivalence (regularFiberVertex X i a)
  change P y ↔ P y'
  have h0 : P (γ 0) ↔ P y := iff_of_eq (congrArg P γ.source)
  have h1 : P (γ 1) ↔ P y' := iff_of_eq (congrArg P γ.target)
  refine h0.symm.trans (?_ : P (γ 0) ↔ P (γ 1)) |>.trans h1
  change IsWeakEquivalence (regularFiberVertex X i (γ 0)) ↔
    IsWeakEquivalence (regularFiberVertex X i (γ 1))
  rw [← e 0, ← e 1]
  exact ⟨fun h ↦ composeWeakEquivalences _ _ (hv 1)
    (weakEquivalence_of_precomp _ _ (hv 0) h),
    fun h ↦ composeWeakEquivalences _ _ (hv 0) (weakEquivalence_of_precomp _ _ (hv 1) h)⟩

private def GoodEdge (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (a : (ordinaryRows X).obj (op ⦋1⦌)) : Prop :=
  IsWeakEquivalence (regularFiberVertex X (0 : Fin 2) a)

private theorem goodEdge_unit (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) :
    GoodEdge X (ReducedBarSpec.monoidalUnit (ReducedBarSpec.realizedRows X)) := by
  let f := SimplexCategory.σ (0 : Fin 1)
  let y : (ordinaryRows X).obj (op ⦋0⦌) := (ReducedBarSpec.realizedRows X).zero
  have hy := regularFiberVertex_last X hX 0 y
  have hf : IsWeakEquivalence (restrictFiber X f y) :=
    (regularFiberVertex_weak_iff X hX f y).mpr hy
  have hcomp : IsWeakEquivalence ((regularFiberVertex X (0 : Fin 2)
      ((ordinaryRows X).map f.op y)).comp (restrictFiber X f y)) := by
    rw [regularFiberVertex_natural]
    exact hy
  exact weakEquivalence_of_precomp _ _ hf hcomp

end TransitionComponent

section TransitionComposition

open P202Specs.Topology (PointedMap higherInduced componentMap IsWeakHomotopyEquivalence)
open P202.Topology (higherInduced_comp componentMap_comp)
open private higherInduced_bijective_along_path from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private theorem weakEquivalence_middle_of_two_composites {A B D E : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace E]
    (f : C(A, B)) (g : C(B, D)) (k : C(D, E))
    (hgf : IsWeakEquivalence (g.comp f)) (hkg : IsWeakEquivalence (k.comp g)) :
    IsWeakEquivalence g := by
  have h₁ := (whiteheadCompatibility _).mp hgf
  have h₂ := (whiteheadCompatibility _).mp hkg
  have c₁ : Function.Bijective (componentMap g ∘ componentMap f) := by
    simpa only [← componentMap_comp] using h₁.1
  have c₂ : Function.Bijective (componentMap k ∘ componentMap g) := by
    simpa only [← componentMap_comp] using h₂.1
  have cs : Function.Surjective (componentMap f) :=
    c₁.surjective.of_comp_left c₂.injective.of_comp
  apply (whiteheadCompatibility _).mpr
  refine ⟨⟨c₂.injective.of_comp, c₁.surjective.of_comp⟩, ?_⟩
  intro n b
  obtain ⟨a, ha⟩ := cs (ZerothHomotopy.mk b)
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
  have hpath : Joined (f a) b := Quotient.exact ha
  apply higherInduced_bijective_along_path g n hpath.somePath
  let f₀ : PointedMap A B a (f a) := ⟨f, rfl⟩
  let g₀ : PointedMap B D (f a) (g (f a)) := ⟨g, rfl⟩
  let k₀ : PointedMap D E (g (f a)) (k (g (f a))) := ⟨k, rfl⟩
  have hg₁ : Function.Bijective (higherInduced n (g₀.comp f₀)) := h₁.2 n a
  have hg₂ : Function.Bijective (higherInduced n (k₀.comp g₀)) := h₂.2 n (f a)
  simp only [higherInduced_comp, MonoidHom.coe_comp] at hg₁ hg₂
  exact ⟨hg₂.injective.of_comp, hg₁.surjective.of_comp⟩

private theorem restrictFiber_comp_weak_iff (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n)
    (y : (ordinaryRows X).obj (op n)) :
    IsWeakEquivalence ((restrictFiber X f ((ordinaryRows X).map g.op y)).comp
      (restrictFiber X g y)) ↔ IsWeakEquivalence (restrictFiber X (f ≫ g) y) := by
  let F := ordinaryRows X
  let G := regularRows X
  let z := F.map f.op (F.map g.op y)
  have hz : F.map (f ≫ g).op y = z := by
    rw [op_comp, Functor.map_comp]
    rfl
  let h := congrArg id ((regularProjection X).naturality (f ≫ g).op).symm
  let S := mapFiberAt (f := (regularProjection X).app (op n))
    (g := (regularProjection X).app (op l)) (G.map (f ≫ g).op) (F.map (f ≫ g).op)
    h y z hz
  have e : (restrictFiber X f (F.map g.op y)).comp (restrictFiber X g y) = S := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    apply Prod.ext
    · change G.map f.op (G.map g.op p.val.1) = G.map (f ≫ g).op p.val.1
      rw [op_comp, Functor.map_comp]
      rfl
    · ext t
      change F.map f.op (F.map g.op (p.val.2 t)) = F.map (f ≫ g).op (p.val.2 t)
      rw [op_comp, Functor.map_comp]
      rfl
  rw [e]
  have htype (w : F.obj (op l)) (hw : F.map (f ≫ g).op y = w) :
      IsWeakEquivalence (mapFiberAt (G.map (f ≫ g).op) (F.map (f ≫ g).op) h y w hw) ↔
      IsWeakEquivalence (restrictFiber X (f ≫ g) y) := by
    subst w
    rfl
  exact htype z hz

private theorem goodEdge_iff_vertex (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) {n : ℕ} (e : ⦋1⦌ ⟶ ⦋n⦌)
    (he : e.toOrderHom 1 = Fin.last n) (y : (ordinaryRows X).obj (op ⦋n⦌)) :
    GoodEdge X ((ordinaryRows X).map e.op y) ↔
      IsWeakEquivalence (regularFiberVertex X (e.toOrderHom 0) y) := by
  have ht : IsWeakEquivalence (restrictFiber X e y) := by
    apply (regularFiberVertex_weak_iff X hX e y).mpr
    change IsWeakEquivalence (regularFiberVertex X (e.toOrderHom 1) y)
    rw [he]
    exact regularFiberVertex_last X hX n y
  rw [← regularFiberVertex_natural X e 0 y]
  exact ⟨fun hg ↦ composeWeakEquivalences _ _ ht hg,
    fun hgf ↦ weakEquivalence_of_precomp _ _ ht hgf⟩

end TransitionComposition

section GrouplikeTransitions

open private continuous_kification_of_small_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback

private abbrev barRow (X : ReducedBarSpec.ReducedSimplicialBar.{u}) (n : ℕ) :=
  (ReducedBarSpec.realizedRows X).space.obj (op ⦋n⦌)

private theorem segalSpine_apply (X : ReducedBarSpec.ReducedSimplicialBar.{u}) {n : ℕ}
    (x : barRow X n) (i : Fin n) :
    ReducedBarSpec.realizedBarSegalMap X n x i =
      (ReducedBarSpec.realizedRows X).space.map (SimplexCategory.mkOfSucc i).op x := by
  change DerivedBarSegalComparisonSpec.kRealization.map
      (DerivedBarSegalComparisonSpec.powerProjection (X.rows.obj (op ⦋1⦌)) i)
      (DerivedBarSegalComparisonSpec.kRealization.map (ReducedBarSpec.segalMap X n) x) = _
  rw [← TopCat.comp_app, ← Functor.map_comp]
  rfl

private theorem joinedInPower {A : TopCat.{u}} {n : ℕ}
    {v w : DerivedBarSegalComparisonSpec.topologicalPower A n}
    (h : ∀ i, Joined (v i) (w i)) : Joined v w := by
  let p : Path (X := Fin n → A) v w := Path.pi (fun i ↦ (h i).somePath)
  exact ⟨⟨⟨fun t ↦ p t,
    continuous_kification_of_small_compact (Y := TopCat.of (Fin n → A)) p.toContinuousMap⟩,
    p.source, p.target⟩⟩

private theorem exists_barSimplex_with_spine (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) {n : ℕ} (v : Fin n → barRow X 1) :
    ∃ x : barRow X n, ∀ i, Joined ((ReducedBarSpec.realizedRows X).space.map
      (SimplexCategory.mkOfSucc i).op x) (v i) := by
  let f := (ReducedBarSpec.realizedBarSegalMap X n).hom
  obtain ⟨x, hx⟩ := (realizedBarSegalMap_weakEquivalence X hX n).1.surjective (ZerothHomotopy.mk v)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  have h : Joined (f x) v := Quotient.exact hx
  refine ⟨x, fun i ↦ ?_⟩
  rw [← segalSpine_apply X x i]
  exact h.map ((continuous_apply i).comp
    (forgetKification (TopCat.of (Fin n → barRow X 1))).continuous)

private theorem joined_of_joined_spines (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) {n : ℕ} {x x' : barRow X n}
    (h : ∀ i : Fin n, Joined ((ReducedBarSpec.realizedRows X).space.map
      (SimplexCategory.mkOfSucc i).op x) ((ReducedBarSpec.realizedRows X).space.map
        (SimplexCategory.mkOfSucc i).op x')) : Joined x x' := by
  suffices he : ZerothHomotopy.mk x = ZerothHomotopy.mk x' from Quotient.exact he
  apply (realizedBarSegalMap_weakEquivalence X hX n).1.injective
  apply Quotient.sound
  apply joinedInPower
  intro i
  simpa only [segalSpine_apply] using h i

private theorem goodEdge_joined (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    {a b : barRow X 1} (h : Joined a b) : GoodEdge X a ↔ GoodEdge X b :=
  regularFiberVertex_joined X (0 : Fin 2)
    (h.map (forgetKification ((ordinaryRows X).obj (op ⦋1⦌))).continuous)

private theorem goodEdge_of_groupLike (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) (hh : BarDeloopingSpec.IsGrouplike X)
    (a : barRow X 1) : GoodEdge X a := by
  let B := (ReducedBarSpec.realizedRows X).space
  let B₀ := ordinaryRows X
  let unit := ReducedBarSpec.monoidalUnit (ReducedBarSpec.realizedRows X)
  obtain ⟨b, p, q, hp₀, hp₁, hp₂, hq₀, hq₁, hq₂⟩ := hh a
  obtain ⟨z, hz⟩ := exists_barSimplex_with_spine X hX (![a, b, a] : Fin 3 → barRow X 1)
  let f := SimplexCategory.δ (3 : Fin 4)
  let g := SimplexCategory.δ (2 : Fin 3)
  let k := SimplexCategory.δ (1 : Fin 2)
  let z₀ := B.map f.op z
  let z₁ := B.map (SimplexCategory.δ (0 : Fin 4)).op z
  have hleft : Joined z₀ p := by
    apply joined_of_joined_spines X hX
    intro i
    fin_cases i
    · have e : SimplexCategory.mkOfSucc (0 : Fin 2) ≫ f = SimplexCategory.mkOfSucc (0 : Fin 3) := by decide
      change Joined (B.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op (B.map f.op z))
        (B.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op p)
      rw [← TopCat.comp_app, ← B.map_comp, ← op_comp, e, SimplexCategory.mkOfSucc_zero_eq_δ]
      exact (hz 0).trans hp₀.symm
    · have e : SimplexCategory.mkOfSucc (1 : Fin 2) ≫ f = SimplexCategory.mkOfSucc (1 : Fin 3) := by decide
      have e' : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 := by decide
      change Joined (B.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op (B.map f.op z))
        (B.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op p)
      rw [← TopCat.comp_app, ← B.map_comp, ← op_comp, e, e']
      exact (hz 1).trans hp₁.symm
  have hright : Joined z₁ q := by
    apply joined_of_joined_spines X hX
    intro i
    fin_cases i
    · have e : SimplexCategory.mkOfSucc (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 4) =
        SimplexCategory.mkOfSucc (1 : Fin 3) := by decide
      change Joined (B.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op
        (B.map (SimplexCategory.δ (0 : Fin 4)).op z)) (B.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op q)
      rw [← TopCat.comp_app, ← B.map_comp, ← op_comp, e, SimplexCategory.mkOfSucc_zero_eq_δ]
      exact (hz 1).trans hq₀.symm
    · have e : SimplexCategory.mkOfSucc (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 4) =
        SimplexCategory.mkOfSucc (2 : Fin 3) := by decide
      have e' : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 := by decide
      change Joined (B.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op
        (B.map (SimplexCategory.δ (0 : Fin 4)).op z)) (B.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op q)
      rw [← TopCat.comp_app, ← B.map_comp, ← op_comp, e, e']
      exact (hz 2).trans hq₁.symm
  let e02 := SimplexCategory.δ (1 : Fin 3)
  let e13 := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)
  have good02 : GoodEdge X (B.map e02.op z₀) :=
    (goodEdge_joined X ((hleft.map (B.map e02.op).hom.continuous).trans hp₂)).mpr
      (goodEdge_unit X hX)
  have good13 : GoodEdge X (B.map e13.op z) := by
    have h : GoodEdge X (B.map (SimplexCategory.δ (1 : Fin 3)).op z₁) :=
      (goodEdge_joined X ((hright.map (B.map (SimplexCategory.δ (1 : Fin 3)).op).hom.continuous).trans
        hq₂)).mpr (goodEdge_unit X hX)
    simpa only [z₁, e13, op_comp, B.map_comp, TopCat.comp_app] using h
  -- In the prefix chain, the two composites drop two vertices each.
  -- The long edges of the inverse triangles make those composites equivalences.
  have wgf : IsWeakEquivalence ((restrictFiber X g (B₀.map f.op z)).comp (restrictFiber X f z)) := by
    apply (restrictFiber_comp_weak_iff X g f z).mpr
    apply (regularFiberVertex_weak_iff X hX (g ≫ f) z).mpr
    exact (goodEdge_iff_vertex X hX e13 (by decide) z).mp good13
  have wkg : IsWeakEquivalence ((restrictFiber X k (B₀.map g.op (B₀.map f.op z))).comp
      (restrictFiber X g (B₀.map f.op z))) := by
    apply (restrictFiber_comp_weak_iff X k g (B₀.map f.op z)).mpr
    apply (regularFiberVertex_weak_iff X hX (k ≫ g) (B₀.map f.op z)).mpr
    exact (goodEdge_iff_vertex X hX e02 (by decide) (B₀.map f.op z)).mp good02
  have wg := weakEquivalence_middle_of_two_composites _ _ _ wgf wkg
  have wf := weakEquivalence_of_comp _ _ wg wgf
  have hv := (regularFiberVertex_weak_iff X hX f z).mp wf
  let e23 := SimplexCategory.mkOfSucc (2 : Fin 3)
  have he23 : GoodEdge X (B.map e23.op z) :=
    (goodEdge_iff_vertex X hX e23 (by decide) z).mpr hv
  exact (goodEdge_joined X (hz 2)).mp he23

private theorem regularProjection_cartesian (X : ReducedBarSpec.ReducedSimplicialBar.{u})
    (hX : ReducedBarSpec.IsSegal X) (hh : BarDeloopingSpec.IsGrouplike X) :
    CartesianDiagramFibersSpec.HasCartesianTransitions.{u,0,0} (regularProjection X) := by
  intro i j f y
  rcases i with ⟨⟨n⟩⟩
  rcases j with ⟨⟨m⟩⟩
  let k := f.unop.toOrderHom (Fin.last m)
  let e := SimplexCategory.mkOfLe k (Fin.last n) (Fin.le_last k)
  change IsWeakEquivalence (restrictFiber X f.unop y)
  apply (regularFiberVertex_weak_iff X hX f.unop y).mpr
  exact (goodEdge_iff_vertex X hX e rfl y).mp (goodEdge_of_groupLike X hX hh _)

end GrouplikeTransitions

/-- The canonical edge-loop map for a group-like coherent monoidal space is
a weak equivalence. -/
theorem barDelooping : BarDeloopingSpec.barDelooping.{u} := by
  intro X hX hh
  exact edgeLoop_weakEquivalence_of_cartesian X (regularProjection_cartesian X hX hh)

/-- Naturality of the edge-loop map with respect to maps of reduced bars. -/
theorem barDelooping_natural : BarDeloopingSpec.barDeloopingNaturality.{u} := by
  intro X Y f x
  let : CompactlyGeneratedSpace ((ReducedBarSpec.realizedRows X).space.obj (op ⦋1⦌)) :=
    ReducedBarSpec.kification_cg _
  let : CompactlyGeneratedSpace ((ReducedBarSpec.realizedRows Y).space.obj (op ⦋1⦌)) :=
    ReducedBarSpec.kification_cg _
  exact groupCompletionUnit_natural (ReducedBarSpec.realizedRowsMap f) x

end KTheoryFoundations.Topology
