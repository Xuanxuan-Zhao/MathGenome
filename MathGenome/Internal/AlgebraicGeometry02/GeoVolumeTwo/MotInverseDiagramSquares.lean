import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseDiagramSquares
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseDiagramSquares
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise Comparison
open Mot.MappingCore Mot.MappingUniversal

variable {C D J T : SSet.{u}}

theorem mapFace : Expected.mapFace.{u} := by
  intro C D T P t k
  rw [Category.assoc, Category.assoc]
  exact congrArg (t ≫ ·) ((pre (stdSimplex.δ k)).naturality P)

theorem mapNamedEdge : Expected.mapNamedEdge.{u} := by
  intro C D P i j e
  have h : name (SSet.yonedaEquiv.symm e.edge) ≫ (ihom Δ[1]).map P =
      name (SSet.yonedaEquiv.symm (e.map P).edge) := by
    apply uncurry_injective
    rw [uncurry_natural_right, name, name, uncurry_curry, uncurry_curry,
      Category.assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  exact congrArg (fun f => f.app _ PUnit.unit) h

private lemma preNamed (A : J ⟶ C) (f : D ⟶ J) :
    ((pre f).app C).app _ (Named A) = Named (f ≫ A) := by
  have h : name A ≫ (pre f).app C = name (f ≫ A) := by
    apply uncurry_injective
    rw [uncurry_pre_app, name, name, uncurry_curry, uncurry_curry,
      ← Category.assoc, rightUnitor_naturality, Category.assoc]
  exact congrArg (fun g => g.app _ PUnit.unit) h

private lemma evalNamed (A : J ⟶ C) (i : Vertex J) :
    (evaluate C i).app _ (Named A) = A.app _ i := by
  have h : name A ≫ evaluate C i = SSet.const (A.app _ i) := by
    unfold evaluate
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
      ← Category.assoc (𝟙_ SSet ◁ name A), whisker_exchange,
      Category.assoc, ← uncurry_natural_left, Category.comp_id,
      name, uncurry_curry, ← SSet.const_comp]
    rfl
  have w := congrArg (fun g : 𝟙_ SSet ⟶ C => g.app (Opposite.op ⦋0⦌) PUnit.unit) h
  simpa [Named] using w

private lemma ends {i j : Vertex J} (e : Edge i j) :
    (pre (SSet.yonedaEquiv.symm e.edge)).app C ≫ src C = evaluate C i ∧
    (pre (SSet.yonedaEquiv.symm e.edge)).app C ≫ tgt C = evaluate C j := by
  constructor
  · refine (eval_pre _ (stdSimplex.obj₀Equiv.symm 0)).trans (congrArg (evaluate C) ?_)
    rw [SSet.yonedaEquiv_symm_app, show stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      SimplexCategory.δ 1 from by decide]
    exact e.src_eq
  · refine (eval_pre _ (stdSimplex.obj₀Equiv.symm 1)).trans (congrArg (evaluate C) ?_)
    rw [SSet.yonedaEquiv_symm_app, show stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      SimplexCategory.δ 0 from by decide]
    exact e.tgt_eq

theorem diagramSquare : Expected.diagramSquare.{u} := by
  intro J C A B i j e
  let V := mappingSpace (Named A) (Named B)
  let v : V ⟶ Arr (Mapping J C) := forgetEndpoints _ _
  let f := SSet.yonedaEquiv.symm e.edge
  let r := (pre f).app C
  let w := v ≫ act r
  have hv := mem (𝟙 V) (x := Named A) (y := Named B)
  rw [Category.id_comp] at hv
  change v ≫ src _ = _ ∧ v ≫ tgt _ = _ at hv
  have h₂ : Square.tri w 0 ≫ edgeRestriction C 2 =
      SSet.const (Named (SSet.yonedaEquiv.symm (e.map A).edge)) := by
    rw [Square.bottom, show w ≫ src _ = _ from ev v r 0, hv.1, SSet.const_comp,
      show r.app _ (Named A) = _ from preNamed A f, show f ≫ A = _ from
        SSet.yonedaEquiv_symm_comp e.edge A]
    rfl
  have h₀ : Square.tri w 1 ≫ edgeRestriction C 0 =
      SSet.const (Named (SSet.yonedaEquiv.symm (e.map B).edge)) := by
    rw [Square.top, show w ≫ tgt _ = _ from ev v r 1, hv.2, SSet.const_comp,
      show r.app _ (Named B) = _ from preNamed B f, show f ≫ B = _ from
        SSet.yonedaEquiv_symm_comp e.edge B]
    rfl
  have l : Square.tri w 1 ≫ edgeRestriction C 2 = v ≫ act (evaluate C i) := by
    rw [Square.left, show w = v ≫ act r from rfl, Category.assoc, act, act,
      ← Functor.map_comp, show r ≫ src C = _ from (ends (C := C) e).1]
  have h : Square.tri w 0 ≫ edgeRestriction C 0 = v ≫ act (evaluate C j) := by
    rw [Square.right, show w = v ≫ act r from rfl, Category.assoc, act, act,
      ← Functor.map_comp, show r ≫ tgt C = _ from (ends (C := C) e).2]
  let z := Square.tri w 0 ≫ edgeRestriction C 1
  have s : z ≫ src C = SSet.const (A.app _ i) := by
    unfold z
    rw [Square.seam, (faceEnds _).1, l, src, ev, hv.1, SSet.const_comp, evalNamed]
  have t : z ≫ tgt C = SSet.const (B.app _ j) := by
    unfold z
    rw [(faceEnds _).2.1, h, tgt, ev, hv.2, SSet.const_comp, evalNamed]
  exact ⟨restrictTo z s t, Square.tri w 0, Square.tri w 1, h₂, h, rfl, l, h₀,
    (Square.seam w).symm⟩

end GeoVolumeTwo.MotInverseDiagramSquares
