import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversePatchDecode
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversePatchEncode
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Monoidal SSet MotMappingCore Mot.MappingCore Raw
open MotMappingCore.Pointwise.Comparison

namespace Decode
variable {T A : SSet.{u}} {d : ℕ} {m : SimplexCategory}

private lemma realize (v : ∀ m : SimplexCategory, (m ⟶ ⦋d⦌) → T.obj (op m) → A.obj (op m))
    (h : ∀ m a x l (f : l ⟶ m), A.map f.op (v m a x) = v l (f ≫ a) (T.map f.op x)) :
    ∃ t : T ⟶ Mapping Δ[d] A, ∀ m a x, v m a x = Raw.read t m a x := by
  let g : Δ[d] ⊗ T ⟶ A := {
    app n := ↾fun z => v n.unop (stdSimplex.objEquiv z.1) z.2
    naturality := by
      intro n k f
      ext z
      exact (h n.unop (stdSimplex.objEquiv z.1) z.2 k.unop f.unop).symm }
  refine ⟨curry g, ?_⟩
  intro n a x
  rw [Raw.read, uncurry_curry]
  rfl

private lemma face (f : T ⟶ Mapping Δ[2] A) (i : Fin 3) (a : m ⟶ ⦋1⦌) (x : T.obj (op m)) :
    Raw.read (f ≫ edgeRestriction A i) m a x = Raw.read f m (a ≫ SimplexCategory.δ i) x := by
  rw [Raw.read,edgeRestriction,uncurry_pre_app]
  rfl

private lemma named (z : A _⦋d⦌) (a : m ⟶ ⦋d⦌) (x : T.obj (op m)) :
    Raw.read (SSet.const (X := T) (Named (SSet.yonedaEquiv.symm z))) m a x = A.map a.op z := by
  rw [Raw.read,constName,uncurry_natural_left,name,uncurry_curry]
  rfl

private lemma squareEnd {x y : Vertex A} (p : T ⟶ Mapping Δ[1] (mappingSpace x y))
    (a : m ⟶ ⦋1⦌) (i : Fin 2) (z : T.obj (op m)) :
    Raw.read ((p ≫ evalAt _ 1 i) ≫ forgetEndpoints _ _) m a z =
      Raw.square p m a (m.const _ i) z := by
  rw [← end_uncurry,Category.assoc,Raw.read,uncurry_natural_left]
  rfl

private lemma restrict {x y : Vertex A} (q : T ⟶ Mapping Δ[1] A)
    (s : ∀ m z, Raw.read q m (m.const _ 0) z = A.map (m.const ⦋0⦌ 0).op x)
    (t : ∀ m z, Raw.read q m (m.const _ 1) z = A.map (m.const ⦋0⦌ 0).op y) :
    ∃ a : T ⟶ mappingSpace x y, q = a ≫ forgetEndpoints _ _ := by
  refine ⟨MappingUniversal.restrictTo q ?_ ?_, rfl⟩
  · rw [src, ← end_uncurry]
    ext n z
    exact s n.unop z
  · rw [tgt, ← end_uncurry]
    ext n z
    exact t n.unop z

private lemma monoLabel {C : Palette.{u}} (t : Tile C m) (k : Fin 3)
    (h : ∀ j, t.label j = k) : t.val = constant (C k) m := by
  have w := t.fixed m (𝟙 m) k h
  rw [op_id, CategoryTheory.Functor.map_id] at w
  exact w

end Decode

open Decode in
theorem decode_conditional (extRead : Expected.read_ext.{u+1}) : Expected.decode.{u} := by
  intro i G e F hF T b
  obtain ⟨t, ht⟩ := realize (T := T) (A := Ambient.{u}) (d := 2)
    (fun m a x => (b.tri m a x).val)
    (fun m a x l f => congrArg Tile.val (b.natTri m a x l f))
  obtain ⟨q, hq⟩ := realize (T := Δ[1] ⊗ T) (A := Ambient.{u}) (d := 1)
    (fun m r z => (b.sq m r (stdSimplex.objEquiv z.1) z.2).val)
    (fun m r z l f => congrArg Tile.val (b.natSq m r (stdSimplex.objEquiv z.1) z.2 l f))
  obtain ⟨a, ha⟩ := restrict (x := Ambient.δ 0 i) (y := G) (t ≫ edgeRestriction _ 0)
    (by
      intro m z
      rw [face, ← ht]
      apply monoLabel _ 1
      intro j
      rw [b.labTri]
      rfl)
    (by
      intro m z
      rw [face, ← ht]
      apply monoLabel _ 2
      intro j
      rw [b.labTri]
      rfl)
  obtain ⟨w, hw⟩ := restrict (x := Ambient.δ 1 i) (y := G) q
    (by
      intro m z
      rw [← hq]
      apply monoLabel _ 0
      intro j
      rw [b.labSq]
      rfl)
    (by
      intro m z
      rw [← hq]
      apply monoLabel _ 2
      intro j
      rw [b.labSq]
      rfl)
  have hp : ∀ m r s z, (b.sq m r s z).val = Raw.square (curry w) m r s z := by
    intro m r s z
    rw [Raw.square, uncurry_curry, ← hw]
    exact hq m r (stdSimplex.objEquiv.symm s, z)
  refine ⟨a, t, curry w, ?_, ha, ?_, ?_, ht, hp⟩
  · apply extRead
    intro m r z
    rw [face, ← ht, b.left, named]
    rfl
  · apply extRead
    intro m r z
    rw [squareEnd, ← hp, b.start, face, ht]
  · apply MappingUniversal.mapExt
    rw [SSet.const_comp, hF]
    apply extRead
    intro m r z
    rw [squareEnd, ← hp, b.stop, named]
    rfl

end GeoVolumeTwo.MotInverseLargeExtensions.Prism

universe v8_closure_21cfbeeb52bde736_u0
theorem _root_.«GeoVolumeTwo».«MotInverseLargeExtensions».«Prism».«decode» : _root_.«GeoVolumeTwo».«MotInverseLargeExtensions».«Prism».«Expected».«decode».{v8_closure_21cfbeeb52bde736_u0} :=
  @_root_.«GeoVolumeTwo».«MotInverseLargeExtensions».«Prism».«decode_conditional».{v8_closure_21cfbeeb52bde736_u0} (@_root_.«GeoVolumeTwo».«MotInverseLargeExtensions».«Prism».«Raw».«read_ext».{(v8_closure_21cfbeeb52bde736_u0 + 1)})
