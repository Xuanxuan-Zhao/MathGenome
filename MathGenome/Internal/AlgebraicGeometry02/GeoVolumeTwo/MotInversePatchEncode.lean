import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversePatchEncode
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Monoidal SSet
open MotMappingCore Mot.MappingCore MotMappingCore.Pointwise.Comparison
variable {n : SimplexCategory} {C : Palette.{u}}
lemma tile_ext {x y : Tile C n} (l : x.label = y.label) (e : x.val = y.val) : x = y := by
  cases x; cases y; cases l; cases e; rfl

namespace Raw

variable {T U A : SSet.{u}} {d : ℕ}
variable {m l : SimplexCategory}

lemma read_nat (f : T ⟶ Mapping Δ[d] A) (a : m ⟶ ⦋d⦌) (x : T.obj (op m)) (b : l ⟶ m) :
    A.map b.op (read f m a x) = read f l (b ≫ a) (T.map b.op x) :=
  (NatTrans.naturality_apply (uncurry f) b.op
    ((stdSimplex.objEquiv.symm a,x) : (Δ[d] ⊗ T).obj (op m))).symm

lemma read_ext {f g : T ⟶ Mapping Δ[d] A} (h : ∀ m a x, read f m a x = read g m a x) :
    f = g := by
  apply uncurry_injective
  ext b z
  exact h b.unop (stdSimplex.objEquiv z.1) z.2

lemma read_pre (f : T ⟶ Mapping Δ[d] A) (p : U ⟶ T)
    (a : m ⟶ ⦋d⦌) (x : U.obj (op m)) :
    read (p ≫ f) m a x = read f m a (p.app _ x) := by
  rw [read,uncurry_natural_left]; rfl

lemma read_face (f : T ⟶ Mapping Δ[2] A) (i : Fin 3) (a : m ⟶ ⦋1⦌) (x : T.obj (op m)) :
    read (f ≫ edgeRestriction A i) m a x = read f m (a ≫ SimplexCategory.δ i) x := by
  rw [read,edgeRestriction,uncurry_pre_app]; rfl

lemma read_fixed (z : A _⦋d⦌) (a : m ⟶ ⦋d⦌) (x : T.obj (op m)) :
    read (SSet.const (X := T) (Named (SSet.yonedaEquiv.symm z))) m a x = A.map a.op z := by
  rw [read,constName,uncurry_natural_left,name,uncurry_curry]; rfl

lemma read_end (f : T ⟶ Mapping Δ[1] A) (i : Fin 2) (x : T.obj (op m)) :
    read f m (m.const _ i) x = (f ≫ evalAt A 1 i).app _ x := by
  rw [← end_uncurry]; rfl

lemma map_ends {x y : Vertex A} (q : T ⟶ mappingSpace x y)
    (z : T.obj (op m)) :
    read (q ≫ forgetEndpoints _ _) m (m.const _ 0) z = A.map (m.const ⦋0⦌ 0).op x ∧
    read (q ≫ forgetEndpoints _ _) m (m.const _ 1) z = A.map (m.const ⦋0⦌ 0).op y := by
  obtain ⟨l,r⟩ := MappingUniversal.mem q
  rw [read_end,read_end,← show src A = evalAt A 1 0 from rfl,
    ← show tgt A = evalAt A 1 1 from rfl,l,r]
  exact ⟨rfl,rfl⟩

lemma square_nat {x y : Vertex A} (p : T ⟶ Mapping Δ[1] (mappingSpace x y)) (a b : m ⟶ ⦋1⦌)
    (z : T.obj (op m)) (c : l ⟶ m) :
    A.map c.op (square p m a b z) = square p l (c ≫ a) (c ≫ b) (T.map c.op z) :=
  read_nat (uncurry p ≫ forgetEndpoints _ _) _ _ _

lemma square_end {x y : Vertex A} (p : T ⟶ Mapping Δ[1] (mappingSpace x y)) (a : m ⟶ ⦋1⦌)
    (i : Fin 2) (z : T.obj (op m)) :
    square p m a (m.const _ i) z =
      read ((p ≫ evalAt _ 1 i) ≫ forgetEndpoints _ _) m a z := by
  rw [← end_uncurry,Category.assoc,read_pre]
  rfl

lemma square_ext {x y : Vertex A} {p q : T ⟶ Mapping Δ[1] (mappingSpace x y)}
    (h : ∀ m a b z, square p m a b z = square q m a b z) : p = q := by
  apply uncurry_injective
  apply MappingUniversal.mapExt
  apply read_ext
  intro m a z
  exact h m a (stdSimplex.objEquiv z.1) z.2

lemma square_pre {x y : Vertex A} (p : T ⟶ Mapping Δ[1] (mappingSpace x y)) (j : U ⟶ T)
    (a b : m ⟶ ⦋1⦌) (z : U.obj (op m)) :
    square (j ≫ p) m a b z = square p m a b (j.app _ z) := by
  rw [square,uncurry_natural_left,Category.assoc]
  exact read_pre (uncurry p ≫ forgetEndpoints _ _) (Δ[1] ◁ j) a
    ((stdSimplex.objEquiv.symm b,z) : (Δ[1] ⊗ U).obj (op m))

end Raw

open Raw

theorem encode : Expected.encode.{u} := by
  intro i G e F hF T a t p left right start stop
  have first (m : SimplexCategory) (r : m ⟶ ⦋1⦌) (x : T.obj (op m)) :
      read t m (r ≫ SimplexCategory.δ (2 : Fin 3)) x = Ambient.map r.op i := by
    rw [← read_face,left,read_fixed]
  have corners (m : SimplexCategory) (k : Fin 3) (x : T.obj (op m)) :
      read t m (m.const _ k) x = constant (triple i G k) m := by
    fin_cases k
    · exact (first m (m.const _ 0) x).trans (arrow_const i 0)
    · exact (first m (m.const _ 1) x).trans (arrow_const i 1)
    · change read t m (m.const ⦋1⦌ 1 ≫ SimplexCategory.δ (0 : Fin 3)) x = _
      rw [← read_face,right]
      exact (map_ends a x).2
  let tri (m : SimplexCategory) (d : m ⟶ ⦋2⦌) (x : T.obj (op m)) : Tile (triple i G) m :=
    { label := d.toOrderHom
      val := read t m d x
      fixed := by
        intro l f k h
        have eq : f ≫ d = l.const _ k := by
          ext j
          exact congrArg Fin.val (h j)
        rw [read_nat,eq,corners] }
  let sq (m : SimplexCategory) (r s : m ⟶ ⦋1⦌) (x : T.obj (op m)) : Tile (triple i G) m :=
    { label := (r ≫ SimplexCategory.δ (1 : Fin 3)).toOrderHom
      val := square p m r s x
      fixed := by
        intro l f k h
        have eq : f ≫ r = l.const _ ((f ≫ r).toOrderHom 0) := by
          ext j
          apply congrArg Fin.val
          apply (show ∀ x y : Fin 2, time 1 x = time 1 y → x = y by decide)
          exact (h j).trans (h 0).symm
        have hk : time 1 ((f ≫ r).toOrderHom 0) = k := h 0
        have ends := map_ends (uncurry p)
          ((stdSimplex.objEquiv.symm (f ≫ s),T.map f.op x) : (Δ[1] ⊗ T).obj (op l))
        rw [square_nat,eq,← hk]
        rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) ((f ≫ r).toOrderHom 0) with hb|hb
        · rw [hb]
          exact ends.1
        · rw [hb]
          exact ends.2 }
  refine ⟨⟨tri,sq,fun _ _ _ => rfl,fun _ _ _ _ => rfl,?_,?_,?_,?_,?_⟩,
    fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  · intro m d x l f
    exact tile_ext rfl (read_nat t d x f)
  · intro m r s x l f
    exact tile_ext rfl (square_nat p r s x f)
  · intro m r x
    exact tile_ext rfl (first m r x)
  · intro m r x
    refine tile_ext rfl ?_
    change square p m r (m.const _ 0) x = read t m _ x
    rw [square_end,start,read_face]
  · intro m r x
    refine tile_ext rfl ?_
    change square p m r (m.const _ 1) x = Ambient.map r.op e.edge
    rw [square_end,stop,SSet.const_comp,hF,read_fixed]

end GeoVolumeTwo.MotInverseLargeExtensions.Prism
