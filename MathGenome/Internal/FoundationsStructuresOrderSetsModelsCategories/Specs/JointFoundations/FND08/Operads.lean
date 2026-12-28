import Mathlib.Basic.Finite.Sigma
import Mathlib.Logic.Equiv.Prod

namespace JointFoundations.FND08

/-- FND08-D04-01. The three universes are for colors, operations and finite
input sets. Reindexing pulls back along a bijection from new labels to old. -/
structure ColoredOperad.{u,v,w} where
  Color : Type u
  Op : {I : Type w} → [Finite I] → (I → Color) → Color → Type v
  reindex : ∀ {I I' : Type w} [Finite I] [Finite I'] (e : I' ≃ I)
    {x : I → Color} {z : Color}, Op x z → Op (x ∘ e) z
  unit : ∀ z : Color, Op (fun _ : PUnit.{w+1} => z) z
  subst : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {y : J → Color} {z : Color} {x : ∀ j, I j → Color},
    Op y z → (∀ j, Op (x j) (y j)) → Op (fun p : Sigma I => x p.1 p.2) z
  reindex_refl : ∀ {I : Type w} [Finite I] {x : I → Color} {z} (f : Op x z),
    reindex (Equiv.refl I) f = f
  reindex_trans : ∀ {I I' I'' : Type w} [Finite I] [Finite I'] [Finite I'']
    (e : I' ≃ I) (d : I'' ≃ I') {x : I → Color} {z} (f : Op x z),
    reindex d (reindex e f) = reindex (d.trans e) f
  /-- Relabel blocks and the inputs in each block simultaneously. -/
  reindex_subst : ∀ {J J' : Type w} [Finite J] [Finite J']
    {I : J → Type w} {I' : J' → Type w} [∀ j, Finite (I j)] [∀ j, Finite (I' j)]
    (e : J' ≃ J) (d : ∀ j, I' j ≃ I (e j))
    {y : J → Color} {z} {x : ∀ j, I j → Color}
    (g : Op y z) (f : ∀ j, Op (x j) (y j)),
    reindex (Equiv.sigmaCongr e d) (subst g f) =
      subst (I := I') (x := fun j => x (e j) ∘ d j)
        (reindex e g) (fun j => reindex (d j) (f (e j)))
  unit_subst : ∀ {I : Type w} [Finite I] {x : I → Color} {z} (f : Op x z),
    subst (I := fun _ => I) (x := fun _ => x) (unit z) (fun _ => f) =
      reindex ((Equiv.sigmaEquivProd PUnit.{w+1} I).trans (Equiv.punitProd I)) f
  subst_unit : ∀ {J : Type w} [Finite J] {y : J → Color} {z} (g : Op y z),
    subst (I := fun _ => PUnit.{w+1}) (x := fun j _ => y j) g (fun j => unit (y j)) =
      reindex (Equiv.sigmaPUnit J) g
  subst_assoc : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {K : ∀ j, I j → Type w} [∀ j i, Finite (K j i)]
    {z} {y : J → Color} {x : ∀ j, I j → Color} {a : ∀ j i, K j i → Color}
    (g : Op y z) (f : ∀ j, Op (x j) (y j)) (h : ∀ j i, Op (a j i) (x j i)),
    subst (I := fun p : Sigma I => K p.1 p.2) (x := fun p => a p.1 p.2)
      (subst g f) (fun p => h p.1 p.2) =
    reindex (Equiv.sigmaAssoc K)
      (subst (I := fun j => Sigma (K j)) (x := fun j p => a j p.1 p.2)
        g (fun j => subst (f j) (h j)))

/-- An operad morphism may change the colors. -/
structure ColoredOperad.Hom.{u,v,w,u',v'} (P : ColoredOperad.{u,v,w})
    (Q : ColoredOperad.{u',v',w}) where
  color : P.Color → Q.Color
  map : ∀ {I : Type w} [Finite I] {x : I → P.Color} {z},
    P.Op x z → Q.Op (color ∘ x) (color z)
  map_reindex : ∀ {I I' : Type w} [Finite I] [Finite I'] (e : I' ≃ I)
    {x : I → P.Color} {z} (f : P.Op x z),
    map (P.reindex e f) = Q.reindex e (map f)
  map_unit : ∀ z, map (P.unit z) = Q.unit (color z)
  map_subst : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {y : J → P.Color} {z} {x : ∀ j, I j → P.Color}
    (g : P.Op y z) (f : ∀ j, P.Op (x j) (y j)),
    map (P.subst g f) =
      Q.subst (I := I) (x := fun j => color ∘ x j) (map g) (fun j => map (f j))

end JointFoundations.FND08

namespace Specs.JointFoundations.FND08
open _root_.JointFoundations.FND08

set_option linter.checkUnivs false in
def operadType.{u,v,w} := Type (max (u+1) (v+1) (w+1))
def operadValue.{u,v,w} : operadType.{u,v,w} := ColoredOperad.{u,v,w}

set_option linter.checkUnivs false in
def homType.{u,v,w,s,t} :=
  ColoredOperad.{u,v,w} → ColoredOperad.{s,t,w} → Type (max u v (w+1) s t)
def homValue.{u,v,w,s,t} : homType.{u,v,w,s,t} := ColoredOperad.Hom.{u,v,w,s,t}

end Specs.JointFoundations.FND08
