import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Operads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial

open CategoryTheory
noncomputable section
namespace JointFoundations.FND08

/-- Products of simplicial sets are computed degreewise. The naturality
fields make each structure operation a simplicial map. -/
structure SimplicialOperad.{u,v,w} where
  Color : Type u
  Op : {I : Type w} → [Finite I] → (I → Color) → Color → SSet.{v}
  reindex : ∀ {n : SimplexCategoryᵒᵖ} {I I' : Type w} [Finite I] [Finite I'] (e : I' ≃ I)
    {x : I → Color} {z : Color}, (Op x z).obj n → (Op (x ∘ e) z).obj n
  unit : ∀ {n : SimplexCategoryᵒᵖ} (z : Color), (Op (fun _ : PUnit.{w+1} => z) z).obj n
  subst : ∀ {n : SimplexCategoryᵒᵖ} {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {y : J → Color} {z : Color} {x : ∀ j, I j → Color},
    (Op y z).obj n → (∀ j, (Op (x j) (y j)).obj n) → (Op (fun p : Sigma I => x p.1 p.2) z).obj n
  reindex_natural : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    {I I' : Type w} [Finite I] [Finite I'] (e : I' ≃ I) {x : I → Color} {z}
    (f : (Op x z).obj n),
    (Op (x ∘ e) z).map θ (reindex e f) = reindex e ((Op x z).map θ f)
  unit_natural : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (z : Color),
    (Op (fun _ : PUnit.{w+1} => z) z).map θ (unit z) = unit z
  subst_natural : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {y : J → Color} {z} {x : ∀ j, I j → Color}
    (g : (Op y z).obj n) (f : ∀ j, (Op (x j) (y j)).obj n),
    (Op (fun p : Sigma I => x p.1 p.2) z).map θ (subst g f) =
      subst ((Op y z).map θ g) (fun j => (Op (x j) (y j)).map θ (f j))
  reindex_refl : ∀ {n : SimplexCategoryᵒᵖ} {I : Type w} [Finite I] {x : I → Color} {z} (f : (Op x z).obj n),
    reindex (Equiv.refl I) f = f
  reindex_trans : ∀ {n : SimplexCategoryᵒᵖ} {I I' I'' : Type w} [Finite I] [Finite I'] [Finite I'']
    (e : I' ≃ I) (d : I'' ≃ I') {x : I → Color} {z} (f : (Op x z).obj n),
    reindex d (reindex e f) = reindex (d.trans e) f
  /-- Relabel blocks and the inputs in each block simultaneously. -/
  reindex_subst : ∀ {n : SimplexCategoryᵒᵖ} {J J' : Type w} [Finite J] [Finite J']
    {I : J → Type w} {I' : J' → Type w} [∀ j, Finite (I j)] [∀ j, Finite (I' j)]
    (e : J' ≃ J) (d : ∀ j, I' j ≃ I (e j))
    {y : J → Color} {z} {x : ∀ j, I j → Color}
    (g : (Op y z).obj n) (f : ∀ j, (Op (x j) (y j)).obj n),
    reindex (Equiv.sigmaCongr e d) (subst g f) =
      subst (I := I') (x := fun j => x (e j) ∘ d j)
        (reindex e g) (fun j => reindex (d j) (f (e j)))
  unit_subst : ∀ {n : SimplexCategoryᵒᵖ} {I : Type w} [Finite I] {x : I → Color} {z} (f : (Op x z).obj n),
    subst (I := fun _ => I) (x := fun _ => x) (unit z) (fun _ => f) =
      reindex ((Equiv.sigmaEquivProd PUnit.{w+1} I).trans (Equiv.punitProd I)) f
  subst_unit : ∀ {n : SimplexCategoryᵒᵖ} {J : Type w} [Finite J] {y : J → Color} {z} (g : (Op y z).obj n),
    subst (I := fun _ => PUnit.{w+1}) (x := fun j _ => y j) g (fun j => unit (y j)) =
      reindex (Equiv.sigmaPUnit J) g
  subst_assoc : ∀ {n : SimplexCategoryᵒᵖ} {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {K : ∀ j, I j → Type w} [∀ j i, Finite (K j i)]
    {z} {y : J → Color} {x : ∀ j, I j → Color} {a : ∀ j i, K j i → Color}
    (g : (Op y z).obj n) (f : ∀ j, (Op (x j) (y j)).obj n) (h : ∀ j i, (Op (a j i) (x j i)).obj n),
    subst (I := fun p : Sigma I => K p.1 p.2) (x := fun p => a p.1 p.2)
      (subst g f) (fun p => h p.1 p.2) =
    reindex (Equiv.sigmaAssoc K)
      (subst (I := fun j => Sigma (K j)) (x := fun j p => a j p.1 p.2)
        g (fun j => subst (f j) (h j)))

/-- An operad morphism may change the colors. -/
structure SimplicialOperad.Hom.{u,v,w,u',v'} (P : SimplicialOperad.{u,v,w})
    (Q : SimplicialOperad.{u',v',w}) where
  color : P.Color → Q.Color
  map : ∀ {n : SimplexCategoryᵒᵖ} {I : Type w} [Finite I] {x : I → P.Color} {z},
    (P.Op x z).obj n → (Q.Op (color ∘ x) (color z)).obj n
  natural : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    {I : Type w} [Finite I] {x : I → P.Color} {z} (f : (P.Op x z).obj n),
    (Q.Op (color ∘ x) (color z)).map θ (map f) = map ((P.Op x z).map θ f)
  map_reindex : ∀ {n : SimplexCategoryᵒᵖ} {I I' : Type w} [Finite I] [Finite I'] (e : I' ≃ I)
    {x : I → P.Color} {z} (f : (P.Op x z).obj n),
    map (P.reindex e f) = Q.reindex e (map f)
  map_unit : ∀ {n : SimplexCategoryᵒᵖ} (z : P.Color), map (n := n) (P.unit z) = Q.unit (color z)
  map_subst : ∀ {n : SimplexCategoryᵒᵖ} {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {y : J → P.Color} {z} {x : ∀ j, I j → P.Color}
    (g : (P.Op y z).obj n) (f : ∀ j, (P.Op (x j) (y j)).obj n),
    map (P.subst g f) =
      Q.subst (I := I) (x := fun j => color ∘ x j) (map g) (fun j => map (f j))

structure TopologicalOperad.{u,v,w} extends ColoredOperad.{u,v,w} where
  topology : ∀ {I : Type w} [Finite I] {x : I → Color} {z}, TopologicalSpace (Op x z)
  continuous_reindex : ∀ {I I' : Type w} [Finite I] [Finite I'] (e : I' ≃ I)
    {x : I → Color} {z},
    letI := fun {K : Type w} [Finite K] {a : K → Color} {b} => topology (x := a) (z := b)
    Continuous (reindex e (x := x) (z := z))
  continuous_subst : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {y : J → Color} {z} {x : ∀ j, I j → Color},
    letI := fun {K : Type w} [Finite K] {a : K → Color} {b} => topology (x := a) (z := b)
    Continuous (fun p : Op y z × (∀ j, Op (x j) (y j)) => subst p.1 p.2)

attribute [instance] TopologicalOperad.topology

structure TopologicalOperad.Hom.{u,v,w,s,t} (P : TopologicalOperad.{u,v,w})
    (Q : TopologicalOperad.{s,t,w}) extends ColoredOperad.Hom P.toColoredOperad Q.toColoredOperad where
  continuous_map : ∀ {I : Type w} [Finite I] {x : I → P.Color} {z},
    Continuous (map (x := x) (z := z))

end JointFoundations.FND08

namespace Specs.JointFoundations.FND08
open _root_.JointFoundations.FND08
universe u v w s t

private theorem discreteContinuous {X : Type v} {Y : Type t} (f : X → Y) :
    @Continuous X Y ⊥ ⊥ f := by
  let : TopologicalSpace X := ⊥
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology X := discreteTopology_bot X
  exact continuous_of_discreteTopology

def discreteTop (P : ColoredOperad.{u,v,w}) : TopologicalOperad.{u,v,w} where
  toColoredOperad := P
  topology := ⊥
  continuous_reindex := by intros; exact discreteContinuous _
  continuous_subst := by
    intros
    let : ∀ {K : Type w} [Finite K] {a : K → P.Color} {b}, TopologicalSpace (P.Op a b) := fun {_} _ {_ _} => ⊥
    let : ∀ {K : Type w} [Finite K] {a : K → P.Color} {b}, DiscreteTopology (P.Op a b) := fun {_} _ {_ _} => discreteTopology_bot _
    exact continuous_of_discreteTopology

def discreteTopMap {P : ColoredOperad.{u,v,w}} {Q : ColoredOperad.{s,t,w}}
    (F : P.Hom Q) : (discreteTop P).Hom (discreteTop Q) where
  toHom := F
  continuous_map := by intros; exact discreteContinuous _

def discreteSimp (P : ColoredOperad.{u,v,w}) : SimplicialOperad.{u,v,w} where
  Color := P.Color
  Op x z := (Functor.const _).obj (P.Op x z)
  reindex e _ _ f := P.reindex e f
  unit z := P.unit z
  subst g f := P.subst g f
  reindex_natural := by intros; rfl
  unit_natural := by intros; rfl
  subst_natural := by intros; rfl
  reindex_refl f := P.reindex_refl f
  reindex_trans e d _ _ f := P.reindex_trans e d f
  reindex_subst e d _ _ _ g f := P.reindex_subst e d g f
  unit_subst f := P.unit_subst f
  subst_unit g := P.subst_unit g
  subst_assoc g f h := P.subst_assoc g f h

def discreteSimpMap {P : ColoredOperad.{u,v,w}} {Q : ColoredOperad.{s,t,w}}
    (F : P.Hom Q) : (discreteSimp P).Hom (discreteSimp Q) where
  color := F.color
  map f := F.map f
  natural := by intros; rfl
  map_reindex e _ _ f := F.map_reindex e f
  map_unit z := F.map_unit z
  map_subst g f := F.map_subst g f

private abbrev domain (n : SimplexCategoryᵒᵖ) := SimplexCategory.toTop.{v}.obj n.unop

private abbrev simplex (X : Type v) [TopologicalSpace X] (n : SimplexCategoryᵒᵖ) :=
  (Singular.obj (TopCat.of X)).obj n

private def ev {X : Type v} [TopologicalSpace X] {n} (f : simplex X n) :
    C(domain.{v} n, X) :=
  (show ULift.{0} (domain n ⟶ TopCat.of X) from f).down.hom

private def pack {X : Type v} [TopologicalSpace X] {n} (f : C(domain.{v} n, X)) :
    simplex X n :=
  ULift.up (TopCat.ofHom f)

private theorem ev_ext {X : Type v} [TopologicalSpace X] {n} {f g : simplex X n}
    (h : ∀ a, ev f a = ev g a) : f = g :=
  congrArg pack (ContinuousMap.ext h)

/-- Pair singular simplices by evaluating them at a common point.
This is the inverse product comparison, including the empty family. -/
abbrev singularOperad (P : TopologicalOperad.{u,v,w}) : SimplicialOperad.{u,v,w} where
  Color := P.Color
  Op x z := Singular.obj (TopCat.of (P.Op x z))
  reindex e _ _ f := pack ⟨fun a => P.reindex e (ev f a),
    (P.continuous_reindex e).comp (ev f).continuous⟩
  unit z := pack ⟨fun _ => P.unit z, continuous_const⟩
  subst g f := pack ⟨fun a => P.subst (ev g a) (fun j => ev (f j) a),
    P.continuous_subst.comp ((ev g).continuous.prodMk
      (continuous_pi fun j => (ev (f j)).continuous))⟩
  reindex_natural := by intros; rfl
  unit_natural := by intros; rfl
  subst_natural := by intros; rfl
  reindex_refl f := ev_ext fun a => P.reindex_refl (ev f a)
  reindex_trans e d _ _ f := ev_ext fun a => P.reindex_trans e d (ev f a)
  reindex_subst e d _ _ _ g f := ev_ext fun a =>
    P.reindex_subst e d (ev g a) (fun j => ev (f j) a)
  unit_subst f := ev_ext fun a => P.unit_subst (ev f a)
  subst_unit g := ev_ext fun a => P.subst_unit (ev g a)
  subst_assoc g f h := ev_ext fun a =>
    P.subst_assoc (ev g a) (fun j => ev (f j) a) (fun j i => ev (h j i) a)

private def resize (n : SimplexCategoryᵒᵖ) : C(domain.{t} n, domain.{v} n) :=
  ⟨fun a => ULift.up (ULift.down a), continuous_uliftUp.comp continuous_uliftDown⟩

def singularOperadMap {P : TopologicalOperad.{u,v,w}} {Q : TopologicalOperad.{s,t,w}}
    (F : P.Hom Q) : (singularOperad P).Hom (singularOperad Q) where
  color := F.color
  map f := pack ⟨fun a => F.map (ev f (resize _ a)),
    F.continuous_map.comp ((ev f).continuous.comp (resize _).continuous)⟩
  natural := by intros; rfl
  map_reindex e _ _ f := ev_ext fun a => F.map_reindex e (ev f (resize _ a))
  map_unit z := ev_ext fun _ => F.map_unit z
  map_subst g f := ev_ext fun a =>
    F.map_subst (ev g (resize _ a)) (fun j => ev (f j) (resize _ a))

set_option linter.checkUnivs false in
def enrichedType.{a,b,c} := Type (max (a+1) (b+1) (c+1))

def simplicialValue.{a,b,c} : enrichedType.{a,b,c} := SimplicialOperad.{a,b,c}
def topologicalValue.{a,b,c} : enrichedType.{a,b,c} := TopologicalOperad.{a,b,c}

set_option linter.checkUnivs false
def simplicialHomType := SimplicialOperad.{u,v,w} → SimplicialOperad.{s,t,w} →
  Type (max u v (w+1) s t)
def topologicalHomType := TopologicalOperad.{u,v,w} → TopologicalOperad.{s,t,w} →
  Type (max u v (w+1) s t)

def simplicialHomValue : simplicialHomType.{u,v,w,s,t} := SimplicialOperad.Hom.{u,v,w,s,t}
def topologicalHomValue : topologicalHomType.{u,v,w,s,t} := TopologicalOperad.Hom.{u,v,w,s,t}

def discreteTopType := ColoredOperad.{u,v,w} → TopologicalOperad.{u,v,w}
def discreteSimpType := ColoredOperad.{u,v,w} → SimplicialOperad.{u,v,w}
def singularOperadType := TopologicalOperad.{u,v,w} → SimplicialOperad.{u,v,w}

def discreteTopMapType := ∀ {P : ColoredOperad.{u,v,w}} {Q : ColoredOperad.{s,t,w}},
  P.Hom Q → (discreteTop P).Hom (discreteTop Q)
def discreteSimpMapType := ∀ {P : ColoredOperad.{u,v,w}} {Q : ColoredOperad.{s,t,w}},
  P.Hom Q → (discreteSimp P).Hom (discreteSimp Q)
def singularOperadMapType := ∀ {P : TopologicalOperad.{u,v,w}} {Q : TopologicalOperad.{s,t,w}},
  P.Hom Q → (singularOperad P).Hom (singularOperad Q)

end Specs.JointFoundations.FND08
