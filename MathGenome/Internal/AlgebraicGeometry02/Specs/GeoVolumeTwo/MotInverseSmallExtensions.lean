import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMonoidal

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Inverse
open Monoidal Relations GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotYonedaFree.Transport
abbrev SM := (fullPart Ambient.{u} Segal).toSSet
abbrev inc := (fullPart Ambient.{u} Segal).ι
abbrev Ob (x : Vertex Ambient.{u}) := value (unname x) 1

lemma obEq (x : Vertex Ambient.{u}) : Ob x = underlying (ev.app _ x) := by
  unfold Ob value unname
  have h := uncurry_natural_left (SSet.const (X := 𝟙_ SSet) x) (𝟙 Ambient.{u})
  rw [Category.comp_id] at h
  erw [h]
  let j : Vertex (nerve PointedArity.{u+1}) := nerveEquiv.symm ⟨1⟩
  let e := (uncurry (𝟙 Ambient.{u})).app (op ⦋0⦌)
  change underlying (e (j, (SSet.const (X := 𝟙_ SSet) x).app _ PUnit.unit)) =
    underlying (e ((SSet.const (X := Ambient) j).app _ x, x))
  simp

def image (a : Arrow Ambient.{u}) (x : Vertex (Ob (Ambient.δ 1 a))) :
    Vertex (Ob (Ambient.δ 0 a)) :=
  let e := (SSet.Edge.mk' a).map ev
  (eqToHom ((congrArg underlying e.src_eq).trans (obEq _).symm).symm ≫ edgeFunctor e.edge ≫
    eqToHom ((congrArg underlying e.tgt_eq).trans (obEq _).symm)).app _ x

def unitMap (F : MonoidalDiagram.{u}) : value F 0 ⟶ value F 1 :=
  let f : (⟨0⟩ : PointedArity.{u+1}) ⟶ (⟨1⟩ : PointedArity.{u+1}) := fun _ => none
  let e := (nerve.edgeMk f).map F
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

def Same {C : SSet.{u}} (x y : Vertex C) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)

def UnitAt (F : MonoidalDiagram.{u}) (e : Vertex (value F 1)) : Prop :=
  ∃ z, Same ((unitMap F).app _ z) e

def ProductAt (F : MonoidalDiagram.{u}) (x y z : Vertex (value F 1)) : Prop :=
  ∃ w, Same ((projection F 2 0).app _ w) x ∧ Same ((projection F 2 1).app _ w) y ∧
    Same ((fold F).app _ w) z

def Invertible (F : MonoidalDiagram.{u}) (x : Vertex (value F 1)) : Prop :=
  ∃ y e, UnitAt F e ∧ ProductAt F x y e

abbrev core (C : SSet.{u}) := (SmallCategories.core C).toSSet
def Choices (F : MonoidalDiagram.{u}) (x e : Vertex (value F 1)) : Prop :=
  let C := value F 1
  let j := (SmallCategories.core C).ι
  ∃ (t : C ⟶ value F 2) (p : core C ⟶ core C) (b : Vertex (core C)),
    NaturallyEquivalent (t ≫ projection F 2 0) (SSet.const x) ∧
    NaturallyEquivalent (t ≫ projection F 2 1) (𝟙 C) ∧
    p ≫ j = j ≫ t ≫ fold F ∧ j.app _ b = e ∧
    let H := paths p (SSet.const b)
    (Nonempty (Vertex H) ↔ Invertible F x) ∧
    (Invertible F x → CategoricalEquivalence (t ≫ fold F) ∧ WeakEquivalence p ∧ Contractible H)

def Expected.choices : Prop :=
  ∀ F : SymmetricMonoidal.{u}, ∀ x e, UnitAt F.val e → Choices F.val x e

/-- Walking isomorphism as the nerve of the chaotic groupoid on two points. -/
def walking : SSet.{u} where
  obj n := Index n.unop → ULift.{u} Bool
  map a := ↾fun x i => x (a.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev two := nerve (Discrete (ULift.{u} Bool))
def point (b : Bool) : Vertex two.{u} := nerveEquiv.symm (Discrete.mk (ULift.up b))

structure Generator (K : SSet.{u}) where
  obj : Vertex SM.{u}
  s : tuples K ⟶ value (unname obj.val) 1
  equiv : CategoricalEquivalence s
  concat : Concatenates (unname obj.val) s
  free : ∃ h, Free ⟨unname obj.val, h⟩ s

def Generator.atObj {K : SSet.{u}} (g : Generator K) (x : Vertex K) :
    Vertex (Ob g.obj.val) := (singleton K ≫ g.s).app _ x

abbrev send {a b : Vertex SM.{u}} (f : SSet.Edge a b) :
    Vertex (Ob a.val) → Vertex (Ob b.val) :=
  fun x => (eqToHom (congrArg (fun z => Ob z.val) f.tgt_eq)).app _
    (image (inc.app _ f.edge) ((eqToHom (congrArg (fun z => Ob z.val) f.src_eq).symm).app _ x))

def Leg {J : SSet.{u+1}} {d : J ⟶ SM.{u}} (c : Vertex (cocones d))
    (j : Vertex J) {a b : Vertex SM.{u}} (f : SSet.Edge a b) : Prop :=
  component (legs d c) j = f.edge

abbrev pair := nerve (Discrete (ULift.{u+1} Bool))
abbrev fork := (Λ[2,0] : SSet.{u+1})
abbrev arm (i : Fin 3) (h : i ≠ 0) : Δ[1] ⟶ fork.{u} := SSet.horn.ι 0 i h

def Construction {A B : Vertex SM.{u}} (T : Vertex (Ob A.val)) (i : SSet.Edge A B) : Prop :=
  ∃ (U : Generator (Δ[0] : SSet.{u})) (D : Generator two.{u}) (J : Generator walking.{u})
    (B₀ : Vertex SM.{u}) (a : SSet.Edge A B₀) (b : SSet.Edge U.obj B₀)
    (d : pair.{u} ⟶ SM.{u}) (c : Vertex (cocones d)),
    IsColimit d c ∧ Leg c (point false) a ∧ Leg c (point true) b ∧
    ∃ (l : SSet.Edge D.obj B₀) (r : SSet.Edge D.obj J.obj)
      (s : fork.{u} ⟶ SM.{u}) (p : Vertex (cocones s)) (q : SSet.Edge B₀ B),
      ProductAt (unname B₀.val) (send a T)
        (send b (U.atObj (SSet.stdSimplex.obj₀Equiv.symm 0))) (send l (D.atObj (point false))) ∧
      UnitAt (unname B₀.val) (send l (D.atObj (point true))) ∧
      (∀ k, Same (send r (D.atObj (point k))) (J.atObj (fun _ => ULift.up k))) ∧
      SSet.yonedaEquiv (arm 2 (by decide) ≫ s) = l.edge ∧
      SSet.yonedaEquiv (arm 1 (by decide) ≫ s) = r.edge ∧ IsColimit s p ∧
      Leg p ((arm 2 (by decide)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) q ∧
      ∃ z : SM _⦋2⦌, SM.δ 2 z = a.edge ∧ SM.δ 0 z = q.edge ∧ SM.δ 1 z = i.edge

def InvertsAt {A G : Vertex Ambient.{u}} (T : Vertex (Ob A))
    (F : Vertex (mappingSpace A G)) : Prop :=
  ∃ a : SSet.Edge A G,
    (forgetEndpoints _ _).app _ F = Named (SSet.yonedaEquiv.symm a.edge) ∧
    Invertible (unname G)
      ((eqToHom (congrArg Ob a.tgt_eq)).app _
        (image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ T)))

def Extensions (i : Arrow Ambient.{u}) (T : Vertex (Ob (Ambient.δ 1 i))) : Prop :=
  ∀ G : Vertex Ambient.{u}, Segal G →
    ∀ r : mappingSpace (Ambient.δ 0 i) G ⟶ mappingSpace (Ambient.δ 1 i) G,
      Restriction i G r → ∀ F, InvertsAt T F → Contractible (paths r (SSet.const F))

def Expected.smallExtensions : Prop :=
  Ambient.{u}.Quasicategory → SM.{u}.Quasicategory → Expected.choices.{u} →
  ∀ {A B : Vertex SM.{u}} (T : Vertex (Ob A.val)) (i : SSet.Edge A B),
    Construction T i →
    let f := i.map inc
    Extensions f.edge ((eqToHom (congrArg Ob f.src_eq).symm).app _ T)

end GeoVolumeTwo.Mot.Inverse
