import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Pointed
open Motivic Relations MotSite SSet.HomotopyCategory
variable {A C D : SSet.{u+1}}

def Terminal (t : Vertex C) : Prop := ∀ x, Contractible (mappingSpace x t)
def Initial (t : Vertex C) : Prop := ∀ x, Contractible (mappingSpace t x)
abbrev Under (t : Vertex C) := paths (SSet.const (X := C) t) (𝟙 C)
abbrev forget (t : Vertex C) : Under t ⟶ C := first _ _
abbrev sectionMap (t : Vertex C) : Under t ⟶ Mapping Δ[1] C := second _ _

/-- Universal arrows witnessed by a natural unit. -/
def Adj (L : A ⟶ C) (R : C ⟶ A) : Prop :=
  ∃ η : A ⟶ Mapping Δ[1] A, η ≫ evalAt _ 1 0 = 𝟙 _ ∧ η ≫ evalAt _ 1 1 = L ≫ R ∧
    ∀ x : Vertex A, ∃ c : Vertex (paths (SSet.const x) R),
      c.val.1 = L.app _ x ∧ c.val.2 = η.app _ x ∧ Initial c

def Separate (F : C ⊗ C ⟶ D) : Prop :=
  ∀ x : Vertex C, Preserves.{u+1,u} (lift (SSet.const x) (𝟙 C) ≫ F) ∧
    Preserves.{u+1,u} (lift (𝟙 C) (SSet.const x) ≫ F)

def Stable (L : C ⟶ D) (prod : C ⊗ C ⟶ C) : Prop :=
  ∀ x : Vertex C, ∀ a : Arrow C, Inverts {a} L →
    Inverts {a} (lift (SSet.const x) (𝟙 C) ≫ prod ≫ L) ∧
    Inverts {a} (lift (𝟙 C) (SSet.const x) ≫ prod ≫ L)

/-- Products and coproducts of the two projections are computed in the
functor infinity-category. They exist by presentability and are uniquely
identified there by their ordinary universal properties in its homotopy
category (actual infinity-products and coproducts induce these). -/
def QuotientDiagram (x y z s : Vertex C) : Prop :=
  ∃ (w p : Vertex C) (i : mk x ⟶ mk w) (j : mk y ⟶ mk w)
    (r : mk p ⟶ mk x) (t : mk p ⟶ mk y),
    (∀ (b : Vertex C) (a : mk x ⟶ mk b) (d : mk y ⟶ mk b),
      ∃! f : mk w ⟶ mk b, i ≫ f = a ∧ j ≫ f = d) ∧
    (∀ (b : Vertex C) (a : mk b ⟶ mk x) (d : mk b ⟶ mk y),
      ∃! f : mk b ⟶ mk p, f ≫ r = a ∧ f ≫ t = d) ∧
    ∃ (a : SSet.Edge w p) (b : SSet.Edge w z)
      (f : Span ⟶ C) (c : Vertex (cocones f)),
      i ≫ homMk a ≫ r = 𝟙 _ ∧ j ≫ homMk a ≫ t = 𝟙 _ ∧
      (∃ (l : mk z ⟶ mk x) (m : mk z ⟶ mk y),
        i ≫ homMk a ≫ t = i ≫ homMk b ≫ m ∧ j ≫ homMk a ≫ r = j ≫ homMk b ≫ l) ∧
      SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge ∧
      SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge ∧
      IsColimit f c ∧ Nonempty (mk (apex f c) ≅ mk s)

def Smash (F : C ⊗ C ⟶ C) : Prop :=
  ∃ z : Vertex C, Initial z ∧ Terminal z ∧
    QuotientDiagram (Named (fst C C)) (Named (snd C C)) (Named (SSet.const z)) (Named F)

def foldMap (F : MonoidalDiagram.{u+1}) : value F 2 ⟶ value F 1 :=
  let a : (⟨2⟩ : PointedArity.{u+2}) ⟶ (⟨1⟩ : PointedArity.{u+2}) := fun _ => some 0
  let e := (nerve.edgeMk a).map F
  have h : (e.edge.ob 0).val = value F 2 := congrArg underlying e.src_eq
  have g : (e.edge.ob 1).val = value F 1 := congrArg underlying e.tgt_eq
  eqToHom h.symm ≫ edgeFunctor e.edge ≫ eqToHom g

def Monoidal (sm : C ⊗ C ⟶ C) : Prop :=
  ∃ (F : SymmetricMonoidal.{u+1}) (e : value F.val 1 ⟶ C), CategoricalEquivalence e ∧
    NaturallyEquivalent (foldMap F.val ≫ e)
      (lift (projection F.val 2 0 ≫ e) (projection F.val 2 1 ≫ e) ≫ sm)

def Generates (j : A ⟶ C) : Prop :=
  ∀ x : Vertex C, ∃ J : SSet.{u+1}, Small.{u} J.N ∧
    ∃ f : J ⟶ C, (∀ y : Vertex J, ∃ a : Vertex A, f.app _ y = j.app _ a) ∧
      ∃ c, IsColimit f c ∧ apex f c = x

variable {k : Type u} [Field k]
def ProductFormula (j : B k ⟶ C) (sm : C ⊗ C ⟶ C) : Prop :=
  ∀ X Y : Site k, ∃ Z : Site k,
    Nonempty (obj Z ≅ Over.mk (Limits.pullback.snd (obj X).hom (obj Y).hom ≫ (obj Y).hom)) ∧
    Nonempty (mk (sm.app _ (j.app _ (nerveEquiv.symm X), j.app _ (nerveEquiv.symm Y))) ≅
      mk (j.app _ (nerveEquiv.symm Z)))

structure Construction (M : Model k) where
  prod : P k ⊗ P k ⟶ P k
  product : Adj (lift (𝟙 _) (𝟙 _)) prod
  separate : Separate prod
  stable : Stable (localization M) prod
  pt : Vertex (P k)
  terminal : Terminal pt
  localPt : ∃ y : Vertex (H M), (inclusion M).app _ y = pt
  reflected : Terminal ((localization M).app _ pt)
  L : Under pt ⟶ Under ((localization M).app _ pt)
  sections : L ≫ sectionMap _ = sectionMap pt ≫ (ihom Δ[1]).map (localization M)
  objects : L ≫ forget _ = forget pt ≫ localization M
  R : Under ((localization M).app _ pt) ⟶ Under pt
  adj : Adj L R
  full : Yoneda.fullyFaithful R
  presentable : Presentable.{u+1,u} (Under ((localization M).app _ pt))
  free : H M ⟶ Under ((localization M).app _ pt)
  pointing : Adj free (forget _)
  generated : Generates (M.j ≫ localization M ≫ free)
  raw : Under pt ⊗ Under pt ⟶ Under pt
  quotient : Smash raw
  sm : Under ((localization M).app _ pt) ⊗ Under ((localization M).app _ pt) ⟶
    Under ((localization M).app _ pt)
  smash : Smash sm
  descends : NaturallyEquivalent (raw ≫ L) ((L ⊗ₘ L) ≫ sm)
  coherent : Monoidal sm
  preserves : Separate sm
  formula : ProductFormula (M.j ≫ localization M ≫ free) sm

def Expected.construction : Prop :=
  ∀ (k : Type u) [Field k], ∃ M : Model k, Nonempty (Construction M)
end GeoVolumeTwo.Mot.Pointed
