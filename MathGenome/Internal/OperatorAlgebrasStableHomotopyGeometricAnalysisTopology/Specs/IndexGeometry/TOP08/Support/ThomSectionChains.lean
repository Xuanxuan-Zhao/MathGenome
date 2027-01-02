import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFamilies

noncomputable section
open CategoryTheory Topology JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains IndexGeometry.TOP05
open scoped unitInterval
namespace IndexGeometry.TOP08.ThomSectionChains
open ThomFamily
universe u
variable {A B D X Y Z : TopCat.{u}} (p : C(A,X))

def pair : Pair.{u} := ⟨(fibreCone p).total, Set.range (fibreCone p).sec⟩
abbrev K := Chains.integralChains (pair p)
abbrev pointed := (⟨(space p).space,{(space p).point}⟩ : Pair.{u})

def descend {T : Type u} [TopologicalSpace T] (l r : C(X,T)) (v : C(I × A,T))
    (h₀ : ∀ a, v (0,a) = l (p a)) (h₁ : ∀ a, v (1,a) = r (p a)) :
    C((fibreCone p).total,T) :=
  ⟨Quot.lift (Sum.elim (Sum.elim l r) v) (by
    intro _ _ h
    cases h with
    | bottom a => exact h₀ a
    | top a => exact h₁ a), continuous_quot_lift _
      (continuous_sumElim.mpr ⟨continuous_sumElim.mpr ⟨l.continuous,r.continuous⟩,
        v.continuous⟩)⟩

def collapsePair : pair p ⟶ pointed p :=
  ⟨TopCat.ofHom (descend p
    ⟨fun x => coneInclusion (plusMap p) (.inl x),
      (coneInclusion _).hom.continuous.comp continuous_inl⟩
    (.const _ (space p).point)
    ⟨fun z => coneCylinder (plusMap p) (z.1,.inl z.2),
      (coneCylinder _).continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩
    (fun a => coneCylinder_zero (plusMap p) (.inl a))
    (fun a => coneCylinder_one (plusMap p) (.inl a))),by rintro _ ⟨x,rfl⟩; rfl⟩

def collapse : K p ⟶ OrdinarySpec.red (space p) :=
  relativeMap OrdinarySpec.sing (collapsePair p)

variable {p} {q : C(B,Y)} {r : C(D,Z)}
def pairMap (s : Square p q) : pair p ⟶ pair q :=
  ⟨TopCat.ofHom (descend p ((centre q).comp s.base) ((fibreCone q).sec.comp s.base)
    ⟨fun z => radius q (z.1,s.total z.2),
      (radius q).continuous.comp (continuous_fst.prodMk (s.total.continuous.comp continuous_snd))⟩
    (fun a => (Quot.sound (FibreConeRel.bottom (p := q) (s.total a))).trans
      (congrArg (centre q) (s.comm a)))
    (fun a => (Quot.sound (FibreConeRel.top (p := q) (s.total a))).trans
      (congrArg (fibreCone q).sec (s.comm a)))),by rintro _ ⟨x,rfl⟩; exact ⟨s.base x,rfl⟩⟩

def map (s : Square p q) : K p ⟶ K q := relativeMap OrdinarySpec.sing (pairMap s)

variable (p)
def overMap (i : C(Y,X)) (j : C(Z,X)) (g : C(Y,Z)) (h : ∀ y, j (g y) = i y) :
    Square (pull p i) (pull p j) :=
  ⟨⟨fun z => ⟨(g z.val.1,z.val.2),(h _).trans z.property⟩,
    ((g.continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩,g,fun _ => rfl⟩

def flatten (i : C(Y,X)) (j : C(Z,Y)) :
    Square (pull (pull p i) j) (pull p (i.comp j)) :=
  ⟨⟨fun z => ⟨(z.val.1,z.val.2.val.2),(congrArg i z.property).trans z.val.2.property⟩,
    (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.comp continuous_subtype_val.snd).snd).subtype_mk _⟩,
    .id _,fun _ => rfl⟩

def nest (i : C(Y,X)) (j : C(Z,Y)) :
    Square (pull p (i.comp j)) (pull (pull p i) j) :=
  ⟨⟨fun z => ⟨(z.val.1,⟨(j z.val.1,z.val.2),z.property⟩),rfl⟩,
    (continuous_subtype_val.fst.prodMk (((j.continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _)).subtype_mk _⟩,.id _,fun _ => rfl⟩

namespace Expected
def functorial : Prop :=
  (∀ {A X : TopCat.{u}} (p : C(A,X)), pairMap (identity p) = 𝟙 _ ∧ map (identity p) = 𝟙 _) ∧
  ∀ {A B D X Y Z : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)} {r : C(D,Z)}
    (s : Square p q) (t : Square q r),
    pairMap (t.comp s) = pairMap s ≫ pairMap t ∧ map (t.comp s) = map s ≫ map t

def naturality : Prop :=
  ∀ {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)} (s : Square p q),
    map s ≫ collapse q = collapse p ≫ OrdinarySpec.push s.map

def collapseIso : Prop :=
  ThomFamilySpec.quotientCone.{u} → ∀ {A X : TopCat.{u}} (p : C(A,X)), QuasiIso (collapse p)

def openRestriction : Prop :=
  ∀ {A X Y : TopCat.{u}} (p : C(A,X)) (i : C(Y,X)), IsOpenEmbedding i →
    let f := (pairMap (comparison p i)).map
    IsOpenEmbedding f ∧ Set.range f = (fibreCone p).proj ⁻¹' Set.range i ∧
      f ⁻¹' (pair p).subspace = (pair (pull p i)).subspace

def coherence : Prop :=
  ∀ {A X Y Z : TopCat.{u}} (p : C(A,X)) (i : C(Y,X)) (j : C(Z,X))
    (g : C(Y,Z)) (h : ∀ y, j (g y) = i y),
    pairMap (overMap p i j g h) ≫ pairMap (comparison p j) = pairMap (comparison p i) ∧
    map (overMap p i j g h) ≫ map (comparison p j) = map (comparison p i)

def intersections : Prop :=
  ∀ {A X : TopCat.{u}} (p : C(A,X)) (U V : Set X), IsOpen U → IsOpen V →
    let image := fun W : Set X => Set.range (pairMap (comparison p
      (⟨Subtype.val,continuous_subtype_val⟩ : C(TopCat.of W,X)))).map
    image (U ∩ V) = image U ∩ image V

def composite : Prop :=
  ∀ {A X Y Z : TopCat.{u}} (p : C(A,X)) (i : C(Y,X)) (j : C(Z,Y)),
    (flatten p i j).comp (nest p i j) = identity _ ∧
    (nest p i j).comp (flatten p i j) = identity _ ∧
    (comparison p (i.comp j)).comp (flatten p i j) =
      (comparison p i).comp (comparison (pull p i) j) ∧
    map (flatten p i j) ≫ map (comparison p (i.comp j)) =
      map (comparison (pull p i) j) ≫ map (comparison p i)
end Expected
end IndexGeometry.TOP08.ThomSectionChains
