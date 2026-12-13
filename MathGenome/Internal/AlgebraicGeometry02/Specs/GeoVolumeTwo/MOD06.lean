import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafCohomology
import Mathlib.Algebra.Torsor.Defs
import Mathlib.CategoryTheory.IsomorphismClasses
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06RatioPull
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.CechToCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra.SheafTheory
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open Specs.SchemeFoundations.DerivedSchemeSections (transportSystem)
open GeoVolumeTwo GeoVolumeTwo.Zariski

universe u
noncomputable section
namespace GeoVolumeTwo.LineLifting
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable {X Y W Z : Scheme.{u}}
abbrev global (X : Scheme.{u}) := abelianSections X.toTopCat ⊤
def degree (X : Scheme.{u}) : ℕ → Ab X ⥤ AddCommGrpCat.{u}
  | 0 => global X
  | n+1 => H X ⊤ (n+1)

def comparison (X : Scheme.{u}) : ∀ n, (rightSystem (global X)).value n ≅ degree X n
  | 0 => AdvancedHomologicalAlgebra.CechToCohomology.natRightDerivedIso (global X) 0 ≪≫
      (global X).rightDerivedZeroIsoSelf
  | n+1 => AdvancedHomologicalAlgebra.CechToCohomology.natRightDerivedIso (global X) (n+1)

def system (X : Scheme.{u}) :=
  transportSystem (rightSystem (global X)) (degree X) (comparison X)

abbrev Coh {X : Scheme.{u}} (F : Ab X) (n : ℕ) := (H X ⊤ n).obj F
abbrev ClassMap (X : Scheme.{u}) := ∀ F : Ab X, Torsor F → Coh F 1

def Classifies (c : ClassMap X) : Prop :=
  (∀ F, Function.Surjective (c F)) ∧
  (∀ F P Q, c F P = c F Q ↔ Isomorphic P Q) ∧
  (∀ (F G : Ab X) (f : F ⟶ G) P Q, (H X ⊤ 1).map f (c F P) = c G Q ↔ Change f P Q) ∧
  ∀ F P Q R, c F P + c F Q = c F R ↔ Product P Q R

open AdvancedHomologicalAlgebra.UniversalDeltaFunctors

/-- Normalization by the torsor of lifts of a quotient section. -/
def Normalized (c : ClassMap X) : Prop :=
  ∀ (F : Ab X) (P : Torsor F),
    let S := injectiveSequence F
    ∃ (q : Sec S.X₃ ⊤) (b : ∀ U, P.S U → Sec S.X₂ U),
      c F P = (system X).δ (injectiveSequence_shortExact F) 0 q ∧
      (∀ U t, S.g.hom.app (op U) (b U t) =
        S.X₃.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op q) ∧
      (∀ {U V} (i : V ⟶ U) t, b V (P.res i t) = S.X₂.obj.map i.op (b U t)) ∧
      ∀ U a t, b U (P.act U a t) = S.f.hom.app (op U) a + b U t

structure Thickening where
  X : Scheme.{u}
  Y : Scheme.{u}
  i : X ⟶ Y
  closed : IsClosedImmersion i
  sq : i.ker ^ 2 = ⊥

attribute [instance] Thickening.closed
namespace Thickening
variable (D : Thickening.{u})
abbrev ideal := thickeningIdeal D.i D.sq
abbrev back := LiftGeometry.back D.i D.sq
abbrev up := LiftGeometry.up D.i D.sq
abbrev push := LiftGeometry.transport D.i D.sq
abbrev Lift (L : LineBundle D.X) := MarkedLineLift D.i D.sq L
abbrev val := LiftGeometry.value D.i D.sq

structure Sequence (A : UnitSheaf D.Y) (B : UnitSheaf D.X) where
  inc : D.ideal ⟶ D.push.obj A.group
  red : D.push.obj A.group ⟶ B.group
  zero : inc ≫ red = 0
  exactness : (ShortComplex.mk inc red zero).ShortExact
  inc_val : ∀ U a, (A.units (D.up U) (inc.hom.app (op U) a)).toMul.val = 1 + D.val U a
  red_val : ∀ U a, (B.units U (red.hom.app (op U) a)).toMul.val =
    D.i.appLE (D.up U) U (LiftGeometry.leUp D.i D.sq U) (A.units (D.up U) a).toMul.val
end Thickening

namespace Thickening
variable {D E : Thickening.{u}} {L : LineBundle D.X}
abbrev Ratio (A B : D.Lift L) (P : Torsor D.ideal) : Prop := LiftGeometry.Ratio A B P

structure Map (E D : Thickening.{u}) where
  f : E.X ⟶ D.X
  g : E.Y ⟶ D.Y
  comm : E.i ≫ g = f ≫ D.i

abbrev inverseOpen (m : Map E D) (U : D.X.Opens) :
    E.up (m.f ⁻¹ᵁ U) ≤ m.g ⁻¹ᵁ D.up U := by
  intro y hy
  let e := thickeningHomeomorph E.i E.sq
  let d := thickeningHomeomorph D.i D.sq
  change d.symm (m.g y) ∈ U
  change m.f (e.symm y) ∈ U at hy
  have he : m.g (e (e.symm y)) = d (m.f (e.symm y)) :=
    congrArg (fun p : E.X ⟶ D.Y => p (e.symm y)) m.comm
  rw [e.apply_symm_apply] at he
  rwa [he, d.symm_apply_apply]

variable {K : LineBundle E.X} (m : Map E D)
def Pulled (l : (modulePullback m.f).obj L.val ≅ K.val)
    (A : D.Lift L) (B : E.Lift K) (b : (modulePullback m.g).obj A.line.val ≅ B.line.val) : Prop :=
  Specs.GeoVolumeTwo.MOD06RatioPull.Compatible m.f m.g m.comm l A B b
end Thickening

abbrev direct (f : W ⟶ X) := LiftGeometry.direct f

/-- Pullback on cohomology through degree two, characterized by compatibility
with connecting maps and ordinary pullback on sections. -/
structure Pull (f : W ⟶ X) where
  map : ∀ (n : ℕ) (F : Ab X) (G : Ab W), (F ⟶ (direct f).obj G) →
    ((degree X n).obj F ⟶ (degree W n).obj G)
  zero : ∀ F G a, map 0 F G a = a.hom.app (op ⊤)
  boundary : ∀ (S : ShortComplex (Ab X)) (T : ShortComplex (Ab W))
    (s : S.ShortExact) (t : T.ShortExact) (a : S.X₁ ⟶ (direct f).obj T.X₁)
    (b : S.X₂ ⟶ (direct f).obj T.X₂) (c : S.X₃ ⟶ (direct f).obj T.X₃) (n : ℕ),
      n < 2 → S.f ≫ b = a ≫ (direct f).map T.f → S.g ≫ c = b ≫ (direct f).map T.g →
      (system X).δ s n ≫ map (n+1) _ _ a =
      map n _ _ c ≫ (system W).δ t n

namespace Thickening
variable {D E : Thickening.{u}}
abbrev Diff (D : Thickening.{u}) :=
  ∀ L : LineBundle D.X, D.Lift L → D.Lift L → Coh D.ideal 1
abbrev Autos (D : Thickening.{u}) :=
  ∀ (L : LineBundle D.X) (A : D.Lift L),
    Multiplicative (Sec D.ideal ⊤) ≃* CategoryTheory.Aut A
abbrev Ob (D : Thickening.{u}) := LineBundle D.X → Coh D.ideal 2

def Obstruction (D : Thickening.{u}) (c : ClassMap D.X) (o : D.Ob) : Prop :=
  ∃ (A : UnitSheaf D.Y) (B : UnitSheaf D.X) (s : D.Sequence A B),
    ∀ L, (∃ P, Frames B L P ∧ o L = (system D.X).δ s.exactness 1 (c _ P)) ∧
      (o L = 0 ↔ Nonempty (D.Lift L))

/-- Difference coordinates for a principal homogeneous space on iso classes. -/
def Principal (D : Thickening.{u}) (c : ClassMap D.X) (d : D.Diff) : Prop :=
  ∀ L (A B : D.Lift L),
    (∀ P, d L A B = c D.ideal P ↔ Ratio A B P) ∧
    (d L A B = 0 ↔ Nonempty (A ⟶ B)) ∧
    (∀ C, d L A B + d L B C = d L A C) ∧
    Function.Surjective (d L A)

/-- Objects modulo isomorphisms preserving the chosen restriction identification. -/
abbrev LiftClasses (D : Thickening.{u}) (L : LineBundle D.X) :=
  Quotient (isIsomorphicSetoid (D.Lift L))

abbrev liftClass {L : LineBundle D.X} (A : D.Lift L) : D.LiftClasses L :=
  Quotient.mk (isIsomorphicSetoid (D.Lift L)) A

/-- The difference [B] − [A] for the action is the class of the marked ratio from A to B. -/
def ClassTorsor (D : Thickening.{u}) (o : D.Ob) (d : D.Diff) : Prop :=
  ∀ L, o L = 0 → ∃ t : AddTorsor (Coh D.ideal 1) (D.LiftClasses L),
    letI := t
    ∀ A B : D.Lift L, (liftClass B -ᵥ liftClass A : Coh D.ideal 1) = d L A B

def Scalars (D : Thickening.{u}) (e : D.Autos) : Prop :=
  ∀ L A a U (s : Γ(A.line.val,D.up U)),
    (e L A a).asIso.hom.val.hom.app (D.up U) s =
      (1 + D.val U (D.ideal.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op a.toAdd)) • s

def Natural (m : Map E D) (o : D.Ob) (o' : E.Ob) (d : D.Diff) (d' : E.Diff)
    (e : D.Autos) (e' : E.Autos) : Prop :=
  ∃ (p : Pull m.f) (a : D.ideal ⟶ (direct m.f).obj E.ideal),
    (∀ U x, E.val _ (a.hom.app (op U) x) =
      m.g.appLE _ _ (inverseOpen m U) (D.val U x)) ∧
    ∀ (L : LineBundle D.X) (K : LineBundle E.X) (l : (modulePullback m.f).obj L.val ≅ K.val),
      p.map 2 _ _ a (o L) = o' K ∧
      (∀ A : D.Lift L, ∃ B b, Pulled m l A B b) ∧
      ∀ A B b, Pulled m l A B b →
        (∀ C F k, Pulled m l C F k → p.map 1 _ _ a (d L A C) = d' K B F) ∧
        ∀ x, (modulePullback m.g).map (e L A x).asIso.hom.val.hom ≫ b.hom =
          b.hom ≫ (e' K B (Multiplicative.ofAdd (a.hom.app (op ⊤) x.toAdd))).asIso.hom.val.hom
end Thickening
end GeoVolumeTwo.LineLifting

namespace Specs.GeoVolumeTwo.MOD06
open _root_.GeoVolumeTwo.LineLifting

def lifting : Prop :=
  ∃ (c : ∀ X : Scheme.{u}, ClassMap X) (o : ∀ D : Thickening.{u}, D.Ob)
    (d : ∀ D : Thickening.{u}, D.Diff) (e : ∀ D : Thickening.{u}, D.Autos),
    (∀ X, Classifies (c X) ∧ Normalized (c X)) ∧
    (∀ D : Thickening.{u}, D.Obstruction (c D.X) (o D)) ∧
    (∀ D : Thickening.{u}, D.Principal (c D.X) (d D)) ∧
    (∀ D : Thickening.{u}, D.ClassTorsor (o D) (d D)) ∧
    (∀ D : Thickening.{u}, D.Scalars (e D)) ∧
    ∀ D E (m : Thickening.Map E D),
      Thickening.Natural m (o D) (o E) (d D) (d E) (e D) (e E)
end Specs.GeoVolumeTwo.MOD06
