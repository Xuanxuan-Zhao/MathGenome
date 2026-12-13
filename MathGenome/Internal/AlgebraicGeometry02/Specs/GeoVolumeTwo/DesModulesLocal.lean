import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesSites
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.QCoh

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u t v w z
noncomputable section
namespace GeoVolumeTwo.DesModulesLocal

abbrev modules := Scheme.Modules.pseudofunctor.{u}.comp Bicategory.Adj.forget₁

variable {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{w,z}}
  {ι : Type t} {S Y : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ S}

/-- Compare a local object with the given datum on every common test. -/
structure Comparison (D : F.DescentData f) (g : Y ⟶ S) (M : F.obj (.mk (op Y))) where
  e ⦃Z : Scheme.{u}⦄ (a : Z ⟶ Y) ⦃i : ι⦄ (b : Z ⟶ T i) (h : b ≫ f i = a ≫ g) :
    (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj (D.obj i)
  nat ⦃Z W : Scheme.{u}⦄ (a : Z ⟶ Y) ⦃i : ι⦄ (b : Z ⟶ T i) (h : b ≫ f i = a ≫ g)
    (k : W ⟶ Z) (a' : W ⟶ Y) (b' : W ⟶ T i) (ha : k ≫ a = a') (hb : k ≫ b = b') :
    pullHom (e a b h).hom k a' b' ha hb = (e a' b' (by rw [← ha, ← hb]; simp [h])).hom
  compat ⦃Z : Scheme.{u}⦄ (a : Z ⟶ Y) ⦃i j : ι⦄ (b : Z ⟶ T i) (c : Z ⟶ T j)
    (h : b ≫ f i = a ≫ g) (l : c ≫ f j = a ≫ g) :
    (e a b h).hom ≫ D.hom (a ≫ g) b c h l = (e a c l).hom

def PullQC : Prop := ∀ {X Y : Scheme.{u}} (a : Y ⟶ X) {M : X.Modules},
  IsQuasicoherent M → IsQuasicoherent ((modulePullback a).obj M)

def HomQC : Prop := ∀ {ι : Type t} {S : Scheme.{u}} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ S),
  Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S →
  ∀ {M N : S.Modules}, IsQuasicoherent M → IsQuasicoherent N →
    Function.Bijective (fun a : M ⟶ N => (modules.toDescentData f).map a)

def Solution (D : modules.DescentData f) (g : Y ⟶ S) : Prop :=
  ∃ M : Y.Modules, IsQuasicoherent M ∧ Nonempty (Comparison D g M)

def Effective (f : ∀ i, T i ⟶ S) : Prop :=
  ∀ E : modules.DescentData f, (∀ i, IsQuasicoherent (X := T i) (E.obj i)) →
    ∃ L : S.Modules, IsQuasicoherent L ∧ Nonempty ((modules.toDescentData f).obj L ≅ E)

end GeoVolumeTwo.DesModulesLocal

namespace Specs.GeoVolumeTwo.DesModulesLocal
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.DesModulesLocal

def solvesType := ∀ {ι : Type t} {S Y : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ S},
  modules.DescentData f → (Y ⟶ S) → Prop

def factor : Prop := PullQC.{u} →
  ∀ {ι : Type t} {S Y : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ S}
    (D : modules.DescentData f), (∀ i, IsQuasicoherent (X := T i) (D.obj i)) →
    ∀ (g : Y ⟶ S) (i : ι) (a : Y ⟶ T i), a ≫ f i = g → Solution D g

def glue : Prop := PullQC.{u} → HomQC.{u,t} → HomQC.{u,v} →
  ∀ {ι : Type t} {S Y : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ S},
    Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S →
    ∀ D : modules.DescentData f, (∀ i, IsQuasicoherent (X := T i) (D.obj i)) →
    ∀ (g : Y ⟶ S) {κ : Type v} {U : κ → Scheme.{u}} (p : ∀ j, U j ⟶ Y),
    Presieve.ofArrows U p ∈ Descent.fpqcPrecoverage Y → Effective p →
    (∀ j, Solution D (p j ≫ g)) → Solution D g

def finish : Prop :=
  ∀ {ι : Type t} {S : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ S}
    (D : modules.DescentData f), Solution D (𝟙 S) →
    ∃ M : S.Modules, IsQuasicoherent M ∧ Nonempty ((modules.toDescentData f).obj M ≅ D)

end Specs.GeoVolumeTwo.DesModulesLocal
