import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower

/-!
# Relative differentials and exterior powers

The base ring on the source is the inverse image of the target structure sheaf.
The sectionwise Kähler modules form a presheaf whose sheafification carries
the universal relative derivation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open PresheafOfModulesOfCommRing (Derivation')
open PresheafOfModulesOfCommRing.DifferentialsConstruction

namespace Specs.SchemeFoundations.RelativeDifferentialSheaf

universe u

variable {X S : Scheme.{u}}

/-- The underlying ring presheaf of the inverse image of the structure sheaf. -/
def inverseImageStructurePresheaf (f : X ⟶ S) : X.carrier.Presheaf CommRingCat.{u} :=
  ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).obj

/-- The structure map from the inverse image ring presheaf to the source structure presheaf. -/
def relativeStructureMap (f : X ⟶ S) : inverseImageStructurePresheaf f ⟶ X.presheaf :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv
    S.sheaf X.sheaf).symm (show S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj
      X.sheaf from ⟨f.c⟩) |>.hom

/-- Sectionwise Kähler differentials with restriction induced by restriction of rings. -/
def relativeDifferentialsPresheaf (f : X ⟶ S) : X.PresheafOfModules :=
  relativeDifferentials' (relativeStructureMap f)

/-- Module sheafification for the structure sheaf of a scheme. -/
abbrev sheafifyModules (X : Scheme.{u}) :
    X.PresheafOfModules ⥤ SheafOfModules.{u} X.ringCatSheaf :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

/-- The sheaf of relative Kähler differentials. -/
def relativeDifferentials (f : X ⟶ S) : X.Modules :=
  (sheafifyModules X).obj (relativeDifferentialsPresheaf f)

/-- The derivation into the sheaf of differentials, induced by the sectionwise derivations. -/
def relativeDifferential (f : X ⟶ S) :
    Derivation' (relativeDifferentials f).val (relativeStructureMap f) :=
  (derivation' (relativeStructureMap f)).postcomp
    (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
      (𝟙 ((sheafifyModules X).obj (relativeDifferentialsPresheaf f))))

/-- Universal property of the derivation into the sheaf of relative differentials. -/
def RelativeDifferentialIsUniversal : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
    (D : Derivation' M.val (relativeStructureMap f)),
    ∃! g : relativeDifferentials f ⟶ M,
      (relativeDifferential f).postcomp (show (relativeDifferentials f).val ⟶ M.val from g.val) = D

section ExteriorPower

variable {R T : CommRingCat.{u}} (φ : R ⟶ T) {M : ModuleCat.{u} R} {N : ModuleCat.{u} T}

/-- The map on exterior powers of a semilinear map, viewed as linear into a
module with restricted scalars. -/
def exteriorPowerMap (n : ℕ) (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N) :
    M.exteriorPower n ⟶ (ModuleCat.restrictScalars φ.hom).obj (N.exteriorPower n) :=
  let h : M → N := fun x ↦ g x
  ModuleCat.exteriorPower.desc
    { toFun := fun v ↦ exteriorPower.ιMulti T n (h ∘ v)
      map_update_add' := by
        classical
        intro _ v i a b
        change exteriorPower.ιMulti T n (h ∘ Function.update v i (a + b)) =
          exteriorPower.ιMulti T n (h ∘ Function.update v i a) +
          exteriorPower.ιMulti T n (h ∘ Function.update v i b)
        have hh : h (a + b) = h a + h b := g.hom.map_add a b
        simp only [Function.comp_update, hh, AlternatingMap.map_update_add]
      map_update_smul' := by
        classical
        intro _ v i r a
        change exteriorPower.ιMulti T n (h ∘ Function.update v i (r • a)) =
          φ r • exteriorPower.ιMulti T n (h ∘ Function.update v i a)
        have hh : h (r • a) = φ r • h a := g.hom.map_smul r a
        simp only [Function.comp_update, hh, AlternatingMap.map_update_smul]
      map_eq_zero_of_eq' := by
        intro v i j h hij
        exact (exteriorPower.ιMulti T n).map_eq_zero_of_eq (g ∘ v)
          (congrArg g h) hij }

@[simp]
lemma exteriorPowerMap_apply_mk (n : ℕ) (g : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
    (v : Fin n → M) :
    exteriorPowerMap φ n g (ModuleCat.exteriorPower.mk v) = ModuleCat.exteriorPower.mk (M := N) (g ∘ v) :=
  ModuleCat.exteriorPower.desc_mk _ _

end ExteriorPower

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The presheaf of sectionwise exterior powers with restrictions on wedges. -/
def exteriorPowerPresheaf {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (P : PresheafOfModulesOfCommRing.{u} R) (n : ℕ) : PresheafOfModulesOfCommRing.{u} R :=
  PresheafOfModulesOfCommRing.mk (R := R)
    (fun U ↦ (PresheafOfModulesOfCommRing.obj P U).exteriorPower n)
    (fun i ↦ exteriorPowerMap (R.map i) n (P.map i))
    (by
      intro U
      refine ModuleCat.exteriorPower.hom_ext
        (M := PresheafOfModulesOfCommRing.obj P U)
        (N := (ModuleCat.restrictScalars (R.map (𝟙 U)).hom).obj
          ((PresheafOfModulesOfCommRing.obj P U).exteriorPower n)) ?_
      apply ModuleCat.AlternatingMap.ext
      intro v
      change exteriorPowerMap (R.map (𝟙 U)) n (P.map (𝟙 U))
        (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj P U) v) =
        ((ModuleCat.restrictScalarsId' (R.map (𝟙 U)).hom
          (congrArg CommRingCat.Hom.hom (R.map_id U))).inv.app _)
          (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj P U) v)
      rw [exteriorPowerMap_apply_mk (N := PresheafOfModulesOfCommRing.obj P U)]
      have hv : (fun k ↦ P.map (𝟙 U) (v k)) = v := by
        funext k
        simp
      exact congrArg (fun w ↦ ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj P U) w) hv)
    (by
      intro U V W i j
      refine ModuleCat.exteriorPower.hom_ext
        (M := PresheafOfModulesOfCommRing.obj P U)
        (N := (ModuleCat.restrictScalars (R.map (i ≫ j)).hom).obj
          ((PresheafOfModulesOfCommRing.obj P W).exteriorPower n)) ?_
      apply ModuleCat.AlternatingMap.ext
      intro v
      simp only [ModuleCat.AlternatingMap.postcomp_apply, exteriorPowerMap_apply_mk,
        ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply]
      change exteriorPower.ιMulti (R.obj W) n (fun k ↦ P.map (i ≫ j) (v k)) =
        exteriorPower.ιMulti (R.obj W) n (fun k ↦ P.map j (P.map i (v k)))
      exact congrArg (exteriorPower.ιMulti (R.obj W) n)
        (funext (fun k ↦ P.map_comp_apply i j (v k))))

/-- The exterior power of a sheaf of modules, formed by module sheafification. -/
def exteriorPower (M : X.Modules) (n : ℕ) : X.Modules :=
  (sheafifyModules X).obj (exteriorPowerPresheaf (R := X.presheaf) M.val n)

/-- Differential forms of degree n, including n = 0. -/
def relativeDifferentialForms (f : X ⟶ S) (n : ℕ) : X.Modules :=
  exteriorPower (relativeDifferentials f) n

/-- The image of a wedge of sections under the sheafification unit. -/
def exteriorProduct (M : X.Modules) (n : ℕ) (U : X.Opens)
    (v : Fin n → M.val.obj (Opposite.op U)) : (exteriorPower M n).val.obj (Opposite.op U) :=
  let unit := PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
    (𝟙 ((sheafifyModules X).obj (exteriorPowerPresheaf (R := X.presheaf) M.val n)))
  unit.app (Opposite.op U) (ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (Opposite.op U)) v)

/-- A frame on an open is a sectionwise basis on its subopens, compatible with restriction. -/
structure LocalFrame (M : X.Modules) (U : X.Opens) (n : ℕ) where
  basis (V : Over U) : Module.Basis (Fin n) (X.presheaf.obj (Opposite.op V.left))
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (Opposite.op V.left))
  map_basis {V W : Over U} (i : V ⟶ W) (k : Fin n) :
    M.val.map i.left.op (basis W k) = basis V k

/-- Local freeness of constant rank, expressed by frames on an open cover. -/
def IsLocallyFreeOfRank (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (LocalFrame M U n)

/-- On every open that admits a rank-`n` frame, its ordered wedge gives a frame
of the determinant. This includes the empty wedge in rank zero. -/
def ExteriorPowerHasDeterminantFrame : Prop :=
  ∀ {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (n : ℕ) (b : LocalFrame M U n),
    ∃ c : LocalFrame (exteriorPower M n) U 1, ∀ V : Over U,
      c.basis V 0 = exteriorProduct M n V.left (b.basis V)

def RelativeDifferentialsType := ∀ {X S : Scheme.{u}} (_ : X ⟶ S), X.Modules

def RelativeDifferentialType :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    Derivation' (relativeDifferentials f).val (relativeStructureMap f)

def ExteriorPowerType := ∀ {X : Scheme.{u}} (_ : X.Modules) (_ : ℕ), X.Modules

def RelativeDifferentialFormsType := ∀ {X S : Scheme.{u}} (_ : X ⟶ S) (_ : ℕ), X.Modules

end Specs.SchemeFoundations.RelativeDifferentialSheaf
