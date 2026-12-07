import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomCochains
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction

open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.DerivedSheafHomCochains (InternalMaps)

noncomputable section

abbrev push {Z P : Scheme.{u}} (i : Z ⟶ P) := Scheme.Modules.pushforward i

/-- Annihilation by the defining ideal is tested on every subopen. -/
def Annihilated {Z P : Scheme.{u}} (i : Z ⟶ P) {N : P.Modules} {U : P.Opens}
    (s : Γ(N, U)) : Prop :=
  ∀ (V : P.Opens) (j : V ⟶ U) (a : RingHom.ker (i.app V).hom),
    a.val • N.presheaf.map j.op s = 0

/-- The unshifted annihilator adjunction on all sheaves of modules. -/
structure ClosedAdjunction {Z P : Scheme.{u}} (i : Z ⟶ P) where
  right : P.Modules ⥤ Z.Modules
  adj : push i ⊣ right
  exactPush : PreservesFiniteColimits (push i)
  additiveRight : right.Additive
  counitInjective (N : P.Modules) (U : P.Opens) :
    Function.Injective ((adj.counit.app N).app U)
  counitImage (N : P.Modules) (U : P.Opens) (s : Γ(N, U)) :
    s ∈ Set.range ((adj.counit.app N).app U) ↔ Annihilated i s

/-- The sectionwise internal Hom isomorphism takes the adjunct by factoring
through the counit on every subopen. -/
structure ClosedHom {Z P : Scheme.{u}} {i : Z ⟶ P} (A : ClosedAdjunction i)
    (H : InternalMaps.{u}) where
  iso (M : Z.Modules) (N : P.Modules) :
    internalHom ((push i).obj M) N ≅ (push i).obj (internalHom M (A.right.obj N))
  onSections (M : Z.Modules) (N : P.Modules) (U : P.Opens)
      (v : HomOn ((push i).obj M) N U) :
    ∃ w : HomOn M (A.right.obj N) (i ⁻¹ᵁ U),
      (iso M N).hom.app U
          ((homToSheaf ((push i).obj M) N).app (op U) v) =
        (homToSheaf M (A.right.obj N)).app (op (i ⁻¹ᵁ U)) w ∧
      ∀ (V : Over U) (t : Γ(M, i ⁻¹ᵁ V.left)),
        (A.adj.counit.app N).app V.left
          (w.val.apply (Over.mk ((Opens.map i.base).map V.hom)) t) = v.val.apply V t
  naturality {M M' : Z.Modules} {N N' : P.Modules} (f : M' ⟶ M) (g : N ⟶ N') :
    H.map ((push i).map f) g ≫ (iso M' N').hom =
      (iso M N).hom ≫ (push i).map (H.map f (A.right.map g))
  unitIso (N : P.Modules) : internalHom ((push i).obj (unit Z)) N ≅
    (push i).obj (A.right.obj N)
  unitIso_counit (N : P.Modules) (U : P.Opens)
      (v : HomOn ((push i).obj (unit Z)) N U) :
    ((unitIso N).hom ≫ A.adj.counit.app N).app U
      ((homToSheaf _ _).app (op U) v) =
        v.val.apply (Over.mk (𝟙 U)) (1 : Γ(Z, i ⁻¹ᵁ U))

/-- Evaluation of a local map from the closed structure sheaf on its unit. -/
abbrev valueAtOne {Z P : Scheme.{u}} {i : Z ⟶ P} {N : P.Modules} {U : P.Opens}
    (v : HomOn ((push i).obj (unit Z)) N U) : Γ(N, U) :=
  v.val.apply (Over.mk (𝟙 U)) (1 : Γ(Z, i ⁻¹ᵁ U))

/-- Sectionwise identification of the annihilator, before descent to the source. -/
def evaluationType : Prop :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i]
    (N : P.Modules) (U : P.Opens),
    Function.Injective (valueAtOne (i := i) (N := N) (U := U)) ∧
      ∀ s : Γ(N, U), s ∈ Set.range (valueAtOne (i := i)) ↔ Annihilated i s

def closedAdjunctionType : Prop :=
  ∀ {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i],
    Nonempty (ClosedAdjunction i)

def sheafHomType : Prop :=
  ∀ {Z P : Scheme.{u}} {i : Z ⟶ P} [IsClosedImmersion i]
    (A : ClosedAdjunction i) (H : InternalMaps.{u}), Nonempty (ClosedHom A H)


end

end Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
