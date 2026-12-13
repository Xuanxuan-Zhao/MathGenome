import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations.LineBundleSpecs SchemeFoundations.DivisorSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.LineMaps

def operations : Prop :=
  UnitIsLineBundle.{u} ∧ TensorIsLineBundle.{u} ∧ DualIsLineBundle.{u} ∧
  PowerIsLineBundle.{u} ∧ PullbackIsLineBundle.{u} ∧ TensorLaws.{u} ∧
  DualEvaluation.{u} ∧ PullbackUnit.{u} ∧ LinePullbackTensor.{u} ∧
  PicGroup.{u} ∧ PicFunctorial.{u} ∧ GenerationCover.{u} ∧ NonvanishingFiber.{u}

def powers : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle Y) (n : ℤ),
    Nonempty ((Scheme.Modules.pullback f).obj (intPower L.val n) ≅
      intPower ((Scheme.Modules.pullback f).obj L.val) n) ∧
    Nonempty ((Scheme.Modules.pullback f).obj (dual L.val) ≅
      dual ((Scheme.Modules.pullback f).obj L.val))

def projective : Prop :=
  SchemeFoundations.RelativeProjectiveSpace.StandardChartsStatement.{u} ∧
  UniversalTupleStatement.{u} ∧ PullbackStatement.{u} ∧ ChartMapStatement.{u} ∧
  RepresentabilityStatement.{u}

variable {X : Scheme.{u}}

/-- A section of Mᵛ in its linear functional presentation. -/
def asSection (M : X.Modules) (f : M ⟶ unit X) : Γ(dual M, ⊤) :=
  (homToSheaf M (unit X)).app (op ⊤)
    (show HomOn M (unit X) ⊤ from
      ⟨Functor.whiskerLeft (Over.forget (⊤ : X.Opens)).op f.mapPresheaf,
        fun _ a s => f.app_smul a s⟩)

def dualSections : Prop :=
  ∀ (X : Scheme.{u}) (L : LineBundle X),
    Nonempty (dual (dual L.val) ≅ L.val) ∧ Function.Bijective (asSection L.val)

/-- The section of the dual line is regular precisely when its evaluation
map is injective. The line M is the negative twist. -/
structure RegularSection (X : Scheme.{u}) where
  M : LineBundle X
  eval : M.val ⟶ unit X
  inj : ∀ U : X.Opens, Function.Injective (eval.app U)

def Defines (s : RegularSection X) (D : EffectiveCartier X) : Prop :=
  ∀ (U : X.affineOpens) (a : Γ(X, U.1)),
    a ∈ D.val.ideal U ↔ ∃ m : Γ(s.M.val, U.1), s.eval.app U.1 m = a

def cartier : Prop :=
  ∀ X : Scheme.{u},
    (∀ s : RegularSection X, ∃! D : EffectiveCartier X, Defines s D) ∧
    (∀ D : EffectiveCartier X, ∃ s : RegularSection X, Defines s D) ∧
    (∀ (s t : RegularSection X) (D E : EffectiveCartier X), Defines s D → Defines t E →
      (D = E ↔ ∃ e : s.M.val ≅ t.M.val, e.hom ≫ t.eval = s.eval))

end Specs.GeoVolumeTwo.LineMaps
