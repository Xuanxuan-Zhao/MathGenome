import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGm
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveModel
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

open AlgebraicGeometry CategoryTheory Limits Opposite
open Specs.SchemeFoundations.IntegralSchemeNormalization
universe u
noncomputable section
namespace GeoVolumeTwo.Etale.Divisor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : Scheme.{u}} (d : rootsDescent.{u}) (c : continuousChange.{u})

abbrev Closed (X : Scheme.{u}) := {x : X // IsClosed ({x} : Set X)}

abbrev Z (T : Scheme.{u}) :=
  (constantAb T).obj (AddCommGrpCat.of (integerCoefficients T))

abbrev summand (x : Closed X) : AbSheaf X :=
  (direct AddCommGrpCat c (X.fromSpecResidueField x.val)).obj (Z _)

local instance coproducts (T : Scheme.{u}) : HasCoproducts.{u} (AbSheaf T) := by
  intro J
  haveI : HasColimitsOfShape (Discrete J) AddCommGrpCat.{u} := inferInstance
  haveI : HasWeakSheafify T.smallEtaleTopology AddCommGrpCat.{u} := inferInstance
  exact Sheaf.instHasColimitsOfShape

abbrev divisors (X : Scheme.{u}) : AbSheaf X := ∐ (summand c (X := X))

def projection (x : Closed X) : divisors c X ⟶ summand c x := by
  classical
  exact Sigma.desc fun y => if h : y = x then eqToHom (congrArg (summand c) h) else 0

def integerSection {T : Scheme.{u}} (U : T.Etale) (n : ℤ) :
    (Z T).obj.obj (op U) :=
  (toSheafify T.smallEtaleTopology
    ((Functor.const T.Etaleᵒᵖ).obj (AddCommGrpCat.of (integerCoefficients T)))).app
      (op U) (ULift.up n)

variable [IsIntegral X]
abbrev rational (X : Scheme.{u}) [IsIntegral X] : AbSheaf X :=
  (direct AddCommGrpCat c (genericPointMorphism X)).obj (Gm d _)

abbrev inclusion (X : Scheme.{u}) [IsIntegral X] : Gm d X ⟶ rational d c X :=
  rootsDirect d c (genericPointMorphism X) 0

/-- Evaluate at each point of the fibre, using the residue field as test object. -/
def IsOrder (q : rational d c X ⟶ divisors c X) : Prop :=
  ∀ (U : X.Etale) [IsIntegral U.left] [IsLocallyNoetherian U.left]
    (a : Roots 0 (pullback U.hom (genericPointMorphism X)))
    (g : Spec U.left.functionField ⟶ pullback U.hom (genericPointMorphism X)),
    g ≫ pullback.fst _ _ = genericPointMorphism U.left →
    ∀ (x : Closed X) (V : (Spec (X.residueField x.val)).Etale)
      (r : V ⟶ (change (X.fromSpecResidueField x.val)).obj U)
      (y : U.left), Set.range (r.left ≫ pullback.fst U.hom (X.fromSpecResidueField x.val)) = {y} →
    (Z _).obj.map r.op (((q ≫ projection c x).hom.app (op U)) a) =
      integerSection V (Scheme.ord ((Scheme.ΓSpecIso U.left.functionField).hom
        (resRoot 0 g a).toMul.val.val) y)

end GeoVolumeTwo.Etale.Divisor

namespace Specs.GeoVolumeTwo.EtaDivisor
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Etale _root_.GeoVolumeTwo.Etale.Divisor
def sequence : Prop :=
  ∀ (d : rootsDescent.{u}) (c : continuousChange.{u}) {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (h : IsIntegralCurve p) [Smooth p],
    letI := h.1
    ∃ (q : rational d c X ⟶ divisors c X) (w : inclusion d c X ≫ q = 0),
      IsOrder d c q ∧ (ShortComplex.mk _ _ w).ShortExact
end Specs.GeoVolumeTwo.EtaDivisor
