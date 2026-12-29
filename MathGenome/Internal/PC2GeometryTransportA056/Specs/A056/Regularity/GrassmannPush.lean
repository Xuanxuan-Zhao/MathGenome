import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VarifoldData

open MeasureTheory
open scoped ENNReal
namespace A056.GrassmannPushSpec

def weight_radon : Prop := ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m),
  IsRadon V.weight

def image_space : Prop := ∀ {N m : ℕ} (A : E N →L[ℝ] E N) (S : G N m),
  Function.Injective A → planeSubspace (planeImage A S) = (planeSubspace S).map A.toLinearMap

def joint : Prop := ∀ (N m : ℕ),
  Continuous (fun p : {A : E N →L[ℝ] E N // Function.Injective A} × G N m =>
    (planeImage p.1.val p.2, planeJacobian p.1.val p.2))

def chain : Prop := ∀ {N m : ℕ} (A B : E N →L[ℝ] E N) (S : G N m),
  Function.Injective A → Function.Injective B →
  planeImage (B.comp A) S = planeImage B (planeImage A S) ∧
  planeJacobian (B.comp A) S = planeJacobian B (planeImage A S) * planeJacobian A S

def bundle_continuous : Prop := ∀ {N m : ℕ} {U W : Set (E N)} (F : C1Diffeomorphism U W),
  Continuous (bundleMap (m := m) F) ∧
  Continuous (fun z : GrassmannBundle U m => planeJacobian (fderiv ℝ F.val.1 z.1) z.2)

def push_radon : Prop := ∀ {N m : ℕ} {U W : Set (E N)} (V : Varifold U m)
    (F : C1Diffeomorphism U W), IsRadon (V.push F)

def push_test : Prop := ∀ {N m : ℕ} {U W : Set (E N)} (V : Varifold U m)
    (F : C1Diffeomorphism U W) (φ : GrassmannBundle W m → ℝ≥0∞), Measurable φ →
  (∫⁻ y, φ y ∂V.push F) =
    ∫⁻ z, φ (bundleMap F z) * ENNReal.ofReal (planeJacobian (fderiv ℝ F.val.1 z.1) z.2) ∂V.val

def push_id : Prop := ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m)
    (I : C1Diffeomorphism U U), Set.EqOn I.val.1 id U → V.push I = V.val

def push_comp : Prop := ∀ {N m : ℕ} {U W Z : Set (E N)} (V : Varifold U m)
    (F : C1Diffeomorphism U W) (H : C1Diffeomorphism W Z),
    ∃ (P : Varifold W m) (K : C1Diffeomorphism U Z),
      P.val = V.push F ∧ K.val = (H.val.1 ∘ F.val.1, F.val.2 ∘ H.val.2) ∧
      P.push H = V.push K

end A056.GrassmannPushSpec
