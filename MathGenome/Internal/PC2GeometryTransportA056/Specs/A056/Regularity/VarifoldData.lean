import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace A056

variable {N m : ℕ} {U W : Set (E N)}

abbrev GrassmannBundle (U : Set (E N)) (m : ℕ) := U × G N m

/-- Chapter 7 uses positive m. The same space includes chapter 9 factors. -/
abbrev Varifold (U : Set (E N)) (m : ℕ) :=
  {V : Measure (GrassmannBundle U m) // IsOpen U ∧ m ≤ N ∧ IsRadon V}

def Varifold.weight (V : Varifold U m) : Measure U := V.val.map Prod.fst

def Varifold.M (V : Varifold U m) : Set U := V.weight.support

def Varifold.WeaklyConverges {ι : Type*} (l : Filter ι) (v : ι → Varifold U m)
    (V : Varifold U m) : Prop := VaguelyConverges l (fun i => (v i).val) V.val

/-- Ambient representatives, with no requirements outside the indicated opens. -/
abbrev C1Diffeomorphism (U W : Set (E N)) :=
  {p : (E N → E N) × (E N → E N) //
    IsOpen U ∧ IsOpen W ∧ Set.MapsTo p.1 U W ∧ Set.MapsTo p.2 W U ∧
    Set.InvOn p.2 p.1 U W ∧ ContDiffOn ℝ 1 p.1 U ∧ ContDiffOn ℝ 1 p.2 W}

/-- Totalized by S only for maps dropping rank on S. -/
def planeImage (A : E N →L[ℝ] E N) (S : G N m) : G N m :=
  let T := (planeSubspace S).map A.toLinearMap
  if h : Module.finrank ℝ T = m then
    ⟨T.starProjection, isStarProjection_starProjection, by rw [T.range_starProjection, h]⟩
  else S

def planeJacobian (A : E N →L[ℝ] E N) (S : G N m) : ℝ :=
  columnJacobian (A.comp (planeSubspace S).subtypeL)

def bundleMap (F : C1Diffeomorphism U W) (z : GrassmannBundle U m) :
    GrassmannBundle W m :=
  (⟨F.val.1 z.1, F.property.2.2.1 z.1.property⟩,
    planeImage (fderiv ℝ F.val.1 z.1) z.2)

/-- Underlying measure of the pushforward. Radon regularity belongs to GrassmannPush. -/
def Varifold.push (V : Varifold U m) (F : C1Diffeomorphism U W) :
    Measure (GrassmannBundle W m) :=
  (V.val.withDensity (fun z =>
    ENNReal.ofReal (planeJacobian (fderiv ℝ F.val.1 z.1) z.2))).map (bundleMap F)

/-- Underlying measure of v(a + S, 1) in the open domain U. -/
def unitPlaneVarifold (U : Set (E N)) (a : E N) (S : G N m) :
    Measure (GrassmannBundle U m) :=
  (((H (X := E N) m).restrict {x | x - a ∈ planeSubspace S}).comap
    (Subtype.val : U → E N)).map (fun x => (x, S))

def zeroPlane (N : ℕ) : G N 0 :=
  ⟨(⊥ : Submodule ℝ (E N)).starProjection, isStarProjection_starProjection,
    by rw [Submodule.range_starProjection]; simp⟩

namespace VarifoldDataSpec
def GrassmannBundleType := ∀ {N : ℕ}, Set (E N) → ℕ → Type
def GrassmannBundleValue : GrassmannBundleType := @A056.GrassmannBundle

def VarifoldType := ∀ {N : ℕ}, Set (E N) → ℕ → Type
def VarifoldValue : VarifoldType := @A056.Varifold

def weightType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Measure U
def weightValue : weightType := @A056.Varifold.weight

def MType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Set U
def MValue : MType := @A056.Varifold.M

def WeaklyConvergesType := ∀ {N m : ℕ} {U : Set (E N)} {ι : Type*}, Filter ι → (ι → Varifold U m) → Varifold U m → Prop
def WeaklyConvergesValue : WeaklyConvergesType := @A056.Varifold.WeaklyConverges

def C1DiffeomorphismType := ∀ {N : ℕ}, Set (E N) → Set (E N) → Type
def C1DiffeomorphismValue : C1DiffeomorphismType := @A056.C1Diffeomorphism

def planeImageType := ∀ {N m : ℕ}, (E N →L[ℝ] E N) → G N m → G N m
def planeImageValue : planeImageType := @A056.planeImage

def planeJacobianType := ∀ {N m : ℕ}, (E N →L[ℝ] E N) → G N m → ℝ
def planeJacobianValue : planeJacobianType := @A056.planeJacobian

def bundleMapType := ∀ {N m : ℕ} {U W : Set (E N)}, C1Diffeomorphism U W → GrassmannBundle U m → GrassmannBundle W m
def bundleMapValue : bundleMapType := @A056.bundleMap

def pushType := ∀ {N m : ℕ} {U W : Set (E N)}, Varifold U m → C1Diffeomorphism U W → Measure (GrassmannBundle W m)
def pushValue : pushType := @A056.Varifold.push

def unitPlaneVarifoldType := ∀ {N m : ℕ} (U : Set (E N)), E N → G N m → Measure (GrassmannBundle U m)
def unitPlaneVarifoldValue : unitPlaneVarifoldType := @A056.unitPlaneVarifold

def zeroPlaneType := ∀ N : ℕ, G N 0
def zeroPlaneValue : zeroPlaneType := @A056.zeroPlane

end VarifoldDataSpec
end A056
