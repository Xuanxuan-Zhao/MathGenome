import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandlePlaneStrip

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff
variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u : ℝ}

abbrev Core (d : U → ℝ) (u : ℝ) := {x | d x ≤ u}

/-- The ambient domain for solving the two coordinate equations. -/
def middleImage (f : U → B) (d : U → ℝ) (u : ℝ) : Set Plane :=
  (Subtype.val ∘ f) '' {x : U | d x < u}

/-- A coordinate change sending the rectangle to an infinite vertical strip. -/
structure BandChart (U : Set Plane) (d : U → ℝ) (v : ℝ) where
  toBand : Plane → Plane
  fromBand : Plane → Plane
  to_smooth : ContDiffOn ℝ ∞ toBand U
  from_smooth : ContDiff ℝ ∞ fromBand
  width : ∀ x : U, |(toBand x.val).1| = d x
  left : ∀ x : U, fromBand (toBand x.val) = x.val
  right : ∀ y, toBand (fromBand y) = y
  inside : ∀ y, |y.1| < v → fromBand y ∈ U

variable {v : ℝ}

/-- A smooth map into the band with proper height and the prescribed collars.
Its derivative can still be singular in the middle. -/
structure BandMap (f : U → B) (C : BandChart U d v) (u : ℝ) where
  map : Plane → Plane
  smooth : ContDiffOn ℝ ∞ map (range (Subtype.val ∘ f))
  fixed : ∀ x : U, d x = u → ∀ᶠ y in 𝓝 x, map (f y).val = C.toBand y.val
  inside : ∀ x : U, d x < u → |(map (f x).val).1| < u
  proper : IsProperMap (fun x : Core d u => (map (f x.val).val).2)

def RegularOn (F : Plane → Plane) (V : Set Plane) : Prop :=
  ∀ y ∈ V, ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt F (L : Plane →L[ℝ] Plane) y

namespace BandMap
variable {C : BandChart U d v} (A : BandMap f C u)

def level (y : Plane) := (A.map y).2

def critical : Set (Core d u) :=
  {x | fderiv ℝ A.level (f x.val).val = 0}

def horizontal (y : Plane) := (A.map y).1

def imageCore (f : U → B) (d : U → ℝ) (u : ℝ) : Set Plane :=
  (Subtype.val ∘ f) '' {x | d x ≤ u}

def sides (f : U → B) (d : U → ℝ) (u : ℝ) : Set Plane :=
  (Subtype.val ∘ f) '' {x | d x = u}

end BandMap

namespace Tilt
def MorseOn (g : Plane → ℝ) (Ω : Set Plane) : Prop :=
  ∀ x ∈ Ω, fderiv ℝ g x = 0 → Function.Injective (fderiv ℝ (fderiv ℝ g) x)

def Distinct (g : Plane → ℝ) (Ω : Set Plane) : Prop :=
  ∀ x ∈ Ω, fderiv ℝ g x = 0 → ∀ y ∈ Ω, fderiv ℝ g y = 0 → g x = g y → x = y

end Tilt

/-- The outstanding problem is to eliminate interior critical points
and supply a complementary coordinate with the prescribed germs. -/
def MorseStraightening : Prop :=
  ∀ (l r a b : ℝ), l < r → a < b →
    let U : Set Plane := Ioo l r ×ˢ Ioo a b
    ∀ (B : Set Plane) (f : U → B), IsEmbedding f →
    ∀ (p : Plane → ℝ) (c v w u : ℝ), 0 < w → w < u → u < v →
      ((p = Prod.fst ∧ l = c - v ∧ r = c + v) ∨
       (p = Prod.snd ∧ a = c - v ∧ b = c + v)) →
      let d := fun x : U => |p x.val - c|
      (∀ x : U, w ≤ d x → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
      ∀ (C : BandChart U d v) (A : BandMap f C u),
      Tilt.MorseOn A.level (range (Subtype.val ∘ f)) →
      Tilt.Distinct A.level (range (Subtype.val ∘ f)) →
      (∀ x : U, u ≤ d x → A.map (f x).val = C.toBand x.val) →
      ∃ D : BandMap f C u, RegularOn D.map (middleImage f d u)

open JointTopology.CollarComparison
namespace Transport
def tangent (h : Plane → ℝ) (x : Plane) : Plane :=
  (-(fderiv ℝ h x (0,1)), fderiv ℝ h x (1,0))

def coeff (h r : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ r x (tangent h x)

def fiber (h : Plane → ℝ) (Z : Set Plane) (c : ℝ) := Z ∩ h ⁻¹' {c}

/-- A complementary coordinate, with its boundary conditions imposed on
ambient germs. -/
structure Good (h r : Plane → ℝ) (S : Set Plane) (u : ℝ)
    (g : Plane → ℝ) (x : Plane) : Prop where
  smooth : Nice g x
  rank : coeff h g x ≠ 0
  fixed : x ∈ S → g =ᶠ[𝓝 x] r
  inside : x ∉ S → |g x| < u

end Transport

def reduce_to_morseSpec : Prop :=
  MorseStraightening → plane_strip_smoothingSpec

namespace BandMap
open Transport

def regular_of_fiberSpec : Prop :=
  ∀ {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
    {C : BandChart U d v} (A : BandMap f C u),
    IsOpen U → IsEmbedding f → Continuous d →
    (∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
    (∀ x : Core d u, x ∉ A.critical) →
    ∀ {g : Plane → ℝ}, (∀ x ∈ fiber A.level (imageCore f d u) 0,
      Transport.Good A.level A.horizontal (sides f d u) u g x) →
    ∃ D : BandMap f C u, RegularOn D.map (middleImage f d u)

end BandMap
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
