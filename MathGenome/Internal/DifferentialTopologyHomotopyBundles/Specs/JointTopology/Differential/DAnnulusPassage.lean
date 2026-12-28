import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBPantsSmooth
import Mathlib.Dynamics.Flow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace JointTopology.Bands.Annulus.Planar
open Set Topology HandleData
universe u

abbrev Action := _root_.Flow ℝ ℂ

/-- A short compact transverse arc through each point, with the
saturation for bounded times containing a neighborhood of that point. -/
def Boxes (F : Action) : Prop :=
  ∀ z, ∃ (S : Set ℂ) (a : ℝ), 0 < a ∧ IsCompact S ∧ IsPathConnected S ∧
    (∀ y ∈ S, ∀ t ∈ Ioo 0 a, F t y ∉ S) ∧
    {w | ∃ s : ℝ, |s| ≤ a ∧ F s w ∈ S} ∈ 𝓝 z

def Deck (F : Action) : Prop :=
  ∀ (n : ℤ) (t : ℝ) (z : ℂ), F t (z + ↑n) = F t z + ↑n

def Ends (F : Action) : Prop :=
  ∀ (z : ℂ) (t : ℝ), (z.im ≤ 1/16 ∧ z.im + t ≤ 1/16) ∨
    (15/16 ≤ z.im ∧ 15/16 ≤ z.im + t) → F t z = z + (t : ℂ) * Complex.I

def Bridge (F : Action) : Prop :=
  ∃ x P : ℝ, 0 < P ∧ (F P (x : ℂ)).im = 1

def Passes (F : Action) : Prop :=
  ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 →
    (∃ t : ℝ, 0 < t ∧ 1 < (F t z).im) ∧ (∃ t : ℝ, t < 0 ∧ (F t z).im < 0)

def Collared {T : Body.{u} 2} (f : (Sphere 2 × unitInterval) ≃ₜ T.X) : Prop :=
  ∀ p : Sphere 2 × unitInterval, p.2.val < 1/8 ∨ 7/8 < p.2.val →
    matchesAt (pair (ambient Subtype.val) (ambient Subtype.val)) (charts T.smooth) f p

def circlePoint (x : ℝ) : Sphere 2 :=
  ⟨Complex.orthonormalBasisOneI.repr (Circle.exp (2 * Real.pi * x) : ℂ), by
    rw [LinearIsometryEquiv.norm_map]
    exact Circle.norm_coe _⟩

def Tube {T : Body.{u} 2} (f : (Sphere 2 × unitInterval) ≃ₜ T.X) (F : Action) : Prop :=
  ∀ (d : ℕ) (s : Set (SmoothManifolds.ModelData.Euclidean d)) (g : s → ℝ × ℝ) (x : s),
    let q := fun y => F (g y).2 ((g y).1 : ℂ)
    ∀ h : ∀ y, (q y).im ∈ Icc (0 : ℝ) 1, ContinuousAt g x →
      (ambient id s g x ↔ charts T.smooth s
        (fun y => f (circlePoint (q y).re, ⟨(q y).im, h y⟩)) x)

def passageType : Prop :=
  ∀ F : Action, Boxes F → Deck F → Ends F → Bridge F → Passes F

end JointTopology.Bands.Annulus.Planar
