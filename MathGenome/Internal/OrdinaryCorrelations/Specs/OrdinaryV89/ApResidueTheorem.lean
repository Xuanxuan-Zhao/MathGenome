import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic

open Complex Filter Metric Set
open scoped Topology Interval

namespace OrdinaryV89.ApResidueTheoremSpec

/-- The analytic numerator obtained by clearing a finite power at a pole. -/
def cleared (f : ℂ → ℂ) (a : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  (z - a) ^ m * f z

noncomputable def poleBound (f : ℂ → ℂ) (a : ℂ) : ℕ := by
  classical
  exact if h : MeromorphicAt f a then Nat.find h else 0

/-- Taylor coefficients are indexed by the natural-number degree. -/
noncomputable def taylorCoefficient (F : ℂ → ℂ) (a : ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j F a / j.factorial

/-- The Taylor coefficient of the cleared numerator, indexed before dividing by the power. -/
noncomputable abbrev coefficient (f : ℂ → ℂ) (a : ℂ) (m j : ℕ) : ℂ :=
  taylorCoefficient (cleared f a m) a j

/-- The degree minus one coefficient associated with an analytic numerator. -/
noncomputable def residueOfClearing (F : ℂ → ℂ) (a : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else taylorCoefficient F a (m - 1)

noncomputable def residue (f : ℂ → ℂ) (a : ℂ) : ℂ :=
  let m := poleBound f a
  residueOfClearing (cleared f a m) a m

def laurentExpansion : Prop :=
  ∀ {f F : ℂ → ℂ} {a : ℂ} {m : ℕ}, AnalyticAt ℂ F a →
    cleared f a m =ᶠ[𝓝[≠] a] F →
    ∃ r > 0, ∀ z ∈ ball a r, z ≠ a →
      HasSum (fun j : ℕ ↦ taylorCoefficient F a j * (z - a) ^ ((j : ℤ) - m)) (f z)

/-- The residue is independent of the choice of clearing exponent and analytic extension. -/
def residue_eq_of_clearing : Prop :=
  ∀ {f F : ℂ → ℂ} {a : ℂ} {m : ℕ}, MeromorphicAt f a → AnalyticAt ℂ F a →
    cleared f a m =ᶠ[𝓝[≠] a] F → residue f a = residueOfClearing F a m

/-- The canonical clearing exponent gives the expansion whose degree minus one coefficient
is used in the contour formulae. -/
def laurentAtMeromorphicPoint : Prop :=
  ∀ {f : ℂ → ℂ} {a : ℂ}, MeromorphicAt f a →
    let m := poleBound f a
    ∃ r > 0, ∀ z ∈ ball a r, z ≠ a →
      HasSum (fun j : ℕ ↦ coefficient f a m j * (z - a) ^ ((j : ℤ) - m)) (f z)

/-- Axis-aligned closed rectangle and its interior, with lower left and upper right corners. -/
def closedRectangle (u v : ℂ) : Set ℂ := Icc u.re v.re ×ℂ Icc u.im v.im

def openRectangle (u v : ℂ) : Set ℂ := Ioo u.re v.re ×ℂ Ioo u.im v.im

/-- The counterclockwise contour integral, starting along the bottom edge. -/
noncomputable def rectangleIntegral (u v : ℂ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in u.re..v.re, f (x + u.im * I)) -
  (∫ x : ℝ in u.re..v.re, f (x + v.im * I)) +
  I * (∫ y : ℝ in u.im..v.im, f (v.re + y * I)) -
  I * (∫ y : ℝ in u.im..v.im, f (u.re + y * I))

/-- A complex affine map with nonzero multiplier preserves orientation and takes the
coordinate rectangle to an arbitrary translated and rotated rectangle. -/
def rectangleMap (b d z : ℂ) : ℂ := b + d * z

noncomputable def mappedRectangleIntegral (u v b d : ℂ) (f : ℂ → ℂ) : ℂ :=
  rectangleIntegral u v (fun z ↦ d * f (rectangleMap b d z))

def mappedRectangleAdmissible (U : Set ℂ) (f : ℂ → ℂ) (P : Finset ℂ)
    (u v b d : ℂ) : Prop :=
  d ≠ 0 ∧ IsOpen U ∧ MeromorphicOn f U ∧
    AnalyticOnNhd ℂ f (rectangleMap b d '' closedRectangle u v \ ↑P) ∧
    u.re < v.re ∧ u.im < v.im ∧ rectangleMap b d '' closedRectangle u v ⊆ U ∧
    (↑P : Set ℂ) ⊆ rectangleMap b d '' openRectangle u v

def mappedRectangleResidueFormula : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {P : Finset ℂ} {u v b d : ℂ},
    mappedRectangleAdmissible U f P u v b d →
    mappedRectangleIntegral u v b d f = (2 * (Real.pi : ℂ) * I) * ∑ a ∈ P, residue f a

def diskAdmissible (U : Set ℂ) (f : ℂ → ℂ) (P : Finset ℂ) (c : ℂ) (r : ℝ) : Prop :=
  IsOpen U ∧ MeromorphicOn f U ∧ AnalyticOnNhd ℂ f (closedBall c r \ ↑P) ∧
    0 < r ∧ closedBall c r ⊆ U ∧ (↑P : Set ℂ) ⊆ ball c r

def rectangleAdmissible (U : Set ℂ) (f : ℂ → ℂ) (P : Finset ℂ) (u v : ℂ) : Prop :=
  IsOpen U ∧ MeromorphicOn f U ∧ AnalyticOnNhd ℂ f (closedRectangle u v \ ↑P) ∧
    u.re < v.re ∧ u.im < v.im ∧ closedRectangle u v ⊆ U ∧
    (↑P : Set ℂ) ⊆ openRectangle u v

def diskResidueFormula : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {P : Finset ℂ} {c : ℂ} {r : ℝ},
    diskAdmissible U f P c r →
    (∮ z in C(c, r), f z) = (2 * (Real.pi : ℂ) * I) * ∑ a ∈ P, residue f a

def rectangleResidueFormula : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {P : Finset ℂ} {u v : ℂ},
    rectangleAdmissible U f P u v →
    rectangleIntegral u v f = (2 * (Real.pi : ℂ) * I) * ∑ a ∈ P, residue f a

/-- An exhausting sequence may have additional oriented boundary pieces.
The limit retains the limit of their total contribution. -/
def truncatedContourLimit : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot] {f : ℂ → ℂ}
    {P : ι → Finset ℂ} {J B : ι → ℂ} {j b s : ℂ},
    (∀ᶠ n in l, J n + B n = (2 * (Real.pi : ℂ) * I) * ∑ a ∈ P n, residue f a) →
    Tendsto J l (𝓝 j) → Tendsto B l (𝓝 b) →
    Tendsto (fun n ↦ ∑ a ∈ P n, residue f a) l (𝓝 s) →
    j = (2 * (Real.pi : ℂ) * I) * s - b

def truncatedDiskLimit : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot] {f : ℂ → ℂ} {U : ι → Set ℂ}
    {P : ι → Finset ℂ} {c : ι → ℂ} {r : ι → ℝ} {J B : ι → ℂ} {j b s : ℂ},
    (∀ᶠ n in l, diskAdmissible (U n) f (P n) (c n) (r n)) →
    (∀ᶠ n in l, J n + B n = ∮ z in C(c n, r n), f z) →
    Tendsto J l (𝓝 j) → Tendsto B l (𝓝 b) →
    Tendsto (fun n ↦ ∑ a ∈ P n, residue f a) l (𝓝 s) →
    j = (2 * (Real.pi : ℂ) * I) * s - b

def truncatedRectangleLimit : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot] {f : ℂ → ℂ} {U : ι → Set ℂ}
    {P : ι → Finset ℂ} {u v J B : ι → ℂ} {j b s : ℂ},
    (∀ᶠ n in l, rectangleAdmissible (U n) f (P n) (u n) (v n)) →
    (∀ᶠ n in l, J n + B n = rectangleIntegral (u n) (v n) f) →
    Tendsto J l (𝓝 j) → Tendsto B l (𝓝 b) →
    Tendsto (fun n ↦ ∑ a ∈ P n, residue f a) l (𝓝 s) →
    j = (2 * (Real.pi : ℂ) * I) * s - b

def truncatedMappedRectangleLimit : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot] {f : ℂ → ℂ} {U : ι → Set ℂ}
    {P : ι → Finset ℂ} {u v b d J B : ι → ℂ} {j β s : ℂ},
    (∀ᶠ n in l, mappedRectangleAdmissible (U n) f (P n) (u n) (v n) (b n) (d n)) →
    (∀ᶠ n in l, J n + B n = mappedRectangleIntegral (u n) (v n) (b n) (d n) f) →
    Tendsto J l (𝓝 j) → Tendsto B l (𝓝 β) →
    Tendsto (fun n ↦ ∑ a ∈ P n, residue f a) l (𝓝 s) →
    j = (2 * (Real.pi : ℂ) * I) * s - β

end OrdinaryV89.ApResidueTheoremSpec
