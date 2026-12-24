import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Slice coordinates and the marked inner disks of the two-return annulus -/

noncomputable section

open Set
open scoped ENNReal Function

namespace Specs.YeChenExp.CAnnulusDef

open CReturnDef (returnTime returnSliceCount returnHeight returnMap returnMapDomain)

abbrev IsAnnulusInterval_type := Set ℝ → ℝ → ℝ → Prop

/-- A nonempty closed parameter interval compactly contained in the open strip interval. -/
def IsAnnulusInterval : IsAnnulusInterval_type :=
  fun I α γ => α ≤ γ ∧ Icc α γ ⊆ I

abbrev annulusTime_type := ℕ → ℕ → ℤ → ℕ

/-- The least nonnegative residue of the signed time (jp) modulo (p+q). -/
def annulusTime : annulusTime_type :=
  fun p q j => (j * (p : ℤ) % (returnTime p q : ℤ)).toNat

abbrev annulusIterateChart_type := (ℂ → ℂ) → (ℂ → ℂ) → ℕ → ℕ → ℤ → ℂ → ℂ

/-- The dynamical chart at the time of slice (j). -/
def annulusIterateChart : annulusIterateChart_type :=
  fun f chart p q j Z => (f^[annulusTime p q j]) (chart Z)

abbrev annulusSliceHeight_type := ℕ → ℕ → ℝ → ℝ → ℤ → ℝ

def annulusSliceHeight : annulusSliceHeight_type :=
  fun p q a b j => if annulusTime p q j < q then a else b

abbrev annulusBackwardReturn_type := (ℂ → ℂ) → (ℂ → ℂ) → Set ℂ → Set ℂ → ℕ → ℂ → ℂ

/-- Invert (M_q) on the prescribed source piece (V) near the upward translate.
The inputs on which this represents the inverse are in the image of
(V ∩ returnMapDomain f chart U q). Here (U) is the coordinate neighborhood
used for (M_q), and the source piece is taken in its region of univalence. -/
def annulusBackwardReturn : annulusBackwardReturn_type :=
  fun f chart U V q =>
    Function.invFunOn (returnMap f chart U q) (V ∩ returnMapDomain f chart U q)

abbrev annulusTransition_type :=
  (ℂ → ℂ) → (ℂ → ℂ) → Set ℂ → Set ℂ → ℕ → ℕ → ℤ → ℂ → ℂ

def annulusTransition : annulusTransition_type :=
  fun f chart U V p q j =>
    if annulusTime p q j < q then returnMap f chart U p
    else annulusBackwardReturn f chart U V q

abbrev annulusBaseHeight_type := ℕ → ℕ → ℝ → ℝ → ℤ → ℝ

/-- The signed sum of the intervening slice heights from index zero to index (j). -/
def annulusBaseHeight : annulusBaseHeight_type :=
  fun p q a b j =>
    if 0 ≤ j then ∑ k ∈ Finset.range j.toNat, annulusSliceHeight p q a b k
    else -(∑ k ∈ Finset.range (-j).toNat, annulusSliceHeight p q a b (-(k : ℤ) - 1))

abbrev annulusSliceCoordinate_type :=
  (ℂ → ℂ) → (ℂ → ℂ) → Set ℂ → Set ℂ → ℕ → ℕ → ℝ → ℝ → ℤ → ℝ → ℝ → ℂ

/-- Straight interpolation between the two edges in the return coordinate.
Its slice domain is (x,v) ∈ [α,γ] × [0,ℓ_j]. -/
def annulusSliceCoordinate : annulusSliceCoordinate_type :=
  fun f chart U V p q a b j x v =>
    (x : ℂ) + ((v / annulusSliceHeight p q a b j : ℝ) : ℂ) *
      (annulusTransition f chart U V p q j x - (x : ℂ))

abbrev annulusSliceMap_type := annulusSliceCoordinate_type

def annulusSliceMap : annulusSliceMap_type :=
  fun f chart U V p q a b j x v =>
    annulusIterateChart f chart p q j (annulusSliceCoordinate f chart U V p q a b j x v)

abbrev annulusPhi_type :=
  (ℂ → ℂ) → (ℂ → ℂ) → Set ℂ → Set ℂ → (p q : ℕ) → (a b : ℝ) →
    ℝ → AddCircle (returnHeight p q a b) → ℂ

/-- The glued map on the cylinder, using the representative in [0,H) and
the half-open slice [B_j,B_(j+1)). The horizontal variable is used on the
prescribed closed interval. At a seam the two closed-slice formulas agree
for valid return data. The zero value is a total default if no slice applies. -/
def annulusPhi : annulusPhi_type :=
  fun f chart U V p q a b x y => by
    classical
    let H := returnHeight p q a b
    exact if hH : 0 < H then
      letI : Fact (0 < H) := ⟨hH⟩
      let Y : ℝ := (AddCircle.equivIco H 0 y).1
      if hj : ∃ j : ℕ, j < returnSliceCount p q ∧
          Y ∈ Ico (annulusBaseHeight p q a b j) (annulusBaseHeight p q a b ((j : ℤ) + 1))
      then
        let j : ℤ := (Classical.choose hj : ℕ)
        annulusSliceMap f chart U V p q a b j x (Y - annulusBaseHeight p q a b j)
      else 0
    else 0

abbrev annulusCylinderMap_type :=
  {H : ℝ} → (ℝ → AddCircle H → ℂ) → (α γ : ℝ) → Icc α γ × AddCircle H → ℂ

/-- Restrict the horizontal variable to obtain the closed cylinder map. -/
def annulusCylinderMap : annulusCylinderMap_type :=
  fun {_} Φ _ _ z => Φ z.1.val z.2

abbrev annulusCrossSection_type := {H : ℝ} → (ℝ → AddCircle H → ℂ) → ℝ → Set ℂ

def annulusCrossSection : annulusCrossSection_type :=
  fun {_} Φ x => range (Φ x)

abbrev annulusInnerDisk_type := {H : ℝ} → (ℝ → AddCircle H → ℂ) → ℝ → Set ℂ

/-- The bounded side of the cross section. For a Jordan curve exactly one
component of the complement is bounded. -/
def annulusInnerDisk : annulusInnerDisk_type :=
  fun {_} Φ x =>
    {z ∈ (annulusCrossSection Φ x)ᶜ |
      Bornology.IsBounded (connectedComponentIn (annulusCrossSection Φ x)ᶜ z)}

abbrev IsAnnulusInwardSign_type := ℝ → ℝ → (ℝ → Set ℂ) → ℝ → Prop

/-- The inward order of two sections in the fixed parameter interval. -/
def IsAnnulusInwardSign : IsAnnulusInwardSign_type :=
  fun α γ D σ => (σ = 1 ∨ σ = -1) ∧
    ∀ x ∈ Icc α γ, ∀ x' ∈ Icc α γ, 0 < σ * (x' - x) → closure (D x') ⊆ D x

universe u

abbrev annulusInwardSign_type :=
  {ι : Type u} → Ultrafilter ι → ℝ → ℝ → (ι → ℝ → Set ℂ) → ℝ

/-- Fix the sign along the ultrafilter, once eventual nesting is known.
The value zero serves as a default if there is no eventual sign. -/
def annulusInwardSign : annulusInwardSign_type :=
  fun {_} l α γ D => by
    classical
    exact if h : ∃ σ, ∀ᶠ i in l.toFilter, IsAnnulusInwardSign α γ (D i) σ
      then Classical.choose h else 0

abbrev annulusGreen_type := Set ℂ → ℂ → ℂ → ℝ≥0∞

/-- The positive Green height of a marked inner disk, including the infinite pole. -/
def annulusGreen : annulusGreen_type := Geometry.green

abbrev IsAnnulusRiemannCoordinate_type :=
  Set ℂ → ℂ → (ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- Any biholomorphic coordinate on the inner disk (D) sending (c) to zero.
The other function is its inverse on the unit disk. -/
def IsAnnulusRiemannCoordinate : IsAnnulusRiemannCoordinate_type :=
  fun D c φ ψ => c ∈ D ∧ D12Complex.BiholomorphicPair D Base.unitDisk φ ψ ∧ φ c = 0

abbrev annulusRiemannCoordinate_type := Set ℂ → ℂ → ℂ → ℂ

/-- A choice of centered disk coordinate, using the same Riemann pair as the
Green height. This choice also normalizes the inverse derivative at zero. -/
def annulusRiemannCoordinate : annulusRiemannCoordinate_type :=
  fun D c => (Geometry.normalizedRiemannPair D c).2

def annulusBaseHeight_zero_type : Prop :=
  ∀ (p q : ℕ) (a b : ℝ), annulusBaseHeight p q a b 0 = 0

def annulusBaseHeight_succ_type : Prop :=
  ∀ (p q : ℕ) (a b : ℝ) (j : ℤ),
    annulusBaseHeight p q a b (j + 1) - annulusBaseHeight p q a b j =
      annulusSliceHeight p q a b j

def annulusBackwardReturn_spec_type : Prop :=
  ∀ {f chart : ℂ → ℂ} {U V : Set ℂ} {q : ℕ} {Z : ℂ},
    Z ∈ returnMap f chart U q '' (V ∩ returnMapDomain f chart U q) →
    annulusBackwardReturn f chart U V q Z ∈ V ∩ returnMapDomain f chart U q ∧
      (f^[q]) (chart (annulusBackwardReturn f chart U V q Z)) = chart Z

def annulusPhi_on_slice_type : Prop :=
  ∀ {f chart : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ} {a b x y : ℝ} {j : ℕ},
    0 < a → 0 < b → 0 < returnHeight p q a b →
    j < returnSliceCount p q →
    y ∈ Ico 0 (returnHeight p q a b) →
    y ∈ Ico (annulusBaseHeight p q a b j) (annulusBaseHeight p q a b ((j : ℤ) + 1)) →
    annulusPhi f chart U V p q a b x y =
      annulusSliceMap f chart U V p q a b j x (y - annulusBaseHeight p q a b j)

def annulusInwardSign_spec_type : Prop :=
  ∀ {ι : Type u} {l : Ultrafilter ι} {α γ : ℝ} {D : ι → ℝ → Set ℂ},
    (∃ σ, ∀ᶠ i in l.toFilter, IsAnnulusInwardSign α γ (D i) σ) →
    ∀ᶠ i in l.toFilter, IsAnnulusInwardSign α γ (D i) (annulusInwardSign l α γ D)

/-- The shared Green function is the negative logarithmic modulus of the
chosen coordinate away from the pole, with an infinite value at the pole. -/
def annulusGreen_eq_log_type : Prop := by
  classical
  exact ∀ {D : Set ℂ} {c z : ℂ}, Geometry.IsRiemannComponent D c →
    z ∈ connectedComponentIn D c →
    annulusGreen D c z =
      if z = c then ⊤ else ENNReal.ofReal (-Real.log ‖annulusRiemannCoordinate D c z‖)

end Specs.YeChenExp.CAnnulusDef
