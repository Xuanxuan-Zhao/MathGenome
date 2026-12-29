import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set
namespace A056.BoxQuantiles
variable {n : ℕ}

/-- Height first, then the n Euclidean horizontal coordinates. -/
structure Box (n : ℕ) where
  lo : ℝ
  hi : ℝ
  left : E n
  right : E n

def Box.base (b : Box n) : Set (E n) :=
  {x | ∀ i, x i ∈ Icc (b.left i) (b.right i)}

def region (B : Finset (Box n)) : Set (ℝ × E n) :=
  ⋃ b ∈ B, Icc b.lo b.hi ×ˢ b.base

def area (B : Finset (Box n)) (x : ℝ) : ℝ :=
  volume.real (Prod.mk x ⁻¹' region B)

def cumulative (B : Finset (Box n)) (x : ℝ) : ℝ :=
  ∫ y in Iic x, area B y

def good (D : Set ℝ) := Ioo (0 : ℝ) 1 \ D

structure Quantile (B : Finset (Box n)) (D : Set ℝ) (a : ℝ → ℝ) : Prop where
  finite : D.Finite
  increasing : StrictMonoOn a (Ioo 0 1)
  inverse : ∀ u ∈ Ioo (0 : ℝ) 1, cumulative B (a u) = u
  positive : ∀ u ∈ good D, 0 < area B (a u)
  affine : ∀ l r : ℝ, Ioo l r ⊆ good D → ∀ u ∈ Ioo l r, ∀ v ∈ Ioo l r,
    area B (a v) = area B (a u) ∧ a v = a u + (v - u) / area B (a u)

def height (a b : ℝ → ℝ) (t u : ℝ) := (1-t) * a u + t * b u

def existenceSpec : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ B : Finset (Box n), volume (region B) = 1 →
    ∃ D a, Quantile B D a

def interpolationSpec : Prop :=
  ∀ {n : ℕ} {B C : Finset (Box n)} {D F : Set ℝ} {a b : ℝ → ℝ},
    Quantile B D a → Quantile C F b → ∀ t ∈ Ioo (0 : ℝ) 1,
    StrictMonoOn (height a b t) (Ioo 0 1) ∧
    (∀ I J : Set ℝ, I ⊆ Ioo 0 1 → J ⊆ Ioo 0 1 → Disjoint I J →
      Disjoint (height a b t '' I) (height a b t '' J)) ∧
    ∀ l r : ℝ, Ioo l r ⊆ good (D ∪ F) → ∀ u ∈ Ioo l r,
      let m := (1-t) / area B (a u) + t / area C (b u)
      height a b t '' Ioo l r =
        Ioo (height a b t u + (l-u)*m) (height a b t u + (r-u)*m) ∧
      volume.real (height a b t '' Ioo l r) = (r-l)*m
end A056.BoxQuantiles
