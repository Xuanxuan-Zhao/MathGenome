import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_05

noncomputable section
open MeasureTheory
open scoped Pointwise
universe u v
namespace A056.Geometry
def intrinsicVolume {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : ℕ) (K : ConvexBody V) : ℝ :=
  let n := Module.finrank ℝ V
  (n.choose j : ℝ) * mixedVolume (fun i : Fin n => if i.val < j then K else unitBody V) /
    (κ (n-j)).toReal

def intrinsicVolumeSet {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : ℕ) (S : Set V) : ℝ :=
  open Classical in
  if h : ∃ K : ConvexBody V, (K : Set V) = S then intrinsicVolume j h.choose else 0

namespace GSteinerSpec

def intrinsicVolumeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (j : ℕ) (K : ConvexBody V), ℝ
def intrinsicVolumeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : ℕ) (K : ConvexBody V) : ℝ :=
  let n := Module.finrank ℝ V
  (n.choose j : ℝ) * mixedVolume (fun i : Fin n => if i.val < j then K else unitBody V) /
    (κ (n-j)).toReal

def intrinsicVolumeSetType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (j : ℕ) (S : Set V), ℝ
def intrinsicVolumeSetValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : ℕ) (S : Set V) : ℝ :=
  open Classical in
  if h : ∃ K : ConvexBody V, (K : Set V) = S then intrinsicVolume j h.choose else 0

def intrinsicVolumeSet_empty : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] , ∀ j : ℕ, intrinsicVolumeSet j (∅ : Set V) = 0

def intrinsicVolumeSet_coe : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] , ∀ (j : ℕ) (K : ConvexBody V), intrinsicVolumeSet j (K : Set V) = intrinsicVolume j K

def intrinsicVolume_coeff : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ {j : ℕ}, j ≤ n → ∀ K : ConvexBody V,
    (κ (n-j)).toReal * intrinsicVolume j K =
    (n.choose j : ℝ) * mixedVolume (fun i : Fin n => if i.val < j then K else unitBody V)

def steiner : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ (K : ConvexBody V) (r : ℝ), 0 ≤ r →
    volume.real ((K + r • unitBody V : ConvexBody V) : Set V) =
      ∑ j ∈ Finset.range (n+1), (κ (n-j)).toReal * intrinsicVolume j K * r^(n-j)

def steiner_unique : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ (K : ConvexBody V) (a : ℕ → ℝ), (∀ r : ℝ, 0 ≤ r →
    volume.real ((K + r • unitBody V : ConvexBody V) : Set V) =
      ∑ j ∈ Finset.range (n+1), (κ (n-j)).toReal * a j * r^(n-j)) →
    ∀ j ≤ n, a j = intrinsicVolume j K

def intrinsicVolume_zero : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] , ∀ K : ConvexBody V, intrinsicVolume 0 K = 1

def intrinsicVolume_top : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ K : ConvexBody V, intrinsicVolume n K = volume.real (K : Set V)

def continuous_intrinsicVolume : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ {j : ℕ}, j ≤ n → Continuous (intrinsicVolume j : ConvexBody V → ℝ)

def intrinsicVolume_rigidMotion : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ {j : ℕ}, j ≤ n → ∀ {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W],
    ∀ (e : V ≃ₗᵢ[ℝ] W) (b : W) (K : ConvexBody V) (L : ConvexBody W),
    (L : Set W) = (fun x => e x + b) '' (K : Set V) → intrinsicVolume j L = intrinsicVolume j K

def intrinsicVolume_smul : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ {j : ℕ}, j ≤ n → ∀ (K : ConvexBody V) (c : ℝ), 0 ≤ c →
    intrinsicVolume j (c • K) = c^j * intrinsicVolume j K

def intrinsicVolume_nonneg : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ {j : ℕ}, j ≤ n → ∀ K : ConvexBody V, 0 ≤ intrinsicVolume j K

def intrinsicVolume_mono : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ {j : ℕ}, j ≤ n → ∀ K L : ConvexBody V, K ≤ L → intrinsicVolume j K ≤ intrinsicVolume j L

end GSteinerSpec
end A056.Geometry
