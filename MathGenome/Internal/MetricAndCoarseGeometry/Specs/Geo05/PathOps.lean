import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Curves
import Mathlib.Topology.Subpath

/-! Linear normalization of compact interval paths and the extended lengths of path operations. -/

open Set unitInterval
open scoped ENNReal

namespace Specs.Geo05.PathOps

universe u v

def NormalizeType :=
  ∀ {X : Type u} [TopologicalSpace X] (γ : ℝ → X) {a b : ℝ},
    a ≤ b → ContinuousOn γ (Icc a b) → Path (γ a) (γ b)

/-- Restrict to the interval and use the affine map from the unit interval. -/
noncomputable def normalizeValue {X : Type u} [TopologicalSpace X] (γ : ℝ → X)
    {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) : Path (γ a) (γ b) :=
  let l : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let r : Icc a b := ⟨b, right_mem_Icc.mpr hab⟩
  { toFun := fun t => γ (Icc.convexComb l r t)
    continuous_toFun := hγ.domRestrict.comp (Icc.continuous_convexComb l r)
    source' := by simp [l]
    target' := by simp [r] }

def LengthType := ∀ {X : Type u} [MetricSpace X] {x y : X}, Path x y → ℝ≥0∞

noncomputable def lengthValue : LengthType.{u} :=
  fun p => Curves.lengthValue p.extend 0 1

def NormalizeApply : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (t : I),
    normalizeValue γ hab hγ t = γ ((1 - (t : ℝ)) * a + (t : ℝ) * b)

def NormalizeRange : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)),
    range (normalizeValue γ hab hγ) = γ '' Icc a b

def NormalizeSelf : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (γ : ℝ → X) (a : ℝ)
    (hγ : ContinuousOn γ (Icc a a)),
    normalizeValue γ le_rfl hγ = Path.refl (γ a)

def NormalizeLength : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)),
    lengthValue (normalizeValue γ hab hγ) = Curves.lengthValue γ a b

def SubpathLength : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : Path x y) (s t : I),
    lengthValue (p.subpath s t) =
      Curves.lengthValue p.extend (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ))

def ReversalLength : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : Path x y),
    lengthValue p.symm = lengthValue p

def ConcatenationLength : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y z : X} (p : Path x y) (q : Path y z),
    lengthValue (p.trans q) = lengthValue p + lengthValue q

/-- Projection uses the target metric and only needs a topology on the path's source space. -/
def MappedLength : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [MetricSpace Y]
    {x y : X} (p : Path x y) {f : X → Y} (hf : Continuous f),
    lengthValue (p.map hf) = Curves.lengthValue (f ∘ p.extend) 0 1

def NormalizedMappedLength : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [MetricSpace Y] (γ : ℝ → X)
    {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    {f : X → Y} (hf : Continuous f),
    lengthValue ((normalizeValue γ hab hγ).map hf) = Curves.lengthValue (f ∘ γ) a b

end Specs.Geo05.PathOps
