import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FreeLoops
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LengthLaws

set_option autoImplicit false

namespace Geo0701.LoopLength.Specs

open Set unitInterval
open scoped ENNReal BigOperators
open SmoothManifolds.AtlasData P202.MetricData P202.CompleteExponentialData
open P202.CurveData
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic normalize)

universe u v w

def arcLengthType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}, RiemannianMetric S →
    ∀ {A : Type v} [LinearOrder A], (A → M) → Set A → ℝ≥0∞

/-- Supremum of ordered partition sums for arbitrary paths and subarcs. -/
noncomputable def arcLength : arcLengthType.{u,v} := fun g _ _ f s =>
  ⨆ p : ℕ × {t : ℕ → _ // Monotone t ∧ ∀ i, t i ∈ s},
    ∑ i ∈ Finset.range p.1,
      ENNReal.ofReal (lengthDistance g (f (p.2.1 (i + 1))) (f (p.2.1 i)))

def loop_lengthType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (α : Loop M),
    FreeLoops.Specs.length g α = arcLength g (fun t : I => α.2 t) univ

def subarc_addType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) {A : Type v} [LinearOrder A] (f : A → M)
    {a b c : A}, a ≤ b → b ≤ c →
    arcLength g f (Icc a c) = arcLength g f (Icc a b) + arcLength g f (Icc b c)

def subdivisionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) {A : Type v} [LinearOrder A] (f : A → M)
    (t : ℕ → A), Monotone t → ∀ k : ℕ,
    arcLength g f (Icc (t 0) (t k)) =
      ∑ i ∈ Finset.range k, arcLength g f (Icc (t i) (t (i + 1)))

def monotone_parameterType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) {A : Type v} [LinearOrder A] {B : Type w} [LinearOrder B]
    (f : A → M) (h : B → M) (φ : B → A) (s : Set B),
    MonotoneOn φ s → EqOn h (f ∘ φ) s →
    arcLength g h s = arcLength g f (φ '' s)

def constant_arcType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) {A : Type v} [LinearOrder A] (f : A → M)
    (s : Set A), (f '' s).Subsingleton → arcLength g f s = 0

def cyclic_concatType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (α : Loop M) (k : ℕ) (t : ℕ → I),
    Monotone t → t 0 = 0 → t k = 1 →
    ∀ (e : ℕ → C(I, M)) (φ : ℕ → C(I, I)),
      (∀ i < k, Monotone (φ i)) →
      (∀ i < k, range (φ i) = Icc (t i) (t (i + 1))) →
      (∀ i < k, ∀ s : I, e i s = α.2 (φ i s)) →
      FreeLoops.Specs.length g α =
        ∑ i ∈ Finset.range k, arcLength g (e i) univ

def reparam_lengthType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (α β : Loop M) (φ : C(I, I)),
    Monotone φ → φ 0 = 0 → φ 1 = 1 → (∀ t : I, β.2 t = α.2 (φ t)) →
    FreeLoops.Specs.length g β = FreeLoops.Specs.length g α

def reparam_homotopicType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (α β : Loop X) (φ : C(I, I)),
    Monotone φ → φ 0 = 0 → φ 1 = 1 → (∀ t : I, β.2 t = α.2 (φ t)) →
    freelyHomotopic α β

/-- Removing a constant subinterval identifies exactly its points when some
parameter interval remains. For a wholly constant loop the result is constant. -/
def delete_constant_subarcType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (α : Loop M)
    (a b : I), a ≤ b → (∀ t ∈ Icc a b, α.2 t = α.2 a) →
    ∃ (β : Loop M) (φ : C(I, I)),
      Monotone φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t : I, α.2 t = β.2 (φ t)) ∧
      ((a ≠ 0 ∨ b ≠ 1) → ∀ x y : I,
        φ x = φ y ↔ x = y ∨ (x ∈ Icc a b ∧ y ∈ Icc a b)) ∧
      freelyHomotopic β α ∧ FreeLoops.Specs.length g β = FreeLoops.Specs.length g α

/-- Traverse the original loop starting at r, keeping its orientation and speed. -/
noncomputable def rotationValue {X : Type u} [TopologicalSpace X] (α : Loop X)
    (r t : I) : X :=
  if (r : ℝ) + t ≤ 1 then α.2 (projIcc 0 1 zero_le_one ((r : ℝ) + t))
  else α.2 (projIcc 0 1 zero_le_one ((r : ℝ) + t - 1))

def rotateType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (α : Loop X) (r : I),
    ∃ β : Loop X, (∀ t : I, β.2 t = rotationValue α r t) ∧ freelyHomotopic α β

def rotate_lengthType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (α β : Loop M) (r : I),
    (∀ t : I, β.2 t = rotationValue α r t) →
    FreeLoops.Specs.length g β = FreeLoops.Specs.length g α

def normalize_lengthType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) {a b : ℝ} (hab : a < b) (γ : C(Icc a b, M))
    (hγ : γ ⟨a, le_rfl, hab.le⟩ = γ ⟨b, hab.le, le_rfl⟩) (f : ℝ → M),
    (∀ t : Icc a b, γ t = f t) →
    FreeLoops.Specs.length g (normalize hab γ hγ) = arcLength g f (Icc a b)

def piecewiseC1_boundType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) {a b : ℝ} (c : PiecewiseC1Curve S a b),
    arcLength g c (Icc a b) ≤ ENNReal.ofReal (P202.CurveData.length g c)

def minimizing_edgesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) {a b : ℝ} (c : PiecewiseC1Curve S a b)
    (k : ℕ) (t : Fin (k + 1) → ℝ), Monotone t → t 0 = a → t (Fin.last k) = b →
    ∀ (e : (i : Fin k) → PiecewiseC1Curve S (t i.castSucc) (t i.succ)),
      (∀ i : Fin k, EqOn (e i) c (Icc (t i.castSucc) (t i.succ))) →
      (∀ i : Fin k, P202.CurveData.length g (e i) =
        lengthDistance g (c (t i.castSucc)) (c (t i.succ))) →
      arcLength g c (Icc a b) =
        ∑ i : Fin k, ENNReal.ofReal (lengthDistance g (c (t i.castSucc)) (c (t i.succ))) ∧
      P202.CurveData.length g c =
        ∑ i : Fin k, lengthDistance g (c (t i.castSucc)) (c (t i.succ))

end Geo0701.LoopLength.Specs
