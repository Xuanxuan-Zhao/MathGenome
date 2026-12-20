import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LipschitzCalculus
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeCharts

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ArcRules

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.CurveData P202.MetricData
open Specs.Geo0702.Causal.Conventions
open Set MeasureTheory
open scoped BigOperators

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : LorentzMetric S}

/-- Two arcs fit together at their common parameter endpoint. -/
noncomputable def join (c d : ℝ → M) (b : ℝ) (t : ℝ) : M :=
  if t ≤ b then c t else d t

def CausalRestrict : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {c : ℝ → M} {a b l r : ℝ},
    IsFutureCausalOn o c a b → a ≤ l → l ≤ r → r ≤ b → IsFutureCausalOn o c l r

def CausalAffine : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {c : ℝ → M} {l r m k : ℝ},
    l ≤ r → 0 < m → IsFutureCausalOn o c (m * l + k) (m * r + k) →
    let d := fun t => c (m * t + k)
    IsFutureCausalOn o d l r ∧
    lorentzianLength g.toPseudoMetric d l r =
      lorentzianLength g.toPseudoMetric c (m * l + k) (m * r + k) ∧
    ∀ h : RiemannianMetric S,
      (∫ t in l..r, speed h d t) = ∫ t in (m * l + k)..(m * r + k), speed h c t

def CausalReverse : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} (o : TimeOrientation g),
    ∃ op : TimeOrientation g, (∀ p, op.future p = o.past p) ∧
    ∀ {c : ℝ → M} {a b : ℝ}, IsFutureCausalOn o c a b →
      let d := fun t => c (a + b - t)
      IsFutureCausalOn op d a b ∧
      lorentzianLength g.toPseudoMetric d a b = lorentzianLength g.toPseudoMetric c a b ∧
      ∀ h : RiemannianMetric S,
        (∫ t in a..b, speed h d t) = ∫ t in a..b, speed h c t

def CausalJoin : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {c d : ℝ → M} {a b z : ℝ},
    IsFutureCausalOn o c a b → IsFutureCausalOn o d b z → c b = d b →
    IsFutureCausalOn o (join c d b) a z

def CausalFiniteJoin : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {k : ℕ}
    (node : Fin (k + 1) → ℝ) (p : Fin (k + 1) → M) (c : Fin k → ℝ → M),
    Monotone node →
    (∀ i : Fin k, IsFutureCausalOn o (c i) (node i.castSucc) (node i.succ)) →
    (∀ i : Fin k, c i (node i.castSucc) = p i.castSucc ∧ c i (node i.succ) = p i.succ) →
    ∃ d : ℝ → M, IsFutureCausalOn o d (node 0) (node (Fin.last k)) ∧
      d (node 0) = p 0 ∧ d (node (Fin.last k)) = p (Fin.last k) ∧
      ∀ i : Fin k, EqOn d (c i) (Icc (node i.castSucc) (node i.succ))

/-- The summands may be the restricted arc or any representatives agreeing on
the respective closed pieces. In particular this applies to concatenation. -/
def CausalSubdivisionLengths : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {k : ℕ}
    (node : Fin (k + 1) → ℝ) (c : ℝ → M) (piece : Fin k → ℝ → M),
    Monotone node → IsFutureCausalOn o c (node 0) (node (Fin.last k)) →
    (∀ i : Fin k, EqOn c (piece i) (Icc (node i.castSucc) (node i.succ))) →
    lorentzianLength g.toPseudoMetric c (node 0) (node (Fin.last k)) =
      ∑ i : Fin k, lorentzianLength g.toPseudoMetric (piece i) (node i.castSucc) (node i.succ) ∧
    ∀ h : RiemannianMetric S,
      (∫ t in (node 0)..(node (Fin.last k)), speed h c t) =
        ∑ i : Fin k, ∫ t in (node i.castSucc)..(node i.succ), speed h (piece i) t

def TimelikeRestrict : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {c : ℝ → M} {a b l r : ℝ},
    IsFutureTimelikeOn o c a b → a ≤ l → l < r → r ≤ b → IsFutureTimelikeOn o c l r

def TimelikeAffine : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {c : ℝ → M} {l r m k : ℝ},
    l < r → 0 < m → IsFutureTimelikeOn o c (m * l + k) (m * r + k) →
    IsFutureTimelikeOn o (fun t => c (m * t + k)) l r

def TimelikeReverse : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o op : TimeOrientation g},
    (∀ p, op.future p = o.past p) →
    ∀ {c : ℝ → M} {a b : ℝ}, IsFutureTimelikeOn o c a b →
      IsFutureTimelikeOn op (fun t => c (a + b - t)) a b

def TimelikeJoin : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {c d : ℝ → M} {a b z : ℝ},
    IsFutureTimelikeOn o c a b → IsFutureTimelikeOn o d b z → c b = d b →
    IsFutureTimelikeOn o (join c d b) a z

def TimelikeFiniteJoin : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {k : ℕ}
    (node : Fin (k + 2) → ℝ) (p : Fin (k + 2) → M) (c : Fin (k + 1) → ℝ → M),
    StrictMono node →
    (∀ i : Fin (k + 1), IsFutureTimelikeOn o (c i) (node i.castSucc) (node i.succ)) →
    (∀ i : Fin (k + 1), c i (node i.castSucc) = p i.castSucc ∧ c i (node i.succ) = p i.succ) →
    ∃ d : ℝ → M, IsFutureTimelikeOn o d (node 0) (node (Fin.last (k + 1))) ∧
      d (node 0) = p 0 ∧ d (node (Fin.last (k + 1))) = p (Fin.last (k + 1)) ∧
      ∀ i : Fin (k + 1), EqOn d (c i) (Icc (node i.castSucc) (node i.succ))

def TimelikePositiveLength : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} {c : ℝ → M} {a b : ℝ},
    IsFutureTimelikeOn o c a b →
    IsFutureCausalOn o c a b ∧ 0 < lorentzianLength g.toPseudoMetric c a b

def TimeChartIncrease : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {o : TimeOrientation g} (h : RiemannianMetric S)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) {B : ℝ}, 0 < B →
    let i : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) g.dimension⟩
    (∀ p (hp : p ∈ e.source) (v : TangentSpace S p), v ∈ o.closedFuture p →
      B * tangentNorm h p v ≤ (tangentStructure S).fiberCoordinates.equiv e he p hp v i) →
    ∀ {c : ℝ → M} {a b : ℝ}, IsFutureCausalOn o c a b → MapsTo c (Icc a b) e.source →
    ∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ b →
      B * (∫ t in l..r, speed h c t) ≤ (e (c r)).val i - (e (c l)).val i ∧
      ((e (c l)).val i = (e (c r)).val i → ∀ t ∈ Icc l r, c t = c l) ∧
      ((∃ t ∈ Icc l r, c t ≠ c l) → (e (c l)).val i < (e (c r)).val i)

end Specs.Geo0702.Causal.ArcRules
