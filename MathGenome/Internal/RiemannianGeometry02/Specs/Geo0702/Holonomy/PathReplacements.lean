import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Normal
import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.PathReplacements

open Set unitInterval CategoryTheory
open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData
open Specs.Geo0702.Core.Geodesics

universe u v w w₁

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- A unit path whose position admits an affine geodesic extension across both ends. -/
def AffinePath (g : RiemannianMetric S) {x y : M} (p : Path x y) : Prop :=
  ∃ s : Segment (leviCivitaConnectionValue g) 0 1, ∀ t : I, p t = (s.phase t).1

/-- The pieces are affine geodesics in their rescaled parameters. -/
def BrokenPath (g : RiemannianMetric S) {x y : M} (p : Path x y) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → I), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last k) = 1 ∧
    ∀ i : Fin k, AffinePath g (p.subpath (t i.castSucc) (t i.succ))

def BrokenRepresentative : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) {x y : M} (p : Path x y) (O : Set M),
    IsOpen O → range p ⊆ O →
    ∃ q : Path x y, range q ⊆ O ∧ BrokenPath g q ∧
      ∃ H : p.Homotopy q, range H ⊆ O

variable {x y : M} {p q : Path x y}

/-- A row of the original homotopy, before subdividing it. -/
def row (H : p.Homotopy q) (r : I) : Path (H (r, 0)) (H (r, 1)) where
  toFun t := H (r, t)
  continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

/-- A column of the original homotopy, before subdividing it. -/
def column (H : p.Homotopy q) (t : I) : Path (H (0, t)) (H (1, t)) where
  toFun r := H (r, t)
  continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

/-- The two edge families share vertices. Each edge belongs to every incident
cell, so an interior edge lies in the intersection of its two cover sets. -/
structure ReplacementGrid (g : RiemannianMetric S) {ι : Type v} (U : ι → Set M)
    (H : p.Homotopy q) (k : ℕ) where
  t : Fin (k + 1) → I
  strictMono : StrictMono t
  first : t 0 = 0
  last : t (Fin.last k) = 1
  cell : Fin k → Fin k → ι
  cell_image (i j : Fin k) (z : I × I) :
    z.1 ∈ Icc (t i.castSucc) (t i.succ) →
    z.2 ∈ Icc (t j.castSucc) (t j.succ) → H z ∈ U (cell i j)
  horizontal (i : Fin (k + 1)) (j : Fin k) :
    Path (H (t i, t j.castSucc)) (H (t i, t j.succ))
  vertical (i : Fin k) (j : Fin (k + 1)) :
    Path (H (t i.castSucc, t j)) (H (t i.succ, t j))
  horizontal_boundary (i : Fin (k + 1)) (j : Fin k) :
    i = 0 ∨ i = Fin.last k →
    horizontal i j = (row H (t i)).subpath (t j.castSucc) (t j.succ)
  vertical_boundary (i : Fin k) (j : Fin (k + 1)) :
    j = 0 ∨ j = Fin.last k →
    vertical i j = (column H (t j)).subpath (t i.castSucc) (t i.succ)
  horizontal_interior (i : Fin (k + 1)) (j : Fin k) :
    i ≠ 0 → i ≠ Fin.last k → AffinePath g (horizontal i j)
  vertical_interior (i : Fin k) (j : Fin (k + 1)) :
    j ≠ 0 → j ≠ Fin.last k → AffinePath g (vertical i j)
  horizontal_lower (i j : Fin k) : range (horizontal i.castSucc j) ⊆ U (cell i j)
  horizontal_upper (i j : Fin k) : range (horizontal i.succ j) ⊆ U (cell i j)
  vertical_left (i j : Fin k) : range (vertical i j.castSucc) ⊆ U (cell i j)
  vertical_right (i j : Fin k) : range (vertical i j.succ) ⊆ U (cell i j)
  cell_homotopy (i j : Fin k) :
    ∃ K : ((horizontal i.castSucc j).trans (vertical i j.succ)).Homotopy
        ((vertical i j.castSucc).trans (horizontal i.succ j)),
      range K ⊆ U (cell i j)

def ReplacementGridExists : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) {ι : Type v} (U : ι → Set M),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∀ {x y : M} {p q : Path x y} (H : p.Homotopy q),
      ∃ k > 0, Nonempty (ReplacementGrid g U H k)

/-- The algebraic laws are required only on paths in the assignment's domain.
Monotone endpoint-preserving reparametrizations include changing the speed at a break. -/
structure PathAssignment (g : RiemannianMetric S) {ι : Type v} (U : ι → Set M)
    {A : Type w} [Groupoid.{w₁} A] (F : M → A) where
  admissible : ∀ {a b : M}, Path a b → Prop
  affine {a b : M} (p : Path a b) : AffinePath g p → admissible p
  constant (a : M) : admissible (Path.refl a)
  subpath {a b : M} (p : Path a b) : admissible p →
    ∀ s t : I, admissible (p.subpath s t)
  concat {a b c : M} (p : Path a b) (q : Path b c) :
    admissible p → admissible q → admissible (p.trans q)
  value {a b : M} (p : Path a b) : admissible p → (F a ⟶ F b)
  value_constant (a : M) : value (Path.refl a) (constant a) = 𝟙 (F a)
  value_concat {a b c : M} (p : Path a b) (q : Path b c)
    (hp : admissible p) (hq : admissible q) :
    value (p.trans q) (concat p q hp hq) = value p hp ≫ value q hq
  value_reverse {a b : M} (p : Path a b) (hp : admissible p) (hr : admissible p.symm) :
    value p.symm hr = inv (value p hp)
  value_reparam {a b : M} (p : Path a b) (hp : admissible p)
    (f : I → I) (hc : Continuous f) (hm : Monotone f) (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (hr : admissible (p.reparam f hc h₀ h₁)) :
    value (p.reparam f hc h₀ h₁) hr = value p hp
  local_value {a b : M} (p q : Path a b) (hp : admissible p) (hq : admissible q)
    (i : ι) : range p ⊆ U i → range q ⊆ U i → value p hp = value q hq

def PathAssignmentDescends : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) {ι : Type v} (U : ι → Set M),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∀ {A : Type w} [Groupoid.{w₁} A] (F : M → A) (T : PathAssignment g U F),
    ∀ x y : M, ∃ f : Path.Homotopic.Quotient x y → (F x ⟶ F y),
      ∀ p : Path x y, ∀ hp : T.admissible p, f (.mk p) = T.value p hp

end Specs.Geo0702.Holonomy.PathReplacements
