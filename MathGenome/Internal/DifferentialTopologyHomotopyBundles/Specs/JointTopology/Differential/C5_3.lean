import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace JointTopology.WhitneySphere
open DoubleData Matrix ContDiff
abbrev V (m : ℕ) := Fin m → ℝ
abbrev Sq (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev Ambient (m : ℕ) := Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ
variable {m : ℕ}

def radiusSq (p : ℝ × V m) := p.1 * p.1 + ∑ i, p.2 i * p.2 i
def sphere (m : ℕ) := {p : ℝ × V m | radiusSq p = 1}
def w (p : ℝ × V m) : V m × V m := (p.2, p.1 • p.2)
def tangent (p : ℝ × V m) := {u | fderiv ℝ radiusSq p u = 0}
def sheet (p : ℝ × V m) := fderiv ℝ w p '' tangent p

/-- Columns of the differential on the tangent frame (0,P) at (t,0). -/
def frame (t : ℝ) (P : Sq m) : Block m :=
  Matrix.of fun i j =>
    let y := fderiv ℝ w (t, (0 : V m)) (0, fun k => P k j)
    Sum.elim y.1 y.2 i

/-- Extrinsic immersion criterion on a regular hypersurface. -/
def immersionType : Prop := ∀ m : ℕ, 1 ≤ m →
  ContDiff ℝ ∞ (@radiusSq m) ∧ ContDiff ℝ ∞ (@w m) ∧
  ∀ p ∈ sphere m, Function.Surjective (fderiv ℝ radiusSq p) ∧
    Set.InjOn (fderiv ℝ w p) (tangent p)

def doubleType : Prop := ∀ m : ℕ, 1 ≤ m →
  (1, 0) ∈ sphere m ∧ (-1, 0) ∈ sphere m ∧
  DoublePair (@w m) (1, 0) (-1, 0) ∧ w (1, (0 : V m)) = 0 ∧
  ∀ p ∈ sphere m, ∀ q ∈ sphere m, DoublePair w p q →
    (p = (1, 0) ∧ q = (-1, 0)) ∨ (p = (-1, 0) ∧ q = (1, 0))

def transverseType : Prop := ∀ m : ℕ, 1 ≤ m →
  let N := sheet (1, (0 : V m))
  let S := sheet (-1, (0 : V m))
  N = {y | y.2 = y.1} ∧ S = {y | y.2 = -y.1} ∧
  ∀ z, ∃! ab : (V m × V m) × (V m × V m), ab.1 ∈ N ∧ ab.2 ∈ S ∧ ab.1 + ab.2 = z

/-- The outward radial vector followed by the columns of (0,P). -/
def normalFrame (t : ℝ) (P : Sq m) :=
  fromBlocks (Matrix.of fun _ _ : Fin 1 => t) (0 : Matrix (Fin 1) (Fin m) ℝ)
    (0 : Matrix (Fin m) (Fin 1) ℝ) P

def poleFramesType : Prop := ∀ m : ℕ, 1 ≤ m →
  (∀ t : ℝ, (t, (0 : V m)) ∈ sphere m →
    tangent (t, (0 : V m)) = {u | u.1 = 0}) ∧
  ∀ P Q : Sq m, 0 < (normalFrame 1 P).det * (normalFrame (-1) Q).det ↔
    P.det * Q.det < 0

/-- Outward normal first gives opposite coordinate orientations at the poles.
Thus det P and det Q have opposite signs for either coherent source orientation.
C converts standard coordinates into any oriented ambient coordinates.
R acts on the target before the coordinate change. -/
def signType : Prop := ∀ m : ℕ, 1 ≤ m → Even m →
  (∃ P Q : Sq m, P.det * Q.det < 0) ∧
  ∀ (P Q : Sq m), P.det * Q.det < 0 → ∀ C : Ambient m, C.det ≠ 0 →
    let A := frame 1 P
    let B := frame (-1) Q
    let s := orderedSign (C * A) (C * B)
    (s = 1 ∨ s = -1) ∧ s = -Real.sign C.det ∧
    orderedSign (C * B) (C * A) = s ∧
    ∀ R : Ambient m, R.det < 0 → orderedSign (C * R * A) (C * R * B) = -s
end JointTopology.WhitneySphere
