import Mathlib.Analysis.Matrix.Normed

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpinAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KahlerConnection

noncomputable section
namespace IndexGeometry.GEO12.KahlerLift
open Spin
open scoped Matrix ContDiff Matrix.Norms.Elementwise

abbrev CM (n : ℕ) := Matrix (Fin (n/2)) (Fin (n/2)) ℂ
variable {n : ℕ}

/-- Interlaced real frame e₀, Je₀, e₁, Je₁, ... -/
def realify (h : Even n) (U : CM n) : Rotation n :=
  Matrix.of fun i j =>
    let z := U ⟨i.val/2, by obtain ⟨k,hk⟩ := h; omega⟩
      ⟨j.val/2, by obtain ⟨k,hk⟩ := h; omega⟩
    if i.val % 2 = j.val % 2 then z.re else if j.val % 2 = 0 then z.im else -z.im

def wedgeColumn (U : CM n) (j : Fin (n/2)) : Mat n :=
  ∑ i, U i j • creation n i

/-- Spin connection form in a unitary frame, including the connection on
det T¹⁰ with its half weight. B i j is the i-th coefficient of ∇eⱼ. -/
def liftedForm (h : Even n) (B : CM n) : Mat n :=
  (1/4 : ℂ) • (∑ i, ∑ j, (↑(realify h B j i) : ℂ) •
    (generator n i * generator n j)) + (B.trace / 2) • (1 : Mat n)

end IndexGeometry.GEO12.KahlerLift

namespace Specs.IndexGeometry.GEO12.KahlerLift
open _root_.IndexGeometry.GEO12.Spin _root_.IndexGeometry.GEO12.KahlerLift
open scoped Matrix ContDiff Matrix.Norms.Elementwise

def parity : Prop := ∀ n : ℕ, Even n →
  volumeMatrix n = Matrix.diagonal (fun I : Word n => (-1 : ℂ) ^ I.card)

/-- The exterior representation on (0,1)-covectors (identified by the
metric with the defining representation) is specified by its vacuum and
intertwining of the wedge generators. Smooth extension in matrix entries. -/
def canonical : Prop := ∀ n : ℕ, ∀ h : Even n,
  ∃ F : CM n → Mat n, ContDiff ℝ ∞ F ∧ F 1 = 1 ∧
    ∀ U : CM n, Uᴴ * U = 1 →
      LiftElement true (realify h U) (F U) U.det ∧
      (∀ B, SpinPair n (realify h U) B →
        ‖B ∅ ∅‖ = 1 ∧ (B ∅ ∅)⁻¹ ^ 2 = U.det ∧ F U = (B ∅ ∅)⁻¹ • B) ∧
      (∀ I, F U I ∅ = if I = ∅ then 1 else 0) ∧
      (∀ j : Fin (n/2), F U * creation n j = wedgeColumn U j * F U) ∧
      ∀ V : CM n, Vᴴ * V = 1 → F (U * V) = F U * F V

/-- The exterior connection annihilates the vacuum and acts on every
wedge product by the derivation rule with infinitesimal action B. -/
def connection : Prop := ∀ n : ℕ, ∀ h : Even n, ∀ B : CM n, Bᴴ = -B →
  (∀ I, liftedForm h B I ∅ = 0) ∧
  ∀ j : Fin (n/2), liftedForm h B * creation n j - creation n j * liftedForm h B =
    wedgeColumn B j

end Specs.IndexGeometry.GEO12.KahlerLift
