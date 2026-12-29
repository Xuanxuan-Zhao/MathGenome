import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PolyExhaustion
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SectionTopology
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ClosedPush

noncomputable section
open TopologicalSpace
universe u
namespace FourVolumes.AN05.PolyhedronLift

variable {X : TopCat.{u}} {A : ComplexSpace X}

abbrev stageOpen (s : PolyhedralStage A) : Opens X := ⟨s.W,s.openW⟩

/-- Ambient chart polydiscs with the whole embedded trace of their closures
in the smaller stage. -/
def Refines (s t : PolyhedralStage A) (K : Set X) (D : Set (Cn t.n)) : Prop :=
  ∃ B : Set (Set (Cn t.n)), B.Finite ∧
    K ⊆ tupleValue A t.F ⁻¹' (⋃ b ∈ B, b) ∧
    ∀ b ∈ B, (∃ a r, b = polydisc a r) ∧ closure b ⊆ D ∧
      t.W ∩ tupleValue A t.F ⁻¹' closure b ⊆ s.W ∧
      ∃ e : AnalyticChart A.toLocalComplexSheaf t.n,
        closure b ⊆ (e.ambient : Set _) ∧
        (e.domain : Set X) = t.W ∩ tupleValue A t.F ⁻¹' (e.ambient : Set _) ∧
        ∀ y, e.coord y = tupleValue A t.F y.val

/-- K may be the union of any finite family of compact chart tests.
The direct image on U is written out as sections on its inverse image P
in the larger stage. The two restriction identities specify the germ
on a whole neighborhood of the compact inverse image. -/
def liftType : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X) (s t : PolyhedralStage A), s.Extends t →
  ∀ (F : Modules A.ring), coherent F → ∀ K : Set X, IsCompact K → K ⊆ s.W →
  ∃ (i : Fin s.n ↪ Fin t.n) (c : Fin s.n → ℂ) (a : ℝ)
    (r₀ r : Polyradius t.n) (U : Opens (Cn t.n)) (P : Opens X),
    (∀ j, c j ≠ 0 ∧ t.F (i j) = A.scalar ⊤ (c j) * s.F j) ∧
    0 < a ∧ a < 1 ∧ (∀ j, r.val j ≤ r₀.val j ∧ r₀.val j < 1) ∧
    closedPolydisc 0 r = closedPolydisc 0 r₀ ∩ {z | ∀ j, ‖z (i j) / c j‖ ≤ a} ∧
    tupleValue A t.F '' K ⊆ polydisc 0 r ∧
    Refines s t K (polydisc 0 r) ∧
    closedPolydisc 0 r ⊆ (U : Set _) ∧ (∀ z ∈ U, ∀ j, ‖z j‖ < 1) ∧
    (P : Set X) = t.W ∩ tupleValue A t.F ⁻¹' (U : Set _) ∧
    (let L := t.W ∩ tupleValue A t.F ⁻¹' closedPolydisc 0 r
     IsCompact L ∧ IsClopen {x : L | x.val ∈ s.W}) ∧
    ∃ N : Opens X, (N : Set X) = (P : Set X) \ s.W ∧
      ∃ h : N ≤ P, ∀ f : Sections F (stageOpen s), ∃ g : Sections F P,
        restrict F (inf_le_left : P ⊓ stageOpen s ≤ P) g =
          restrict F inf_le_right f ∧ restrict F h g = 0
end FourVolumes.AN05.PolyhedronLift
