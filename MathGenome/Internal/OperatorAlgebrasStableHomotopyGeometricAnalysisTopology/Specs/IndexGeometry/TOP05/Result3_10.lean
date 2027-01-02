import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A4

noncomputable section
namespace IndexGeometry.TOP05.RealBottSpec
open RealSpec RealGluingSpec AntipodalSpec EightfoldSpec ClassicalGroups
open JointTopology.Bundles.Clutch
universe u

/-- KO in degree -r at the point, using the equator-based r-sphere. -/
def coefficients : Prop :=
  Function.Bijective (BundleKSpec.rankAt ℝ ()) ∧
  (∀ b : Rim 1, Nonempty (red ℝ b ≃+ ZMod 2)) ∧
  (∀ b : Rim 2, Nonempty (red ℝ b ≃+ ZMod 2)) ∧
  (∀ b : Rim 3, Subsingleton (red ℝ b)) ∧
  (∀ b : Rim 4, Nonempty (red ℝ b ≃+ ℤ)) ∧
  ∀ j : ℕ, 4 ≤ j → j ≤ 6 → ∀ b : Rim (j+1), Subsingleton (red ℝ b)

/-- Identify a fixed suspension with ordinary reduced real bundle theory
by restriction of complexification to the kernel of evaluation. -/
def Comparison (P : Pointed.{u}) : Prop :=
  ∃ h : P.action = fixed P.base,
    ∃ (e : BundleKSpec.Group ℝ P.base ≃+ KR0 P.action)
      (r : BundleKSpec.reduced ℝ P.base ≃+ reduced P),
      (∀ V E, Form V E → e (BundleKSpec.ofBundle V) =
        ofBundle _ (h.symm ▸ E : RealBundle P.action)) ∧
      ∀ z, (r z).val = e z.val

/-- Positive degrees are transported to fixed suspensions by successive
exterior products with the same coefficient. -/
inductive Transport (c : reduced D) (P : Pointed.{u}) : ℤ → Prop
| base (q : ℤ) (hq : q ≤ 0) (e : Comparison (suspended q P)) : Transport c P q
| step (q : ℤ) (p : Periodic c P q) (t : Transport c P (q-8)) : Transport c P q

def periodicity : Prop :=
  ∃ (d : EightfoldSpec.KO) (c : reduced D), Realifies d c ∧
    ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (A : Set X) (ha : IsClosed A),
      let P := pairSpace (fixed X) A ha (fun _ h => h)
      (∀ q : ℤ, q ≤ 0 → Comparison (suspended q P)) ∧
      ∀ q : ℤ, Periodic c P q ∧ Transport c P q

/-- The sphere models for the coefficients agree with the grading used
in periodicity, at the quotient of the point by the empty set. -/
def pointPair := pairSpace (fixed Unit) ∅ isClosed_empty (fun _ h => h)

def pointModels : Prop :=
  Nonempty (graded 0 pointPair ≃+ BundleKSpec.KO0 Unit) ∧
  (∀ j : ℕ, ∃ b : Rim (j+1), Nonempty (graded (-↑(j+1 : ℕ)) pointPair ≃+ red ℝ b)) ∧
  Nonempty (graded (-8) pointPair ≃+ EightfoldSpec.KO)

end IndexGeometry.TOP05.RealBottSpec
