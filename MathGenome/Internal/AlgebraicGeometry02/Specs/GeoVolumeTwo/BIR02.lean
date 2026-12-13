import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BirDivisors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothDimensionStrata

open AlgebraicGeometry CategoryTheory Order
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.SchemeFoundations.SmoothDimensionStrata
open GeoVolumeTwo.Birational
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.BIR02

/-- Sum over the prime divisors whose closures contain the centre.
Only primes meeting a fixed affine neighbourhood of its generic point contribute. -/
def boundaryWeight {X : Scheme.{u}} (I : X.IdealSheafData) (D : QDiv X) : ℚ := by
  classical
  exact ∑ᶠ y : X, if (I.support : Set X) ⊆ closure {y} then D.val y else 0

/-- BIR02, evaluated at every prime divisor of the blowup. The reduced
exceptional divisor has coefficient one precisely over the centre.
The compatible canonical choices and the pullback of K+D are taken
component by component, allowing disconnected smooth schemes. -/
def discrepancy : Prop := by
  classical
  exact ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (I : X.IdealSheafData)
    [Smooth (i I ≫ s)] [IrreducibleSpace (Z I)] (c : ℕ),
    2 ≤ c → ConstantCodimension (i I) c →
    ∀ (D K : QDiv X) (T L P : QDiv (B I)),
      CoordinateCrossings s D I c →
      IsStrictTransform (π I) I.support.compl D T →
      ComponentCompatible s (π I) K L →
      ComponentPullback (π I) (K + D) P →
      ∀ x : B I, coheight x = 1 →
        L.val x + T.val x = P.val x +
          (if π I x ∈ I.support then (c : ℚ) - 1 - boundaryWeight I D else 0)

end Specs.GeoVolumeTwo.BIR02
