import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomRealization

noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Bundles
open scoped OnePoint
namespace IndexGeometry.TOP05.OrientedThomPlaneQuotientSpec
open ThomHomologySpec ThomLevels Cohomology

def predecessor : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A) (c : RankOneSpec.Coordinate A R)
    (t : Tables A) e g, fiberClass A R c t e g →
    {e.symm ∞} = Set.range (Projective.inclusion (K := ℂ) (Nat.le_succ 0))

def chartExists : Prop :=
  ∀ (e : LineSpaces.CP ≃ₜ Sphere) (X : BasedSpace.{0}), ∃ q, quotientChart e X q

def doubleCW : Prop :=
  ∀ X : CW.{0}, IsObject (suspension (suspension X.val))

def fibers : Prop :=
  ∀ (e : LineSpaces.CP ≃ₜ Sphere) (X : BasedSpace.{0}) q, quotientChart e X q →
    Function.Surjective q ∧
    (∀ p x, q (p,x) = (suspension (suspension X)).point ↔ p = e.symm ∞ ∨ x = X.point) ∧
    Set.InjOn q {z | z.1 ≠ e.symm ∞ ∧ z.2 ≠ X.point}

def natural : Prop :=
  ∀ (e : LineSpaces.CP ≃ₜ Sphere) (X Y : BasedSpace.{0}) q qY,
    quotientChart e X q → quotientChart e Y qY → ∀ (a : BasedMap X Y) p x,
    suspMap (suspMap a) (q (p,x)) = qY (p,a x)

end IndexGeometry.TOP05.OrientedThomPlaneQuotientSpec
