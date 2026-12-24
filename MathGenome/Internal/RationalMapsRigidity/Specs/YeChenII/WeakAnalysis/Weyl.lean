import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs

open MeasureTheory Set

namespace YeChenII.WeylSpec

open DiskSpec QcSpec

/-- A locally integrable distributional solution of the homogeneous Cauchy–Riemann
equation has a holomorphic representative, unique on its open domain. -/
def holomorphic_representative : Prop :=
  ∀ {U : Set ℂ} {u : ℂ → ℂ}, HasWeakDbar U u 0 →
    ∃ v : ℂ → ℂ, HolomorphicOn U v ∧ v =ᵐ[planeArea.restrict U] u ∧
      ∀ w : ℂ → ℂ, HolomorphicOn U w → w =ᵐ[planeArea.restrict U] u → EqOn w v U

/-- A continuous distributional solution is itself holomorphic. -/
def holomorphic_of_continuous : Prop :=
  ∀ {U : Set ℂ} {u : ℂ → ℂ}, HasWeakDbar U u 0 → ContinuousOn u U → HolomorphicOn U u

end YeChenII.WeylSpec
