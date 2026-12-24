import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CoefficientLaws

open Set Filter MeasureTheory
open scoped Topology

namespace YeChenII.BaseTransportSpec

open GermSpec ChangeSpec CompactConvergenceSpec CoefficientLawsSpec LimitSpec

/-- Strong local convergence of coefficient representatives on either model.
Only compact subsets eventually lying in the domains of definition are tested. -/
def ModelCoefficientTendstoLocallyL1 {ι : Type*} {M : Model}
    (l : Filter ι) (domains : ι → Set M.Point) (v : ι → M.Point → ℂ)
    (U : Set M.Point) (ν : M.Point → ℂ) : Prop :=
  EventuallyContainsCompacts l domains U ∧
  ∀ K : Set M.Point, IsCompact K → K ⊆ U →
    IntegrableOn ν K (area M) ∧ (∀ᶠ i in l, IntegrableOn (v i) K (area M)) ∧
    Tendsto (fun i => ∫ x in K, ‖v i x - ν x‖ ∂area M) l (𝓝 0)

def ModelCoefficientTendstoLocallyL1_type :=
  ∀ {ι : Type*} {M : Model}, Filter ι → (ι → Set M.Point) →
    (ι → M.Point → ℂ) → Set M.Point → (M.Point → ℂ) → Prop

/-- Transport for a holomorphic limit nonconstant on each component. In
particular, moving maps need only land in the field domain eventually on
each compact subset of the limit domain. -/
def baseTransport_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : Set M.Point} {W : Set N.Point} {domains : ι → Set M.Point}
    {G : ι → M.Point → N.Point} {g : M.Point → N.Point}
    (v : ι → AEEqFun N.Point ℂ ((area N).restrict W))
    (ν : AEEqFun N.Point ℂ ((area N).restrict W)),
    HolomorphicConvergence l domains G D g →
    ComponentwiseNonconstant D g → IsOpen W → MapsTo g D W →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ᵐ y ∂(area N).restrict W, ‖v i y‖ ≤ C) →
    ModelCoefficientTendstoLocallyL1 l (fun _ => W) (fun i y => v i y) W ν →
    ModelCoefficientTendstoLocallyL1 l (fun i => domains i ∩ G i ⁻¹' W)
      (fun i => coefficientPull (G i) (v i)) D (coefficientPull g ν)

/-- Transport with the local univalence hypothesis, expressed as local degree one. -/
def baseTransportLocallyUnivalent_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : Set M.Point} {W : Set N.Point} {domains : ι → Set M.Point}
    {G : ι → M.Point → N.Point} {g : M.Point → N.Point}
    (v : ι → AEEqFun N.Point ℂ ((area N).restrict W))
    (ν : AEEqFun N.Point ℂ ((area N).restrict W)),
    HolomorphicConvergence l domains G D g →
    (∀ x ∈ D, degree g x = 1) → IsOpen W → MapsTo g D W →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ᵐ y ∂(area N).restrict W, ‖v i y‖ ≤ C) →
    ModelCoefficientTendstoLocallyL1 l (fun _ => W) (fun i y => v i y) W ν →
    ModelCoefficientTendstoLocallyL1 l (fun i => domains i ∩ G i ⁻¹' W)
      (fun i => coefficientPull (G i) (v i)) D (coefficientPull g ν)

/-- The values of the limiting pullback at the isolated critical points are arbitrary. -/
def baseTransportCriticalValues_type : Prop :=
  ∀ {M N : Model} {D : Set M.Point} {g : M.Point → N.Point}
    (ν : N.Point → ℂ) (u : M.Point → ℂ),
    Holomorphic D g → ComponentwiseNonconstant D g →
    EqOn u (coefficientPull g ν) (D \ criticalPoints D g) →
    u =ᵐ[(area M).restrict D] coefficientPull g ν

/-- An a.e. relation between the actual fields passes to their strong limits.
The maps in this relation may, in particular, be chart representations of iterates
or inverse branches with arbitrary filtered times. -/
def baseTransportIntertwining_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {D : Set M.Point} {W : Set N.Point} {domains src : ι → Set M.Point}
    {G : ι → M.Point → N.Point} {g : M.Point → N.Point}
    (v : ι → AEEqFun N.Point ℂ ((area N).restrict W))
    (ν : AEEqFun N.Point ℂ ((area N).restrict W))
    (u : ι → M.Point → ℂ) (μ : M.Point → ℂ),
    HolomorphicConvergence l domains G D g →
    (∀ x ∈ D, degree g x = 1) → IsOpen W → MapsTo g D W →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ᵐ y ∂(area N).restrict W, ‖v i y‖ ≤ C) →
    ModelCoefficientTendstoLocallyL1 l (fun _ => W) (fun i y => v i y) W ν →
    ModelCoefficientTendstoLocallyL1 l src u D μ →
    (∀ᶠ i in l, u i =ᵐ[(area M).restrict (src i ∩ (domains i ∩ G i ⁻¹' W))]
      coefficientPull (G i) (v i)) →
    μ =ᵐ[(area M).restrict D] coefficientPull g ν

end YeChenII.BaseTransportSpec
