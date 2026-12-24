import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDisks
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Julia

open Set
open scoped Topology

namespace YeChenII.ClMotionliftSpec

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (criticalSet localDegree)
open DynSpec (fatouSet)
open ClBallSpec (ParameterBall)
open ClRecorddefsSpec (BasinRecords ConstantBasinDataDisk)
open ClParamdefsSpec (ParameterSpace IsHolomorphicMotion)

abbrev basinMotionDomain_type := {d : ℕ} → Rat d → Set S

/-- The Fatou set with the full forward and backward critical grand orbit deleted. -/
def basinMotionDomain : basinMotionDomain_type := fun f =>
  fatouSet f \ {x | ∃ c ∈ criticalSet univ f.val,
    ∃ a b : ℕ, ratIterate f b x = ratIterate f a c}

def iterateCriticalValues_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (l : ℕ),
    ratIterate f l '' criticalSet univ (ratIterate f l) =
      ⋃ j ∈ Icc 1 l, ratIterate f j '' criticalSet univ f.val

/-- The lift is defined throughout the given disk. Its trajectory is the unique
continuous lift at every time whose terminal point lies in the trapping set. -/
def basinMotionLift_type : Prop :=
  ∀ {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base),
    let C := R.toBasinCoordinates
    let f := C.rat base
    let X₀ := C.trappingSet base
    let E := basinMotionDomain f
    let T := Metric.ball (0 : ParameterSpace 1) D.radius
    let e := (OrthonormalBasis.singleton (Fin 1) ℂ).repr
    let b : T → C.domain := fun t =>
      ⟨D.parameter (e.symm t.val), D.mapsTo (by
        rw [Metric.mem_ball, ← e.symm.map_zero, e.symm.dist_map]
        exact t.property)⟩
    let zero : T := ⟨0, Metric.mem_ball_self D.radius_pos⟩
    (fatouSet f).Nonempty →
    fatouSet f = ⋃ l : ℕ, ratIterate f l ⁻¹' X₀ →
    Dense E ∧
    ∃ hf : MapsTo f.val E E,
    ∃ (h₀ : ℂ → S → S) (h : ParameterSpace 1 → E → S),
      (∀ (t : T) (j : ClRecorddefsSpec.BasinPhase B) x,
        x ∈ (C.phaseChart j).disk base.val (C.phaseRadius j.1) →
        h₀ (e.symm t.val) x =
          ((C.phaseChart j).chart.symm
            ((b t).val, ((C.phaseChart j).chart (base.val, x)).2)).2) ∧
      IsHolomorphicMotion 0 D.radius 0 E h ∧
      (∀ (t : T) (x : E),
        h t.val ⟨f.val x.val, hf x.property⟩ = (C.rat (b t)).val (h t.val x)) ∧
      (∀ (t : T) (x : E), x.val ∈ X₀ → h t.val x = h₀ (e.symm t.val) x.val) ∧
      (∀ (x : E) (l : ℕ), ratIterate f l x.val ∈ X₀ →
        (∀ (t : T) y, ratIterate (C.rat (b t)) l y = h₀ (e.symm t.val) (ratIterate f l x.val) →
          localDegree (ratIterate (C.rat (b t)) l) y = 1) ∧
        (∀ t : T, ratIterate (C.rat (b t)) l (h t.val x) =
          h₀ (e.symm t.val) (ratIterate f l x.val)) ∧
        ∀ g : C(T, S), g zero = x.val →
          (∀ t : T, ratIterate (C.rat (b t)) l (g t) =
            h₀ (e.symm t.val) (ratIterate f l x.val)) →
          ∀ t : T, g t = h t.val x)

end YeChenII.ClMotionliftSpec
