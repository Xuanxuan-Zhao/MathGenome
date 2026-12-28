import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_13

noncomputable section
open P202Specs.CupProduct Bundle
namespace JointTopology.Characteristic
open ProjectiveFormula BOrientationSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe w
variable {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
  {X : Type w} [TopologicalSpace X]

/-- The constant term 1 and all positive-index classes, indexed by the
exponents r-i of the projective relation. -/
def total (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
    (V : VBundle K X) : HStar R (TopCat.of X) :=
  letI := (μ.ring (TopCat.of X)).gradedRing
  1 + ∑ j, liftCoeff V (coeff μ std V) j

def Whitney (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
    (V W : VBundle K X) : Prop :=
  letI := (μ.ring (TopCat.of X)).gradedRing
  total μ std (V.sum W) = total μ std V * total μ std W

def whitneyRealType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} (ZMod 2)) {B : Type w} [TopologicalSpace B]
    (V W : VBundle ℝ B), Whitney μ (d := 1) (fun z => z 0) V W

def whitneyComplexType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {B : Type w} [TopologicalSpace B]
    (V W : VBundle ℂ B), Whitney μ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) V W

variable (V : VBundle ℝ X)
abbrev LineCore := VectorBundleCore ℝ X ℝ (Chart V)

def lineOfCore (A : LineCore V) : VBundle ℝ X where
  F := ℝ
  E := A.Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup ℝ)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ ℝ)

/-- D uses the top exterior power representation. S is the real line
associated to the two-sheeted cover of orientations by the sign representation:
its transitions restrict to permutations of {+1,-1}. -/
def DetAndOrientation (D S : LineCore V) : Prop :=
  (∀ i, D.baseSet i = i.val.baseSet ∧ S.baseSet i = i.val.baseSet) ∧
  ∀ i j : Chart V, ∀ x, ∀ h : x ∈ i.val.baseSet ∩ j.val.baseSet,
    let g := (frame V i x h.1).trans (frame V j x h.2).symm
    (∀ t, D.coordChange i j x t = (LinearEquiv.det g.toLinearEquiv).val * t) ∧
    (∀ t, S.coordChange i j x t = (LinearSignSpec.sign g : ℝ) * t) ∧
    (V.rank = 0 → ∀ t, S.coordChange i j x t = t)

def whitneyDetType : Prop :=
  ∀ {B : Type w} [TopologicalSpace B] (W : VBundle ℝ B),
    ∃ D S : LineCore W, DetAndOrientation W D S ∧
      ∀ μ : NaturalCohomologyRing.{0,w} (ZMod 2),
        sw μ W 1 = sw μ (lineOfCore W D) 1 ∧ sw μ W 1 = sw μ (lineOfCore W S) 1
end JointTopology.Characteristic
