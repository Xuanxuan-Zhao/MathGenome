import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.Topology.MetricSpace.UniformConvergence

open scoped BigOperators Topology

noncomputable section
universe u

namespace YeChenII.RatdefsSpec

open YeChenII.DiskSpec (S sphereFinite sphereInfty sphericalDist)

abbrev BinaryForm_type := ℕ → Type

/-- Coefficients in the basis (X^iY^{d-i}) of degree (d) binary forms. -/
abbrev BinaryForm : BinaryForm_type := fun d => Fin (d + 1) → ℂ

abbrev evalBinaryForm_type := {d : ℕ} → BinaryForm d → ℂ → ℂ → ℂ

def evalBinaryForm : evalBinaryForm_type := fun {d} A X Y =>
  ∑ i : Fin (d + 1), A i * (X ^ (i : ℕ) * Y ^ (d - (i : ℕ)))

abbrev HomogeneousPair_type := ℕ → Type

abbrev HomogeneousPair : HomogeneousPair_type := fun d => BinaryForm d × BinaryForm d

abbrev IsAdmissible_type := {d : ℕ} → HomogeneousPair d → Prop

/-- The two forms have no common zero at a nonzero representative of a projective point. -/
def IsAdmissible : IsAdmissible_type := fun M =>
  ∀ X Y : ℂ, (X, Y) ≠ 0 → evalBinaryForm M.1 X Y ≠ 0 ∨ evalBinaryForm M.2 X Y ≠ 0

abbrev AdmissiblePair_type := ℕ → Type

abbrev AdmissiblePair : AdmissiblePair_type := fun d => {M : HomogeneousPair d // IsAdmissible M}

abbrev projectivePoint_type := ℂ → ℂ → S

/-- The point ([X:Y]), used for nonzero pairs of coordinates. -/
def projectivePoint : projectivePoint_type := fun X Y =>
  if Y = 0 then sphereInfty else sphereFinite (X / Y)

abbrev sphereRepresentative_type := S → ℂ × ℂ

/-- The representatives ((1,0)) at infinity and ((z,1)) at finite points. -/
def sphereRepresentative : sphereRepresentative_type := fun p =>
  OnePoint.elim p (1, 0) (fun z => (z, 1))

abbrev evalHomogeneousPair_type := {d : ℕ} → AdmissiblePair d → S → S

def evalHomogeneousPair : evalHomogeneousPair_type := fun M p =>
  let (X, Y) := sphereRepresentative p
  projectivePoint (evalBinaryForm M.val.1 X Y) (evalBinaryForm M.val.2 X Y)

abbrev ScalarEquivalent_type := {d : ℕ} → AdmissiblePair d → AdmissiblePair d → Prop

def ScalarEquivalent : ScalarEquivalent_type := fun M N =>
  ∃ c : ℂ, c ≠ 0 ∧ N.val = c • M.val

abbrev Rat_type := ℕ → Type

/-- Actual sphere functions represented by admissible pairs of positive degree. -/
abbrev Rat : Rat_type := fun d =>
  {f : S → S // 1 ≤ d ∧ ∃ M : AdmissiblePair d, f = evalHomogeneousPair M}

abbrev ratCoeFun_type := (d : ℕ) → CoeFun (Rat d) (fun _ => S → S)

@[instance_reducible] def ratCoeFun : ratCoeFun_type := fun _ => ⟨Subtype.val⟩

abbrev representedRat_type := {d : ℕ} → 1 ≤ d → AdmissiblePair d → Rat d

def representedRat : representedRat_type := fun hd M =>
  ⟨evalHomogeneousPair M, hd, M, rfl⟩

/-- The chordal metric has the canonical sphere topology. Its uniformity also
gives uniform convergence for (d_\# = \arcsin) of chordal distance. -/
@[instance_reducible] def chordalMetric : MetricSpace S :=
  Classical.choose D12Complex.Chordal.chordal_metric

attribute [local instance] chordalMetric

abbrev ratTopology_type := (d : ℕ) → TopologicalSpace (Rat d)

@[instance_reducible] def ratTopology : ratTopology_type := fun d =>
  TopologicalSpace.induced (fun f : Rat d => UniformFun.ofFun f.val) inferInstance

abbrev ratIterate_type := {d : ℕ} → Rat d → ℕ → S → S

def ratIterate : ratIterate_type := fun f n => f.val^[n]

def evalBinaryForm_scale_type : Prop :=
  ∀ {d : ℕ} (A : BinaryForm d) (c X Y : ℂ),
    evalBinaryForm A (c * X) (c * Y) = c ^ d * evalBinaryForm A X Y

def evalHomogeneousPair_projectivePoint_type : Prop :=
  ∀ {d : ℕ} (M : AdmissiblePair d) (X Y : ℂ), (X, Y) ≠ 0 →
    evalHomogeneousPair M (projectivePoint X Y) =
      projectivePoint (evalBinaryForm M.val.1 X Y) (evalBinaryForm M.val.2 X Y)

def scalarEquivalent_equivalence_type : Prop :=
  ∀ d : ℕ, Equivalence (@ScalarEquivalent d)

def evalHomogeneousPair_eq_of_scalarEquivalent_type : Prop :=
  ∀ {d : ℕ} {M N : AdmissiblePair d}, ScalarEquivalent M N →
    evalHomogeneousPair M = evalHomogeneousPair N

def rat_tendsto_iff_type : Prop :=
  ∀ {d : ℕ} {ι : Type u} (l : Filter ι) (F : ι → Rat d) (f : Rat d),
    Filter.Tendsto F l (@nhds (Rat d) (ratTopology d) f) ↔
      ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ p : S, sphericalDist ((F i).val p) (f.val p) < ε

end YeChenII.RatdefsSpec
