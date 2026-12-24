import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRoots
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Params

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace YeChenII.ClFiniteSpec

open DiskSpec (S)
open DegreeDefsSpec (criticalSet)
open RatdefsSpec ClRootsSpec ClParamdefsSpec ClProjectiveSpec

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

/-- Simple critical parameters for which the critical orbit indices through time `N`
have distinct values. -/
def finiteCriticalLocus (d N : ℕ) : Set (Rat d) :=
  {f ∈ simpleCriticalLocus d | Function.Injective
    (fun p : criticalSet univ f.val × Fin (N + 1) => ratIterate f p.2.val p.1.val)}

abbrev finiteCriticalLocus_type := (d N : ℕ) → Set (Rat d)

/-- A parameter with two selected critical points. The points may coincide, since
the two times in a collision can differ. -/
def CriticalPair (d : ℕ) :=
  {p : simpleCriticalLocus d × (S × S) //
    p.2.1 ∈ criticalSet univ p.1.val.val ∧ p.2.2 ∈ criticalSet univ p.1.val.val}

instance (d : ℕ) : TopologicalSpace (CriticalPair d) := by
  unfold CriticalPair
  infer_instance

/-- A collision valid on a neighborhood in the space of the two marked critical
points. Locally this is equality of the two holomorphically labeled orbit maps. -/
def CriticalCollisionGerm {d : ℕ} (n m : ℕ) (p : CriticalPair d) : Prop :=
  ∀ᶠ q : CriticalPair d in 𝓝 p,
    ratIterate q.val.1.val n q.val.2.1 = ratIterate q.val.1.val m q.val.2.2

def simpleCritical_discriminant_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d),
    ∃ (F : MvPolynomial (CoefficientIndex d) ℂ)
      (e : rationalCoefficientLocus d ≃ₜ Rat d),
      (∃ k, F.IsHomogeneous k) ∧
      (∀ p : rationalCoefficientLocus d,
        e p = representedRat (by omega) ⟨(pairCoefficients d).symm p.val.rep, p.property⟩) ∧
      simpleCriticalLocus d = e '' ((↑) ⁻¹' coefficientComplement (fun _ : Fin 1 => F))

def simpleCritical_properties_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → IsOpen (simpleCriticalLocus d) ∧
    IsPathConnected (simpleCriticalLocus d) ∧ Dense (simpleCriticalLocus d)

def criticalCollision_continuation_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (n m : ℕ) (γ : C(I, simpleCriticalLocus d))
    (p : CriticalPair d), p.val.1 = γ 0 → CriticalCollisionGerm n m p →
    ∃ (a b : C(I, S)), a 0 = p.val.2.1 ∧ b 0 = p.val.2.2 ∧
      ∀ t, ∃ q : CriticalPair d,
        q.val = (γ t, (a t, b t)) ∧ CriticalCollisionGerm n m q ∧
        (a t = b t ↔ p.val.2.1 = p.val.2.2)

def finiteCritical_properties_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ N : ℕ, IsOpen (finiteCriticalLocus d N) ∧
    Dense (finiteCriticalLocus d N)

end YeChenII.ClFiniteSpec
