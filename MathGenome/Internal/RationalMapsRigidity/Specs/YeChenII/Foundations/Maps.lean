import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Homogeneous
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Germs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.Mobius

noncomputable section

namespace YeChenII.MapsSpec

open DiskSpec (S SphereHolomorphicOn)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (localDegree)
open Set
open scoped BigOperators

def rational_iff_type : Prop :=
  ∀ f : S → S, (∃ (d : ℕ) (r : Rat d), r.val = f) ↔
    SphereHolomorphicOn univ f ∧ ¬ ∃ c : S, f = fun _ => c

def rat_holomorphic_type : Prop :=
  ∀ {d : ℕ} (r : Rat d), SphereHolomorphicOn univ r.val

def rat_nonconstant_type : Prop :=
  ∀ {d : ℕ} (r : Rat d), ¬ ∃ c : S, r.val = fun _ => c

def rat_degree_unique_type : Prop :=
  ∀ {d e : ℕ} (r : Rat d) (s : Rat e), r.val = s.val → d = e

def rat_localMultiplicity_type : Prop :=
  ∀ {d : ℕ} (r : Rat d) (p : S),
    D12Complex.RationalDegree.localMultiplicity r.val (r.val p) p = localDegree r.val p

def rat_fibers_finite_type : Prop :=
  ∀ {d : ℕ} (r : Rat d) (y : S), {p | r.val p = y}.Finite

def rat_fiber_total_type : Prop :=
  ∀ {d : ℕ} (r : Rat d) (y : S), ∃ A : Finset S,
    (∀ p, p ∈ A ↔ r.val p = y) ∧ ∑ p ∈ A, localDegree r.val p = d

def rat_surjective_type : Prop :=
  ∀ {d : ℕ} (r : Rat d), Function.Surjective r.val

def rat_localDegree_le_type : Prop :=
  ∀ {d : ℕ} (r : Rat d) (p : S), localDegree r.val p ≤ d

def rat_comp_type : Prop :=
  ∀ {d e : ℕ} (r : Rat d) (s : Rat e), ∃ t : Rat (d * e), t.val = r.val ∘ s.val

def rat_iterate_type : Prop :=
  ∀ {d : ℕ} (r : Rat d) (n : ℕ), ∃ t : Rat (d ^ n), t.val = ratIterate r n

def degree_one_iff_mobius_type : Prop :=
  ∀ f : S → S, (∃ r : Rat 1, r.val = f) ↔
    ∃ M : D12Complex.Mobius.Coefficients, D12Complex.Mobius.Regular M ∧
      f = D12Complex.Mobius.mobiusMap M

def rat_bijective_iff_type : Prop :=
  ∀ {d : ℕ} (r : Rat d), Function.Bijective r.val ↔ d = 1

def rat_fixedPoints_finite_type : Prop :=
  ∀ {d : ℕ} (r : Rat d), r.val ≠ id → {p | r.val p = p}.Finite

end YeChenII.MapsSpec
