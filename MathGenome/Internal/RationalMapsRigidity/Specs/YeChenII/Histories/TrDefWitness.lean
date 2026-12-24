import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs
import Mathlib.Data.Nat.Find
import Mathlib.Order.WithBot

open Filter
open scoped Topology

namespace YeChenII.TrDefWitnessSpec

open DiskSpec (S sphericalDisk sphericalDist sphereSphericalDeriv SphereUnivalentOn)
open DegreeDefsSpec (criticalSet)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)
open LimitSpec (FreeUltrafilter freeFilter)

abbrev WeakWitness_type :=
  {d : ℕ} → Rat d → S → S → ℝ → ℝ → ℕ → (S → S) → Prop

/-- A weak witness at `p` with source center `xStar`, scale `s`, constant `B`,
time `L`, and inverse branch `I`. The inverse is specified on the whole
spherical disk, using a total representative there. -/
def WeakWitness : WeakWitness_type := fun {d} f xStar p s B L I =>
  2 ≤ d ∧ p ∈ criticalSet Set.univ f.val ∧ p ∈ juliaSet f ∧
  0 < s ∧ 8 ≤ B ∧ 1 ≤ L ∧
  SphereUnivalentOn (sphericalDisk p (s / B)) I ∧
  Set.EqOn (ratIterate f L ∘ I) id (sphericalDisk p (s / B)) ∧
  sphericalDist (I p) xStar ≤ B * s * sphereSphericalDeriv I p

abbrev StrongWitness_type :=
  {d : ℕ} → Rat d → S → S → ℝ → (S → ℝ) → ℝ → ℕ → (S → S) → Prop

/-- The clearance is in the prescribed positive units at every critical
point, along the orbit segment beginning at `I p` and ending before time `L`. -/
def StrongWitness : StrongWitness_type := fun f xStar p s units B L I =>
  WeakWitness f xStar p s B L I ∧
  (∀ c ∈ criticalSet Set.univ f.val, 0 < units c) ∧
  ∀ l < L, ∀ c ∈ criticalSet Set.univ f.val,
    units c / B ≤ sphericalDist (ratIterate f l (I p)) c

abbrev WeakWitnessSequence_type :=
  {d : ℕ} → FreeUltrafilter → Rat d → S → S → (ℕ → ℝ) → Prop

/-- One constant works along the ultrafilter, with times and inverse branches
chosen at each relevant index. -/
def WeakWitnessSequence : WeakWitnessSequence_type := fun u f xStar p s =>
  Tendsto s (freeFilter u) (𝓝 0) ∧
  ∃ B : ℝ, 8 ≤ B ∧
    ∀ᶠ n in freeFilter u, ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p (s n) B L I

abbrev StrongWitnessSequence_type :=
  {d : ℕ} → FreeUltrafilter → Rat d → S → S → (ℕ → ℝ) → (ℕ → S → ℝ) → Prop

/-- The clearance units may vary with the index and with the critical point. -/
def StrongWitnessSequence : StrongWitnessSequence_type := fun u f xStar p s units =>
  Tendsto s (freeFilter u) (𝓝 0) ∧
  ∃ B : ℝ, 8 ≤ B ∧
    ∀ᶠ n in freeFilter u, ∃ (L : ℕ) (I : S → S),
      StrongWitness f xStar p (s n) (units n) B L I

abbrev leastAdmissibleWitnessConstant_type := (ℝ → Prop) → WithTop ℕ

/-- The least admissible nonnegative integer constant, or infinity when the
predicate holds at no integer. Witness admissibility itself requires B ≥ 8. -/
noncomputable def leastAdmissibleWitnessConstant : leastAdmissibleWitnessConstant_type :=
  fun admissible => by
    classical
    exact if h : ∃ b : ℕ, admissible (b : ℝ) then (Nat.find h : WithTop ℕ) else ⊤

abbrev leastWeakWitnessConstant_type := {d : ℕ} → Rat d → S → S → ℝ → WithTop ℕ

noncomputable def leastWeakWitnessConstant : leastWeakWitnessConstant_type :=
  fun f xStar p s =>
    leastAdmissibleWitnessConstant fun B => ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p s B L I

abbrev leastStrongWitnessConstant_type :=
  {d : ℕ} → Rat d → S → S → ℝ → (S → ℝ) → WithTop ℕ

noncomputable def leastStrongWitnessConstant : leastStrongWitnessConstant_type :=
  fun f xStar p s units =>
    leastAdmissibleWitnessConstant fun B =>
      ∃ (L : ℕ) (I : S → S), StrongWitness f xStar p s units B L I

end YeChenII.TrDefWitnessSpec
