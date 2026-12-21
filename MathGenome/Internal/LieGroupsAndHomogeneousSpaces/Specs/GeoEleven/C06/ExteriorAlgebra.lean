import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ExteriorDerivative

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ExteriorAlgebra

open Specs.GeoEleven.Forms

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Transport a form along equality of its degrees. -/
def regradeValue {p q : ℕ} (h : p = q) (α : FormValue (M := M) I p ℝ) :
    FormValue (M := M) I q ℝ :=
  h ▸ α

set_option linter.checkUnivs false in
def regradeType :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {p q : ℕ}, p = q →
    FormValue (M := M) I p ℝ → FormValue (M := M) I q ℝ

def wedge_smoothType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {p q : ℕ}
    (α : FormValue (M := M) I p ℝ) (β : FormValue (M := M) I q ℝ),
    IsSmoothValue I α → IsSmoothValue I β → IsSmoothValue I (wedgeValue I α β)

def wedge_assocType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {p q r : ℕ}
    (α : FormValue (M := M) I p ℝ) (β : FormValue (M := M) I q ℝ)
    (γ : FormValue (M := M) I r ℝ),
    regradeValue I (Nat.add_assoc p q r) (wedgeValue I (wedgeValue I α β) γ) =
      wedgeValue I α (wedgeValue I β γ)

def wedge_oneType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {p : ℕ} (α : FormValue (M := M) I p ℝ),
    wedgeValue I α (ofFunctionValue I (fun _ => 1)) = α

def one_wedgeType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {p : ℕ} (α : FormValue (M := M) I p ℝ),
    regradeValue I (Nat.zero_add p) (wedgeValue I (ofFunctionValue I (fun _ => 1)) α) = α

def wedge_commType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {p q : ℕ}
    (α : FormValue (M := M) I p ℝ) (β : FormValue (M := M) I q ℝ),
    regradeValue I (Nat.add_comm p q) (wedgeValue I α β) =
      ((-1 : ℝ) ^ (p * q)) • wedgeValue I β α

def pullback_wedgeType : Prop :=
  ∀ {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) {p q : ℕ} (f : M → N)
    (α : FormValue (M := N) J p ℝ) (β : FormValue (M := N) J q ℝ),
    pullbackValue I J f (wedgeValue J α β) =
      wedgeValue I (pullbackValue I J f α) (pullbackValue I J f β)

def exteriorDerivative_wedgeType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {p q : ℕ}
    (α : FormValue (M := M) I p ℝ) (β : FormValue (M := M) I q ℝ),
    IsSmoothValue I α → IsSmoothValue I β →
    exteriorDerivativeValue I (wedgeValue I α β) =
      regradeValue I (by omega : (p + 1) + q = (p + q) + 1)
        (wedgeValue I (exteriorDerivativeValue I α) β) +
      ((-1 : ℝ) ^ p) • wedgeValue I α (exteriorDerivativeValue I β)

def isSmooth_unitType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H),
    IsSmoothValue I (ofFunctionValue I (fun _ : M => (1 : ℝ)))

end

end Specs.GeoEleven.ExteriorAlgebra
