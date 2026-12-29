import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatRelaxation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralPush

noncomputable section
open scoped ENNReal NNReal
namespace A056.Flat
attribute [local instance] group uniform topology compatible

def boxClamp {N : ℕ} (a b x : E N) : E N :=
  WithLp.toLp 2 (fun i => max (a i) (min (b i) (x i)))

def flatFactor (L : ℝ≥0) (m : ℤ) : ℝ≥0 := max (L ^ m.toNat) (L ^ (m+1).toNat)

section
variable [Fact IntegerFlatMetric.Spec.laws] [Fact PolyhedralOperations.Spec.boundary]
variable {N : ℕ}

def ExtendsPush (f : E N → E N) (L : ℝ≥0)
    (P : ∀ m : ℤ, PolyhedralChain N m →+ PolyhedralChain N m)
    (F : ∀ m : ℤ, Chain N m →+ Chain N m) : Prop :=
  ∀ m : ℤ, LipschitzWith (flatFactor L m) (F m) ∧
    (∀ T : PolyhedralChain N m, IsPushLimit T.val f (P m T).val ∧
      F m (embed T) = embed (P m T)) ∧
    ∀ A : Chain N m, boundary (F m A) = F (m-1) (boundary A) ∧
      mass (F m A) ≤ (L : ℝ≥0∞) ^ m.toNat * mass A ∧
      norm (F m A) ≤ (flatFactor L m : ℝ≥0∞) * norm A

def BoxApprox {m : ℤ} (K : Set (E N)) (A : Chain N m) : Prop :=
  mass A < ∞ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : PolyhedralChain N m,
    T.val ∈ polyhedralIn K m ∧ norm (embed T - A) < ε ∧
      polyhedralMass T < mass A + ε ∧ mass A < polyhedralMass T + ε
end

namespace Spec

def properties : Prop := realization ∧ testAction ∧ relaxation

def pushforward : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
    ∀ {N : ℕ} {f : E N → E N} {L : ℝ≥0}, LipschitzWith L f →
      PolyhedralPush.PiecewiseAffine f → ∃ P F, ExtendsPush f L P F

def boxes : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
    ∀ {N : ℕ} {K : Set (E N)}, IsChainBox K →
      ∃ a b : E N, (∀ i, a i ≤ b i) ∧ K = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} ∧
        LipschitzWith 1 (boxClamp a b) ∧ PolyhedralPush.PiecewiseAffine (boxClamp a b) ∧
        Set.range (boxClamp a b) ⊆ K ∧ Set.EqOn (boxClamp a b) id K ∧
        ∃ P F, ExtendsPush (boxClamp a b) 1 P F ∧ ∀ m : ℤ,
          (∀ T, (P m T).val ∈ polyhedralIn K m) ∧
          (∀ A, F m A ∈ inSet K m) ∧
          ∀ A ∈ inSet K m, F m A = A ∧ boundary A ∈ inSet K (m-1) ∧
            BoxApprox K A ∧ BoxApprox K (boundary A)

end Spec
end A056.Flat
