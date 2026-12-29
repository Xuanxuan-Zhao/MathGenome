import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Sobolev.Minors

noncomputable section
open MeasureTheory Filter VariationalNotes.Sobolev Minors
open scoped NNReal Topology

namespace A056.MinorContinuity

def jac {d q : ℕ} (f : E d → E q) (x : E d) : Gradient q d :=
  WithLp.toLp 2 fun ij => fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ ij.2) ij.1

def WeakStar {d : ℕ} (U : Set (E d)) (g : ℕ → E d → ℝ) (h : E d → ℝ) : Prop :=
  (∃ C : ℝ, (∀ n, ∀ x ∈ U, ‖g n x‖ ≤ C) ∧ ∀ x ∈ U, ‖h x‖ ≤ C) ∧
  ∀ w : E d → ℝ, IntegrableOn w U volume →
    (∀ n, IntegrableOn (fun x => w x * g n x) U volume) ∧
    IntegrableOn (fun x => w x * h x) U volume ∧
    Tendsto (fun n => ∫ x in U, w x * g n x) atTop (𝓝 (∫ x in U, w x * h x))

namespace Spec

def minorsWeakStar : Prop :=
  ∀ {d q k : ℕ} {U : Set (E d)}, IsOpen U → Bornology.IsBounded U →
    ∀ {L : ℝ≥0} {F : ℕ → E d → E q} {f : E d → E q},
    (∀ n, LipschitzOnWith L (F n) U) → TendstoUniformlyOn F f atTop U →
    ∀ a : Index q d k, WeakStar U (fun n x => minor a (jac (F n) x))
      (fun x => minor a (jac f x))

def weighted : Prop :=
  ∀ {d q k : ℕ} {U : Set (E d)}, IsOpen U → Bornology.IsBounded U →
    ∀ {L : ℝ≥0} {F : ℕ → E d → E q} {f : E d → E q},
    (∀ n, LipschitzOnWith L (F n) U) → TendstoUniformlyOn F f atTop U →
    ∀ (a : Index q d k) {b : ℕ → E d → ℝ} {c : E d → ℝ} {B : ℝ},
    (∀ n, AEStronglyMeasurable (b n) (volume.restrict U)) →
    (∀ n, ∀ x ∈ U, ‖b n x‖ ≤ B) → TendstoUniformlyOn b c atTop U →
    WeakStar U (fun n x => b n x * minor a (jac (F n) x))
      (fun x => c x * minor a (jac f x))

def first : Prop :=
  ∀ {d q : ℕ} {U : Set (E d)}, IsOpen U → Bornology.IsBounded U →
    ∀ {L : ℝ≥0} {F : ℕ → E d → E q} {f : E d → E q},
    (∀ n, LipschitzOnWith L (F n) U) → TendstoUniformlyOn F f atTop U →
    ∀ (i : Fin q) (j : Fin d), WeakStar U
      (fun n x => fderiv ℝ (F n) x (EuclideanSpace.basisFun (Fin d) ℝ j) i)
      (fun x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) i)

end Spec
end A056.MinorContinuity
