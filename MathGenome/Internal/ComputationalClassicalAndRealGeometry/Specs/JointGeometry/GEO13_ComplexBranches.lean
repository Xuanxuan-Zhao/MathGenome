import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SquarefreeBranch
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch20.PuncturedDiskLoops
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch20.MapsMultiplicity
import Mathlib.Algebra.MvPolynomial.Equiv

noncomputable section

namespace JointGeometry.ComplexBranches

open D12Complex.Ch20.PuncturedDiskLoops

abbrev Equation := Polynomial (MvPolynomial (Fin 1) ℝ)

def specialize {K : Type} [CommRing K] (i : ℝ →+* K) (t : K)
    (P : Equation) : Polynomial K :=
  P.map (MvPolynomial.eval₂Hom i (fun _ => t))

abbrev RootLocus (Q : Equation) (ρ : ℝ) :=
  {x : Disk ρ × ℂ // (specialize Complex.ofRealHom (x.1 : ℂ) Q).eval x.2 = 0}

def projection {Q : Equation} {ρ : ℝ} (x : RootLocus Q ρ) : Disk ρ := x.val.1

abbrev Component {Q : Equation} {ρ : ℝ} (a : RootLocus Q ρ) :=
  {x : RootLocus Q ρ // ConnectedComponents.mk x = ConnectedComponents.mk a}

end JointGeometry.ComplexBranches

namespace JointGeometry.Specs

open Set D12Complex D12Complex.Ch20 D12Complex.Ch20.PuncturedDiskLoops
open D12Complex.Surfaces JointGeometry.ComplexBranches

/-- The finite holomorphic root covering and the connected surface selected by
the lift of the positive real radius. Both coordinates are scalar holomorphic. -/
def complexBranches : Prop :=
  ∀ (ε : ℝ) (f : ℝ → ℝ) (P : Equation),
    0 < ε → ContinuousOn f (Ico 0 ε) → P ≠ 0 →
    (∀ t ∈ Ioo 0 ε, (specialize (RingHom.id ℝ) t P).eval (f t) = 0) →
    ∃ (ρ : ℝ) (Q : Equation), 0 < ρ ∧ ρ < ε ∧ 0 < Q.natDegree ∧
      (∀ t : Disk ρ,
        let q := specialize Complex.ofRealHom (t : ℂ) Q
        q.natDegree = Q.natDegree ∧ q.Separable ∧
        ∀ w : ℂ, (specialize Complex.ofRealHom (t : ℂ) P).eval w = 0 ↔ q.eval w = 0) ∧
      IsCoveringMap (projection (Q := Q) (ρ := ρ)) ∧
      (∀ t : Disk ρ, Nat.card (projection (Q := Q) ⁻¹' {t}) = Q.natDegree) ∧
      ∃ A : Set (ComplexChart (RootLocus Q ρ)), IsAtlas A ∧
        (∀ e ∈ A, EqOn e.val (fun x => (projection x : ℂ)) e.val.source ∧
          HolomorphicOn e.val.target (fun z => (e.val.symm z).val.2)) ∧
      ∃ (lift : Ioo (0 : ℝ) ρ → RootLocus Q ρ), Continuous lift ∧
        (∀ t, ((projection (lift t) : Disk ρ) : ℂ) = ((t : ℝ) : ℂ) ∧
          (lift t).val.2 = (f t : ℂ)) ∧
        ∃ a : RootLocus Q ρ, (∀ t, ConnectedComponents.mk (lift t) = ConnectedComponents.mk a) ∧
          ∃ (S : RiemannSurface (Component a)) (m : ℕ),
            0 < m ∧
            let p : Component a → Disk ρ := fun x => projection x.val
            IsCovering p ∧ Function.Surjective p ∧
            (∀ t, Nat.card (p ⁻¹' {t}) = m) ∧
            ScalarHolomorphic S (fun x => (p x : ℂ)) ∧
            ScalarHolomorphic S (fun x => x.val.val.2)

end JointGeometry.Specs
