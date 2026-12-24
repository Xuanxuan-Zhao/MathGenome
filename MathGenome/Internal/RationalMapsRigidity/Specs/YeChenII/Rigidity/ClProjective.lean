import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClParamdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClResultant
import Mathlib.Topology.Connected.PathConnected

noncomputable section

namespace YeChenII.ClProjectiveSpec

open ClParamdefsSpec RatdefsSpec
open Set D12Complex

abbrev coefficientTopology_type := (d : ℕ) → TopologicalSpace (ProjectiveCoefficients d)

/-- The quotient of the punctured coefficient vector space. -/
def coefficientTopology : coefficientTopology_type := fun d =>
  TopologicalSpace.coinduced
    (Projectivization.mk' ℂ : {v : CoefficientIndex d → ℂ // v ≠ 0} → _) inferInstance

instance (d : ℕ) : TopologicalSpace (ProjectiveCoefficients d) := coefficientTopology d

/-- The projective coefficient classes with no common projective zero. -/
def rationalCoefficientLocus (d : ℕ) : Set (ProjectiveCoefficients d) :=
  {p | IsAdmissible ((pairCoefficients d).symm p.rep)}

/-- The complement of a finite family of homogeneous equations within the rational locus. -/
def coefficientComplement {d k : ℕ}
    (F : Fin k → MvPolynomial (CoefficientIndex d) ℂ) : Set (ProjectiveCoefficients d) :=
  {p ∈ rationalCoefficientLocus d | ∀ j, MvPolynomial.eval p.rep (F j) ≠ 0}

/-- The projective line through distinct endpoints, extended to equal endpoints
by taking their common projective point. -/
def coefficientLine {d : ℕ} (p q : ProjectiveCoefficients d) : Set (ProjectiveCoefficients d) :=
  {r | r.submodule ≤ p.submodule ⊔ q.submodule}

def rationalCoefficientLocus_mk_type : Prop :=
  ∀ {d : ℕ} (v : CoefficientIndex d → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv ∈ rationalCoefficientLocus d ↔
      IsAdmissible ((pairCoefficients d).symm v)

def rationalCoefficientLocus_resultant_type : Prop :=
  ∀ (n : ℕ) (p : ProjectiveCoefficients (n + 1)),
    p ∈ rationalCoefficientLocus (n + 1) ↔
      ClResultantSpec.binaryResultant
        ((pairCoefficients (n + 1)).symm p.rep).1
        ((pairCoefficients (n + 1)).symm p.rep).2 ≠ 0

def coefficientChart_open_type : Prop :=
  ∀ {d : ℕ} (i : CoefficientIndex d), IsOpen (coefficientChartSource i)

def coefficientChart_homeomorph_type : Prop :=
  ∀ {d : ℕ} (i : CoefficientIndex d),
    ∃ e : coefficientChartSource i ≃ₜ ParameterSpace (2 * d + 1),
      (∀ p, e p = coefficientCoordinates i p.val) ∧
      (∀ t, (e.symm t).val = coefficientChartPoint i t)

def rationalCoefficientLocus_open_type : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → IsOpen (rationalCoefficientLocus d)

def rat_equiv_coefficientLocus_type : Prop :=
  ∀ {d : ℕ} (hd : 1 ≤ d), ∃ e : rationalCoefficientLocus d ≃ Rat d,
    ∀ i (t : rationalChartDomain i),
      ∃ h : coefficientChartPoint i t.val ∈ rationalCoefficientLocus d,
        e ⟨coefficientChartPoint i t.val, h⟩ = ratInCoefficientChart hd i t

def coefficientChart_restrict_type : Prop :=
  ∀ {d : ℕ} (i : CoefficientIndex d) (t : ParameterSpace (2 * d + 1)),
    coefficientChartPoint i t ∈ rationalCoefficientLocus d ↔ t ∈ rationalChartDomain i

def rationalChartDomain_open_type : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ i : CoefficientIndex d, IsOpen (rationalChartDomain i)

def coefficientChart_transition_type : Prop :=
  ∀ {d : ℕ} (i j : CoefficientIndex d),
    DifferentiableOn ℂ (coefficientCoordinates j ∘ coefficientChartPoint i)
      {t | coefficientChartPoint i t ∈ coefficientChartSource j}

/-- Joint holomorphy in coefficient and source coordinates, with finite and
reciprocal target coordinates covering all values, including poles. -/
def ratIterate_jointHolomorphic_type : Prop :=
  ∀ {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d) (n : ℕ) (c : SphereCoordinate),
    ∃ f : ParameterSpace (2 * d + 1) × ℂ → DiskSpec.S,
      (∀ t : rationalChartDomain i, ∀ z,
        f (t.val, z) = ratIterate (ratInCoefficientChart hd i t) n
          ((sphereCoordinate c).symm z)) ∧
      ∀ u ∈ (rationalChartDomain i ×ˢ (sphereCoordinate c).target),
        ∃ b : SphereCoordinate, ∃ V : Set (ParameterSpace (2 * d + 1) × ℂ),
          IsOpen V ∧ u ∈ V ∧ V ⊆ (rationalChartDomain i ×ˢ (sphereCoordinate c).target) ∧
            MapsTo f V (sphereCoordinate b).source ∧
            DifferentiableOn ℂ (fun v => sphereCoordinate b (f v)) V

def rationalCoefficientLocus_pathConnected_type : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → IsPathConnected (rationalCoefficientLocus d)

def coefficientComplement_by_lines_type : Prop :=
  ∀ {d k : ℕ}, 1 ≤ d → ∀ (F : Fin k → MvPolynomial (CoefficientIndex d) ℂ),
    (∀ j, ∃ m, (F j).IsHomogeneous m) →
    ∀ p ∈ coefficientComplement F, ∀ q ∈ coefficientComplement F,
      JoinedIn (coefficientComplement F ∩ coefficientLine p q) p q

def coefficientComplement_dense_type : Prop :=
  ∀ {d k : ℕ}, 1 ≤ d → ∀ (F : Fin k → MvPolynomial (CoefficientIndex d) ℂ),
    (∀ j, ∃ m, (F j).IsHomogeneous m) → (coefficientComplement F).Nonempty →
    Dense ((↑) ⁻¹' coefficientComplement F : Set (rationalCoefficientLocus d))

abbrev rationalCoefficientLocus_type := (d : ℕ) → Set (ProjectiveCoefficients d)
abbrev coefficientComplement_type := {d k : ℕ} →
  (Fin k → MvPolynomial (CoefficientIndex d) ℂ) → Set (ProjectiveCoefficients d)
abbrev coefficientLine_type := {d : ℕ} →
  ProjectiveCoefficients d → ProjectiveCoefficients d → Set (ProjectiveCoefficients d)

end YeChenII.ClProjectiveSpec
