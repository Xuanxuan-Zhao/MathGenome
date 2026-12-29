import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RealPrincipal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_04

noncomputable section
open TopologicalSpace Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN19.ProjectedFlow
open RealPrincipal.Geometry
abbrev Phase (n : ℕ) := E n × E n
variable {n : ℕ}

def weight (m : ℝ) (z : Phase n) : ℝ := ‖z.2‖ ^ (1 - m)

def reduced (m : ℝ) (p : Phase n → ℝ) (z : Phase n) := weight m z * p z

/-- Local left symbols modulo one lower order, with the given real homogeneous
representative outside a bounded frequency ball. -/
def HasPrincipal {U : Opens (E n)} (m : ℝ) (P : Kernel U) (p : Phase n → ℝ) : Prop :=
  ∀ x ∈ U, ∃ (V : Opens (E n)) (a b : Sym n) (R : ℝ), x ∈ V ∧
    HasLocalLeftSymbol V m P a ∧ b ∈ LeadingSymbol V m a ∧
    ∀ y ∈ V, ∀ ξ, R < ‖ξ‖ → b (y,ξ) = (p (y,ξ) : ℂ)

def Expected.reduction : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {P : Kernel U} {p : Phase n → ℝ},
    IsProperPsi m P → IsClassicalPsi m P →
    RealHomogeneousOn (puncturedChart U) m p →
    (∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ c, Change.PrincipalAt P m x ξ c ↔ c = (p (x,ξ) : ℂ)) →
    ∃ W Q : Kernel U, IsProperPsi (1-m) W ∧ IsClassicalPsi (1-m) W ∧
      HasPrincipal (1-m) W (weight m) ∧
      (∀ z ∈ puncturedChart U, KernelEllipticAt (1-m) W z) ∧
      ProperCalculus.ProductKernel W P Q ∧ IsProperPsi 1 Q ∧ IsClassicalPsi 1 Q ∧
      HasPrincipal 1 Q (reduced m p) ∧
      ∀ A, LocalMapping.DualAction P A → ∃ B, LocalMapping.DualAction Q B ∧
        ∀ u s, sobolevWavefrontSet s (B u) ⊆ sobolevWavefrontSet (s-m+1) (A u) ∧
          smoothWavefrontSet (B u) ⊆ smoothWavefrontSet (A u)

def Expected.rescaling : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {p : Phase n → ℝ},
    RealHomogeneousOn (puncturedChart U) m p →
    RealHomogeneousOn (puncturedChart U) 1 (reduced m p) ∧
    characteristicSet U (reduced m p) = characteristicSet U p ∧
    ∀ z ∈ characteristicSet U p, 0 < weight m z ∧
      principalHamiltonField (reduced m p) z = weight m z • principalHamiltonField p z ∧
      (NonradialAt (reduced m p) z ↔ NonradialAt p z)

def Expected.descent : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {q : Phase n → ℝ},
    RealHomogeneousOn (puncturedChart U) 1 q →
    ContDiffOn ℝ ∞ (projectedHamiltonField q) (puncturedChart U) ∧
    ∀ z ∈ puncturedChart U,
      (projectedHamiltonField q z ≠ 0 ↔ NonradialAt q z) ∧
      ∀ r : ℝ, 0 < r → projectedHamiltonField q (z.1,r • z.2) = projectedHamiltonField q z

def InBox (U : Set (E n)) (q : Phase n → ℝ) (W : Set (Phase n)) : Prop :=
  ∃ V F, HamiltonFlowBox U q W V F

def Expected.box : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {q : Phase n → ℝ},
    RealHomogeneousOn (puncturedChart U) 1 q →
    ∀ S, ConicPhaseOpen U S → ∀ z ∈ S, NonradialAt q z →
      ∃ W, z ∈ W ∧ W ⊆ S ∧ InBox U q W

/-- The sign selects increasing or decreasing Hamilton time. -/
def Trajectory (U : Set (E n)) (q : Phase n → ℝ) (d : ℝ)
    (γ : ℝ → Phase n) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (γ t).1 ∈ U ∧ ‖(γ t).2‖ = 1 ∧
    HasDerivWithinAt γ (d • projectedHamiltonField q (γ t)) I t

def Expected.tube : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {q : Phase n → ℝ},
    RealHomogeneousOn (puncturedChart U) 1 q →
    ∀ S, ConicPhaseOpen U S → ∀ d : ℝ, d = 1 ∨ d = -1 →
    ∀ a b : ℝ, a ≤ b → ∀ γ, Trajectory U q d γ (Icc a b) →
    (∀ t ∈ Icc a b, γ t ∈ S ∧ NonradialAt q (γ t)) →
    ∀ O, IsOpen O → γ a ∈ O →
    ∃ (V : Set (Phase n)) (τ : ℕ → ℝ) (N : ℕ) (W : ℕ → Set (Phase n))
      (Φ : Phase n → ℝ → Phase n), IsOpen V ∧ γ a ∈ V ∧ V ⊆ O ∧
      τ 0 = a ∧ Monotone τ ∧ 0 < N ∧ τ N = b ∧
      (∀ i < N, W i ⊆ S ∧ InBox U q (W i)) ∧
      EqOn (Φ (γ a)) γ (Icc a b) ∧
      ∀ x ∈ V, ‖x.2‖ = 1 → Φ x a = x ∧ Trajectory U q d (Φ x) (Icc a b) ∧
        ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i+1)), ∀ᶠ s in 𝓝 t, Φ x s ∈ W i

/-- A change of time preserving order and the entire closed segment. -/
def OrientedChange (a b c e : ℝ) (σ : ℝ → ℝ) : Prop :=
  c ≤ e ∧ StrictMonoOn σ (Icc c e) ∧ σ c = a ∧ σ e = b ∧ σ '' Icc c e = Icc a b ∧
    ∀ t ∈ Icc c e, ∃ r : ℝ, 0 < r ∧ HasDerivAt σ r t

def Expected.curves : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {p : Phase n → ℝ},
    RealHomogeneousOn (puncturedChart U) m p →
    ∀ {γ : ℝ → Phase n} {a b : ℝ},
    (BicharacteristicSegment U p γ a b →
      ∃ c e σ, OrientedChange a b c e σ ∧
        BicharacteristicSegment U (reduced m p) (γ ∘ σ) c e ∧
        Trajectory U (reduced m p) 1 (cosphereProjection ∘ γ ∘ σ) (Icc c e)) ∧
    (BicharacteristicSegment U (reduced m p) γ a b →
      ∃ c e σ, OrientedChange a b c e σ ∧ BicharacteristicSegment U p (γ ∘ σ) c e)

end JointExpansions.AN19.ProjectedFlow
