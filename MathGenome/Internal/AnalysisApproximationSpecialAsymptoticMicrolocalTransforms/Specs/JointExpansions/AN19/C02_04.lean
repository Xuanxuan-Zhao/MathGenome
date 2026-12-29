import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_02

noncomputable section
open TopologicalSpace Filter Topology
open scoped ContDiff InnerProductSpace
namespace JointExpansions.AN19.Commutator
open ProperCalculus
variable {n : ℕ}

abbrev Phase (n : ℕ) := E n × E n
def X (i : Fin n) : Phase n := (EuclideanSpace.single i 1, 0)
def Y (i : Fin n) : Phase n := (0, EuclideanSpace.single i 1)

/-- Hamilton vector field of a acting on b, in base and frequency coordinates. -/
def hamilton (a b : Sym n) : Sym n := fun z =>
  ∑ i, (fderiv ℝ a z (Y i) * fderiv ℝ b z (X i) -
         fderiv ℝ a z (X i) * fderiv ℝ b z (Y i))

def principal (a b : Sym n) : Sym n := fun z => -Complex.I * hamilton a b z

def Expected.commutator : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m l : ℝ} {K L : Kernel U},
    IsProperPsi m K → IsProperPsi l L →
    ∃ M N : Kernel U, ProductKernel K L M ∧ ProductKernel L K N ∧
      IsProperPsi (m+l-1) (M-N) ∧
      ∀ (V : Opens (E n)) (a b : Sym n),
        HasLocalLeftSymbol V m K a → HasLocalLeftSymbol V l L b →
        ∃ c, HasLocalLeftSymbol V (m+l-1) (M-N) c ∧
          principal a b ∈ LeadingSymbol V (m+l-1) c ∧
          (ClassicalSymbol V m a → ClassicalSymbol V l b →
            ClassicalSymbol V (m+l-1) c) ∧
          ∀ p q, PrincipalHomogeneous V m a p → PrincipalHomogeneous V l b q →
            PrincipalHomogeneous V (m+l-1) c (principal p q)

def Expected.representatives : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m l : ℝ} {a b p q : Sym n},
    IsSymbol U m a → IsSymbol U l b → p ∈ LeadingSymbol U m a →
    q ∈ LeadingSymbol U l b →
    hamilton p q ∈ LeadingSymbol U (m+l-1) (hamilton a b)

/-- Pullback of the tautological one-form. For a lift with base F this says
    the transpose of DF takes the new covector to the old covector. -/
def tautological (z v : Phase n) : ℝ := ⟪z.2, v.1⟫_ℝ

def Expected.invariance : Prop :=
  ∀ {n : ℕ} {T : Phase n → Phase n} {z : Phase n} {a b : Sym n},
    ContDiffAt ℝ 2 T z →
    (∀ᶠ w in 𝓝 z, ∀ v, tautological (T w) (fderiv ℝ T w v) = tautological w v) →
    DifferentiableAt ℝ a (T z) → DifferentiableAt ℝ b (T z) →
    hamilton (a ∘ T) (b ∘ T) z = hamilton a b (T z)

end JointExpansions.AN19.Commutator
