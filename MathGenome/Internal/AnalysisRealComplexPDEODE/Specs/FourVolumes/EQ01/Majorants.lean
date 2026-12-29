import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GermTransfer

noncomputable section
open MvPowerSeries FourVolumes.EQ01.Series.Spec
open scoped Classical
namespace FourVolumes.EQ01.Majorants.Spec

/-- Count ordered words of the given multiplicities (the multinomial coefficient). -/
def geometric (D : Type) [Fintype D] (M R : ℝ) : Scalar D ℝ :=
  fun α => ∑ w : Fin α.degree → D,
    if α = ∑ i, Finsupp.single (w i) 1 then M / R ^ α.degree else 0

def commonType : Prop :=
  ∀ {K D I : Type} [RCLike K] [Fintype D] [Fintype I] (f : I → (D → K) → K),
    (∀ i, AnalyticGerm 0 (f i)) →
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧ ∀ i, Majorized (taylor 0 (f i)) (geometric D M R)

def absoluteType : Prop :=
  ∀ {K D : Type} [RCLike K] [Fintype D] (M R : ℝ), 0 < M → 0 < R →
    ∀ (f : Scalar D K), Majorized f (geometric D M R) →
    ∀ z : D → K, ∑ j, ‖z j‖ < R →
    Summable (fun α => ‖coeff α f * ∏ i, z i ^ α i‖)

def valueType : Prop :=
  ∀ {D : Type} [Fintype D] (M R : ℝ), 0 < M → 0 < R →
    ∀ z : D → ℝ, ∑ j, ‖z j‖ < R →
    HasSum (fun α => coeff α (geometric D M R) * ∏ i, z i ^ α i)
      (M / (1 - (∑ j, z j) / R))

/-- Local bounds suffice. For α t ≤ k all required β satisfy β t ≤ k.
For spatial differentiation the extra unit also leaves time unchanged. -/
def Below {K D : Type} [RCLike K] (α : D →₀ ℕ) (f : Scalar D K) (F : Scalar D ℝ) :=
  ∀ β ≤ α, ‖coeff β f‖ ≤ coeff β F

def arithmeticType : Prop :=
  ∀ {K D : Type} [RCLike K] (α : D →₀ ℕ) (f g : Scalar D K) (F G : Scalar D ℝ),
    Below α f F → Below α g G →
    Below α (plus f g) (plus F G) ∧ Below α (times f g) (times F G)

def derivativeType : Prop :=
  ∀ {K D : Type} [RCLike K] (α : D →₀ ℕ) (i : D) (f : Scalar D K) (F : Scalar D ℝ),
    Below (α + Finsupp.single i 1) f F → Below α (diff i f) (diff i F)

def contribution {K D I : Type} [RCLike K] (f : Scalar I K) (g : Vector D I K)
    (α : D →₀ ℕ) (d : I →₀ ℕ) : K :=
  coeff d f • coeff α (d.prod fun i n => g i ^ n)

def formalType : Prop :=
  ∀ {K D I : Type} [RCLike K] [Fintype I] (α : D →₀ ℕ)
    (f : Scalar I K) (g : Vector D I K) (F : Scalar I ℝ) (G : Vector D I ℝ),
    Majorized f F → (∀ i, Below α (g i) (G i)) → ZeroConstants g → ZeroConstants G →
    Below α (compose f g) (compose F G)

/-- Coefficientwise convergence of the majorant substitution suffices at each
requested index, even with nonzero constants on either side. -/
def convergentType : Prop :=
  ∀ {K D I : Type} [RCLike K] (α : D →₀ ℕ)
    (f : Scalar I K) (g : Vector D I K) (F : Scalar I ℝ) (G : Vector D I ℝ),
    Majorized f F → (∀ i, Below α (g i) (G i)) → Summable (contribution F G α) →
    Summable (fun d => ‖contribution f g α d‖) ∧
    ‖∑' d, contribution f g α d‖ ≤ ∑' d, contribution F G α d

def mixedType : Prop :=
  ∀ {K D I : Type} [RCLike K] [Fintype I] (α : D →₀ ℕ)
    (f : Scalar I K) (g : Vector D I K) (F : Scalar I ℝ) (G : Vector D I ℝ),
    Majorized f F → (∀ i, Below α (g i) (G i)) → ZeroConstants g →
    Summable (contribution F G α) →
    ‖coeff α (compose f g)‖ ≤ ∑' d, contribution F G α d

end FourVolumes.EQ01.Majorants.Spec
