import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs

noncomputable section
namespace FourVolumeAnalysis.AN09.Specs
open ExpandedFA.TraceIdeals.TraceClassDefinitions.Spec
open scoped ComplexConjugate
def memSchatten_one_iff : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K),
  MemSchattenValue 1 A ↔ IsTraceClassValue A

def schattenNorm_one : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K),
  schattenNormValue 1 A = TraceNormValue A

def idealTrace_basis : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {ι : Type*} (b : HilbertBasis ι ℂ H),
  MemSchattenValue 1 A →
  Summable (fun i => ‖inner ℂ (b i) (A (b i))‖) ∧
  HasSum (fun i => inner ℂ (b i) (A (b i))) (idealTraceValue A)

def idealTrace_bound : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H),
  MemSchattenValue 1 A → ‖idealTraceValue A‖ ≤ schattenNormValue 1 A

def idealTrace_add : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H),
  MemSchattenValue 1 A → MemSchattenValue 1 B →
  MemSchattenValue 1 (A + B) ∧ idealTraceValue (A + B) = idealTraceValue A + idealTraceValue B

def idealTrace_smul : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℂ) (A : H →L[ℂ] H),
  MemSchattenValue 1 A →
  MemSchattenValue 1 (c • A) ∧ idealTraceValue (c • A) = c * idealTraceValue A

def idealTrace_adjoint : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H),
  MemSchattenValue 1 A → idealTraceValue A.adjoint = conj (idealTraceValue A)

def idealTrace_cyclic : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) (B : K →L[ℂ] H),
  (MemSchattenValue 1 A ∨ MemSchattenValue 1 B) →
  MemSchattenValue 1 (B.comp A) ∧ MemSchattenValue 1 (A.comp B) ∧
  idealTraceValue (B.comp A) = idealTraceValue (A.comp B)

def idealTrace_rankOne : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x y : H),
  idealTraceValue ((innerSL ℂ y).smulRight x) = inner ℂ y x

def memSchatten_finiteRank : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) (p : ℝ),
  FiniteDimensional ℂ A.range → 1 ≤ p → MemSchattenValue p A

end FourVolumeAnalysis.AN09.Specs

