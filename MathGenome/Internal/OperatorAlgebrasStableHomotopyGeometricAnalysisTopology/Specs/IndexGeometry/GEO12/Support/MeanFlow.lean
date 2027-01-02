import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Filter
namespace IndexGeometry.GEO12.MeanFlow

abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))
variable {M : Manifold} {m : ℕ}

def differential (F : M → Ambient m) (x : M) (v : Tangent M x) : Ambient m :=
  mfderiv M.model 𝓘(ℝ, Ambient m) F x v

def hypersurface (F : M → Ambient m) : Prop :=
  M.dim = m ∧ M.model.boundary M = ∅ ∧ ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ F ∧
  ∀ x, Function.Injective (differential F x)

def unitNormal (F : M → Ambient m) (x : M) (ν : Ambient m) : Prop :=
  ‖ν‖ = 1 ∧ ∀ v, ⟪differential F x v, ν⟫_ℝ = 0

def inducedGram (F : M → Ambient m) (x : M) (b : Fin M.dim → Tangent M x) :
    Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => ⟪differential F x (b i), differential F x (b j)⟫_ℝ

/-- D04 sign. The extension of w is constant in coordinates at x.
The normal pairing removes the tangential change-of-frame term. -/
def flowSecondForm (F : M → Ambient m) (x : M) (ν : Ambient m)
    (v w : Tangent M x) : ℝ :=
  ⟪differential (fun y => differential F y (Geometry.extend x w y)) x v, ν⟫_ℝ

def scalarMean (F : M → Ambient m) (x : M) (ν : Ambient m) : ℝ :=
  let b := Geometry.basis x
  ∑ i, ∑ j, (inducedGram F x b)⁻¹ i j * flowSecondForm F x ν (b i) (b j)

/-- Δ_M F in its Euclidean hypersurface formula Hν. A pointwise normal
suffices as both factors change sign together. -/
def meanVector (F : M → Ambient m) (x : M) : Ambient m := by
  classical
  exact if h : ∃ ν, unitNormal F x ν then
    scalarMean F x h.choose • h.choose else 0

/-- Time intervals can include an initial endpoint. -/
def smoothMCF (I : Set ℝ) (F : ℝ → M → Ambient m) : Prop :=
  Set.OrdConnected I ∧ I.Nontrivial ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
    (Function.uncurry F) (I ×ˢ Set.univ) ∧
  ∀ t ∈ I, hypersurface (F t) ∧ ∀ x, ∀ ν, unitNormal (F t) x ν →
    ⟪derivWithin (fun s => F s x) I t, ν⟫_ℝ = scalarMean (F t) x ν

def closedMCF (I : Set ℝ) (F : ℝ → M → Ambient m) : Prop :=
  Closed M ∧ smoothMCF I F

def normalParametrization (I : Set ℝ) (F : ℝ → M → Ambient m) : Prop :=
  ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => F s x) (meanVector (F t) x) I t

/-- For t < t₀. The dimension is that of the slice. -/
def huiskenKernel (x₀ : Ambient m) (t₀ t : ℝ) (x : Ambient m) : ℝ :=
  let τ := t₀ - t
  (4 * Real.pi * τ) ^ (-(m : ℝ) / 2) * Real.exp (-(‖x - x₀‖ ^ 2) / (4 * τ))

/-- Integration on the parameter manifold counts immersed sheets.
Use the induced volume density in each of the disjoint chart pieces. -/
def gaussianMass (P : Geometry.ChartPartition M) (F : ℝ → M → Ambient m)
    (x₀ : Ambient m) (t₀ t : ℝ) : ℝ :=
  ∑' i : P.indices,
    let a := P.center i
    let e := extChartAt M.model a
    ∫ z in e '' P.piece i,
      let x := e.symm z
      huiskenKernel x₀ t₀ t (F t x) *
        Real.sqrt (inducedGram (F t) x (Geometry.chartFrame a x)).det

def hasGaussianDensity (P : Geometry.ChartPartition M) (I : Set ℝ)
    (F : ℝ → M → Ambient m) (x₀ : Ambient m) (t₀ θ : ℝ) : Prop :=
  let L := 𝓝[I ∩ Set.Iio t₀] t₀
  L.NeBot ∧ Tendsto (gaussianMass P F x₀ t₀) L (𝓝 θ)

abbrev Base (m : ℕ) := ℝ × (Fin m → ℝ)
abbrev Slices (m : ℕ) := ℝ → Set (Ambient m)

/-- For embedded slices. An open spatial coordinate box moving through an open range of times.
The first component of z is time. The same linear spatial coordinates
are used for every sheet and the limit. -/
def graphSheets (S : ℕ → Slices m) (N : Slices m) (q : ℕ)
    (a : Ambient m) (t : ℝ) : Prop :=
  ∃ (A : ((Fin m → ℝ) × ℝ) ≃L[ℝ] Ambient m)
    (U : Set (Base m)) (V : Set ℝ) (u : Base m → ℝ)
    (v : ℕ → Fin q → Base m → ℝ),
    IsOpen U ∧ (t, 0) ∈ U ∧ (∀ z ∈ U, z.1 < 0) ∧ IsOpen V ∧ 0 ∈ V ∧
    ContDiffOn ℝ ∞ u U ∧
    (∀ z ∈ U, u z ∈ V ∧ ∀ r ∈ V, (a + A (z.2, r) ∈ N z.1 ↔ r = u z)) ∧
    (∀ᶠ j in atTop, (∀ i, ContDiffOn ℝ ∞ (v j i) U) ∧
      ∀ z ∈ U, Function.Injective (fun i => v j i z) ∧
        (∀ i, v j i z ∈ V) ∧
        ∀ r ∈ V, (a + A (z.2, r) ∈ S j z.1 ↔ ∃ i, r = v j i z)) ∧
    ∀ i k, TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ k (v j i))
      (iteratedFDeriv ℝ k u) atTop U

/-- D04.07 for embedded slices. J records the possibly expanding rescaled time intervals.
At points outside the limit track an entire neighborhood must eventually
be empty. On the track all sheets are accounted for, with joint space
and time derivatives of every order including zero. -/
def smoothLocalConvergence (J : ℕ → Set ℝ) (S : ℕ → Slices m)
    (N : Slices m) (q : ℕ) : Prop :=
  0 < q ∧ (∀ K : Set ℝ, IsCompact K → K ⊆ Set.Iio 0 → ∀ᶠ j in atTop, K ⊆ J j) ∧
  ∀ t : ℝ, t < 0 → ∀ a : Ambient m,
    (a ∈ N t → graphSheets S N q a t) ∧
    (a ∉ N t → ∃ W ∈ 𝓝 (t, a), ∀ᶠ j in atTop,
      ∀ p : ℝ × Ambient m, p ∈ W → p.1 < 0 → p.2 ∉ S j p.1)

/-- Local graphs for an immersion. The smooth lifts into the parameter
manifold enumerate the entire fibre over each horizontal coordinate
inside the box. Heights may coincide even when the lifts are distinct. -/
def parameterSheets {ι : Type} (F : ℝ → M → Ambient m) (a : Ambient m)
    (A : ((Fin m → ℝ) × ℝ) ≃L[ℝ] Ambient m)
    (U : Set (Base m)) (V : Set ℝ) (u : ι → Base m → ℝ) : Prop :=
  ∃ p : ι → Base m → M,
    (∀ i, ContMDiffOn 𝓘(ℝ, Base m) M.model ∞ (p i) U ∧ ContDiffOn ℝ ∞ (u i) U) ∧
    ∀ z ∈ U, Function.Injective (fun i => p i z) ∧
      (∀ i, u i z ∈ V ∧ F z.1 (p i z) = a + A (z.2, u i z)) ∧
      ∀ x : M, ∀ r ∈ V, F z.1 x = a + A (z.2, r) → ∃ i, p i z = x

variable {L : Manifold}

/-- Each of the n local branches of a proper limit immersion receives
q sheets. A common transverse direction allows crossing branches. -/
def immersedGraphSheets (F : ℕ → ℝ → M → Ambient m) (N : ℝ → L → Ambient m)
    (q : ℕ) (a : Ambient m) (t : ℝ) : Prop :=
  ∃ (n : ℕ) (A : ((Fin m → ℝ) × ℝ) ≃L[ℝ] Ambient m)
    (U : Set (Base m)) (V : Set ℝ) (u : Fin n → Base m → ℝ)
    (v : ℕ → Fin n × Fin q → Base m → ℝ),
    0 < n ∧ IsOpen U ∧ (t, 0) ∈ U ∧ (∀ z ∈ U, z.1 < 0) ∧ IsOpen V ∧ 0 ∈ V ∧
    parameterSheets N a A U V u ∧
    (∀ᶠ j in atTop, parameterSheets (F j) a A U V (v j)) ∧
    ∀ (i : Fin n × Fin q) k,
      TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ k (v j i))
        (iteratedFDeriv ℝ k (u i.1)) atTop U

/-- D04.07 for parametrized flows, using the same domains as in gaussianMass.
The set predicates above are for embedded slices only. -/
def smoothLocalImmersionConvergence (J : ℕ → Set ℝ)
    (F : ℕ → ℝ → M → Ambient m) (N : ℝ → L → Ambient m) (q : ℕ) : Prop :=
  0 < q ∧ (∀ K : Set ℝ, IsCompact K → K ⊆ Set.Iio 0 → ∀ᶠ j in atTop, K ⊆ J j) ∧
  ∀ t : ℝ, t < 0 → ∀ a : Ambient m,
    (a ∈ Set.range (N t) → immersedGraphSheets F N q a t) ∧
    (a ∉ Set.range (N t) → ∃ W ∈ 𝓝 (t, a), ∀ᶠ j in atTop,
      ∀ p : ℝ × Ambient m, p ∈ W → p.1 < 0 → p.2 ∉ Set.range (F j p.1))

end IndexGeometry.GEO12.MeanFlow
namespace Specs.IndexGeometry.GEO12.MeanFlow
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.MeanFlow

def differentialType := {M : Manifold} → {m : ℕ} → (M → Ambient m) → (x : M) → Tangent M x → Ambient m
def differentialValue : differentialType := @IndexGeometry.GEO12.MeanFlow.differential

def hypersurfaceType := {M : Manifold} → {m : ℕ} → (M → Ambient m) → Prop
def hypersurfaceValue : hypersurfaceType := @IndexGeometry.GEO12.MeanFlow.hypersurface

def unitNormalType := {M : Manifold} → {m : ℕ} → (M → Ambient m) → M → Ambient m → Prop
def unitNormalValue : unitNormalType := @IndexGeometry.GEO12.MeanFlow.unitNormal

def inducedGramType := {M : Manifold} → {m : ℕ} → (M → Ambient m) → (x : M) → (Fin M.dim → Tangent M x) → Matrix (Fin M.dim) (Fin M.dim) ℝ
def inducedGramValue : inducedGramType := @IndexGeometry.GEO12.MeanFlow.inducedGram

def flowSecondFormType := {M : Manifold} → {m : ℕ} → (M → Ambient m) → (x : M) → Ambient m → Tangent M x → Tangent M x → ℝ
def flowSecondFormValue : flowSecondFormType := @IndexGeometry.GEO12.MeanFlow.flowSecondForm

def scalarMeanType := {M : Manifold} → {m : ℕ} → (M → Ambient m) → M → Ambient m → ℝ
def scalarMeanValue : scalarMeanType := @IndexGeometry.GEO12.MeanFlow.scalarMean

def meanVectorType := {M : Manifold} → {m : ℕ} → (M → Ambient m) → M → Ambient m
def meanVectorValue : meanVectorType := @IndexGeometry.GEO12.MeanFlow.meanVector

def smoothMCFType := {M : Manifold} → {m : ℕ} → Set ℝ → (ℝ → M → Ambient m) → Prop
def smoothMCFValue : smoothMCFType := @IndexGeometry.GEO12.MeanFlow.smoothMCF

def closedMCFType := {M : Manifold} → {m : ℕ} → Set ℝ → (ℝ → M → Ambient m) → Prop
def closedMCFValue : closedMCFType := @IndexGeometry.GEO12.MeanFlow.closedMCF

def normalParametrizationType := {M : Manifold} → {m : ℕ} → Set ℝ → (ℝ → M → Ambient m) → Prop
def normalParametrizationValue : normalParametrizationType := @IndexGeometry.GEO12.MeanFlow.normalParametrization

def huiskenKernelType := {m : ℕ} → Ambient m → ℝ → ℝ → Ambient m → ℝ
def huiskenKernelValue : huiskenKernelType := @IndexGeometry.GEO12.MeanFlow.huiskenKernel

def gaussianMassType := {M : Manifold} → {m : ℕ} → Geometry.ChartPartition M → (ℝ → M → Ambient m) → Ambient m → ℝ → ℝ → ℝ
def gaussianMassValue : gaussianMassType := @IndexGeometry.GEO12.MeanFlow.gaussianMass

def hasGaussianDensityType := {M : Manifold} → {m : ℕ} → Geometry.ChartPartition M → Set ℝ → (ℝ → M → Ambient m) → Ambient m → ℝ → ℝ → Prop
def hasGaussianDensityValue : hasGaussianDensityType := @IndexGeometry.GEO12.MeanFlow.hasGaussianDensity

def graphSheetsType := {m : ℕ} → (ℕ → Slices m) → Slices m → ℕ → Ambient m → ℝ → Prop
def graphSheetsValue : graphSheetsType := @IndexGeometry.GEO12.MeanFlow.graphSheets

def smoothLocalConvergenceType := {m : ℕ} → (ℕ → Set ℝ) → (ℕ → Slices m) → Slices m → ℕ → Prop
def smoothLocalConvergenceValue : smoothLocalConvergenceType := @IndexGeometry.GEO12.MeanFlow.smoothLocalConvergence

def parameterSheetsType := {M : Manifold} → {m : ℕ} → {ι : Type} → (ℝ → M → Ambient m) → Ambient m → (((Fin m → ℝ) × ℝ) ≃L[ℝ] Ambient m) → Set (Base m) → Set ℝ → (ι → Base m → ℝ) → Prop
def parameterSheetsValue : parameterSheetsType := @IndexGeometry.GEO12.MeanFlow.parameterSheets

def immersedGraphSheetsType := {M : Manifold} → {m : ℕ} → {L : Manifold} → (ℕ → ℝ → M → Ambient m) → (ℝ → L → Ambient m) → ℕ → Ambient m → ℝ → Prop
def immersedGraphSheetsValue : immersedGraphSheetsType := @IndexGeometry.GEO12.MeanFlow.immersedGraphSheets

def smoothLocalImmersionConvergenceType := {M : Manifold} → {m : ℕ} → {L : Manifold} → (ℕ → Set ℝ) → (ℕ → ℝ → M → Ambient m) → (ℝ → L → Ambient m) → ℕ → Prop
def smoothLocalImmersionConvergenceValue : smoothLocalImmersionConvergenceType := @IndexGeometry.GEO12.MeanFlow.smoothLocalImmersionConvergence

end Specs.IndexGeometry.GEO12.MeanFlow
