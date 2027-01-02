import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import Mathlib.GroupTheory.Perm.Sign
noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Forms
open Geometry

variable {M : Manifold} {K : Type} [RCLike K] {p q : ℕ}
abbrev ScalarForm (M : Manifold) (K : Type) [RCLike K] (q : ℕ) :=
  ∀ x : M, FormAt x K q

abbrev BundleForm (E : SmoothBundle M K) (q : ℕ) :=
  ∀ x : M, @FormAt M x (E.fiber x) _ (Module.restrictScalars ℝ K (E.fiber x)) q

def SmoothScalar (α : ScalarForm M K q) : Prop :=
  ∀ U, IsOpen U → ∀ X : Fin q → TangentField M, (∀ i, VectorFieldOn M U (X i)) →
    ScalarOn M U (fun x => α x (fun i => X i x))

variable {E : SmoothBundle M K}
def SmoothForm (α : BundleForm E q) : Prop :=
  ∀ U, IsOpen U → ∀ X : Fin q → TangentField M, (∀ i, VectorFieldOn M U (X i)) →
    E.SectionOn U (fun x => α x (fun i => X i x))

def Flat (D : E.Connection) : Prop :=
  ∀ U, IsOpen U → ∀ X Y, VectorFieldOn M U X → VectorFieldOn M U Y →
    ∀ s, E.SectionOn U s → ∀ x ∈ U, bundleCurvature D X Y s x = 0

/-- Graphs on smooth forms. The extensions are constant in the chart at x,
so the bracket terms in the alternating derivative vanish there. -/
def DeRham (α : ScalarForm M K q) (η : ScalarForm M K (q+1)) : Prop :=
  SmoothScalar α ∧ SmoothScalar η ∧ ∀ x (v : Fin (q+1) → Tangent M x),
    η x v = ∑ i : Fin (q+1), (-1 : K)^i.val *
      (@id K (mfderiv M.model 𝓘(ℝ, K)
        (fun y => α y (fun j => extend x (v (i.succAbove j)) y)) x (v i)))

def CovariantExterior (D : E.Connection) (α : BundleForm E q)
    (η : BundleForm E (q+1)) : Prop :=
  SmoothForm α ∧ SmoothForm η ∧ ∀ x (v : Fin (q+1) → Tangent M x),
    @id (E.fiber x) (η x v) = ∑ i : Fin (q+1), (-1 : K)^i.val •
      covD D (fun y => α y (fun j => extend x (v (i.succAbove j)) y)) x (v i)

def FlatDeRham (D : E.Connection) (α : BundleForm E q) (η : BundleForm E (q+1)) :=
  Flat D ∧ CovariantExterior D α η

section Algebra
variable {V : Type} [AddCommGroup V] [Module K V] {x : M}
abbrev Alt (K : Type) [RCLike K] (V : Type) [AddCommGroup V] [Module K V]
    (x : M) (q : ℕ) := @FormAt M x V _ (Module.restrictScalars ℝ K V) q

def ExteriorMultiply (ξ : Tangent M x →ₗ[ℝ] K) (α : Alt K V x q)
    (η : Alt K V x (q+1)) : Prop :=
  ∀ v, @id V (η v) = ∑ i : Fin (q+1), ((-1 : K)^i.val * ξ (v i)) •
    (@id V (α (fun j => v (i.succAbove j))))

/-- Insertion of the metric dual of the conjugate covector, expressed
using the inverse real Gram matrix. This also applies to (0,1) covectors. -/
def AdjointContraction (g : RiemannianMetric M) (ξ : Tangent M x →ₗ[ℝ] K)
    (η : Alt K V x (q+1)) (α : Alt K V x q) : Prop :=
  ∀ v, @id V (α v) = ∑ i, ∑ j,
    (RCLike.ofReal ((gram g x (basis x))⁻¹ i j) * star (ξ (basis x j))) •
      (@id V (η (Fin.cons (α := fun _ => Tangent M x) (basis x i) v)))

/-- Full antisymmetrization divided by p!q!, with bilinear evaluation. -/
def WedgeEvaluation (α : Alt K V x p) (η : Alt K (Module.Dual K V) x q)
    (θ : FormAt x K (p+q)) : Prop :=
  ∀ v, θ v = ((Nat.factorial p : K) * (Nat.factorial q : K))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (p+q)), ((Equiv.Perm.sign σ : ℤ) : K) *
      (@id (Module.Dual K V) (η (fun i => v (σ (Fin.natAdd p i)))))
        (α (fun i => v (σ (Fin.castAdd q i))))
end Algebra

abbrev Space (n : ℕ) := Fin n → ℂ

structure ComplexAtlas (M : Manifold) where
  n : ℕ
  dimension : M.dim = 2*n
  chart : M → OpenPartialHomeomorph M (Space n)
  cover : ∀ a, a ∈ (chart a).source
  smooth : ∀ a, ContMDiffOn M.model 𝓘(ℝ, Space n) ∞ (chart a) (chart a).source
  inverseSmooth : ∀ a, ContMDiffOn 𝓘(ℝ, Space n) M.model ∞ (chart a).symm (chart a).target
  holomorphic : ∀ a b, DifferentiableOn ℂ ((chart b) ∘ (chart a).symm)
    ((chart a).target ∩ (chart a).symm ⁻¹' (chart b).source)

variable {A : ComplexAtlas M} {W : SmoothBundle M ℂ}

/-- Holomorphic trivializations can differ from the preferred smooth frames. -/
structure HolomorphicBundle (A : ComplexAtlas M) (W : SmoothBundle M ℂ) where
  patch : M → Set M
  opened : ∀ a, IsOpen (patch a)
  cover : ∀ a, a ∈ patch a
  coord : ∀ _a x : M, W.fiber x ≃ₗ[ℂ] Space W.rank
  smooth : ∀ a b v i, ScalarOn M (patch a ∩ W.patch b)
    (fun x => coord a x ((W.coord b x).symm v) i)
  inverseSmooth : ∀ a b v i, ScalarOn M (patch a ∩ W.patch b)
    (fun x => W.coord b x ((coord a x).symm v) i)
  holomorphic : ∀ a b c v i, DifferentiableOn ℂ (fun z =>
    let x := (A.chart c).symm z
    coord a x ((coord b x).symm v) i)
    ((A.chart c).target ∩ (A.chart c).symm ⁻¹' (patch a ∩ patch b))

def chartVector (A : ComplexAtlas M) (a x : M) (v : Space A.n) : Tangent M x :=
  (mfderiv M.model 𝓘(ℝ, Space A.n) (A.chart a) x).inverse v

def complexStructure (A : ComplexAtlas M) (x : M) : Tangent M x →ₗ[ℝ] Tangent M x :=
  let L : Tangent M x →L[ℝ] Space A.n := mfderiv M.model 𝓘(ℝ, Space A.n) (A.chart x) x
  L.inverse.toLinearMap.comp (Complex.I • L.toLinearMap)

def antiPart (A : ComplexAtlas M) {x : M} (ξ : Cotangent M x) :
    Tangent M x →ₗ[ℝ] ℂ :=
  let c := Complex.ofRealCLM.toLinearMap.comp ξ
  (2 : ℂ)⁻¹ • (c + Complex.I • c.comp (complexStructure A x))

/-- The antiholomorphic factor comes first, with holomorphic forms treated
as part of the coefficient bundle. -/
abbrev BiForm (W : SmoothBundle M ℂ) (p q : ℕ) :=
  ∀ x : M, FormAt x (Alt ℂ (W.fiber x) x p) q

def SmoothBiForm (A : ComplexAtlas M) (α : BiForm W p q) : Prop :=
  (∀ U, IsOpen U → ∀ X : Fin q → TangentField M, ∀ Y : Fin p → TangentField M,
    (∀ i, VectorFieldOn M U (X i)) → (∀ i, VectorFieldOn M U (Y i)) →
      W.SectionOn U (fun x => α x (fun i => X i x) (fun j => Y j x))) ∧
  ∀ x (v : Fin q → Tangent M x) (u : Fin p → Tangent M x),
    (∀ i, α x (Function.update v i (complexStructure A x (v i))) u =
      (-Complex.I) • (α x v u)) ∧
    (∀ j, α x v (Function.update u j (complexStructure A x (u j))) =
      Complex.I • (α x v u))

def coefficient (H : HolomorphicBundle A W) (α : BiForm W p q) (a b : M)
    (r : Fin W.rank) (v : Fin q → Space A.n) (u : Fin p → Space A.n)
    (z : Space A.n) : ℂ :=
  let x := (A.chart a).symm z
  H.coord b x (α x (chartVector A a x ∘ v) (chartVector A a x ∘ u)) r

def antiDerivative {n : ℕ} (f : Space n → ℂ) (z v : Space n) :=
  (fderiv ℝ f z v + Complex.I * fderiv ℝ f z (Complex.I • v)) / 2

def Dolbeault (H : HolomorphicBundle A W) (α : BiForm W p q)
    (η : BiForm W p (q+1)) : Prop :=
  SmoothBiForm A α ∧ SmoothBiForm A η ∧
    ∀ a b x, x ∈ (A.chart a).source ∩ H.patch b → ∀ r v u,
      coefficient H η a b r v u (A.chart a x) =
        ∑ i : Fin (q+1), (-1 : ℂ)^i.val *
          antiDerivative (coefficient H α a b r (fun j => v (i.succAbove j)) u)
            (A.chart a x) (v i)

def scalarLine (M : Manifold) : SmoothBundle M ℂ where
  rank := 1
  fiber _ := ℂ
  patch _ := Set.univ
  opened _ := isOpen_univ
  covers _ := Set.mem_univ _
  coord _ _ := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  transition _ _ _ _ := contMDiffOn_const

def trivialHolomorphic (A : ComplexAtlas M) : HolomorphicBundle A (scalarLine M) where
  patch _ := Set.univ
  opened _ := isOpen_univ
  cover _ := Set.mem_univ _
  coord := (scalarLine M).coord
  smooth _ _ _ _ := contMDiffOn_const
  inverseSmooth _ _ _ _ := contMDiffOn_const
  holomorphic _ _ _ _ _ := differentiableOn_const _

def ScalarDolbeault (A : ComplexAtlas M) (α : BiForm (scalarLine M) p q)
    (η : BiForm (scalarLine M) p (q+1)) := Dolbeault (trivialHolomorphic A) α η

end IndexGeometry.GEO12.Forms

namespace Specs.IndexGeometry.GEO12.Forms
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Forms
open _root_.IndexGeometry.GEO12.Geometry

def scalarFormType := Manifold → (K : Type) → [RCLike K] → ℕ → Type
def bundleFormType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → ℕ → Type
def smoothScalarType := {M : Manifold} → {K : Type} → [RCLike K] → {q : ℕ} →
  ScalarForm M K q → Prop
def smoothFormType := {M : Manifold} → {K : Type} → [RCLike K] → {q : ℕ} →
  {E : SmoothBundle M K} → BundleForm E q → Prop
def flatType := {M : Manifold} → {K : Type} → [RCLike K] →
  {E : SmoothBundle M K} → E.Connection → Prop
def deRhamType := {M : Manifold} → {K : Type} → [RCLike K] → {q : ℕ} →
  ScalarForm M K q → ScalarForm M K (q+1) → Prop
def covariantExteriorType := {M : Manifold} → {K : Type} → [RCLike K] → {q : ℕ} →
  {E : SmoothBundle M K} → E.Connection → BundleForm E q → BundleForm E (q+1) → Prop
def flatDeRhamType := covariantExteriorType
def exteriorMultiplyType := {M : Manifold} → {K : Type} → [RCLike K] → {q : ℕ} →
  {V : Type} → [AddCommGroup V] → [Module K V] → {x : M} →
  (Tangent M x →ₗ[ℝ] K) → Alt K V x q → Alt K V x (q+1) → Prop
def adjointContractionType := {M : Manifold} → {K : Type} → [RCLike K] → {q : ℕ} →
  {V : Type} → [AddCommGroup V] → [Module K V] → {x : M} →
  RiemannianMetric M → (Tangent M x →ₗ[ℝ] K) → Alt K V x (q+1) → Alt K V x q → Prop
def wedgeEvaluationType := {M : Manifold} → {K : Type} → [RCLike K] → {p q : ℕ} →
  {V : Type} → [AddCommGroup V] → [Module K V] → {x : M} →
  Alt K V x p → Alt K (Module.Dual K V) x q → FormAt x K (p+q) → Prop
def complexAtlasType := Manifold → Type
def holomorphicBundleType := {M : Manifold} → ComplexAtlas M → SmoothBundle M ℂ → Type
def complexStructureType := {M : Manifold} → ComplexAtlas M → (x : M) →
  Tangent M x →ₗ[ℝ] Tangent M x
def antiPartType := {M : Manifold} → ComplexAtlas M → {x : M} → Cotangent M x →
  Tangent M x →ₗ[ℝ] ℂ
def biFormType := {M : Manifold} → SmoothBundle M ℂ → ℕ → ℕ → Type
def smoothBiFormType := {M : Manifold} → {p q : ℕ} → {W : SmoothBundle M ℂ} →
  ComplexAtlas M → BiForm W p q → Prop
def dolbeaultType := {M : Manifold} → {p q : ℕ} → {A : ComplexAtlas M} →
  {W : SmoothBundle M ℂ} → HolomorphicBundle A W → BiForm W p q → BiForm W p (q+1) → Prop
def scalarDolbeaultType := {M : Manifold} → {p q : ℕ} → ComplexAtlas M →
  BiForm (scalarLine M) p q → BiForm (scalarLine M) p (q+1) → Prop

def scalarFormValue : scalarFormType := @ScalarForm
def bundleFormValue : bundleFormType := @BundleForm
def smoothScalarValue : smoothScalarType := @SmoothScalar
def smoothFormValue : smoothFormType := @SmoothForm
def flatValue : flatType := @Flat
def deRhamValue : deRhamType := @DeRham
def covariantExteriorValue : covariantExteriorType := @CovariantExterior
def flatDeRhamValue : flatDeRhamType := @FlatDeRham
def exteriorMultiplyValue : exteriorMultiplyType := @ExteriorMultiply
def adjointContractionValue : adjointContractionType := @AdjointContraction
def wedgeEvaluationValue : wedgeEvaluationType := @WedgeEvaluation
def complexAtlasValue : complexAtlasType := @ComplexAtlas
def holomorphicBundleValue : holomorphicBundleType := @HolomorphicBundle
def complexStructureValue : complexStructureType := @complexStructure
def antiPartValue : antiPartType := @antiPart
def biFormValue : biFormType := @BiForm
def smoothBiFormValue : smoothBiFormType := @SmoothBiForm
def dolbeaultValue : dolbeaultType := @Dolbeault
def scalarDolbeaultValue : scalarDolbeaultType := @ScalarDolbeault
end Specs.IndexGeometry.GEO12.Forms
