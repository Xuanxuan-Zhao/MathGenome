import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.Analysis.Normed.Module.Alternating.Basic

noncomputable section
namespace A056

/-- A negative degree uses the zero space of alternating (N+1)-forms.
All nonnegative degrees retain their actual arity, including above top degree. -/
def exteriorArity (N : ℕ) : ℤ → ℕ
  | .ofNat k => k
  | .negSucc _ => N + 1

abbrev Covector (N : ℕ) (m : ℤ) := E N [⋀^Fin (exteriorArity N m)]→L[ℝ] ℝ
abbrev ExteriorVector (N : ℕ) (m : ℤ) := StrongDual ℝ (Covector N m)

variable {N M k : ℕ} {m p q : ℤ}

/-- Finite coordinate expansion supplies continuity for the algebraic shuffle product. -/
def forgetContinuityEquiv (N k : ℕ) :
    (E N [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] (E N [⋀^Fin k]→ₗ[ℝ] ℝ) := by
  refine LinearEquiv.ofBijective ContinuousAlternatingMap.toAlternatingMapLinear
    ⟨ContinuousAlternatingMap.toAlternatingMap_injective, ?_⟩
  intro a
  have hc : Continuous a.toMultilinearMap := by
    let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
    have h : (⇑a.toMultilinearMap) = fun v : Fin k → E N =>
        ∑ r : Fin k → Fin N, (∏ i, b.coord (r i) (v i)) • a (fun i => b (r i)) := by
      funext v
      have e := a.toMultilinearMap.map_sum (α := fun _ => Fin N)
        (fun i j => b.repr (v i) j • b j)
      simp only [b.sum_repr, MultilinearMap.map_smul_univ, Module.Basis.coord_apply] at e ⊢
      exact e
    rw [h]
    exact continuous_finsetSum _ fun r _ =>
      (continuous_finsetProd _ fun i _ =>
        (b.coord (r i)).continuous_of_finiteDimensional.comp (continuous_apply i)).smul
          continuous_const
  exact ⟨⟨⟨a.toMultilinearMap, hc⟩, a.map_eq_zero_of_eq'⟩, rfl⟩

def exteriorDualEquiv (N k : ℕ) :
    (E N [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] (⋀[ℝ]^k (E N) →ₗ[ℝ] ℝ) :=
  (forgetContinuityEquiv N k).trans exteriorPower.alternatingMapLinearEquiv

instance finiteDimensionalCovector (N k : ℕ) :
    FiniteDimensional ℝ (E N [⋀^Fin k]→L[ℝ] ℝ) :=
  FiniteDimensional.of_injective (exteriorDualEquiv N k).toLinearMap
    (exteriorDualEquiv N k).injective

def scalarCovector (N : ℕ) : ℝ ≃L[ℝ] Covector N 0 :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (E N) ℝ (Fin 0)).toContinuousLinearEquiv

def scalarVector (N : ℕ) : ℝ ≃L[ℝ] ExteriorVector N 0 :=
  ContinuousLinearMap.toSpanSingletonCLE.trans
    ((scalarCovector N).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))

def frameVector (v : Fin k → E N) : ExteriorVector N k :=
  ContinuousAlternatingMap.apply ℝ (E N) ℝ v

def frameLength (v : Fin k → E N) : ℝ := Real.sqrt (Matrix.gram ℝ v).det

/-- Evaluation identifies the dual of alternating forms with the Gram exterior power. -/
def asExteriorPower (ξ : ExteriorVector N m) : ⋀[ℝ]^(exteriorArity N m) (E N) :=
  (Module.evalEquiv ℝ _).symm
    (ξ.toLinearMap.comp (exteriorDualEquiv N (exteriorArity N m)).symm.toLinearMap)

def exteriorLength (ξ : ExteriorVector N m) : ℝ := ‖asExteriorPower ξ‖

def IsSimpleVector (ξ : ExteriorVector N m) : Prop :=
  0 ≤ m ∧ (m = 0 ∨ ∃ v : Fin (exteriorArity N m) → E N,
    ξ = ContinuousAlternatingMap.apply ℝ (E N) ℝ v)

def IsUnitSimple (ξ : ExteriorVector N m) : Prop :=
  IsSimpleVector ξ ∧ exteriorLength ξ = 1

def comass (a : Covector N m) : ℝ :=
  sSup {t : ℝ | ∃ ξ : ExteriorVector N m, IsUnitSimple ξ ∧ t = |ξ a|}

def massNorm (ξ : ExteriorVector N m) : ℝ :=
  sSup {t : ℝ | ∃ a : Covector N m, comass a ≤ 1 ∧ t = |ξ a|}

def standardOrientation (N : ℕ) : ExteriorVector N N :=
  frameVector (EuclideanSpace.basisFun (Fin N) ℝ)

/-- Shuffle product in the order of the two consecutive blocks. -/
def wedgeNat {i j : ℕ} (a : Covector N i) :
    Covector N j →L[ℝ] Covector N (↑(i + j) : ℤ) :=
  let t := TensorProduct.mk ℝ _ (E N [⋀^Fin j]→ₗ[ℝ] ℝ) (a.toAlternatingMap)
  let mul := LinearMap.compAlternatingMapₗ ℝ (TensorProduct.lid ℝ ℝ).toLinearMap
    (M := E N) (ι := Fin i ⊕ Fin j)
  let reindex := AlternatingMap.domDomCongrₗ ℝ (finSumFinEquiv (m := i) (n := j))
    (M := E N) (N := ℝ) (R := ℝ)
  LinearMap.toContinuousLinearMap <|
    (forgetContinuityEquiv N (i+j)).symm.toLinearMap ∘ₗ reindex.toLinearMap ∘ₗ
      mul ∘ₗ AlternatingMap.domCoprod' ∘ₗ t ∘ₗ (forgetContinuityEquiv N j).toLinearMap

def wedge : {p q : ℤ} → Covector N p → Covector N q →L[ℝ] Covector N (p + q)
  | .ofNat i, .ofNat j, a => wedgeNat (i := i) (j := j) a
  | .negSucc _, _, _ => 0
  | .ofNat _, .negSucc _, _ => 0

def oneCovector (l : E N →L[ℝ] ℝ) : Covector N 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (E N) ℝ (0 : Fin 1) l

def wedgeOne (m : ℤ) (l : E N →L[ℝ] ℝ) : Covector N (m-1) →L[ℝ] Covector N m :=
  Eq.mp (congrArg (fun r : ℤ => Covector N (m-1) →L[ℝ] Covector N r)
    (show 1 + (m-1) = m by omega)) (wedge (p := 1) (q := m-1) (oneCovector l))

def contract (l : E N →L[ℝ] ℝ) (ξ : ExteriorVector N m) : ExteriorVector N (m-1) :=
  ξ.comp (wedgeOne m l)

def exteriorPullback (A : E N →L[ℝ] E M) :
    (m : ℤ) → Covector M m →L[ℝ] Covector N m
  | .ofNat _ => ContinuousAlternatingMap.compContinuousLinearMapCLM A
  | .negSucc _ => 0

def exteriorAction (A : E N →L[ℝ] E M) (ξ : ExteriorVector N m) : ExteriorVector M m :=
  ξ.comp (exteriorPullback A m)

namespace ExteriorDataSpec

def exteriorArityType := ℕ → ℤ → ℕ
def CovectorType := ℕ → ℤ → Type
def ExteriorVectorType := ℕ → ℤ → Type
def scalarCovectorType := (N : ℕ) → ℝ ≃L[ℝ] Covector N 0
def scalarVectorType := (N : ℕ) → ℝ ≃L[ℝ] ExteriorVector N 0
def frameVectorType := {N k : ℕ} → (Fin k → E N) → ExteriorVector N k
def frameLengthType := {N k : ℕ} → (Fin k → E N) → ℝ
def asExteriorPowerType := {N : ℕ} → {m : ℤ} → ExteriorVector N m → ↥(⋀[ℝ]^(exteriorArity N m) (E N))
def exteriorLengthType := {N : ℕ} → {m : ℤ} → ExteriorVector N m → ℝ
def IsSimpleVectorType := {N : ℕ} → {m : ℤ} → ExteriorVector N m → Prop
def IsUnitSimpleType := {N : ℕ} → {m : ℤ} → ExteriorVector N m → Prop
def comassType := {N : ℕ} → {m : ℤ} → Covector N m → ℝ
def massNormType := {N : ℕ} → {m : ℤ} → ExteriorVector N m → ℝ
def standardOrientationType := (N : ℕ) → ExteriorVector N N
def wedgeNatType := {N i j : ℕ} → Covector N i → Covector N j →L[ℝ] Covector N (↑(i+j) : ℤ)
def wedgeType := {N : ℕ} → {p q : ℤ} → Covector N p → Covector N q →L[ℝ] Covector N (p+q)
def oneCovectorType := {N : ℕ} → (E N →L[ℝ] ℝ) → Covector N 1
def wedgeOneType := {N : ℕ} → (m : ℤ) → (E N →L[ℝ] ℝ) → Covector N (m-1) →L[ℝ] Covector N m
def contractType := {N : ℕ} → {m : ℤ} → (E N →L[ℝ] ℝ) → ExteriorVector N m → ExteriorVector N (m-1)
def exteriorPullbackType := {N M : ℕ} → (E N →L[ℝ] E M) → (m : ℤ) → Covector M m →L[ℝ] Covector N m
def exteriorActionType := {N M : ℕ} → {m : ℤ} → (E N →L[ℝ] E M) → ExteriorVector N m → ExteriorVector M m

def covector_outside : Prop :=
  ∀ {N : ℕ} {m : ℤ}, m < 0 ∨ (N : ℤ) < m → Subsingleton (Covector N m)

def exteriorVector_outside : Prop :=
  ∀ {N : ℕ} {m : ℤ}, m < 0 ∨ (N : ℤ) < m → Subsingleton (ExteriorVector N m)

def scalar_pairing : Prop :=
  ∀ (N : ℕ) (x y : ℝ), scalarVector N x (scalarCovector N y) = y * x

def asExteriorPower_frame : Prop :=
  ∀ {N k : ℕ} (v : Fin k → E N), asExteriorPower (m := k) (frameVector v) = exteriorPower.ιMulti ℝ k v

def exteriorLength_frame : Prop :=
  ∀ {N k : ℕ} (v : Fin k → E N), exteriorLength (m := k) (frameVector v) = frameLength v

def contract_apply : Prop :=
  ∀ {N : ℕ} {m : ℤ} (l : E N →L[ℝ] ℝ) (ξ : ExteriorVector N m) (b : Covector N (m-1)), contract (m := m) l ξ b = ξ (wedgeOne m l b)

end ExteriorDataSpec
end A056
