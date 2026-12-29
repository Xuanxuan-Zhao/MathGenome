import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace FourVolumes.EQ01.C01_06.Spec
open Spatial.Spec Symbols.Spec Filter Topology ContDiff
variable {n N M m : ℕ}

def coeff (F : Expression n N M m) (z : Jet ℝ n N m) : Coefficients ℝ n N M m :=
  fun x a => LinearMap.toMatrix' ((fderiv ℝ (F x) z).toLinearMap.comp
    (LinearMap.single ℝ (fun _ : Index n m => Fin N → ℝ) a))

def Linearization : Prop :=
  ∀ {n N M m : ℕ} (F : Expression n N M m) (u v : Space n → Fin N → ℝ) (x : Space n),
    DifferentiableAt ℝ (F x) (jet m u x) →
    let A : Coefficients ℝ n N M m := fun y => coeff F (jet m u y) y
    HasDerivAt (fun s : ℝ => F x (jet m u x + s • jet m v x)) (action A v x) 0 ∧
    ∀ ξ, principalSymbol A x ξ =
      ∑ a : Index n m with a.1.val = m,
        frequencyPower a.2.val ξ • (coeff F (jet m u x) x a).map complexify

/-- Increment of the jet from changing just the pure transverse derivative by v.
The top tensor is the m-fold conormal power times v. -/
def shift (m N : ℕ) (e : Space n) : (Fin N → ℝ) →ₗ[ℝ] Jet ℝ n N m where
  toFun v a := if a.1.val = m then (∏ j, e j ^ a.2.val.count j) • v else 0
  map_add' v w := by ext a i; simp [smul_add]; split <;> simp
  map_smul' r v := by ext a i; simp; split <;> simp [mul_left_comm]

def equation (F : Expression n N N m) (e : Space n)
    (q : (Space n × Jet ℝ n N m) × (Fin N → ℝ)) :=
  F q.1.1 (q.1.2 + shift m N e q.2)

def TestBranch : Prop :=
  ∀ {n N m : ℕ} (F : Expression n N N m) (p e : Space n) (z : Jet ℝ n N m),
    ContDiffAt ℝ ∞ (Function.uncurry F) (p,z) → F p z = 0 →
    let D := fderiv ℝ (fun v => F p (z + shift m N e v)) 0
    let A := coeff F z
    principalSymbol A p e = Complex.I ^ m • (LinearMap.toMatrix' D.toLinearMap).map Complex.ofReal ∧
    (Noncharacteristic A p e ↔ D.IsInvertible) ∧
    (Noncharacteristic A p e →
      ∃ g : Space n × Jet ℝ n N m → Fin N → ℝ,
        g (p,z) = 0 ∧ ContDiffAt ℝ ∞ g (p,z) ∧
        (∀ᶠ q in 𝓝 (p,z), equation F e (q,g q) = 0) ∧
        (∀ᶠ q in 𝓝 ((p,z),0), equation F e q = 0 ↔ g q.1 = q.2))

def Lower : Prop :=
  ∀ {n N M m : ℕ} (Ω : Domain n) (S : Set (Jet ℝ n N (m+1)))
    (F : Expression n N M (m+1)), Quasilinear Ω S F →
    ∀ p ∈ Ω, ∀ z w, S ∈ 𝓝 z → S ∈ 𝓝 w →
    project (Nat.le_succ m) z = project (Nat.le_succ m) w →
    DifferentiableAt ℝ (F p) z → DifferentiableAt ℝ (F p) w →
    ∀ e, principalSymbol (coeff F z) p e = principalSymbol (coeff F w) p e

def cubic (r : ℝ) := r^2 * (r-1)
def Roots : Prop :=
  let u : ℝ → ℝ := fun _ => 0
  let v : ℝ → ℝ := id
  u 0 = v 0 ∧ u 0 = 0 ∧
    ∀ t, cubic (deriv u t) = 0 ∧ cubic (deriv v t) = 0 ∧
      deriv cubic (deriv u t) = 0 ∧ deriv cubic (deriv v t) = 1 ∧
      Matrix.rank (fun _ _ : Fin 1 => deriv cubic (deriv u t) : Matrix (Fin 1) (Fin 1) ℝ) = 0 ∧
      Matrix.rank (fun _ _ : Fin 1 => deriv cubic (deriv v t) : Matrix (Fin 1) (Fin 1) ℝ) = 1
end FourVolumes.EQ01.C01_06.Spec
