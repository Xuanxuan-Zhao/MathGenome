import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import Mathlib.Data.Fintype.Vector

/-! EQ01, Chapter 1. Fields and expressions are total representatives.
Only their values on the specified open domain and admissible jets matter.
Sym (Fin n) d is the subtype of spatial multiindices of cardinality d. -/
noncomputable section
namespace FourVolumes.EQ01.Symbols.Spec
open FourVolumes.EQ01.Spatial.Spec

abbrev IndexType := ℕ → ℕ → Type
abbrev Index : IndexType :=
  fun n m => Σ d : Fin (m+1), Sym (Fin n) d.val

abbrev JetType := Type → ℕ → ℕ → ℕ → Type
abbrev Jet : JetType :=
  fun K n N m => Index n m → (Fin N → K)

abbrev jetType := {n N : ℕ} → {K : Type} → [RCLike K] → (m : ℕ) → (Space n → Fin N → K) → Space n → Jet K n N m
abbrev jet : jetType :=
  fun {_ _} {_} _ _ u x a j => multiPartial (fun y => u y j) a.2.val x

abbrev projectType := {K : Type} → {n N m r : ℕ} → r ≤ m → Jet K n N m → Jet K n N r
abbrev project : projectType :=
  fun h z a => z ⟨Fin.castLE (Nat.succ_le_succ h) a.1, a.2⟩

abbrev topType := {K : Type} → {n N m : ℕ} → Jet K n N m → Sym (Fin n) m → Fin N → K
abbrev top : topType :=
  fun {_} {_ _ m} z a => z ⟨Fin.last m, a⟩

abbrev ExpressionType := ℕ → ℕ → ℕ → ℕ → Type
abbrev Expression : ExpressionType :=
  fun n N M m => Space n → Jet ℝ n N m → Fin M → ℝ

/- Product boxes allow arbitrary coordinate sets, in particular intervals. -/
abbrev jetBoxType := {n N m : ℕ} → (Index n m → Fin N → Set ℝ) → Set (Jet ℝ n N m)
abbrev jetBox : jetBoxType :=
  fun I => {z | ∀ a j, z a j ∈ I a j}

abbrev FactorsThroughType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N m) → Expression n N M m → ℕ → Prop
abbrev FactorsThrough : FactorsThroughType :=
  fun {n N M m} Ω D F r =>
    ∃ (h : r ≤ m) (G : Expression n N M r), ∀ x ∈ Ω, ∀ z ∈ D,
      F x z = G x (project h z)

abbrev HasOrderType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N m) → Expression n N M m → ℕ → Prop
abbrev HasOrder : HasOrderType :=
  fun Ω D F r => IsLeast {k | FactorsThrough Ω D F k} r

abbrev TopAffectsType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N m) → Expression n N M m → Prop
abbrev TopAffects : TopAffectsType :=
  fun {n N _ m} Ω D F =>
    ∃ x ∈ Ω, ∃ z ∈ D, ∃ y ∈ D, ∃ a : Index n m, a.1.val = m ∧
      ∃ j : Fin N, (∀ b i, b ≠ a ∨ i ≠ j → z b i = y b i) ∧ F x z ≠ F x y

abbrev AffineInTopType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N (m+1)) → Expression n N M (m+1) → Prop
abbrev AffineInTop : AffineInTopType :=
  fun {n N M m} Ω D F =>
    ∀ x ∈ Ω, ∀ w : Jet ℝ n N m,
      ∃ (L : (Sym (Fin n) (m+1) → Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (b : Fin M → ℝ),
        ∀ z ∈ D, project (Nat.le_succ m) z = w → F x z = L (top z) + b

abbrev FullyNonlinearType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N (m+1)) → Expression n N M (m+1) → Prop
abbrev FullyNonlinear : FullyNonlinearType :=
  fun Ω D F => ¬ AffineInTop Ω D F

abbrev QuasilinearType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N (m+1)) → Expression n N M (m+1) → Prop
abbrev Quasilinear : QuasilinearType :=
  fun {n N M m} Ω D F =>
    ∃ (A : Space n → Jet ℝ n N m → Sym (Fin n) (m+1) → Matrix (Fin M) (Fin N) ℝ)
      (B : Expression n N M m), ∀ x ∈ Ω, ∀ z ∈ D,
        let w := project (Nat.le_succ m) z
        F x z = (∑ α, (A x w α).mulVec (top z α)) + B x w

abbrev SemilinearType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N (m+1)) → Expression n N M (m+1) → Prop
abbrev Semilinear : SemilinearType :=
  fun {n N M m} Ω D F =>
    ∃ (A : Space n → Sym (Fin n) (m+1) → Matrix (Fin M) (Fin N) ℝ)
      (B : Expression n N M m), ∀ x ∈ Ω, ∀ z ∈ D,
        let w := project (Nat.le_succ m) z
        F x z = (∑ α, (A x α).mulVec (top z α)) + B x w

/- W is the projected jet set. The affine extension has value −f at zero. -/
abbrev AffineLowerTermType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N m) → Expression n N M m → (Space n → Fin M → ℝ) → Prop
abbrev AffineLowerTerm : AffineLowerTermType :=
  fun {n N M m} Ω W B f =>
    ∀ x ∈ Ω, ∃ L : Jet ℝ n N m →ₗ[ℝ] (Fin M → ℝ),
      ∀ w ∈ W, B x w = L w - f x

abbrev ZeroForcingType := {n M : ℕ} → Domain n → (Space n → Fin M → ℝ) → Prop
abbrev ZeroForcing : ZeroForcingType :=
  fun Ω f => ∀ x ∈ Ω, f x = 0

abbrev multiFactorialType := {n : ℕ} → MultiIndex n → ℕ
abbrev multiFactorial : multiFactorialType :=
  fun α => ∏ j, (α.count j).factorial

abbrev CoefficientsType := Type → ℕ → ℕ → ℕ → ℕ → Type
abbrev Coefficients : CoefficientsType :=
  fun K n N M m => Space n → Index n m → Matrix (Fin M) (Fin N) K

/- Includes the affine lower terms. The constant term is −f. -/
abbrev LinearEquationType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N m) → Expression n N M m → (Space n → Fin M → ℝ) → Prop
abbrev LinearEquation : LinearEquationType :=
  fun {n N M m} Ω D F f =>
    ∃ A : Coefficients ℝ n N M m, ∀ x ∈ Ω, ∀ z ∈ D,
      F x z = (∑ a, (A x a).mulVec (z a)) - f x

abbrev HomogeneousType := {n N M m : ℕ} → Domain n → Set (Jet ℝ n N m) → Expression n N M m → Prop
abbrev Homogeneous : HomogeneousType :=
  fun Ω D F => LinearEquation Ω D F 0

abbrev actionType := {n N M m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N M m → (Space n → Fin N → K) → Space n → Fin M → K
abbrev action : actionType :=
  fun {_ _ _ m} {_} _ A u x => ∑ a, (A x a).mulVec (jet m u x a)

abbrev frequencyPowerType := {n : ℕ} → MultiIndex n → Space n → ℂ
abbrev frequencyPower : frequencyPowerType :=
  fun α ξ => ∏ j, (Complex.I * (ξ j : ℂ)) ^ α.count j

abbrev complexifyType := {K : Type} → [RCLike K] → K → ℂ
abbrev complexify : complexifyType :=
  fun {_} _ z => (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I

abbrev fullSymbolType := {n N M m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N M m → Space n → Space n → Matrix (Fin M) (Fin N) ℂ
abbrev fullSymbol : fullSymbolType :=
  fun {_ _ _ _} {_} _ A x ξ =>
    ∑ a, frequencyPower a.2.val ξ • (A x a).map complexify

abbrev degreeSymbolType := {n N M m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N M m → ℕ → Space n → Space n → Matrix (Fin M) (Fin N) ℂ
abbrev degreeSymbol : degreeSymbolType :=
  fun {_ _ _ _} {_} _ A k x ξ =>
    ∑ a with a.1.val = k, frequencyPower a.2.val ξ • (A x a).map complexify

abbrev principalSymbolType := {n N M m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N M m → Space n → Space n → Matrix (Fin M) (Fin N) ℂ
abbrev principalSymbol : principalSymbolType :=
  fun {_ _ _ m} {_} _ A => degreeSymbol A m

abbrev NoncharacteristicType := {n N m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N N m → Space n → Space n → Prop
abbrev Noncharacteristic : NoncharacteristicType :=
  fun A p e => IsUnit (principalSymbol A p e)

abbrev RegularLevelAtType := {n : ℕ} → ℕ → (Space n → ℝ) → Space n → Prop
abbrev RegularLevelAt : RegularLevelAtType :=
  fun m φ p => φ p = 0 ∧ ContDiffAt ℝ (↑(max m 1)) φ p ∧ gradient φ p ≠ 0

abbrev NoncharacteristicLevelType := {n N m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N N m → (Space n → ℝ) → Space n → Prop
abbrev NoncharacteristicLevel : NoncharacteristicLevelType :=
  fun {_ _ m} {_} _ A φ p =>
    RegularLevelAt m φ p ∧ Noncharacteristic A p (gradient φ p)

/- T is the tangent hyperplane. Test all nonzero elements of its annihilator. -/
abbrev IntrinsicNoncharacteristicType := {n N m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N N m → Space n → Submodule ℝ (Space n) → Prop
abbrev IntrinsicNoncharacteristic : IntrinsicNoncharacteristicType :=
  fun {n _ _} {_} _ A p T =>
    ∀ e : Space n, e ≠ 0 → (∀ v ∈ T, (∑ j, e j * v j) = 0) →
      Noncharacteristic A p e

abbrev EllipticAtType := {n N m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N N m → Space n → Prop
abbrev EllipticAt : EllipticAtType :=
  fun A p => ∀ ξ, ξ ≠ 0 → Noncharacteristic A p ξ

abbrev EllipticOnType := {n N m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n N N m → Domain n → Prop
abbrev EllipticOn : EllipticOnType :=
  fun A Ω => ∀ p ∈ Ω, EllipticAt A p

abbrev characteristicValueType := {n m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n 1 1 m → Space n → Space n → Space n → ℝ → ℂ
abbrev characteristicValue : characteristicValueType :=
  fun {_ m} {_} _ A p e η τ =>
    (Complex.I ^ m)⁻¹ * principalSymbol A p (η + τ • e) 0 0

abbrev StrictlyHyperbolicType := {n m : ℕ} → {K : Type} → [RCLike K] → Coefficients K n 1 1 m → Space n → Space n → Prop
abbrev StrictlyHyperbolic : StrictlyHyperbolicType :=
  fun {n m} {_} _ A p e =>
    Noncharacteristic A p e ∧ ∀ η : Space n, (¬ ∃ c : ℝ, η = c • e) →
      ∃ roots : Fin m ↪ ℝ, ∀ τ : ℝ,
        characteristicValue A p e η τ = 0 ↔ τ ∈ Set.range roots

end FourVolumes.EQ01.Symbols.Spec
