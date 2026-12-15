import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeparatePhases
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRemoveSixth
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeparate

namespace OrdinaryV89.SexticDualCost.Spec

open LocalUniformity.Eisenstein SeparationSpec
open scoped ContDiff
open Classical

noncomputable section

abbrev q (I : NonzeroIdeal) : ℝ := idealNorm I
abbrev qElement (h : Integer) : ℝ := normSquared (embedding h)

def normWindow : Window ℝ where
  core := Set.Icc 1 2
  outer := Set.Ioo (1 / 2) 3
  compact_core := isCompact_Icc
  open_outer := isOpen_Ioo
  core_subset := fun _ hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩

/-- The Poisson kernel after pulling out the prefactor at the two column scales.
The parameter is the nonnegative square root of the scaled dual row norm. -/
def kernel (f : SchwartzMap ℂ ℂ) (p : ℝ) (v : Joint ℝ ℝ) : ℂ :=
  let r := (WithLp.ofLp v).1 * (WithLp.ofLp v).2
  (Real.sqrt r : ℂ)⁻¹ * RadialSpec.profile (fourier f) (p ^ 2 / r)

def kernelStatement : Prop :=
  ∀ (f : SchwartzMap ℂ ℂ) (C : ℝ), 0 ≤ C →
    ∃ D : ℝ, 0 < D ∧ ∀ p ∈ Set.Icc (0 : ℝ) C,
      HasCjBound 4 (jointOuter normWindow normWindow) (kernel f p) D

def divFamily (t : NonzeroIdeal) (F : Finset NonzeroIdeal) : Finset NonzeroIdeal :=
  F.filter (fun x => x.val ≤ t.val)

def mass (t : NonzeroIdeal) (F : Finset NonzeroIdeal) (z : NonzeroIdeal → ℂ) : ℝ :=
  ∑ x ∈ divFamily t F, ‖z x‖ ^ 2

/-- One fixed-divisor term after phase separation. The two finite families are
indexed by their exponent-one factors, with the shared and higher parts fixed.
Separate restrictions (including the other higher part and the split at the
unit ideal) are included in the finite families before applying `divFamily`.
The sign and the row-dependent fixed phase are included in `w`. -/
def contribution (f : SchwartzMap ℂ ℂ) (C A X₁ X₂ : ℝ)
    (c₀ e t : NonzeroIdeal) (F₁ F₂ : Finset NonzeroIdeal)
    (a₁ a₂ : NonzeroIdeal → ℂ) (w : Integer → ℂ) : ℂ :=
  let σ := q c₀ * X₁ * X₂
  (idealMobius t : ℂ) * ((A / (q e * Real.sqrt σ) : ℝ) : ℂ) *
    ∑ᶠ h : Integer,
      if h ∈ SexticIdealSizes.Spec.elementsUpTo (max 1 (4 * C) * (σ * q e / A)) then
        w h * ∑ x ∈ divFamily t F₁, ∑ y ∈ divFamily t F₂,
          (a₁ x * star (sexticSymbol x h)) * (a₂ y * sexticSymbol y h) *
            kernel f (Real.sqrt (A * qElement h / (σ * q e)))
              (join (q x / X₁) (q y / X₂))
      else 0

/-- The unnormalized kernel in the Poisson term, with the conductor written
as the product of the fixed conductor and the two linear factors. -/
def poissonWeight (f : SchwartzMap ℂ ℂ) (A : ℝ)
    (c₀ e x y : NonzeroIdeal) (h : Integer) : ℂ :=
  let C := q c₀ * q x * q y
  ((A / (q e * Real.sqrt C) : ℝ) : ℂ) *
    RadialSpec.profile (fourier f) (A * qElement h / (C * q e))

def poissonContribution (f : SchwartzMap ℂ ℂ) (A : ℝ)
    (c₀ e t : NonzeroIdeal) (F₁ F₂ : Finset NonzeroIdeal)
    (a₁ a₂ : NonzeroIdeal → ℂ) (w : Integer → ℂ) : ℂ :=
  (idealMobius t : ℂ) *
    ∑ᶠ h : Integer, if h = 0 then 0 else
      w h * ∑ x ∈ divFamily t F₁, ∑ y ∈ divFamily t F₂,
        (a₁ x * star (sexticSymbol x h)) * (a₂ y * sexticSymbol y h) *
          poissonWeight f A c₀ e x y h

def normalizationStatement : Prop :=
  ∀ Φ f C, SexticIdeals.Spec.majorantValue Φ f C →
    ∀ (A X₁ X₂ : ℝ), 0 < A → 0 < X₁ → 0 < X₂ →
    ∀ c₀ e t F₁ F₂,
      (∀ x ∈ F₁, q x / X₁ ∈ normWindow.core) →
      (∀ y ∈ F₂, q y / X₂ ∈ normWindow.core) →
      ∀ a₁ a₂ w,
        poissonContribution f A c₀ e t F₁ F₂ a₁ a₂ w =
          contribution f C A X₁ X₂ c₀ e t F₁ F₂ a₁ a₂ w

/-- The scale comparisons are those of the dyadic block with the linear
factors removed from the conductor: (σ=q_{c₀} X₁ X₂), while the conductor
with those factors reinstated has norm (q_{c₀}q_{x₁}q_{x₂}).
The mass families include the retained families and may keep columns failing
the other-higher-part coprimality condition. -/
def costStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (β : ℝ), ValidExclusions ∅ S →
    7 / 6 < β → β ≤ 2 → SexticSieveDefs.Spec.hypothesisValue S β →
    ∀ Φ f C, SexticIdeals.Spec.majorantValue Φ f C →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ (A B U Z X₁ X₂ : ℝ), 1 ≤ A → 1 ≤ B → 0 < U → 0 < Z →
      1 ≤ X₁ → X₁ ≤ B → 1 ≤ X₂ → X₂ ≤ B →
      Z ≤ X₁ * B / A → Z ≤ X₂ * B / A →
    ∀ c₀ e t : NonzeroIdeal,
      U ^ 2 ≤ 4 * (q c₀ * X₁ * X₂) →
      q c₀ * X₁ * X₂ * q e / A ≤ 1024 * Z →
    ∀ (F₁ F₂ G₁ G₂ : Finset NonzeroIdeal), F₁ ⊆ G₁ → F₂ ⊆ G₂ →
      (∀ x ∈ F₁, IsGood S x.val ∧ CoeffSpec.Squarefree x ∧ q x / X₁ ∈ normWindow.core) →
      (∀ y ∈ F₂, IsGood S y.val ∧ CoeffSpec.Squarefree y ∧ q y / X₂ ∈ normWindow.core) →
    ∀ (a₁ a₂ z₁ z₂ : NonzeroIdeal → ℂ) (w : Integer → ℂ),
      (∀ x ∈ F₁, ‖a₁ x‖ ≤ ‖z₁ x‖) → (∀ y ∈ F₂, ‖a₂ y‖ ≤ ‖z₂ y‖) →
      (∀ h, ‖w h‖ ≤ 1) →
      ‖poissonContribution f A c₀ e t F₁ F₂ a₁ a₂ w‖ ≤
        K * (2 * A * B) ^ ε * (A / U) *
          Real.sqrt (mass t G₁ z₁ * SexticSieveDefs.Spec.dualBoundValue β Z X₁) *
          Real.sqrt (mass t G₂ z₂ * SexticSieveDefs.Spec.dualBoundValue β Z X₂)

/-- The cutoffs in `costStatement` are available from one original pair in
the fixed block, before imposing the auxiliary common divisor of the linear
factors. This distinction allows the divisor expansion at noncoprime pairs. -/
def blockScalesStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (A B : ℝ), 1 ≤ A → 1 ≤ B →
  ∀ (k : Fin 5 → ℕ) (b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e : NonzeroIdeal),
    b₁ ∈ SexticSieveDefs.Spec.columnsValue S B → b₂ ∈ SexticSieveDefs.Spec.columnsValue S B →
    SexticSieveDefs.Spec.inBlockValue k b₁ → SexticSieveDefs.Spec.inBlockValue k b₂ →
    SexticSieveDefs.Spec.matchingRadicalValue b₁ b₂ ≤ e.val →
    let g := SexticSieveDefs.Spec.commonRadicalValue b₁ b₂
    d₁.val = SexticSieveDefs.Spec.sharedPartValue b₁ g →
    d₂.val = SexticSieveDefs.Spec.sharedPartValue b₂ g →
    y₁.val = SexticSieveDefs.Spec.higherPartValue b₁ g →
    y₂.val = SexticSieveDefs.Spec.higherPartValue b₂ g →
    x₁.val = SexticSieveDefs.Spec.linearPartValue b₁ g →
    x₂.val = SexticSieveDefs.Spec.linearPartValue b₂ g →
    SexticSieveDefs.Spec.conductorValue b₁ b₂ = c₀.val * x₁.val * x₂.val →
    let U := SexticSieveDefs.Spec.reducedScaleValue (SexticSieveDefs.Spec.blockScaleValue k) b₁ b₂
    let Z := SexticSieveDefs.Spec.dualScaleValue A (SexticSieveDefs.Spec.blockScaleValue k) b₁ b₂ e
    let X₁ := SexticBlockSizes.Spec.linearScale k d₁
    let X₂ := SexticBlockSizes.Spec.linearScale k d₂
    0 < U ∧ 0 < Z ∧
      1 ≤ X₁ ∧ X₁ ≤ B ∧ 1 ≤ X₂ ∧ X₂ ≤ B ∧
      Z ≤ X₁ * B / A ∧ Z ≤ X₂ * B / A ∧
      U ^ 2 ≤ 4 * (q c₀ * X₁ * X₂) ∧ q c₀ * X₁ * X₂ * q e / A ≤ 1024 * Z

/-- Relate the sum indexed by linear factors to the mass indexed by the
original columns. Each linear factor determines at most one original
column once the shared and higher parts have been fixed. -/
def massComparisonStatement : Prop :=
  ∀ (family : Set NonzeroIdeal), family.Finite → ∀ (G : Finset NonzeroIdeal)
    (parent : G ↪ family) (z : family → ℂ) (z' : NonzeroIdeal → ℂ)
    (g d y : Ideal Integer) (t : NonzeroIdeal),
    (∀ x : G, SexticSieveDefs.Spec.sharedPartValue (parent x).val g = d ∧
      SexticSieveDefs.Spec.higherPartValue (parent x).val g = y ∧
      SexticSieveDefs.Spec.linearPartValue (parent x).val g = x.val.val ∧
      ‖z' x.val‖ ≤ ‖z (parent x)‖) →
    mass t G z' ≤ SexticSieveDefs.Spec.coefficientMassValue family z g d y t


/-- The linear factors retained after the separate column restrictions.
The underlying family is the original block family, and so may contain
columns excluded from the separated sum. -/
structure BlockSide (S : Set (Ideal Integer)) (B : ℝ) (k : Fin 5 → ℕ)
    (g : Ideal Integer) (d y : NonzeroIdeal) where
  family : Set NonzeroIdeal
  inBlock : ∀ b ∈ family, b ∈ SexticSieveDefs.Spec.columnsValue S B ∧
    SexticSieveDefs.Spec.inBlockValue k b
  coeff : family → ℂ
  retained : Finset NonzeroIdeal
  parent : retained ↪ family
  parts : ∀ x : retained,
    SexticSieveDefs.Spec.sharedPartValue (parent x).val g = d.val ∧
    SexticSieveDefs.Spec.higherPartValue (parent x).val g = y.val ∧
    SexticSieveDefs.Spec.linearPartValue (parent x).val g = x.val.val

/-- The fixed contribution in (cut-cost), with the masses taken on the
original block families. The original pair witnesses the block and conductor
scales. The separated coefficients are bounded by the corresponding original
coefficients, and the phase includes the fixed residue sign and fixed Gauss
and row factors. -/
def cutCostStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (β : ℝ), ValidExclusions ∅ S →
    7 / 6 < β → β ≤ 2 → SexticSieveDefs.Spec.hypothesisValue S β →
    ∀ Φ f C, SexticIdeals.Spec.majorantValue Φ f C →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ (A B : ℝ), 1 ≤ A → 1 ≤ B →
    ∀ (k : Fin 5 → ℕ) (b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e t : NonzeroIdeal),
      b₁ ∈ SexticSieveDefs.Spec.columnsValue S B → b₂ ∈ SexticSieveDefs.Spec.columnsValue S B →
      SexticSieveDefs.Spec.inBlockValue k b₁ → SexticSieveDefs.Spec.inBlockValue k b₂ →
      SexticSieveDefs.Spec.matchingRadicalValue b₁ b₂ ≤ e.val →
      let g := SexticSieveDefs.Spec.commonRadicalValue b₁ b₂
      d₁.val = SexticSieveDefs.Spec.sharedPartValue b₁ g →
      d₂.val = SexticSieveDefs.Spec.sharedPartValue b₂ g →
      y₁.val = SexticSieveDefs.Spec.higherPartValue b₁ g →
      y₂.val = SexticSieveDefs.Spec.higherPartValue b₂ g →
      x₁.val = SexticSieveDefs.Spec.linearPartValue b₁ g →
      x₂.val = SexticSieveDefs.Spec.linearPartValue b₂ g →
      SexticSieveDefs.Spec.conductorValue b₁ b₂ = c₀.val * x₁.val * x₂.val →
      ∀ (L : BlockSide S B k g d₁ y₁) (R : BlockSide S B k g d₂ y₂)
        (a₁ a₂ : NonzeroIdeal → ℂ) (w : Integer → ℂ),
        (∀ x : L.retained, ‖a₁ x.val‖ ≤ ‖L.coeff (L.parent x)‖) →
        (∀ y : R.retained, ‖a₂ y.val‖ ≤ ‖R.coeff (R.parent y)‖) →
        (∀ h, ‖w h‖ ≤ 1) →
        let U := SexticSieveDefs.Spec.reducedScaleValue (SexticSieveDefs.Spec.blockScaleValue k) b₁ b₂
        let Z := SexticSieveDefs.Spec.dualScaleValue A (SexticSieveDefs.Spec.blockScaleValue k) b₁ b₂ e
        let X₁ := SexticBlockSizes.Spec.linearScale k d₁
        let X₂ := SexticBlockSizes.Spec.linearScale k d₂
        let M₁ := SexticSieveDefs.Spec.coefficientMassValue L.family L.coeff g d₁.val y₁.val t.val
        let M₂ := SexticSieveDefs.Spec.coefficientMassValue R.family R.coeff g d₂.val y₂.val t.val
        ‖poissonContribution f A c₀ e t L.retained R.retained a₁ a₂ w‖ ≤
          K * (2 * A * B) ^ ε * (A / U) *
            Real.sqrt (M₁ * SexticSieveDefs.Spec.dualBoundValue β Z X₁) *
            Real.sqrt (M₂ * SexticSieveDefs.Spec.dualBoundValue β Z X₂)


end

end OrdinaryV89.SexticDualCost.Spec
