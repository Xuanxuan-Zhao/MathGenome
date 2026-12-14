import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace LocalUniformity.BoxSpec

noncomputable section

def cyclicExtendType := (m : ℕ) → Finset ℤ → (ℤ → ℂ) → ZMod m → ℂ

/-- Zero extension under an injective reduction on the indicated support. -/
def cyclicExtend : cyclicExtendType :=
  fun m S f y => ∑ n ∈ S, if (n : ZMod m) = y then f n else 0

def groupBoxNonnegStatement : Prop :=
  ∀ {G : Type*} [Fintype G] [AddCommGroup G] {j : ℕ} (H : Fin j → Multiset G)
    (f : G → ℂ), 0 < j → (∀ i, H i ≠ 0) →
    (CubeSpec.groupBox H f).im = 0 ∧ 0 ≤ (CubeSpec.groupBox H f).re

def groupBoxMixedLeStatement : Prop :=
  ∀ {G : Type*} [Fintype G] [AddCommGroup G] {j : ℕ} (H : Fin j → Multiset G)
    (f : CubeVertex j → G → ℂ), 0 < j → (∀ i, H i ≠ 0) →
    ‖CubeSpec.groupBoxMixed H f‖ ≤
      ∏ ω, (CubeSpec.groupBox H (f ω)).re ^ ((2 ^ j : ℝ)⁻¹)

def groupCubeNonnegStatement : Prop :=
  ∀ {G : Type*} [Fintype G] [AddCommGroup G] {j : ℕ} (f : G → ℂ), 0 < j →
    (CubeSpec.groupCubeMean (j := j) (fun _ => f)).im = 0 ∧
      0 ≤ (CubeSpec.groupCubeMean (j := j) (fun _ => f)).re

def groupCubeMixedLeStatement : Prop :=
  ∀ {G : Type*} [Fintype G] [AddCommGroup G] {j : ℕ} (f : CubeVertex j → G → ℂ),
    0 < j → ‖CubeSpec.groupCubeMean f‖ ≤ ∏ ω, CubeSpec.groupGowers j (f ω)

def intervalCubeLiftStatement : Prop :=
  ∀ {j m : ℕ} [NeZero m] (I : ShortInterval), 2 * I.integers.card < m →
    ∀ (x : ZMod m) (h : Fin j → ZMod m),
      (∀ ω : CubeVertex j, ∃ n ∈ I.integers, (n : ZMod m) = CubeSpec.position x h ω) →
      ∃! c : ℤ × (Fin j → ℤ), c ∈ CubeSpec.intervalCubes j I ∧
        (c.1 : ZMod m) = x ∧ ∀ i, (c.2 i : ZMod m) = h i

def intervalCubeTransferStatement : Prop :=
  ∀ {j m : ℕ} [NeZero m] (I : ShortInterval) (f : CubeVertex j → ℤ → ℂ),
    2 * I.integers.card < m →
    CubeSpec.groupCubeMean (fun ω => cyclicExtend m I.integers (f ω)) =
      ((CubeSpec.intervalCubes j I).card : ℂ) / (m : ℂ) ^ (j + 1) *
        CubeSpec.intervalCubeMean I f

def intervalCubeNonnegStatement : Prop :=
  ∀ {j : ℕ} (I : ShortInterval) (f : ℤ → ℂ), 0 < j →
    (CubeSpec.intervalCubeMean (j := j) I (fun _ => f)).im = 0 ∧
      0 ≤ (CubeSpec.intervalCubeMean (j := j) I (fun _ => f)).re

def intervalCubeMixedLeStatement : Prop :=
  ∀ {j : ℕ} (I : ShortInterval) (f : CubeVertex j → ℤ → ℂ), 0 < j →
    ‖CubeSpec.intervalCubeMean I f‖ ≤ ∏ ω, CubeSpec.intervalGowers j I (f ω)

def intervalGowersExtensionStatement : Prop :=
  ∀ {j m : ℕ} [NeZero m] (I : ShortInterval) (f : ℤ → ℂ),
    0 < j → I.integers.Nonempty → 2 * I.integers.card < m →
    CubeSpec.groupGowers j (cyclicExtend m I.integers f) =
      CubeSpec.groupGowers j (cyclicExtend m I.integers (fun _ => 1)) *
        CubeSpec.intervalGowers j I f

def integerBoxTransferStatement : Prop :=
  ∀ {j m : ℕ} [NeZero m] (H : Fin j → Multiset ℤ)
    (f : CubeVertex j → (ℤ →₀ ℂ)) (B : ℕ),
    (∀ ω n, n ∈ (f ω).support → |n| ≤ (B : ℤ)) →
    (∀ i n, n ∈ H i → |n| ≤ (B : ℤ)) →
    (2 * j + 2) * B < m →
    CubeSpec.groupBoxMixed (fun i => (H i).map (fun n : ℤ => (n : ZMod m)))
      (fun ω => cyclicExtend m (f ω).support (f ω)) =
      (m : ℂ)⁻¹ * CubeSpec.integerBoxMixed H f

def integerBoxNonnegStatement : Prop :=
  ∀ {j : ℕ} (H : Fin j → Multiset ℤ) (f : ℤ →₀ ℂ), 0 < j → (∀ i, H i ≠ 0) →
    (CubeSpec.integerBox H f).im = 0 ∧ 0 ≤ (CubeSpec.integerBox H f).re

def integerBoxMixedLeStatement : Prop :=
  ∀ {j : ℕ} (H : Fin j → Multiset ℤ) (f : CubeVertex j → (ℤ →₀ ℂ)),
    0 < j → (∀ i, H i ≠ 0) →
    ‖CubeSpec.integerBoxMixed H f‖ ≤
      ∏ ω, (CubeSpec.integerBox H (f ω)).re ^ ((2 ^ j : ℝ)⁻¹)

end
end LocalUniformity.BoxSpec
