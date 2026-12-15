import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box

open LocalUniformity (CubeVertex ShortInterval)
open LocalUniformity.CubeSpec
open LocalUniformity.BoxSpec (cyclicExtend)

namespace OrdinaryV89.AffineCubeTransferSpec

/-- The real interval with integer letters from `a` through `a + m - 1`. -/
noncomputable def translatedBlock (a : ℤ) (m : ℕ) : ShortInterval :=
  ⟨(a : ℝ) - 1, (m : ℝ)⟩

def translatedBlockType := ℤ → ℕ → ShortInterval

def translatedBlockIntegersStatement : Prop :=
  ∀ (a : ℤ) (m : ℕ), (translatedBlock a m).integers = Finset.Ico a (a + (m : ℤ))

def translatedBlockCardStatement : Prop :=
  ∀ (a : ℤ) (m : ℕ), (translatedBlock a m).integers.card = m

/-- Translation moves the base and leaves all signed steps unchanged. -/
def translatedCubesStatement : Prop :=
  ∀ (s : ℕ) (a : ℤ) (m : ℕ),
    intervalCubes s (translatedBlock a m) =
      (cubes s m).map
        ⟨fun c => (a + c.1, c.2), by
          intro c d h
          have h₁ : a + c.1 = a + d.1 := congrArg Prod.fst h
          have h₂ := congrArg (fun p : CubeTuple s => p.2) h
          exact Prod.ext (add_left_cancel h₁) h₂⟩

def translatedCubeMeanStatement : Prop :=
  ∀ (s : ℕ) (a : ℤ) (m : ℕ) (f : CubeVertex s → ℤ → ℂ),
    intervalCubeMean (translatedBlock a m) f =
      intervalCubeMean (blockInterval m) (fun ω i => f ω (a + i))

def intervalCubeLiftStatement : Prop :=
  ∀ {s M : ℕ} [NeZero M] (I : ShortInterval), 2 * I.integers.card < M →
    ∀ (x : ZMod M) (h : Fin s → ZMod M),
      (∀ ω : CubeVertex s, ∃ n ∈ I.integers, (n : ZMod M) = position x h ω) →
      ∃! c : CubeTuple s, c ∈ intervalCubes s I ∧
        (c.1 : ZMod M) = x ∧ ∀ i, (c.2 i : ZMod M) = h i

def intervalCubeTransferStatement : Prop :=
  ∀ {s M : ℕ} [NeZero M] (I : ShortInterval) (f : CubeVertex s → ℤ → ℂ),
    2 * I.integers.card < M →
    groupCubeMean (fun ω => cyclicExtend M I.integers (f ω)) =
      ((intervalCubes s I).card : ℂ) / (M : ℂ) ^ (s + 1) * intervalCubeMean I f

/-- Each word may be extended by zero from its own subinterval of the enclosing interval. -/
def supportedCubeTransferStatement : Prop :=
  ∀ {s M : ℕ} [NeZero M] (I : ShortInterval)
    (S : CubeVertex s → Finset ℤ) (f : CubeVertex s → ℤ → ℂ),
    (∀ ω, S ω ⊆ I.integers) → 2 * I.integers.card < M →
    groupCubeMean (fun ω => cyclicExtend M (S ω) (f ω)) =
      ((intervalCubes s I).card : ℂ) / (M : ℂ) ^ (s + 1) *
        intervalCubeMean I (fun ω i => if i ∈ S ω then f ω i else 0)

def intervalGowersTransferStatement : Prop :=
  ∀ {s M : ℕ} [NeZero M] (I : ShortInterval) (f : ℤ → ℂ),
    0 < s → 2 * I.integers.card < M →
    groupGowers s (cyclicExtend M I.integers f) =
      (((intervalCubes s I).card : ℝ) / (M : ℝ) ^ (s + 1)) ^ ((2 ^ s : ℝ)⁻¹) *
        intervalGowers s I f

end OrdinaryV89.AffineCubeTransferSpec
