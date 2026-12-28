import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

noncomputable section
namespace Specs.JointFoundations.FND08
universe w

/-- Ambient Euclidean interior, so touching faces are allowed. -/
def boxInterior {n : ℕ} (b : Fin n → ℝ × ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j, (b j).1 < x j ∧ x j < (b j).2}

/-- FND08-D04-05. Both spaces inherit the product subspace topology.
The formulas work uniformly in dimension n, in particular for n ≥ 1. -/
abbrev LittleCubes (n : ℕ) (I : Type w) [Finite I] :=
  {b : I → Fin n → ℝ × ℝ //
    (∀ i j, 0 ≤ (b i j).1 ∧ (b i j).1 < (b i j).2 ∧ (b i j).2 ≤ 1) ∧
    ∀ i k, i ≠ k → ∀ x, x ∈ boxInterior (b i) → x ∉ boxInterior (b k)}

abbrev CubeConfigurations (n : ℕ) (I : Type w) [Finite I] :=
  {c : I → Fin n → ℝ //
    (∀ i j, 0 < c i j ∧ c i j < 1) ∧ Function.Injective c}

variable {n : ℕ} {I J : Type w} [Finite I] [Finite J]

def affineCoord (p : ℝ × ℝ) (t : ℝ) : ℝ := p.1 + (p.2 - p.1) * t

def cubeMap (b : LittleCubes n I) (i : I) (t : Fin n → unitInterval) :
    Fin n → unitInterval := fun j =>
  ⟨affineCoord (b.val i j) (t j), by
    obtain ⟨ha, hab, hb⟩ := b.property.1 i j
    have hd := sub_pos.mpr hab
    unfold affineCoord
    constructor
    · exact add_nonneg ha (mul_nonneg hd.le (t j).property.1)
    · have h := mul_le_mul_of_nonneg_left (t j).property.2 hd.le
      linarith⟩

def cubeCenters (b : LittleCubes n I) : CubeConfigurations n I := by
  let c := fun i j => ((b.val i j).1 + (b.val i j).2) / 2
  have inside (i : I) : c i ∈ boxInterior (b.val i) := by
    intro j
    have h := (b.property.1 i j).2.1
    dsimp [c]
    constructor <;> linarith
  refine ⟨c, ?_, ?_⟩
  · intro i j
    exact ⟨lt_of_le_of_lt (b.property.1 i j).1 (inside i j).1,
      lt_of_lt_of_le (inside i j).2 (b.property.1 i j).2.2⟩
  · intro i k h
    by_contra hne
    exact b.property.2 i k hne (c i) (inside i) (h.symm ▸ inside k : c i ∈ boxInterior (b.val k))

def cubeReindex (e : J ≃ I) (b : LittleCubes n I) : LittleCubes n J :=
  ⟨b.val ∘ e, fun i => b.property.1 (e i),
    fun i k h => b.property.2 (e i) (e k) (e.injective.ne h)⟩

def configReindex (e : J ≃ I) (c : CubeConfigurations n I) : CubeConfigurations n J :=
  ⟨c.val ∘ e, fun i => c.property.1 (e i), c.property.2.comp e.injective⟩

def LittleCubesType := (n : ℕ) → (I : Type w) → [Finite I] → Type w
def CubeConfigurationsType := LittleCubesType.{w}
def boxInteriorType := ∀ {n : ℕ}, (Fin n → ℝ × ℝ) → Set (Fin n → ℝ)
def affineCoordType := ℝ × ℝ → ℝ → ℝ
def cubeMapType := ∀ {n : ℕ} {I : Type w} [Finite I],
  LittleCubes n I → I → (Fin n → unitInterval) → Fin n → unitInterval
def cubeCentersType := ∀ {n : ℕ} {I : Type w} [Finite I],
  LittleCubes n I → CubeConfigurations n I
def cubeReindexType := ∀ {n : ℕ} {I J : Type w} [Finite I] [Finite J],
  (J ≃ I) → LittleCubes n I → LittleCubes n J
def configReindexType := ∀ {n : ℕ} {I J : Type w} [Finite I] [Finite J],
  (J ≃ I) → CubeConfigurations n I → CubeConfigurations n J

end Specs.JointFoundations.FND08
