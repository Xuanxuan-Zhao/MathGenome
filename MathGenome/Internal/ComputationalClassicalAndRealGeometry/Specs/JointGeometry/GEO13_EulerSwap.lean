import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EulerIntegral

namespace Specs.JointGeometry.GEO13_EulerSwap

open Set GEO13_OMin GEO13_EulerIntegral
open scoped BigOperators

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

def planarEulerInterchangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ (f : (Fin 2 → F) → ℤ), HasDefinableLevels E f →
      unaryEulerIntegral (fun x => unaryEulerIntegral (fun y => f ![x, y])) =
      unaryEulerIntegral (fun y => unaryEulerIntegral (fun x => f ![x, y]))

def eulerPermutationStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (f : (Fin n → F) → ℤ), HasDefinableLevels E f →
      ∀ σ : Equiv.Perm (Fin n),
        eulerIntegral n (fun x => f (x ∘ σ)) = eulerIntegral n f

def eulerBijectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {s : Set (Fin m → F)} {t : Set (Fin n → F)}
      (f : s ≃ t), DefinableMap E (fun x => (f x).val) →
      eulerCharacteristic s = eulerCharacteristic t

def eulerIntegralLevelsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (f : (Fin n → F) → ℤ) (hf : HasDefinableLevels E f),
      eulerIntegral n f =
        ∑ k ∈ hf.1.toFinset, k * eulerCharacteristic (f ⁻¹' {k})

def eulerFiberIntegralStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} (f : (Fin (m + n) → F) → ℤ), HasDefinableLevels E f →
    let g := fun x : Fin m → F => eulerIntegral n (fun y => f (Fin.append x y))
    HasDefinableLevels E g ∧ eulerIntegral (m + n) f = eulerIntegral m g

/-- Weighted sum over the distinct Euler characteristics of fibers of a definable map.
A restriction to a definable part of the target is obtained by restricting the domain
to its preimage. -/
def eulerMapFibersStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} {s : Set (Fin m → F)} (f : s → (Fin n → F)), DefinableMap E f →
    let g := fun y : Fin n → F =>
      eulerCharacteristic {x : Fin m → F | ∃ hx : x ∈ s, f ⟨x, hx⟩ = y}
    ∃ hg : HasDefinableLevels E g,
      eulerCharacteristic s = ∑ k ∈ hg.1.toFinset, k * eulerCharacteristic (g ⁻¹' {k})

/-- Fiber integration over any finite definable partition of a selected target region. -/
def eulerPartitionFibersStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n k : ℕ} {s : Set (Fin m → F)} (f : s → (Fin n → F)), DefinableMap E f →
    ∀ (P : Fin k → Set (Fin n → F)), (∀ i, Definable E (P i)) →
      (Set.univ : Set (Fin k)).PairwiseDisjoint P →
      ∀ c : Fin k → ℤ,
        (∀ i y, y ∈ P i →
          eulerCharacteristic {x : Fin m → F | ∃ hx : x ∈ s, f ⟨x, hx⟩ = y} = c i) →
        eulerCharacteristic {x : Fin m → F | ∃ hx : x ∈ s, f ⟨x, hx⟩ ∈ ⋃ i, P i} =
          ∑ i, c i * eulerCharacteristic (P i)

end Specs.JointGeometry.GEO13_EulerSwap
