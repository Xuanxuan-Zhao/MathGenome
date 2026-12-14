import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bch
import Mathlib.Data.ZMod.Basic

namespace LocalUniformity.SpTorsionSpec

open FilteredNilmanifold (dilate)
open SpRecordsSpec
open BchSpec

universe u v w z

noncomputable section

variable {V : Type w} {E : Type z}

/-- Records retained after deleting the labels that divide the largest sampling integer. -/
def Retained (I : Incidence V E) (m : ℕ) (e : E) : Prop :=
  ¬ I.p e ∣ m ∧ ¬ I.q e ∣ m

def RetainedStep (I : Incidence V E) (m : ℕ) (a b : V) : Prop :=
  ∃ e, Retained I m e ∧ I.src e = a ∧ I.dst e = b

abbrev Component (I : Incidence V E) (m : ℕ) (root : V) :=
  {a : V // Relation.ReflTransGen (RetainedStep I m) root a}

def retainedDegree [Fintype E] (I : Incidence V E) (m : ℕ) (a : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => I.src e = a ∧ Retained I m e)).card

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
variable [Fintype V] [Fintype E] {C : PositionBounds}

/-- The sampling data and the second identity of (splitedge), for the actual
right factors of the lift. The left factor bounds play no role here. -/
def SplitSamples (G : ComparisonGraph X d V E C) (A : Lift G)
    (ρ : V → ℝ → N.G) (m : V → ℕ) : Prop :=
  (∀ a, IsLeastSamplingInteger X.toFilteredLieGroup G.lattice (ρ a) (m a)) ∧
  ∃ ℓ : E → G.lattice, ∀ e t,
    dilate (G.incidence.q e : ℝ) (ρ (G.incidence.src e)) t =
      (ℓ e : N.G)⁻¹ * dilate (G.incidence.p e : ℝ) (ρ (G.incidence.dst e)) t *
        A.rightFactor e t

/-- Grid membership in the image of the lattice in the quotient by layer j,
expressed via representatives in the original group. -/
def QuotientSampling (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (g : ℝ → N.G) (j n : ℕ) : Prop :=
  F.IsAdapted g ∧ ∀ z : ℤ, ∃ ℓ ∈ Λ, g ((n : ℝ) * (z : ℝ)) * ℓ⁻¹ ∈ F.layer j

def IsLeastQuotientSampling (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (g : ℝ → N.G) (j n : ℕ) : Prop :=
  0 < n ∧ QuotientSampling F Λ g j n ∧
    ∀ s : ℕ, 0 < s → QuotientSampling F Λ g j s → n ≤ s

/-- Finite estimate for the number of lost records, with directed multiplicity. -/
def deletionStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ) (X : FilteredNilmanifold N k)
    (V : Type w) (E : Type z) [Fintype V] [Fintype E] (C : PositionBounds)
    (G : ComparisonGraph X d V E C) (m : ℕ),
    1 < G.T → 0 < m → ∀ a : V,
      ((edgeCount G.incidence {a} Finset.univ - retainedDegree G.incidence m a : ℕ) : ℝ) ≤
        2 * (G.J₀ : ℝ) * (primeCount G.T : ℝ) * Real.log (m : ℝ) / Real.log G.T

/-- Uniform small loss on the scale in Appendix E. The eventual bounds
J₀, δ⁻¹ ≤ S follow from their common subpower bound. -/
def smallLossStatement : Prop :=
  ∀ (B ε : ℝ), 0 ≤ B → 0 < ε → ∃ S₀ : ℝ, ∀ (S T δ : ℝ) (J P m : ℕ),
    S₀ ≤ S → 2 ≤ T → 0 < δ → (J : ℝ) ≤ S → δ⁻¹ ≤ S →
    S ^ (1000 : ℕ) ≤ (P : ℝ) → 0 < m → Real.log (m : ℝ) ≤ B * S →
    2 * (J : ℝ) * (P : ℝ) * Real.log (m : ℝ) / Real.log T ≤ ε * δ * (P : ℝ) ^ 2

/-- The retained component inherits the minimum degree up to an arbitrary
fixed fractional loss for sufficiently large logarithmic scale. -/
def componentDegreeStatement : Prop :=
  ∀ (B ε : ℝ), 0 ≤ B → 0 < ε → ∃ S₀ : ℝ,
    ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ) (X : FilteredNilmanifold N k)
      (V : Type w) (E : Type z) [Fintype V] [Fintype E] (C : PositionBounds)
      (G : ComparisonGraph X d V E C) (m : ℕ) (root : V) (δ : ℝ),
      let S := SpScaleSpec.S G.Y G.windows.length
      let P := (primeCount G.T : ℝ)
      S₀ ≤ S → 2 ≤ G.T → 0 < δ → (G.J₀ : ℝ) ≤ S → δ⁻¹ ≤ S →
      S ^ (1000 : ℕ) ≤ P → 0 < m → Real.log (m : ℝ) ≤ B * S →
      (∀ v, δ * P ^ 2 ≤ (edgeCount G.incidence {v} Finset.univ : ℝ)) →
      (∀ e, Retained G.incidence m e → Retained G.incidence m (G.incidence.reverse e)) ∧
      (∀ e, Retained G.incidence m e →
        Relation.ReflTransGen (RetainedStep G.incidence m) root (G.incidence.src e) →
        Relation.ReflTransGen (RetainedStep G.incidence m) root (G.incidence.dst e)) ∧
      ∀ v : Component G.incidence m root,
        (1 - ε) * δ * P ^ 2 ≤ (retainedDegree G.incidence m v.val : ℝ)

def chainStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ) (X : FilteredNilmanifold N k)
    (V : Type w) (E : Type z) [Fintype V] [Fintype E] (C : PositionBounds)
    (G : ComparisonGraph X d V E C) (A : Lift G) (ρ : V → ℝ → N.G) (m : V → ℕ)
    (root : V), SplitSamples G A ρ m → (∀ a, m a ≤ m root) →
    let U := Component G.incidence (m root) root
    (∀ a : U, m a = m root) ∧ ∃ q : ℕ → ℕ,
      q 1 = 1 ∧ q (k + 1) = m root ∧ (∀ j ≤ k, q j ∣ q (j + 1)) ∧
      ∀ (a : U) j, j ≤ k + 1 →
        IsLeastQuotientSampling X.toFilteredLieGroup G.lattice (ρ a) j (q j)

/-- The common cyclic group, its unit coordinates, and the logarithmic
coefficients that realize those coordinates. The power inequality gives
the stated lower bound with constant 1 / k!. -/
def torsionStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (k d : ℕ) (X : FilteredNilmanifold N k)
    (V : Type w) (E : Type z) [Fintype V] [Fintype E] (C : PositionBounds)
    (G : ComparisonGraph X d V E C) (A : Lift G) (ρ : V → ℝ → N.G) (m : V → ℕ)
    (root : V), SplitSamples G A ρ m → (∀ a, m a ≤ m root) → 1 < m root →
    let I := G.incidence
    let U := Component I (m root) root
    ∃ (q : ℕ → ℕ) (i j n : ℕ),
      q 1 = 1 ∧ q (k + 1) = m root ∧ (∀ l ≤ k, q l ∣ q (l + 1)) ∧
      (∀ (a : U) l, l ≤ k + 1 →
        IsLeastQuotientSampling X.toFilteredLieGroup G.lattice (ρ a) l (q l)) ∧
      1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ (q (j + 1)) ^ k ≥ (q j) ^ k * m root ∧
      0 < n ∧ n ∣ (m root / q j) ^ i ∧ n ∣ m root ^ i ∧ m root ≤ (k.factorial * n) ^ (k * k) ∧
      ∃ (L : LieFiltration N k) (_ : ∀ l, (L.layer l : Set N.Algebra) = X.lieLayer l),
        let W := N.Algebra ⧸ (L.layer (j + 1)).toSubmodule
        let π : N.Algebra →ₗ[ℝ] W := (L.layer (j + 1)).toSubmodule.mkQ
        ∃ (Λj : AddSubgroup W),
          (∀ x : W, x ∈ Λj ↔
            ∃ g ∈ G.lattice, g ∈ X.layer j ∧ π (N.log g) = x) ∧
          ∃ (c : U → ℕ → W) (s r : U → ℝ → N.G)
            (φ : ZMod n →+ W ⧸ Λj) (a : U → (ZMod n)ˣ),
            Function.Injective φ ∧
            (∀ v : U, X.OnGrid (q j : ℝ) G.lattice (s v) ∧
              X.OnGrid (m root : ℝ) G.lattice (r v) ∧
              (∀ t, ρ v t = r v t * s v t ∧ r v t ∈ X.layer j ∧
                π (N.log (r v t)) = ∑ l ∈ Finset.range (j + 1), t ^ l • c v l) ∧
              φ (a v : ZMod n) =
                QuotientAddGroup.mk ((k.factorial : ℝ) • ((q j : ℝ) ^ i • c v i))) ∧
            ∀ (e : E) (_he : Retained I (m root) e)
              (hs : Relation.ReflTransGen (RetainedStep I (m root)) root (I.src e))
              (ht : Relation.ReflTransGen (RetainedStep I (m root)) root (I.dst e)),
              (I.q e : ZMod n) ^ i * (a ⟨I.src e, hs⟩ : ZMod n) =
                (I.p e : ZMod n) ^ i * (a ⟨I.dst e, ht⟩ : ZMod n)

end

end LocalUniformity.SpTorsionSpec
