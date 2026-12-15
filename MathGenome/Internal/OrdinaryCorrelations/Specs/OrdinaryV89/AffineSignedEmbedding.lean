import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeTransfer
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeBand

open scoped BigOperators
open LocalUniformity (primeBand primeBandCount finiteAverage)
open LocalUniformity.BoxSpec (cyclicExtend)
open LocalUniformity.CubeSpec (groupGowers)

namespace OrdinaryV89.AffineSignedEmbeddingSpec

noncomputable section

/-- The cyclic order in the signed prime-step construction, with cube order `l + 1`. -/
def modulus {l : ℕ} (d : Fin l → ℤ) (P : ℕ) : ℕ :=
  20 * (l + 2).factorial * (1 + Finset.univ.sup (fun j => (d j).natAbs)).factorial * P + 1

/-- The prime band as a set of integer addresses. -/
def primeIndices (P : ℕ) : Finset ℤ :=
  (primeBand P).map ⟨Int.ofNat, fun _ _ => Int.ofNat.inj⟩

/-- The addresses actually read from the word with slope `d`. -/
def addresses (P : ℕ) (d : ℤ) : Finset ℤ :=
  ((blockInterval P).integers ×ˢ primeIndices P).image (fun iq => iq.1 + d * iq.2)

/-- The normalized inner mean at a fixed prime step. -/
def innerMean {l : ℕ} (P : ℕ) (d : Fin l → ℤ) (f : ℤ → ℂ)
    (v : Fin l → ℤ → ℂ) (q : ℤ) : ℂ :=
  (∑ i ∈ (blockInterval P).integers, f i * ∏ j, v j (i + d j * q)) / (P : ℂ)

/-- The mixed mean on the cyclic group. -/
def groupMean {l M : ℕ} [NeZero M] (d : Fin l → ℤ)
    (F w : ZMod M → ℂ) (V : Fin l → ZMod M → ℂ) : ℂ :=
  finiteAverage Finset.univ (fun iq : ZMod M × ZMod M =>
    F iq.1 * w iq.2 * ∏ j, V j (iq.1 + (d j : ZMod M) * iq.2))

def modulusType := ∀ {l : ℕ}, (Fin l → ℤ) → ℕ → ℕ
def primeIndicesType := ℕ → Finset ℤ
def addressesType := ℕ → ℤ → Finset ℤ
def innerMeanType := ∀ {l : ℕ}, ℕ → (Fin l → ℤ) → (ℤ → ℂ) →
  (Fin l → ℤ → ℂ) → ℤ → ℂ
def groupMeanType := ∀ {l M : ℕ} [NeZero M], (Fin l → ℤ) →
  (ZMod M → ℂ) → (ZMod M → ℂ) → (Fin l → ZMod M → ℂ) → ℂ

def signedSlopeUnitStatement : Prop :=
  ∀ {l P : ℕ} (d : Fin l → ℤ) (j : Fin l), d j ≠ 0 →
    IsUnit (d j : ZMod (modulus d P))

def addressEmbeddingStatement : Prop :=
  ∀ {l P : ℕ} (d : Fin l → ℤ),
    ∀ j, Set.InjOn (fun a : ℤ => (a : ZMod (modulus d P))) (addresses P (d j))

def signedEmbeddingStatement : Prop :=
  ∀ {l P : ℕ} (d : Fin l → ℤ), 1 ≤ l → Function.Injective d →
    (∀ j, d j ≠ 0) → 0 < primeBandCount P →
    ∀ (f : ℤ → ℂ) (v : Fin l → ℤ → ℂ),
      (∀ i ∈ (blockInterval P).integers, ‖f i‖ ≤ 1) →
      (∀ j a, a ∈ addresses P (d j) → ‖v j a‖ ≤ 1) →
      let M := modulus d P
      letI : NeZero M := ⟨Nat.succ_ne_zero _⟩
      let F := cyclicExtend M (blockInterval P).integers f
      let V := fun j => cyclicExtend M (addresses P (d j)) (v j)
      ∃ w : ZMod M → ℂ,
        (∀ z, (¬ ∃ q ∈ primeBand P, (q : ZMod M) = z) → w z = 0) ∧
        (∀ q ∈ primeBand P, ‖w (q : ZMod M)‖ = (P : ℝ) / primeBandCount P ∧
          w (q : ZMod M) * innerMean P d f v (q : ℤ) =
            ((P : ℝ) / primeBandCount P * ‖innerMean P d f v (q : ℤ)‖ : ℝ)) ∧
        ((finiteAverage (primeBand P) (fun q => ‖innerMean P d f v (q : ℤ)‖) : ℝ) : ℂ) =
          ((M : ℂ) / (P : ℂ)) ^ 2 * groupMean d F w V ∧
        ‖groupMean d F w V‖ ≤ blockGowers (l + 1) P f * groupGowers (l + 1) w

end
end OrdinaryV89.AffineSignedEmbeddingSpec
