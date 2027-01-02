import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PairPath
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PairAgreement

namespace PC2D1.FND05.D01_06
open Enumeration Oracle PairStages

private theorem commonFunction (g : ℕ → ℕ)
    (h₀ : functionReducible g (finalSet false))
    (h₁ : functionReducible g (finalSet true)) : Computable g := by
  obtain ⟨e, he⟩ := h₀
  obtain ⟨j, hj⟩ := h₁
  obtain ⟨n, ⟨even, hfalse, htrue⟩, _⟩ := even_level e j
  obtain ⟨p, hp⟩ := PairPath.existence
  obtain ⟨hlen, often, _⟩ := hp.2 n
  obtain ⟨b, _, left, _⟩ := PairPath.control p hp n
  have common : PairAgreement.Common (p n) g := by
    intro x i
    rw [hlen]
    cases i with
    | false => rw [hfalse]; exact he x
    | true => rw [htrue]; exact hj x
  have late : ∃ t : ℕ, ∀ s ≥ t, ¬ PairAgreement.LeftOf (path s).1 (p n) := by
    refine ⟨b, ?_⟩
    rintro s hs ⟨q, u, v, hu, hv⟩
    exact left s hs ⟨q, v, u, hv, hu⟩
  exact (PairAgreement.computes (p n) g (by rw [hlen]; exact even) often late common).2

theorem minimalPair : Expected.minimalPair := by
  obtain ⟨_, _, _, _, _, _, _, _, hce⟩ := effective
  refine ⟨finalSet false, finalSet true, (hce false).2, (hce true).2,
    PairPath.noncomputableSets false, PairPath.noncomputableSets true, ?_⟩
  intro X h₀ h₁
  refine ⟨characteristic X, commonFunction _ h₀ h₁, ?_⟩
  intro x
  constructor <;> intro h <;> simp [characteristic, bit, h]

end PC2D1.FND05.D01_06
