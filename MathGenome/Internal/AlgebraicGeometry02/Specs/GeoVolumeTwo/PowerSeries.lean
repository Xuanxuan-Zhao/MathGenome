import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.KrullDimension.Basic

namespace Specs.GeoVolumeTwo.PowerSeries

open IsLocalRing MvPowerSeries

universe u v

/-- The normalization respects any prescribed identification of the coefficient
field with the residue field, including in dimension zero. -/
def finiteNormalization : Prop :=
  ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsDomain B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] (d : ℕ),
    ringKrullDim B = d → ringChar (ResidueField B) = ringChar B →
    ∀ (k : Type v) [Field k] (e : k ≃+* ResidueField B),
      ∃ (σ : k →+* B) (F : MvPowerSeries (Fin d) k →+* B),
        (residue B).comp σ = e.toRingHom ∧
        (∀ a, F (C a) = σ a) ∧
        (∀ f, residue B (F f) = e (constantCoeff f)) ∧
        IsLocalHom F ∧ Function.Injective F ∧ F.Finite ∧
        (Ideal.span (Set.range (fun i : Fin d => F (X i)))).radical = maximalIdeal B

/-- A single coefficient field works for every finite generating family
of the maximal ideal. No regularity or minimality is assumed. -/
def presentation : Prop :=
  ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B],
    ringChar (ResidueField B) = ringChar B →
    ∀ (k : Type v) [Field k] (e : k ≃+* ResidueField B),
      ∃ σ : k →+* B, (residue B).comp σ = e.toRingHom ∧
        ∀ (n : ℕ) (x : Fin n → B), Ideal.span (Set.range x) = maximalIdeal B →
          ∃ F : MvPowerSeries (Fin n) k →+* B,
            IsLocalHom F ∧ Function.Surjective F ∧
            (∀ a, F (C a) = σ a) ∧ (∀ i, F (X i) = x i) ∧
            (∀ f, residue B (F f) = e (constantCoeff f)) ∧
            @Continuous _ _ (maximalIdeal (MvPowerSeries (Fin n) k)).adicTopology
              (maximalIdeal B).adicTopology F

end Specs.GeoVolumeTwo.PowerSeries
