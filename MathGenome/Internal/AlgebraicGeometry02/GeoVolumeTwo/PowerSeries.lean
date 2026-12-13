import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PowerSeries
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.FinitePowerSeriesNormalization

namespace GeoVolumeTwo.PowerSeries

open IsLocalRing MvPowerSeries CommutativeAlgebraNotes CommutativeAlgebraNotes.CoefficientRings

theorem finiteNormalization : Specs.GeoVolumeTwo.PowerSeries.finiteNormalization := by
  intro B _ _ _ _ _ d hd hc k _ e
  obtain ⟨σ, x, F, hσ, _, hx, hC, hX, hr, hlocal, _, _, _, _, hi, _, hf, _⟩ :=
    finitePowerSeriesNormalization_equal B d hd hc
  let G := MvPowerSeries.map (σ := Fin d) e.toRingHom
  have hb : Function.Bijective G := by
    constructor
    · intro a b hab
      ext m
      exact e.injective (congrArg (coeff m) hab)
    · intro a
      refine ⟨MvPowerSeries.map e.symm.toRingHom a, ?_⟩
      ext m
      simp [G]
  let : IsLocalHom G := IsLocalHom.of_surjective G hb.2
  have hfinite : F.Finite := hf
  refine ⟨σ.comp e.toRingHom, F.comp G, ?_, ?_, fun f => hr (G f),
    RingHom.isLocalHom_comp F G, hi.comp hb.1,
    hfinite.comp (RingHom.Finite.of_surjective G hb.2), ?_⟩
  · rw [← RingHom.comp_assoc, hσ, RingHom.id_comp]
  · intro a
    simp only [RingHom.comp_apply, G, map_C, hC]
  · simpa only [RingHom.comp_apply, G, map_X, hX] using hx

theorem presentation : Specs.GeoVolumeTwo.PowerSeries.presentation := by
  intro B _ _ _ _ hc k _ e
  obtain ⟨τ, ht, _⟩ := exists_coefficientField B hc
  let σ := τ.comp e.toRingHom
  have hσ (a : k) : residue B (σ a) = e a := RingHom.congr_fun ht (e a)
  refine ⟨σ, RingHom.ext hσ, ?_⟩
  intro n x hx
  have hs : Function.Bijective (ResidueField.map σ) := by
    refine ⟨(ResidueField.map σ).injective, fun b => ⟨residue k (e.symm b), ?_⟩⟩
    rw [ResidueField.map_residue, hσ, e.apply_symm_apply]
  have hm (i : Fin n) : x i ∈ maximalIdeal B := by
    rw [← hx]
    exact Ideal.subset_span (Set.mem_range_self i)
  obtain ⟨F, hl, hcont, hC, hX, hb, hr, hmap⟩ :=
    PowerSeriesEvaluation.evaluation k B σ hs n x hm
  refine ⟨F, hl, ?_, hC, hX, ?_, hcont⟩
  · let S := MvPowerSeries (Fin n) k
    obtain ⟨_, hreg, hcomplete, _⟩ := CompleteRegularPowerSeries.overField k n
    let : IsRegularLocalRing S := hreg
    let : IsAdicComplete (maximalIdeal S) S := hcomplete
    let : Algebra S B := F.toAlgebra
    rw [maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq, hx] at hmap
    exact surjectiveOfMaximalIdealAndResidue (A := S) (B := B) hmap hb.2
  · intro f
    rw [← ResidueField.map_residue, hr, ResidueField.map_residue, hσ]

end GeoVolumeTwo.PowerSeries
