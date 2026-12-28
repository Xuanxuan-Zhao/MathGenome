import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Obstacle

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Obstacle

abbrev scalar : Spec.ScalarType := @Spec.scalar
abbrev feasible : Spec.FeasibleType := @Spec.feasible
abbrev negLaplacian : Spec.LaplacianType := @Spec.negLaplacian

variable {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent)

private theorem posPart_zero_iff (a b : P102.U4.DomainLp ℝ Ω p.ennreal) :
    Lp.posPart (a - b) = 0 ↔ ∀ᵐ x ∂domainMeasure Ω, a x ≤ b x := by
  have hz : ⇑(0 : P102.U4.DomainLp ℝ Ω p.ennreal) =ᵐ[domainMeasure Ω] 0 := Lp.coeFn_zero ℝ p.ennreal (domainMeasure Ω)
  constructor
  · intro h
    have hp := Lp.coeFn_posPart (a - b)
    rw [h] at hp
    filter_upwards [hp, hz, Lp.coeFn_sub a b] with x hx h0 hs
    rw [h0, hs, Pi.zero_apply, Pi.sub_apply] at hx
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx.symm)
  · intro h
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (a - b), hz, Lp.coeFn_sub a b, h] with x hx h0 hs hab
    rw [hx, hs, Pi.sub_apply, max_eq_right (sub_nonpos.mpr hab), h0, Pi.zero_apply]

theorem geometry : Spec.Geometry := by
  intro d Ω p ψ
  have hc : Continuous (fun v => Lp.posPart (scalar Ω p ψ - scalar Ω p v)) :=
    Lp.continuous_posPart.comp (continuous_const.sub (scalar Ω p).continuous)
  refine ⟨hc, ⟨ψ, by unfold Spec.feasible; simp⟩, ?_, ?_⟩
  · have he : feasible Ω p ψ = {v | Lp.posPart (scalar Ω p ψ - scalar Ω p v) = 0} :=
      Set.ext fun v => (posPart_zero_iff Ω p _ _).symm
    rw [← show feasible Ω p ψ = Spec.feasible Ω p ψ from rfl, he]
    exact isClosed_eq hc continuous_const
  · intro u hu v hv a b ha hb hab
    change ∀ᵐ x ∂domainMeasure Ω, scalar Ω p ψ x ≤ scalar Ω p (a • u + b • v) x
    rw [map_add, map_smul, map_smul]
    filter_upwards [hu, hv, Lp.coeFn_add (a • scalar Ω p u) (b • scalar Ω p v),
      Lp.coeFn_smul a (scalar Ω p u), Lp.coeFn_smul b (scalar Ω p v)] with x hx hy hs h₁ h₂
    rw [hs, Pi.add_apply, h₁, h₂]
    calc
      _ = a * scalar Ω p ψ x + b * scalar Ω p ψ x := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem criterion : Spec.Criterion := by
  intro d Ω p ψ u hu L
  have gap (v) (hv : v ∈ feasible Ω p ψ) :
      ∀ᵐ x ∂domainMeasure Ω, 0 ≤ scalar Ω p (v - ψ) x := by
    rw [map_sub]
    filter_upwards [hv, Lp.coeFn_sub (scalar Ω p v) (scalar Ω p ψ)] with x hx hs
    rw [hs, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  constructor
  · intro h
    have pos (φ) (hφ : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ scalar Ω p φ x) : 0 ≤ L φ := by
      have hm : u + φ ∈ feasible Ω p ψ := by
        change ∀ᵐ x ∂domainMeasure Ω, scalar Ω p ψ x ≤ scalar Ω p (u + φ) x
        rw [map_add]
        filter_upwards [hu, hφ, Lp.coeFn_add (scalar Ω p u) (scalar Ω p φ)] with x hx hy hs
        rw [hs, Pi.add_apply]
        exact le_add_of_le_of_nonneg hx hy
      simpa only [add_sub_cancel_left] using h (u + φ) hm
    refine ⟨pos, le_antisymm ?_ (pos _ (gap u hu))⟩
    have ht := h ψ (by unfold Spec.feasible; simp)
    rw [← neg_sub u ψ, map_neg, neg_nonneg] at ht
    exact ht
  · rintro ⟨pos, hz⟩ v hv
    rw [← sub_sub_sub_cancel_right v u ψ, map_sub, hz, sub_zero]
    exact pos _ (gap v hv)

theorem hilbertMatch : Spec.HilbertMatch := by
  intro d Ω
  have pair (u v : H1Zero Ω 1) : Spec.negLaplacian Ω u v = Flux.dirichletPairing Ω u v := by
    change inner ℝ (Spec.gradTwo Ω u) (Spec.gradTwo Ω v) = _
    have rep (w : H1Zero Ω 1) : (Spec.gradTwo Ω w : Domain d → Gradient 1 d) =
        (gradient Ω 1 Exponent.two w.val : Domain d → Gradient 1 d) :=
      lpExponentEquiv_coe (domainMeasure Ω)
        (show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal])
        (gradient Ω 1 Exponent.two w.val)
    rw [L2.inner_def]
    simp only [rep, Flux.dirichletPairing, VariationalNotes.Sobolev.frobenius]
  refine ⟨fun _ => rfl, pair, ?_⟩
  intro f u
  rw [pair]
  simp only [Flux.dirichletPairing, VariationalNotes.Sobolev.frobenius,
    real_inner_self_eq_norm_sq, Flux.dirichletEnergy]

end FourVolumeAnalysis.AN17.Obstacle
