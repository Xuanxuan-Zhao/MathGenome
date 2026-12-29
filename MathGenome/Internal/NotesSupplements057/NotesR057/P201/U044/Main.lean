import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U044.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U044.Closure
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U044.CommonCollar
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U044.Interval
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U116.Main
import MathGenome.Internal.LinearPDE.P201.Potential.GreenConstruction

/-! R057-P2-01-044. Complex Green representation. -/
open MeasureTheory Set P201Specs
namespace NotesR057.P201.U044

/-- R057-P2-01-044. Combine real integrals for either of the two measures. -/
private theorem combine {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (F : α → ℂ) (he : ∀ᵐ y ∂μ, F y = (f y : ℂ) + Complex.I * (g y : ℂ)) :
    Integrable F μ ∧ (∫ y, F y ∂μ) =
      Complex.ofReal (∫ y, f y ∂μ) + Complex.I * Complex.ofReal (∫ y, g y ∂μ) := by
  have hr : Integrable (fun y => (f y : ℂ)) μ := hf.ofReal (𝕜 := ℂ)
  have hi : Integrable (fun y => Complex.I * (g y : ℂ)) μ := (hg.ofReal (𝕜 := ℂ)).const_mul Complex.I
  refine ⟨(hr.add hi).congr (Filter.EventuallyEq.symm he), ?_⟩
  rw [integral_congr_ae (show F =ᵐ[μ] fun y => (f y : ℂ) + Complex.I * (g y : ℂ) from he),
    integral_add hr hi, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

set_option maxHeartbeats 1500000 in
/-- R057-P2-01-044. Fix the collar before taking the two real components. -/
theorem representation : Specs.representation := by
  refine ⟨interval, U116.realRow, U116.complexRow, ?_⟩
  intro m Ω hb hc
  obtain ⟨G, rows, symm, pos, zero, corr, line⟩ :=
    P201.GreenConstruction.construction Ω hb hc
  refine ⟨G, rows, symm, pos, zero, corr, line, ?_⟩
  intro x hx
  obtain ⟨hg, _, ht⟩ := rows x hx
  obtain ⟨r, hr, hball, hC, w, D, τ, vi, ν, hw, hΔ, hp, hv, hν, realFormula⟩ :=
    commonCollar Ω hb hc x hx (G x) hg ht
  refine ⟨r, hr, hball, hC, w, D, τ, vi, ν, hw, hΔ, hp, hv, hν, ?_⟩
  intro N u hu
  obtain ⟨hR, hI, lap⟩ := greenComponents hc hu
  obtain ⟨bR, tR, vR, sR, eR, pR⟩ := realFormula _ hR
  obtain ⟨bI, tI, vI, sI, eI, pI⟩ := realFormula _ hI
  obtain ⟨vol, ev⟩ := combine vR vI (fun y => (G x y : ℂ) * (-laplacian u y)) (by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have l : laplacian u y = Complex.ofReal (laplacian (Complex.re ∘ u) y) +
        Complex.I * Complex.ofReal (laplacian (Complex.im ∘ u) y) := lap y hy
    rw [l]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring)
  obtain ⟨surf, es⟩ := combine sR sI (fun y => u y * (N y : ℂ)) (by
    apply Filter.Eventually.of_forall
    intro y
    change u y * (N y : ℂ) = Complex.ofReal ((u y).re * N y) +
      Complex.I * Complex.ofReal ((u y).im * N y)
    simp only [Complex.ofReal_mul]
    rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im])
  rw [← pR, ← pI] at es
  refine ⟨bR, bI, tR, tI, vol, surf, es, ?_⟩
  rw [ev, es]
  calc
    u x = Complex.ofReal ((Complex.re ∘ u) x) +
        Complex.I * Complex.ofReal ((Complex.im ∘ u) x) := by
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    _ = _ := by rw [eR, eI, Complex.ofReal_sub, Complex.ofReal_sub]; ring

end NotesR057.P201.U044
