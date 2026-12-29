import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1038.Normal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.SmoothBoundaryDivergence

open Set TopologicalSpace MeasureTheory Filter
open ExpandedFA.Distributions ExpandedFA.Sobolev ExpandedFA.SmoothBoundaryDivergence
open scoped Topology

namespace NotesR057.D16.U1038

variable {n : ℕ} (Ω W : Opens (Domain (n+1))) (i : Fin (n+1))
  {g : Domain n → ℝ} (hg : ContDiff ℝ 1 g)
  {ν : Fin (n+1) → Domain (n+1) → ℝ} (hν : IsC1OutwardNormal Ω ν)
  (σ : ℝ) (hσ : σ ^ 2 = 1)
  (hside : ∀ y ∈ W, y ∈ Ω ↔ σ * (y i - g (i.removeNth y)) < 0)
  (hfront : ∀ y ∈ W, y ∈ frontier (Ω : Set (Domain (n+1))) ↔ g (i.removeNth y) = y i)

include hg hν hσ hside hfront

/-- R057-D16-1038. Compare the given negative side with the signed graph. -/
theorem graphNormal (x : Domain (n+1)) (hx : x ∈ W)
    (hb : x ∈ frontier (Ω : Set (Domain (n+1)))) :
    ν i x = σ / Real.sqrt (1 + ∑ k : Fin n,
      (fderiv ℝ g (i.removeNth x) (coordinateVector k)) ^ 2) ∧
    ∀ k : Fin n, ν (i.succAbove k) x =
      -(σ * fderiv ℝ g (i.removeNth x) (coordinateVector k)) /
        Real.sqrt (1 + ∑ l : Fin n, (fderiv ℝ g (i.removeNth x) (coordinateVector l)) ^ 2) := by
  obtain ⟨U,r,hU,hr,hr0,hrΩ,hrp,hrν⟩ := hν.2.2 x hb
  have dg := hg.differentiable one_ne_zero (i.removeNth x)
  have dq := (graphDefiningFunction_hasFDerivAt i dg).differentiableAt
  let s := fun y => σ * graphDefiningFunction i g y
  have ds : DifferentiableAt ℝ s x := dq.const_mul σ
  have zero : s x = 0 := by
    simp [s, graphDefiningFunction, (hfront x hx).mp hb]
  have sides : ∀ᶠ y in 𝓝 x, r y < 0 ↔ s y < 0 := by
    filter_upwards [W.isOpen.mem_nhds hx, U.isOpen.mem_nhds hU] with y yw yu
    exact (hrΩ y yu).symm.trans (hside y yw)
  have coord (j : Fin (n+1)) : fderiv ℝ s x (coordinateVector j) =
      σ * fderiv ℝ (graphDefiningFunction i g) x (coordinateVector j) := by
    unfold s
    rw [fderiv_const_mul dq σ]
    rfl
  have area : (∑ j, (fderiv ℝ s x (coordinateVector j)) ^ 2) =
      1 + ∑ k : Fin n, (fderiv ℝ g (i.removeNth x) (coordinateVector k)) ^ 2 := by
    simp_rw [coord, mul_pow, hσ, one_mul]
    exact graphDefiningFunction_gradient_sq i dg
  have pos : 0 < ∑ j, (fderiv ℝ s x (coordinateVector j)) ^ 2 := by
    rw [area]
    positivity
  have eqn (j : Fin (n+1)) := (hrν j).trans
    (NormalGeometry.normalized_defining_derivatives_eq
      ((hr.contDiffAt (U.isOpen.mem_nhds hU)).differentiableAt one_ne_zero)
      ds hr0 zero sides hrp pos j)
  simp_rw [area, coord] at eqn
  constructor
  · simpa only [graphDefiningFunction_fderiv_vertical i dg, mul_one] using eqn i
  · intro k
    simpa only [graphDefiningFunction_fderiv_horizontal i dg, mul_neg] using eqn (i.succAbove k)

/-- R057-D16-1038. The numerator of each unit normal component remains
after cancellation against the normalized surface area density. -/
theorem graphFlux {f : Domain (n+1) → ℝ} (hf : Continuous f) (hs : tsupport f ⊆ W) :
    (∫ y, f y * ν i y ∂Trace.surfaceMeasure Ω) =
      σ * (∫ z, f (i.insertNth (g z) z) ∂volume) ∧
    ∀ k : Fin n, (∫ y, f y * ν (i.succAbove k) y ∂Trace.surfaceMeasure Ω) =
      (-σ) * (∫ z, f (i.insertNth (g z) z) * fderiv ℝ g z (coordinateVector k) ∂volume) := by
  let J (z : Domain n) := Real.sqrt (1 + ∑ k : Fin n, (fderiv ℝ g z (coordinateVector k)) ^ 2)
  have d : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have cJ : Continuous J := by unfold J; fun_prop
  have proj : Continuous (i.removeNth : Domain (n+1) → Domain n) :=
    continuous_pi fun k => continuous_apply (i.succAbove k)
  have normal := graphNormal Ω W i hg hν σ hσ hside hfront
  have component (j : Fin (n+1)) (a : Domain n → ℝ) (ca : Continuous a)
      (ha : ∀ y ∈ W, y ∈ frontier (Ω : Set (Domain (n+1))) →
        ν j y = a (i.removeNth y) / J (i.removeNth y)) :
      (∫ y, f y * ν j y ∂Trace.surfaceMeasure Ω) =
        ∫ z, f (i.insertNth (g z) z) * a z ∂volume := by
    let F (y : Domain (n+1)) := f y * (a (i.removeNth y) / J (i.removeNth y))
    have m : Measurable F :=
      hf.measurable.mul ((ca.comp proj).measurable.div (cJ.comp proj).measurable)
    have sub : Function.support F ⊆ (W : Set (Domain (n+1))) := by
      intro y hy
      exact hs (subset_tsupport f ((mul_ne_zero_iff.mp hy).1))
    have ae : (fun y => f y * ν j y) =ᵐ[Trace.surfaceMeasure Ω] F := by
      filter_upwards [Trace.surfaceMeasure_ae_frontier Ω] with y hy
      by_cases hw : y ∈ W
      · simp only [F, ha y hw hy]
      · have hzero : f y = 0 := image_eq_zero_of_notMem_tsupport (mt (@hs y) hw)
        simp [F, hzero]
    rw [integral_congr_ae ae, integral_surface_eq_coordinate_graph_integral Ω W i hg hfront F m sub]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change J z * F (i.insertNth (g z) z) = _
    have nz : J z ≠ 0 := by unfold J; positivity
    simp only [F, Fin.removeNth_insertNth]
    field_simp
  constructor
  · rw [component i (fun _ => σ) continuous_const (fun y hw hb => (normal y hw hb).1)]
    rw [integral_mul_const, mul_comm]
  · intro k
    rw [component (i.succAbove k) (fun z => -(σ * fderiv ℝ g z (coordinateVector k)))
      (continuous_const.mul (d.clm_apply continuous_const)).neg
      (fun y hw hb => (normal y hw hb).2 k), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp; ring)

end NotesR057.D16.U1038
