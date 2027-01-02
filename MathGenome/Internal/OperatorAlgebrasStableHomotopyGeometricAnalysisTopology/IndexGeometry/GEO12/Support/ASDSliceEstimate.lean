import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceEstimate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceEstimateInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceEstimateOverlap

noncomputable section
open MeasureTheory P102.U4 P102.Sobolev Set Filter
open scoped ENNReal NNReal ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem lpNorm_cover {ι : Type*} (s : Finset ι) (V : ι → Set X)
    (ho : ∀ i, IsOpen (V i)) (hc : (Ω : Set X) ⊆ ⋃ i ∈ s, V i)
    (f : DomainLp ℂ Ω p) :
    ‖f‖ ≤ ∑ i ∈ s, (eLpNorm f p (μ.restrict (V i))).toReal := by
  classical
  let F (i : ι) := (V i).indicator (fun x => ‖f x‖)
  have hf := Lp.memLp f
  have h : eLpNorm f p μ ≤ eLpNorm (∑ i ∈ s, F i) p μ := by
    apply eLpNorm_mono_ae hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hc hx)
    rw [Finset.sum_apply]
    calc
      ‖f x‖ = F i x := (indicator_of_mem hx' (fun x => ‖f x‖)).symm
      _ ≤ ∑ j ∈ s, F j x := Finset.single_le_sum
        (f := fun j => F j x) (fun j _ => indicator_nonneg (fun _ _ => norm_nonneg _) _) hi
      _ ≤ _ := le_abs_self _
  have hF (i : ι) : eLpNorm (F i) p μ = eLpNorm f p (μ.restrict (V i)) := by
    unfold F
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (ho i).measurableSet.nullMeasurableSet, eLpNorm_norm _ hf.aestronglyMeasurable.restrict]
  rw [Lp.norm_def, ← ENNReal.toReal_sum (fun i _ => (hf.restrict (V i)).eLpNorm_ne_top)]
  apply ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => (hf.restrict (V i)).eLpNorm_ne_top))
  exact h.trans ((eLpNorm_sum_le (Fact.out : 1 ≤ p)).trans_eq
    (Finset.sum_congr rfl fun i _ => hF i))

variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  (P : Presentation B p)

/-- Local estimates on neighborhoods of the *closed* ball suffice, even though
each weak derivative is defined only on the open ball. -/
theorem estimate_of_neighborhoods (R : Maps P → Data P → Prop)
    (loc : ∀ i : Fin P.n, ∀ x : Metric.closedBall (0 : X) 1,
      ∃ V : Set X, ∃ C : ℝ, IsOpen V ∧ x.val ∈ V ∧ 0 ≤ C ∧
      ∀ u z, R u z → ∀ j k α,
        (eLpNorm (sobolevDerivative (u i j k) α) p (μ.restrict V)).toReal ≤
          C * (‖z‖ + ‖(fun i j k => sobolevUnderlying (u i j k) : Data P)‖)) :
    ∃ K : ℝ, ∀ u z, R u z →
      ‖u‖ ≤ K * (‖z‖ + ‖(fun i j k => sobolevUnderlying (u i j k) : Data P)‖) := by
  classical
  choose V C ho hx hC h using loc
  choose s hs using fun i => (isCompact_closedBall (0 : X) 1).elim_finite_subcover
    (V i) (ho i) (fun x he => mem_iUnion.mpr ⟨⟨x,he⟩, hx i ⟨x,he⟩⟩)
  let A (i : Fin P.n) := ∑ _α : SobolevIndex 4 2, ∑ y ∈ s i, C i y
  have hA (i) : 0 ≤ A i := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun y _ => hC i y
  refine ⟨∑ i, A i, ?_⟩
  intro u z hu
  let N := ‖z‖ + ‖(fun i j k => sobolevUnderlying (u i j k) : Data P)‖
  have hn : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb := mul_nonneg (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hA i)) hn
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hb).mpr fun j =>
    (pi_norm_le_iff_of_nonneg hb).mpr fun k => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := A) (fun l _ => hA l) (Finset.mem_univ i)) hn)
  change ‖(u i j k).val‖ ≤ A i * N
  unfold A
  rw [PiLp.norm_eq_of_L1, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [Finset.sum_mul]
  exact (lpNorm_cover (s i) (V i) (ho i) (Metric.ball_subset_closedBall.trans (hs i))
    (sobolevDerivative (u i j k) α)).trans
      (Finset.sum_le_sum fun y _ => h i y u z hu j k α)

/-- Transfer an interior estimate to every point of every closed chart ball.
The chart providing the interior estimate may vary from point to point. -/
theorem estimate_of_interior_and_overlap (g : RiemannianMetric M) (a : Forms P)
    (interiorBound : ∀ i : Fin P.n, ∀ y ∈ (Ω : Set X),
      ∃ V : Set X, ∃ C : ℝ, IsOpen V ∧ y ∈ V ∧ V ⊆ (Ω : Set X) ∧ 0 ≤ C ∧
      ∀ u : Maps P, LogSection P u → Perp P g a (fun i => value (u i)) →
      ∀ b : Forms P, Connections P.pieces (a + b) →
      (∀ i k, ∀ᵐ x ∂μ, value (b i k) x = cov P a u i k x) →
      ∀ z : Data P, Target P g a z → Adjoint P g a b z → ∀ j k α,
        (eLpNorm (sobolevDerivative (u i j k) α) p (μ.restrict V)).toReal ≤
          C * (‖z‖ + ‖(fun i j k => sobolevUnderlying (u i j k) : Data P)‖))
    (transfer : ∀ i l : Fin P.n, ∀ x ∈ Metric.closedBall (0 : X) 1,
      ∀ y ∈ (Ω : Set X), (P.patch i).param y = (P.patch l).param x →
      ∀ V : Set X, IsOpen V → y ∈ V → V ⊆ (Ω : Set X) →
      ∃ U : Set X, ∃ D : ℝ, IsOpen U ∧ x ∈ U ∧ 0 ≤ D ∧
      ∀ u : Maps P, LogSection P u → ∀ N : ℝ, 0 ≤ N →
      (∀ j k α, (eLpNorm (sobolevDerivative (u i j k) α) p (μ.restrict V)).toReal ≤ N) →
      ∀ j k α, (eLpNorm (sobolevDerivative (u l j k) α) p (μ.restrict U)).toReal ≤ D * N) :
    ∃ K : ℝ, ∀ u : Maps P, LogSection P u → Perp P g a (fun i => value (u i)) →
      ∀ b : Forms P, Connections P.pieces (a + b) →
      (∀ i k, ∀ᵐ x ∂μ, value (b i k) x = cov P a u i k x) →
      ∀ z : Data P, Target P g a z → Adjoint P g a b z →
      ‖u‖ ≤ K * (‖z‖ + ‖(fun i j k => sobolevUnderlying (u i j k) : Data P)‖) := by
  let R (u : Maps P) (z : Data P) :=
    LogSection P u ∧ Perp P g a (fun i => value (u i)) ∧ Target P g a z ∧
    ∃ b : Forms P, Connections P.pieces (a + b) ∧
      (∀ i k, ∀ᵐ x ∂μ, value (b i k) x = cov P a u i k x) ∧ Adjoint P g a b z
  suffices h : ∃ K : ℝ, ∀ u z, R u z →
      ‖u‖ ≤ K * (‖z‖ + ‖(fun i j k => sobolevUnderlying (u i j k) : Data P)‖) by
    obtain ⟨K,hK⟩ := h
    exact ⟨K, fun u hu hp b hb hd z hz he => hK u z ⟨hu,hp,hz,b,hb,hd,he⟩⟩
  apply estimate_of_neighborhoods P R
  intro l x
  obtain ⟨i,y,hy,eq⟩ := P.cover ((P.patch l).param x.val)
  obtain ⟨V,C,ho,hv,hs,hC,hi⟩ := interiorBound i y hy
  obtain ⟨U,D,hu,hx,hD,ht⟩ := transfer i l x.val x.property y hy eq V ho hv hs
  refine ⟨U,D*C,hu,hx,mul_nonneg hD hC,?_⟩
  rintro u z ⟨hl,hp,hz,b,hb,hd,he⟩ j k α
  rw [mul_assoc]
  exact ht u hl _ (mul_nonneg hC (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (hi u hl hp b hb hd z hz he) j k α

/-- Global W²ᵖ estimate for the weak covariant Laplacian in the relative
Coulomb slice, with the lower-order Lᵖ norm retained. -/
theorem global_estimate : Specs.IndexGeometry.GEO12.ASDSliceEstimate.estimate := by
  intro M hM r G B g o dim A hA q _ hq h4 P a ha hsm hpos
  exact estimate_of_interior_and_overlap P g a
    (interior_estimate hM B g o dim A hA q hq h4 P a ha hsm hpos)
    (overlap_estimate hM B q hq h4 P)

end IndexGeometry.GEO12.ASDSlice
