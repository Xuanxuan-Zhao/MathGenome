import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HessianTimeDerivative

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.TensorCalculus IndexGeometry.GEO12.Transport.Native
open IndexGeometry.GEO12.Support.SpatialTimeDerivative
open IndexGeometry.GEO12.ConnectionTimeDerivative

namespace IndexGeometry.GEO12.HessianTimeDerivative
variable {M : Manifold} {I : Set ℝ} {t : ℝ}

private lemma evalRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : ℝ → E →ₗ[ℝ] ℝ) (R : E →ₗ[ℝ] ℝ)
    (V : ℝ → E) (A : E)
    (hl : ∀ w, HasDerivWithinAt (fun s => L s w) (R w) I t)
    (hv : HasDerivWithinAt V A I t) :
    HasDerivWithinAt (fun s => L s (V s)) (R (V t) + L t A) I t := by
  let b := Module.finBasis ℝ E
  have hc (i) : HasDerivWithinAt (fun s => b.repr (V s) i) (b.repr A i) I t :=
    (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hv
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (hc i).mul (hl (b i))
  have expand (D : E →ₗ[ℝ] ℝ) (w : E) :
      ∑ i, b.repr w i * D (b i) = D w := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg D (b.sum_repr w)
  simpa only [Pi.mul_def, Finset.sum_add_distrib, expand, add_comm] using hd

private lemma hessEq (G : RiemannianMetric M) (f : M → ℝ)
    (x : M) (hf : ScalarOn M (extChartAt M.model x).source f) (u v : Tangent M x) :
    G.g x (leviCivita G (gradient G f) x u) v =
      d (fun y => d f y (extend x v y)) x u - d f x (leviCivita G (extend x v) x u) := by
  have pair (y : M) (w : Tangent M y) : G.g y (gradient G f y) w = d f y w :=
    (G.symm y _ _).trans (metricDual M G y (mfderiv M.model 𝓘(ℝ, ℝ) f y).toLinearMap w)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hg : VectorFieldOn M (extChartAt M.model x).source (gradient G f) := by
    apply smooth_of_metric G ho
    intro B hb hsub Z hz
    apply (directional_smooth hb (hf.mono hsub) hz).congr
    exact fun y _ => (G.symm y _ _).trans (pair y _)
  have e := compatible M G _ ho _ _ _ (extend_smooth x u) hg (extend_smooth x v)
    x (mem_extChartAt_source x)
  simp only [nabla, extend_self, pair] at e
  exact eq_sub_of_add_eq e.symm

set_option maxHeartbeats 1200000 in
theorem hessianRate : Specs.IndexGeometry.GEO12.HessianTimeDerivative.hessianRate := by
  intro M g I hi hg f hf t ht ft hft x u v
  by_cases hn : I.Nontrivial
  swap
  · rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem ht]
    simp
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have hx : x ∈ U := mem_extChartAt_source x
  have hloc := hf.mono (Set.prod_mono (Set.Subset.refl I) (Set.subset_univ U))
  have hs (s) (hs : s ∈ I) : ScalarOn M U (f s) := by
    have hp : ContMDiffOn M.model (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun y : M => (s,y)) U := contMDiffOn_const.prodMk contMDiffOn_id
    exact hloc.comp hp (by intro y hy; exact ⟨hs,hy⟩)
  have first (w : Tangent M x) := spatialRate (F := f) (R := ft) ho hi ht hloc
    (extend_smooth x w) (fun y _ => hft y)
  have second := spatialRate (F := fun s y => d (f s) y (extend x v y))
    (R := fun y => d ft y (extend x v y)) ho hi ht
    (spatialSmooth (F := f) ho hi hloc (extend_smooth x v)) (extend_smooth x u)
    (first v).2
  have h₂ := second.2 x hx
  simp only [extend_self] at h₂
  let h : Form M := fun y a b => -2 * ricci (g t) y a b
  have hc := extendRate (h := h) hi hg.1 ht (hg.2 t ht) x u v
  have fixed (w : Tangent M x) : HasDerivWithinAt (fun s => d (f s) x w) (d ft x w) I t := by
    simpa only [extend_self] using (first w).2 x hx
  have he := evalRate (E := Model M) (I := I) (t := t)
    (fun s => (mfderiv M.model 𝓘(ℝ, ℝ) (f s) x).toLinearMap)
    (mfderiv M.model 𝓘(ℝ, ℝ) ft x).toLinearMap
    (fun s => leviCivita (g s) (extend x v) x u) (rate (g t) h x u v)
    fixed hc
  rw [hessEq (g t) ft x ((first v).1 hn), sub_sub]
  exact (h₂.sub he).congr_of_mem (fun s hs' => hessEq (g s) (f s) x (hs s hs') u v) ht

end IndexGeometry.GEO12.HessianTimeDerivative
