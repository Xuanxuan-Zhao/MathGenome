import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD03_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RemovalFlux

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory Set Filter Topology Metric
namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry TensorCalculus Transport.Native Neck
open Bochner.MapFormula (pullMetric metric_derivative hessian_symm)

variable {N : Manifold} (h : RiemannianMetric N) {u : Plane → N} {W : Set Plane}

private def entry (u : Plane → N) (i j : Fin 2) (x : Plane) :=
  h.g (u x) (partialMap u i x) (partialMap u j x)

private lemma smoothEntry (ho : IsOpen W) (hu : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u W)
    (i j : Fin 2) {x : Plane} (hx : x ∈ W) : ContDiffAt ℝ ∞ (entry h u i j) x := by
  let a := u x
  have hux := (hu x hx).contMDiffAt (ho.mem_nhds hx)
  have ha : u x ∈ (extChartAt N.model a).source := mem_extChartAt_source _
  have hc : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) (u x) :=
    contMDiffAt_extChartAt' (by simpa using ha)
  let c := fun k y => fderiv ℝ (extChartAt N.model a ∘ u) y (axisVec k)
  have hcol (k) : ContDiffAt ℝ ∞ (c k) x :=
    ((hc.comp x hux).contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const
  let v := fun k y => Extrinsic.liftCoord a (u y) (c k y)
  have he : entry h u i j =ᶠ[𝓝 x] fun y => h.g (u y) (v i y) (v j y) := by
    filter_upwards [ho.mem_nhds hx, hux.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)] with y hy hy'
    have hv (k) : v k y = partialMap u k y :=
      (isInvertible_mfderiv_extChartAt (show u y ∈ (extChartAt N.model a).source from hy')).inverse_apply_eq.mpr
        (chartColumn a ((hu y hy).contMDiffAt (ho.mem_nhds hy)) hy' k).symm
    rw [hv, hv]; rfl
  apply ContDiffAt.congr_of_eventuallyEq _ he
  simp only [v, Extrinsic.expand, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply ContDiffAt.sum
  intro l _
  apply ContDiffAt.sum
  intro k _
  have hs (m b) : ContDiffAt ℝ ∞ (fun y => c m y b) x :=
    (ContinuousLinearMap.proj b : Model N →L[ℝ] ℝ).contDiff.contDiffAt.comp x (hcol m)
  apply (hs _ _).mul
  apply (hs _ _).mul
  exact (((h.smooth _ (isOpen_extChartAt_source a) _ _
    (extend_smooth a (basis a k)) (extend_smooth a (basis a l))).contMDiffAt
      ((isOpen_extChartAt_source a).mem_nhds ha)).comp x hux).contDiffAt

private lemma entryDerivative {M : Manifold} (p : Param M)
    (ho : IsOpen W) (hr : ∀ x, p.val x ∈ W)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u W) (x : M)
    (k i j : Fin M.dim) :
    dir (entry h u (p.index i) (p.index j)) (axisVec (p.index k)) (p.val x) =
      h.g ((u ∘ p.val) x)
        (MapEnergy.mapHessian p.flat.euclidean h (u ∘ p.val) x (basis x k) (basis x i))
        (MapEnergy.differential (u ∘ p.val) x (basis x j)) +
      h.g ((u ∘ p.val) x) (MapEnergy.differential (u ∘ p.val) x (basis x i))
        (MapEnergy.mapHessian p.flat.euclidean h (u ∘ p.val) x (basis x k) (basis x j)) := by
  have hs (y) := (hu (p.val y) (hr y)).contMDiffAt (ho.mem_nhds (hr y))
  have hf : Smooth M N (u ∘ p.val) := fun y => (hs y).comp y (p.smooth y)
  rw [← metric_derivative p.flat.euclidean h hf, bilinearD, p.flat.parallel, p.flat.parallel,
    map_zero, LinearMap.zero_apply, map_zero, sub_zero, sub_zero]
  have he : (fun y => pullMetric h (u ∘ p.val) y
      (Geometry.extend x (basis x i) y) (Geometry.extend x (basis x j) y)) =
      entry h u (p.index i) (p.index j) ∘ p.val := by
    funext y
    have ec (l) : Geometry.extend x (basis x l) y = basis y l := p.flat.coordConst x y l
    rw [ec, ec]
    change h.g (u (p.val y)) (MapEnergy.differential (u ∘ p.val) y (basis y i))
      (MapEnergy.differential (u ∘ p.val) y (basis y j)) = _
    rw [p.columnMap hs, p.columnMap hs]
    rfl
  rw [he]
  exact (p.compD x ((smoothEntry h ho hu _ _ (hr x)).differentiableAt (by simp)) k).symm

private lemma conservation (ho : IsOpen W) (hu : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u W)
    (ht : ∀ x ∈ W, tension h u x = 0) {z : Plane} (hz : z ∈ W) :
    T (entry h u 0 0) z - T (entry h u 1 1) z = -2 * Y (entry h u 0 1) z := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨M,p,hp⟩ := diskParam z hr
  have hrange (x) : p.val x ∈ W := hs (hp ▸ mem_range_self x)
  obtain ⟨x,hx⟩ := (show z ∈ range p.val by rw [hp]; exact mem_ball_self hr)
  rw [← hx]
  have hf : Smooth M N (u ∘ p.val) := fun y =>
    ((hu _ (hrange y)).contMDiffAt (ho.mem_nhds (hrange y))).comp y (p.smooth y)
  have he := (p.tensionEq h ho hrange hu x).trans (ht _ (hrange x))
  unfold MapEnergy.tension at he
  have hgram : gram p.flat.euclidean x (basis x) = 1 := p.flat.ortho x
  simp only [hgram, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
  rw [← Equiv.sum_comp p.index.symm, Fin.sum_univ_two] at he
  let b := fun i => basis x (p.index.symm i)
  have hg := congrArg (h.g ((u ∘ p.val) x) (MapEnergy.differential (u ∘ p.val) x (b 0))) he
  rw [map_add, map_zero (h.g ((u ∘ p.val) x) (MapEnergy.differential (u ∘ p.val) x (b 0)))] at hg
  have hd (k i j : Fin 2) := entryDerivative h p ho hrange hu x
    (p.index.symm k) (p.index.symm i) (p.index.symm j)
  simp only [Equiv.apply_symm_apply] at hd
  unfold T Y
  rw [hd, hd, hd, hessian_symm p.flat.euclidean h hf (b 1) (b 0)]
  simp only [b, h.symm _ (MapEnergy.mapHessian _ _ _ _ _ _)] at hg ⊢
  linarith only [hg]

private lemma periodicEntry {a t : ℝ}
    (ho : IsOpen (slab (Ioi a))) (hu : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u (slab (Ioi a)))
    (hp : ∀ s ∈ Ioi a, Function.Periodic (fun θ => u (pt s θ)) period)
    (ht : t ∈ Ioi a) : Function.Periodic (fun y => entry h u 0 1 (pt t y)) period := by
  intro y
  let x := pt t y
  let S := fun z : Plane => z + pt 0 period
  have he : u ∘ S =ᶠ[𝓝 x] u := by
    filter_upwards [ho.mem_nhds (show x ∈ slab (Ioi a) from ht)] with z hz
    simpa only [Function.comp_apply, S, pt_add, pt_eta] using hp (z 0) hz (z 1)
  have hs : HasFDerivAt S (ContinuousLinearMap.id ℝ Plane) x := (hasFDerivAt_id x).add_const _
  have hx : S x ∈ slab (Ioi a) := by
    change S x 0 ∈ Ioi a
    simpa [S,x,pt] using ht
  have hm := mfderiv_comp x (((hu _ hx).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
    hs.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hs.fderiv] at hm
  have hm' : ∀ i, partialMap (u ∘ S) i x = partialMap u i (S x) :=
    fun i => DFunLike.congr_fun hm _
  dsimp only
  rw [pt_add]
  change entry h u 0 1 (S x) = entry h u 0 1 x
  have hcongr (v w : Plane → N) (hh : v =ᶠ[𝓝 x] w) :
      entry h v 0 1 x = entry h w 0 1 x := by
    unfold entry partialMap
    rw [hh.mfderiv_eq]
    have hhg (p q : N) (hpq : p = q) (v w : Tangent N q) :
        h.g p (tangentSpaceCast N.model q p v) (tangentSpaceCast N.model q p w) = h.g q v w := by
      subst p; rfl
    exact hhg _ _ hh.eq_of_nhds (partialMap w 0 x) (partialMap w 1 x)
  rw [← hcongr _ _ he]
  simp only [entry, hm']
  rfl

theorem removalFlux : Specs.IndexGeometry.GEO12.removalFlux := by
  intro N _ h u a hu hp ht s hs t ht'
  have ho : IsOpen (slab (Ioi a)) := by
    simpa only [isOpen_Ioi.interior_eq] using slabOpen (Ioi a)
  have reg (i j) : Regular (Ioi a) (entry h u i j) :=
    fun _ hx _ => smoothEntry h ho hu i j hx
  let F := fun z => coord (entry h u 0 0) z - coord (entry h u 1 1) z
  let G := fun z => (-2 : ℝ) * coord (Y (entry h u 0 1)) z
  have cg : ContinuousOn G (Ioi a ×ˢ univ) :=
    continuousOn_const.mul (reg 0 1).angle.cont
  have hd (x) (hx : x ∈ Ioi a) : HasDerivAt (slice F) 0 x := by
    have hder : HasDerivAt (slice F) (slice G x) x := by
      refine sliceDeriv (isOpen_Ioi.mem_nhds hx)
        ((reg 0 0).cont.sub (reg 1 1).cont) cg ?_
      intro r hr y
      have d := ((reg 0 0).dt hr y).sub ((reg 1 1).dt hr y)
      rw [conservation h ho hu ht (show pt r y ∈ slab (Ioi a) from hr)] at d
      exact d
    have hc : Continuous (fun y => G (x,y)) :=
      cg.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hx,mem_univ y⟩)
    have dy (y) : HasDerivAt (fun z => -2 * entry h u 0 1 (pt x z)) (G (x,y)) y :=
      ((reg 0 1).dy hx y).const_mul (-2)
    have he := periodicEntry h ho hu hp hx 0
    simp only [zero_add] at he
    have hz : slice G x = 0 := by
      rw [slice, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (show 0 ≤ period by unfold period; positivity),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => dy y)
          (hc.intervalIntegrable _ _), he, sub_self]
    rwa [hz] at hder
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected
    (f := slice F) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hs ht'

end IndexGeometry.GEO12.HarmonicDisk
