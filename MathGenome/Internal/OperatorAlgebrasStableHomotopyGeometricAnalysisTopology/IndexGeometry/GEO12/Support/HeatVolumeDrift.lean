import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HeatVolumeDrift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.VolumeFirstVariation

noncomputable section
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace IndexGeometry.GEO12.Heat
open SymbolRules
variable {ι V : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def matrixEntry (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)

omit [DecidableEq ι] in
private lemma entryD {G : V → Matrix ι ι ℝ} {z : V}
    (hG : DifferentiableAt ℝ G z) (v : V) (i j : ι) :
    fderiv ℝ (fun y => G y i j) z v = fderiv ℝ G z v i j := by
  rw [show (fun y => G y i j) = matrixEntry i j ∘ G from rfl,
    ((matrixEntry i j).hasFDerivAt.comp z hG.hasFDerivAt).fderiv]
  rfl

private lemma densityD {G : V → Matrix ι ι ℝ} {r : V → ℝ} {z : V}
    (hG : DifferentiableAt ℝ G z) (hr : DifferentiableAt ℝ r z)
    (he : ∀ y, r y = Real.sqrt (G y).det) (hp : 0 < (G z).det) (v : V) :
    fderiv ℝ r z v = 1 / 2 * r z * ((G z)⁻¹ * fderiv ℝ G z v).trace := by
  have hd := P202.Geometry.VolumeFirstVariation.sqrt_det_derivative
    (fun t : ℝ => G (z + t • v)) (fderiv ℝ G z v) 0
    (fun i j => ((matrixEntry i j).hasFDerivAt.comp z hG.hasFDerivAt).hasLineDerivAt v)
    (by simpa using hp)
  simp only [zero_smul, add_zero, ← he] at hd
  exact (hr.hasFDerivAt.hasLineDerivAt v).unique hd

private lemma inverseD {G : V → Matrix ι ι ℝ} {z : V}
    (hG : DifferentiableAt ℝ G z) (hp : 0 < (G z).det) :
    HasFDerivAt (fun y => (G y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ _ (G z)⁻¹ (G z)⁻¹).comp (fderiv ℝ G z)) z := by
  have h : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ _ (G z)⁻¹ (G z)⁻¹) (G z) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det (G z)).mpr (isUnit_iff_ne_zero.mpr hp.ne')
    rw [← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse u
  simp only [Matrix.nonsing_inv_eq_ringInverse] at h ⊢
  exact h.comp z hG.hasFDerivAt

private lemma coefficient {G : V → Matrix ι ι ℝ} {r : V → ℝ} {z : V}
    (hG : DifferentiableAt ℝ G z) (hr : DifferentiableAt ℝ r z)
    (he : ∀ y, r y = Real.sqrt (G y).det) (hp : 0 < (G z).det) (v : V) (i k : ι) :
    (r z : ℂ)⁻¹ * fderiv ℝ (fun y => (r y : ℂ) * -(((G y)⁻¹ i k : ℝ) : ℂ)) z v =
      ((((G z)⁻¹ * fderiv ℝ G z v * (G z)⁻¹) i k -
        (G z)⁻¹ i k * ((G z)⁻¹ * fderiv ℝ G z v).trace / 2 : ℝ) : ℂ) := by
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt).mul
    (Complex.ofRealCLM.hasFDerivAt.comp z
      ((matrixEntry i k).hasFDerivAt.comp z (inverseD hG hp))).neg
  have hn : (r z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (by rw [he]; exact (Real.sqrt_pos.mpr hp).ne')
  rw [show (fun y => (r y : ℂ) * -(((G y)⁻¹ i k : ℝ) : ℂ)) =
      (Complex.ofRealCLM ∘ r) * -(Complex.ofRealCLM ∘ matrixEntry i k ∘ (fun y => (G y)⁻¹)) from rfl,
    hd.fderiv]
  simp only [add_apply, smul_apply,
    neg_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, Pi.neg_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, densityD hG hr he hp]
  change (r z : ℂ)⁻¹ * ((r z : ℂ) * -(((-((G z)⁻¹ * fderiv ℝ G z v * (G z)⁻¹)) i k : ℝ) : ℂ) +
    -(((G z)⁻¹ i k : ℝ) : ℂ) * _) = _
  simp only [Matrix.neg_apply]
  push_cast
  field_simp
  ring

omit [DecidableEq ι] in
private lemma contract (H : Matrix ι ι ℝ) (D : ι → Matrix ι ι ℝ)
    (hs : ∀ i j, H i j = H j i) (hd : ∀ i j l, D i j l = D i l j) (k : ι) :
    (∑ i, ((H * D i * H) i k - H i k * (H * D i).trace / 2)) =
      ∑ i, ∑ j, H i j * ∑ l, H k l * ((D i j l + D j l i - D l i j) / 2) := by
  let a := ∑ i, ∑ j, ∑ l, H i j * H k l * D i j l
  let c := ∑ i, ∑ j, ∑ l, H i j * H k l * D l i j
  have ha : (∑ i, (H * D i * H) i k) = a := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [hs l k]
    ring
  have hb : (∑ i, ∑ j, ∑ l, H i j * H k l * D j l i) = a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [hs j i, hd i l j]
  have hc : (∑ i, H i k * (H * D i).trace) = c := by
    unfold c
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [hs l k, hd l j i]
    ring
  rw [Finset.sum_sub_distrib, ha, ← Finset.sum_div, hc]
  simp only [Finset.mul_sum, ← mul_assoc, ← mul_div_assoc, mul_sub, mul_add,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hb]
  change a - c / 2 = (a + a - c) / 2
  ring

private lemma drift {G : V → Matrix ι ι ℝ} {r : V → ℝ} {z : V}
    (hG : DifferentiableAt ℝ G z) (hr : DifferentiableAt ℝ r z)
    (he : ∀ y, r y = Real.sqrt (G y).det) (hp : 0 < (G z).det)
    (sym : ∀ y i j, G y i j = G y j i) (v : ι → V) (k : ι) :
    (∑ i, (r z : ℂ)⁻¹ * fderiv ℝ (fun y => (r y : ℂ) * -(((G y)⁻¹ i k : ℝ) : ℂ)) z (v i)) =
      ((∑ i, ∑ j, (G z)⁻¹ i j * ∑ l, (G z)⁻¹ k l *
        ((fderiv ℝ (fun y => G y j l) z (v i) + fderiv ℝ (fun y => G y l i) z (v j) -
          fderiv ℝ (fun y => G y i j) z (v l)) / 2) : ℝ) : ℂ) := by
  have hs (i j : ι) : (G z)⁻¹ i j = (G z)⁻¹ j i := by
    have ht : (G z).transpose = G z := Matrix.ext fun a b => sym z b a
    change ((G z)⁻¹).transpose j i = _
    rw [Matrix.transpose_nonsing_inv, ht]
  have hd (i j l : ι) : fderiv ℝ G z (v i) j l = fderiv ℝ G z (v i) l j := by
    rw [← entryD hG, ← entryD hG, show (fun y => G y j l) = (fun y => G y l j) from
      funext fun y => sym y j l]
  simp only [coefficient hG hr he hp, entryD hG, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (contract _ (fun i => fderiv ℝ G z (v i)) hs hd k)

theorem volumeDrift : Specs.IndexGeometry.GEO12.Heat.volumeDriftType := by
  intro M E A μ x k
  let e := extChartAt M.model x
  let G := fun y => Geometry.gram A.g (e.symm y) (chartBasis x (e.symm y))
  let r := fun y => μ.d.value (e.symm y) (chartBasis x (e.symm y))
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have hn := (isOpen_extChartAt_source x).mem_nhds hx
  have hr : DifferentiableAt ℝ r (e x) :=
    (inChart A.closed hx ((densitySmooth μ.d x x hx).contMDiffAt hn)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ G (e x) := by
    let L : (Fin M.dim → Fin M.dim → ℝ) →L[ℝ] Matrix (Fin M.dim) (Fin M.dim) ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
    have h : DifferentiableAt ℝ (fun y i j => G y i j) (e x) := by
      apply differentiableAt_pi.mpr
      intro i
      apply differentiableAt_pi.mpr
      intro j
      exact (inChart A.closed hx ((A.g.smooth _ (isOpen_extChartAt_source x) _ _
        (chartFrame x i) (chartFrame x j) x hx).contMDiffAt hn)).differentiableAt (by simp)
    exact L.differentiableAt.comp (e x) h
  have he (y) : r y = Real.sqrt (G y).det := by
    unfold r
    rw [μ.value]
    rfl
  have hp : 0 < (G (e x)).det :=
    Real.sqrt_pos.mp (by rw [← he]; exact μ.d.positive _ _)
  have h := drift hg hr he hp (fun y i j => A.g.symm _ _ _)
    (fun i => Pi.single i 1) k
  have ec : e.symm (e x) = x := e.left_inv hx
  have rc : r (e x) = μ.d.value x (chartBasis x x) := congrArg (fun y => μ.d.value y (chartBasis x y)) ec
  have gc : G (e x) = Geometry.gram A.g x (chartBasis x x) :=
    congrArg (fun y => Geometry.gram A.g y (chartBasis x y)) ec
  rw [rc, gc] at h
  exact h

end IndexGeometry.GEO12.Heat
