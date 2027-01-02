import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciTimeDerivative
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HessianTimeDerivative
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

noncomputable section
open scoped Matrix.Norms.Operator
namespace IndexGeometry.GEO12.MetricVariation
section
open Matrix Polynomial
variable {n : Type} [Fintype n] [DecidableEq n]
variable {A : ℝ → Matrix n n ℝ} {H : Matrix n n ℝ} {I : Set ℝ} {t : ℝ}

omit [DecidableEq n] in
theorem matrixRate (h : ∀ i j, HasDerivWithinAt (fun s => A s i j) (H i j) I t) :
    HasDerivWithinAt A H I t := by
  let L : (n → n → ℝ) ≃L[ℝ] Matrix n n ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hh : HasDerivWithinAt (fun s i j => A s i j) (fun i j => H i j) I t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (h i)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hh

theorem invRate (h : HasDerivWithinAt A H I t) (hu : IsUnit (A t).det) (i j : n) :
    HasDerivWithinAt (fun s => (A s)⁻¹ i j) (-((A t)⁻¹ * H * (A t)⁻¹) i j) I t := by
  have u := (A t).isUnit_iff_isUnit_det.mpr hu
  have q := (hasFDerivAt_ringInverse (𝕜 := ℝ) u.unit).comp_hasDerivWithinAt_of_eq t h u.unit_spec
  have hh : HasDerivWithinAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * H * (A t)⁻¹)) I t := by
    simpa only [Function.comp_def, nonsing_inv_eq_ringInverse, _root_.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, ← Ring.inverse_unit, u.unit_spec] using! q
  exact (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hh

theorem detOneRate (B : Matrix n n ℝ) :
    HasDerivAt (fun r : ℝ => (1 + r • B).det) B.trace 0 := by
  let P := (1 + (X : ℝ[X]) • B.map C).det
  have eq : (fun r : ℝ => P.eval r) = fun r : ℝ => (1 + r • B).det := by
    funext r
    change (evalRingHom r) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite]
    ring
  rw [← eq, ← derivative_det_one_add_X_smul B]
  exact P.hasDerivAt 0

theorem detRate (h : HasDerivWithinAt A H I t) (hu : IsUnit (A t).det) :
    HasDerivWithinAt (fun s => (A s).det) ((A t).det * ((A t)⁻¹ * H).trace) I t := by
  have hd : DifferentiableAt ℝ (fun m : Matrix n n ℝ => m.det) (A t) := by
    simp only [det_apply, Units.smul_def, zsmul_eq_mul]
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    generalize (Finset.univ : Finset n) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.differentiableAt.mul ih
  let F := fun r : ℝ => A t + r • H
  have hf : HasDerivAt F H 0 := by
    simpa only [F, one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add (A t)
  have he : HasDerivAt (Matrix.det ∘ F) ((A t).det * ((A t)⁻¹ * H).trace) 0 := by
    have e : Matrix.det ∘ F = fun r : ℝ => (A t).det * (1 + r • ((A t)⁻¹ * H)).det := by
      funext r
      rw [← det_mul, mul_add, mul_one, mul_smul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
        one_mul]
      rfl
    rw [e]
    exact (detOneRate _).const_mul _
  have heq := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hf (by simp [F])).unique he
  rw [← heq]
  exact hd.hasFDerivAt.comp_hasDerivWithinAt t h
end

open Geometry Transport.Native

theorem inverse : Specs.IndexGeometry.GEO12.MetricVariation.inverse := by
  intro M g I t h dh x b i j
  apply invRate (A := fun s => gram (g s) x b) (H := entries h x b)
  · exact matrixRate fun k l => dh x (b k) (b l)
  · exact isUnit_iff_ne_zero.mpr (gramPositive (g t) x b).det_pos.ne'

theorem volume : Specs.IndexGeometry.GEO12.MetricVariation.volume := by
  intro M g I t h dh x b
  have pos := (gramPositive (g t) x b).det_pos
  have dG : HasDerivWithinAt (fun s => gram (g s) x b) (entries h x b) I t :=
    matrixRate fun k l => dh x (b k) (b l)
  have hd := (detRate dG (isUnit_iff_ne_zero.mpr pos.ne')).sqrt pos.ne'
  unfold volumeDensity
  convert hd using 1
  symm
  apply (div_eq_iff (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr pos).ne')).mpr
  generalize (gram (g t) x b).det = D at *
  rw [show ∀ r : ℝ, r / 2 * Real.sqrt D * (2 * Real.sqrt D) = D * r from
    fun r => by linear_combination r * Real.sq_sqrt pos.le]

open Geometry VectorField
open scoped _root_.Manifold
variable {M : Manifold} (g : RiemannianMetric M) (x : M)

theorem d_scale (c : ℝ) (f : M → ℝ) (v : Tangent M x) :
    d (fun y => c * f y) x v = c * d f x v := by
  by_cases h : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x
  · have e := congrArg (fun a : Tangent M x →L[ℝ] ℝ => a v)
      (mvfderiv_mul (mdifferentiableAt_const (c := c)) h)
    simpa [d, mvfderiv, mfderiv_const] using! e
  by_cases hc : c = 0
  · subst c
    rw [show (fun y => (0 : ℝ) * f y) = fun _ => 0 by funext; ring, zero_mul]
    unfold d
    rw [mfderiv_const]
    rfl
  have hn : ¬ MDifferentiableAt M.model 𝓘(ℝ, ℝ) (fun y => c * f y) x := by
    intro hf
    apply h
    have hh := (mdifferentiableAt_const (c := c⁻¹)).mul hf
    change MDifferentiableAt M.model 𝓘(ℝ, ℝ) (fun y => c⁻¹ * (c * f y)) x at hh
    simpa [← mul_assoc, hc] using hh
  simp [d, mfderiv, h, hn]
  exact (mul_zero c).symm

private theorem euclid_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (V W : E → E) (s : Set E) (p : E) (hs : UniqueDiffWithinAt ℝ s p) :
    lieBracketWithin ℝ (c • V) W s p = c • lieBracketWithin ℝ V W s p := by
  simp [lieBracketWithin, smul_sub, fderivWithin_const_smul_field c hs]

theorem bracket_scale (c : ℝ) (X Y : TangentField M) :
    bracket (c • X) Y x = c • bracket X Y x := by
  simp only [bracket, mlieBracket, mlieBracketWithin_apply, mpullbackWithin_const_smul,
    Set.preimage_univ, Set.univ_inter]
  erw [euclid_scale _ _ _ _ _ (M.model.uniqueDiffOn _ (Set.mem_range_self _)), map_smul]
  rfl

theorem bracket_scale_right (c : ℝ) (X Y : TangentField M) :
    bracket X (c • Y) x = c • bracket X Y x := by
  unfold bracket
  rw [mlieBracket_swap_apply, mlieBracket_swap_apply (V := X) (W := Y), smul_neg]
  exact congrArg Neg.neg (bracket_scale x c Y X)

theorem sharp_scale (c : ℝ) (f : Tangent M x → ℝ) :
    sharp g x (fun w => c * f w) = c • sharp g x f := by
  simp only [sharp, Finset.smul_sum, smul_smul, mul_left_comm c]

theorem levi_scale (c : ℝ) (Y : TangentField M) (v : Tangent M x) :
    leviCivita g (c • Y) x v = c • leviCivita g Y x v := by
  unfold leviCivita
  rw [← sharp_scale]
  congr 1
  funext w
  simp only [koszul, Pi.smul_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, bracket_scale, bracket_scale_right, d_scale]
  have hd (f : M → ℝ) (z : Tangent M x) : d f x (c • z) = c * d f x z :=
    map_smul (mvfderiv M.model f x) c z
  rw [hd]
  ring

theorem trace_scale (c : ℝ) (f : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun v w => c * f v w) = c * traceMetric g x f := by
  simp only [traceMetric, Finset.mul_sum, mul_left_comm c]

theorem laplacian_scale (c : ℝ) (f : M → ℝ) :
    laplacian g (fun y => c * f y) x = c * laplacian g f x := by
  have e : Geometry.gradient g (fun y => c * f y) = c • Geometry.gradient g f := by
    funext y
    unfold Geometry.gradient
    exact (congrArg (sharp g y) (funext (d_scale y c f))).trans (sharp_scale g y c _)
  unfold laplacian divergence
  rw [e, ← trace_scale]
  simp only [levi_scale, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem cov_scale (c : ℝ) (h : Two M) (u v w : Tangent M x) :
    cov g (fun y a b => c * h y a b) x u v w = c * cov g h x u v w := by
  unfold cov ConnectionTimeDerivative.cov
  rw [d_scale]
  ring

theorem pair_scale (c : ℝ) (h k : Two M) :
    pair g (fun y a b => c * h y a b) k x = c * pair g h k x := by
  simp only [pair, mul_assoc c, trace_scale]

/-- The density in any fixed frame is a time-independent multiple of the
density in the chart frame. -/
theorem volumeDensity_change (b : Frame M x) :
    volumeDensity g x b = |((basis x).toMatrix b).det| * volumeDensity g x (basis x) := by
  let A := (basis x).toMatrix b
  have gram_eq (c : Frame M x) : gram g x c = LinearMap.BilinForm.toMatrix c (g.g x) := by
    ext i j
    exact (LinearMap.BilinForm.toMatrix_apply c (g.g x) i j).symm
  have e : A.transpose * gram g x (basis x) * A = gram g x b := by
    rw [gram_eq, gram_eq]
    exact LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (basis x) b (g.g x)
  unfold volumeDensity
  rw [← e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show A.det * (gram g x (basis x)).det * A.det = A.det ^ 2 * (gram g x (basis x)).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The volume law used in D04.03, evaluated on an arbitrary fixed frame. -/
theorem volumeFlow {G : ℝ → RiemannianMetric M} {I : Set ℝ} {t : ℝ}
    (hg : RicciFlow.IsFlow G I) (ht : t ∈ I) (b : Frame M x) :
    HasDerivWithinAt (fun s => volumeDensity (G s) x b)
      (-scalar (G t) x * volumeDensity (G t) x b) I t := by
  let h : Two M := fun y a b => -2 * ricci (G t) y a b
  have e : Matrix.trace ((gram (G t) x (basis x))⁻¹ * entries h x (basis x)) =
      -2 * scalar (G t) x := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entries, Matrix.of_apply,
      h, scalar, traceMetric, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Transport.ricci_symmetric (G t) x (basis x j) (basis x i)]
    ring
  have r := volume M G I t h (hg.2 t ht) x (basis x)
  rw [e, show -2 * scalar (G t) x / 2 = -scalar (G t) x by ring] at r
  simp_rw [volumeDensity_change _ x b]
  rw [mul_left_comm]
  exact r.const_mul _

theorem scalarFlow_of_variation
    (sv : Specs.IndexGeometry.GEO12.MetricVariation.scalarVariation) :
    Specs.IndexGeometry.GEO12.MetricVariation.scalarFlow := by
  intro M G I hI hf t ht x
  let g := G t
  let h : Two M := fun y a b => -2 * ricci g y a b
  have e : divTwo g h = (-1 : ℝ) • Geometry.gradient g (scalar g) := by
    funext y
    change sharp g y (fun w => traceMetric g y fun u v => cov g h y u v w) =
      (-1 : ℝ) • sharp g y (d (scalar g) y)
    rw [← sharp_scale]
    congr 1
    funext w
    simp only [h, cov_scale, trace_scale]
    have b : traceMetric g y (fun a b => cov g (ricci g) y a b w) =
        (1 / 2 : ℝ) * d (scalar g) y w :=
      TensorCalculus.contractedBianchi M g y w
    rw [b]
    ring
  have de : divergence g (divTwo g h) x = -laplacian g (scalar g) x := by
    rw [e]
    unfold laplacian divergence
    simp only [levi_scale, map_smul, LinearMap.smul_apply, smul_eq_mul, trace_scale]
    rw [neg_one_mul]
  have tr : (fun y => traceMetric g y (h y)) = fun y => -2 * scalar g y :=
    funext fun y => trace_scale g y (-2) (ricci g y)
  have r := sv M G I hI hf.1 t ht h (hf.2 t ht) x
  convert r using 1
  change laplacian g (scalar g) x + 2 * pair g (ricci g) (ricci g) x =
    -pair g h (ricci g) x + divergence g (divTwo g h) x -
    laplacian g (fun y => traceMetric g y (h y)) x
  rw [de, tr, laplacian_scale]
  unfold h
  rw [pair_scale]
  ring

theorem traceRate {G : ℝ → RiemannianMetric M} {I : Set ℝ} {t : ℝ} {h : Two M}
    (dh : variation G I t h) (K : ℝ → Two M) (L : Two M)
    (dk : ∀ v w, HasDerivWithinAt (fun s => K s x v w) (L x v w) I t) :
    HasDerivWithinAt (fun s => traceMetric (G s) x (K s x))
      (-pair (G t) h (K t) x + traceMetric (G t) x (L x)) I t := by
  let B := basis x
  let A := (gram (G t) x B)⁻¹
  have symm (i j : Fin M.dim) : A i j = A j i := by
    have e : A.transpose = A := by
      unfold A
      rw [Matrix.transpose_nonsing_inv]
      congr 1
      ext a b
      exact (G t).symm x _ _
    exact congrArg (fun T : Matrix _ _ ℝ => T j i) e
  have r := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
      (inverse M G I t h dh x B i j).mul (dk (B i) (B j))
  convert r using 1
  all_goals try rfl
  simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  congr 2
  change pair (G t) h (K t) x =
    ∑ i, ∑ j, (A * entries h x B * A) i j * K t x (B i) (B j)
  simp only [pair, traceMetric, Matrix.mul_apply, entries, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
    arg 2; ext k
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  change A l i * (A k j * (h x (B l) (B k) * K t x (B i) (B j))) =
    A i l * h x (B l) (B k) * A k j * K t x (B i) (B j)
  rw [symm l i]
  ring

theorem scalarRate_of_ricciRate {G : ℝ → RiemannianMetric M} {I : Set ℝ} {t : ℝ} {h : Two M}
    (dh : variation G I t h) (L : Two M)
    (dk : ∀ v w, HasDerivWithinAt (fun s => ricci (G s) x v w) (L x v w) I t)
    (tr : traceMetric (G t) x (L x) = divergence (G t) (divTwo (G t) h) x -
      laplacian (G t) (fun y => traceMetric (G t) y (h y)) x) :
    HasDerivWithinAt (fun s => scalar (G s) x)
      (-pair (G t) h (ricci (G t)) x + divergence (G t) (divTwo (G t) h) x -
        laplacian (G t) (fun y => traceMetric (G t) y (h y)) x) I t := by
  rw [add_sub_assoc, ← tr]
  exact traceRate x dh (fun s => ricci (G s)) L dk

theorem laplacianRate_of_hessRate {G : ℝ → RiemannianMetric M} {I : Set ℝ} {t : ℝ}
    (hf : RicciFlow.IsFlow G I) (ht : t ∈ I) (f : ℝ → M → ℝ) (ft : M → ℝ)
    (C : Two M) (dk : ∀ v w, HasDerivWithinAt (fun s => hess (G s) (f s) x v w)
      (hess (G t) ft x v w - C x v w) I t)
    (tr : traceMetric (G t) x (C x) = 0) :
    HasDerivWithinAt (fun s => laplacian (G s) (f s) x)
      (laplacian (G t) ft x + 2 * pair (G t) (ricci (G t)) (hess (G t) (f t)) x) I t := by
  have dh : variation G I t (fun y a b => -2 * ricci (G t) y a b) := hf.2 t ht
  have r := traceRate x dh (fun s => hess (G s) (f s))
    (fun y a b => hess (G t) ft y a b - C y a b) dk
  have e : traceMetric (G t) x (fun a b => hess (G t) ft x a b - C x a b) =
      laplacian (G t) ft x - traceMetric (G t) x (C x) := by
    simp only [traceMetric, laplacian, divergence, hess, mul_sub, Finset.sum_sub_distrib]
  rw [pair_scale, e, tr, sub_zero, neg_mul, neg_neg, add_comm] at r
  exact r

theorem symbolRate_ricci (u v : Tangent M x) :
    symbolRate g (fun y a b => -2 * ricci g y a b) x u v =
      sharp g x (fun w => cov g (ricci g) x w u v - cov g (ricci g) x u v w -
        cov g (ricci g) x v u w) := by
  let h : Two M := fun y a b => -2 * ricci g y a b
  change sharp g x (fun w => (cov g h x u v w + cov g h x v u w - cov g h x w u v) / 2) = _
  congr 1
  funext w
  simp only [h, cov_scale]
  ring

/-- Tracing the connection variation against a differential gives zero under
Ricci flow. The two divergence terms each give half the scalar differential. -/
theorem symbolContraction (f : M → ℝ) :
    traceMetric g x (fun u v => d f x
      (symbolRate g (fun y a b => -2 * ricci g y a b) x u v)) = 0 := by
  let R := cov g (ricci g) x
  let B := fun u v w => R w u v - R u v w - R v u w
  have zero (w : Tangent M x) : traceMetric g x (fun u v => B u v w) = 0 := by
    have e : traceMetric g x (fun u v => R u v w) = 1 / 2 * d (scalar g) x w :=
      TensorCalculus.contractedBianchi M g x w
    have ew : traceMetric g x (R w) = d (scalar g) x w :=
      (TensorCalculus.contraction_derivative g (TensorCalculus.ricciForm g)
        isOpen_univ (Set.mem_univ x) (TensorCalculus.ricciForm_smooth g) w).symm
    unfold B
    rw [TensorCalculus.trace_sub, TensorCalculus.trace_sub,
      TensorCalculus.trace_swap g (fun u v => R u v w), e, ew]
    ring
  let L := mvfderiv M.model f x
  have rate (u v : Tangent M x) :
      d f x (symbolRate g (fun y a b => -2 * ricci g y a b) x u v) =
        traceMetric g x (fun a b => L a * B u v b) := by
    rw [symbolRate_ricci]
    change L (sharp g x (B u v)) = _
    simp only [traceMetric, sharp, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [rate]
  rw [TensorCalculus.trace_exchange g (fun u v a b => L a * B u v b)]
  simp only [trace_scale, zero, mul_zero]
  simp [traceMetric]

theorem connection : Specs.IndexGeometry.GEO12.MetricVariation.connection := by
  intro M G I hI hg t ht h dh x u v
  exact ConnectionTimeDerivative.extendRate (h := h) hI hg ht dh x u v

/-- The fixed-chart form of the connection evolution used in D04.02. -/
theorem connectionFlow {G : ℝ → RiemannianMetric M} {I : Set ℝ} {t : ℝ}
    (hI : Convex ℝ I) (hg : RicciFlow.IsFlow G I) (ht : t ∈ I) (u v : Tangent M x) :
    HasDerivWithinAt (fun s => leviCivita (G s) (extend x v) x u)
      (sharp (G t) x (fun w => cov (G t) (ricci (G t)) x w u v -
        cov (G t) (ricci (G t)) x u v w - cov (G t) (ricci (G t)) x v u w)) I t := by
  rw [← symbolRate_ricci]
  exact connection M G I hI hg.1 t ht _ (hg.2 t ht) x u v

theorem scalarVariation : Specs.IndexGeometry.GEO12.MetricVariation.scalarVariation := by
  intro M G I hI hg t ht h dh x
  obtain ⟨L, hL, htr⟩ := RicciTimeDerivative.ricciRate (h := h) hI hg ht dh
  exact scalarRate_of_ricciRate x dh L (hL x) (htr x)

theorem scalarFlow : Specs.IndexGeometry.GEO12.MetricVariation.scalarFlow :=
  scalarFlow_of_variation scalarVariation

theorem laplacianFlow : Specs.IndexGeometry.GEO12.MetricVariation.laplacianFlow := by
  intro M G I hI hg f hf t ht ft hft x
  let h : Two M := fun y a b => -2 * ricci (G t) y a b
  let C : Two M := fun y u v => d (f t) y (symbolRate (G t) h y u v)
  exact laplacianRate_of_hessRate x hg ht f ft C
    (HessianTimeDerivative.hessianRate hI hg f hf t ht ft hft x)
    (symbolContraction (G t) x (f t))

end IndexGeometry.GEO12.MetricVariation
