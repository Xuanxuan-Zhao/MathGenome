import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HuiskenFirstVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow Filter
namespace IndexGeometry.GEO12.HuiskenVariation
open MeanVariation
open private gramPos codim L from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

variable {M : Manifold} {m : ℕ} {f : M → Ambient m}

theorem gramSymm (f : M → Ambient m) (x : M) (b : Frame M x) :
    (inducedGram f x b).transpose = inducedGram f x b := by
  ext i j
  exact real_inner_comm (differential f x (b i)) (differential f x (b j))

theorem areaRate_eq (f V : M → Ambient m) (x : M) (b : Frame M x) :
    areaRate f V x b = ∑ i, ∑ j, (inducedGram f x b)⁻¹ i j *
      ⟪differential V x (b i), differential f x (b j)⟫_ℝ := by
  have s : ((inducedGram f x b)⁻¹).transpose = (inducedGram f x b)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramSymm]
  simp only [areaRate, metricRate, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  let A := (inducedGram f x b)⁻¹
  have h : (∑ i, ∑ j, A i j * ⟪differential V x (b j), differential f x (b i)⟫_ℝ) =
      ∑ i, ∑ j, A i j * ⟪differential V x (b i), differential f x (b j)⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : A j i = A i j := congrArg (fun B => B i j) s
    rw [e]
  dsimp [A] at h
  rw [h]
  simp only [real_inner_comm (differential f x _)]
  ring

theorem trace_gram (hf : hypersurface f) (x : M) (b : Frame M x) :
    (∑ i, ∑ j, (inducedGram f x b)⁻¹ i j *
      ⟪differential f x (b i), differential f x (b j)⟫_ℝ) = (m : ℝ) := by
  have h (i : Fin M.dim) : (∑ j, (inducedGram f x b)⁻¹ i j *
      ⟪differential f x (b i), differential f x (b j)⟫_ℝ) = 1 := by
    trans ((inducedGram f x b)⁻¹ * inducedGram f x b) i i
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
      rfl
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gramPos hf x b).ne'), Matrix.one_apply_eq]
  simp [h, hf.1]

theorem kernel_spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Ambient m} {p : E} (hg : DifferentiableAt ℝ g p)
    (x₀ : Ambient m) (t₀ t : ℝ) (ht : t < t₀) (u : E) :
    fderiv ℝ (fun z => huiskenKernel x₀ t₀ t (g z)) p u =
    -(2 * (t₀ - t))⁻¹ * ⟪g p - x₀, fderiv ℝ g p u⟫_ℝ * huiskenKernel x₀ t₀ t (g p) := by
  have h := (((hg.hasFDerivAt.sub_const x₀).norm_sq.neg.mul_const
    (4 * (t₀ - t))⁻¹).exp).const_mul ((4 * Real.pi * (t₀ - t)) ^ (-(m : ℝ) / 2))
  unfold huiskenKernel
  simp only [div_eq_mul_inv] at h ⊢
  erw [h.fderiv]
  simp [inner_sub_left]
  have := sub_pos.mpr ht
  field_simp
  ring

def projection (f : M → Ambient m) (x : M) (b : Frame M x) (W : Ambient m) :=
  ∑ i, ∑ j, ((inducedGram f x b)⁻¹ i j * ⟪W, differential f x (b j)⟫_ℝ) •
    differential f x (b i)

theorem projection_eq (hf : hypersurface f) (x : M) (b : Frame M x)
    (W n : Ambient m) (hn : unitNormal f x n) :
    W - projection f x b W = ⟪W,n⟫_ℝ • n := by
  let A := inducedGram f x b
  let T := projection f x b W
  have h (k : Fin M.dim) : ⟪L f x (b k), T⟫_ℝ = ⟪W, differential f x (b k)⟫_ℝ := by
    simp only [T, projection, inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
    trans ∑ j, (A * A⁻¹) k j * ⟪W, differential f x (b j)⟫_ℝ
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change A⁻¹ i j * _ * A k i = _
      ring
    rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (gramPos hf x b).ne')]
    simp [Matrix.one_apply]
  let K := (LinearMap.range (L f x))ᗮ
  have hr : W - T ∈ K := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    rw [← b.sum_repr v, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, real_inner_smul_left, inner_sub_right, h, real_inner_comm W, show L f x (b k) = differential f x (b k) from rfl, sub_self, mul_zero]
  have hnK : n ∈ K := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    exact hn.2 v
  let a : K := ⟨n,hnK⟩
  have ha : a ≠ 0 := fun he => by
    have he' : n = 0 := congrArg Subtype.val he
    simpa [he'] using hn.1
  have hb : (⟨W - T,hr⟩ : K) ∈ Submodule.span ℝ {a} := by
    rw [(finrank_eq_one_iff_of_nonzero a ha).mp (codim hf x)]
    trivial
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hb
  have he : W - T = c • n := congrArg Subtype.val hc.symm
  have hz : ⟪T,n⟫_ℝ = 0 := by
    simp [T, projection, sum_inner, real_inner_smul_left, hn.2]
  have hd := congrArg (fun z => ⟪z,n⟫_ℝ) he
  simp only [inner_sub_left, hz, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hn.1, one_pow, mul_one] at hd
  rw [hd]
  exact he

theorem projection_pair (hf : hypersurface f) (x : M) (b : Frame M x)
    (y W n : Ambient m) (hn : unitNormal f x n) :
    (∑ i, ∑ j, (inducedGram f x b)⁻¹ i j *
      (⟪y,differential f x (b i)⟫_ℝ * ⟪W,differential f x (b j)⟫_ℝ)) =
    ⟪y,W⟫_ℝ - ⟪y,n⟫_ℝ * ⟪W,n⟫_ℝ := by
  trans ⟪y,projection f x b W⟫_ℝ
  · simp only [projection, inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e := congrArg (fun z => ⟪y,z⟫_ℝ) (projection_eq hf x b W n hn)
  simp only [inner_sub_right, real_inner_smul_right] at e
  linarith

/-- Trace the differential of the Gaussian times the tangential part of W.
The hypothesis is the differentiated inner product against each chart vector. -/
theorem trace_projected (hf : hypersurface f) (V U : M → Ambient m)
    (x : M) (y W n : Ambient m) (hn : unitNormal f x n) (c ρ : ℝ)
    (hd : ∀ v w : Tangent M x,
      ⟪differential U x v,differential f x w⟫_ℝ =
      ρ * (⟪differential V x v,differential f x w⟫_ℝ +
        c * ⟪differential f x v,differential f x w⟫_ℝ -
        c * (⟪y,differential f x v⟫_ℝ * ⟪W,differential f x w⟫_ℝ) +
        ⟪W,n⟫_ℝ * flowSecondForm f x n v w)) :
    areaRate f U x (basis x) =
    (areaRate f V x (basis x) + (m : ℝ) * c - c * ⟪y,W⟫_ℝ +
      (scalarMean f x n + c * ⟪y,n⟫_ℝ) * ⟪W,n⟫_ℝ) * ρ := by
  have aux (a d g r s z : ℝ) :
      (a + d * c - c * r + (g + c * s) * z) * ρ =
      (a + d * c - c * (r - s * z) + g * z) * ρ := by ring
  rw [aux, ← projection_pair hf x (basis x) y W n hn, areaRate_eq, areaRate_eq,
    ← trace_gram hf x (basis x)]
  unfold scalarMean
  dsimp only
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hd]
  ring

open private rep chart pt invNear invSmooth df pairConst evalD chartPair firstRep
  formRep center from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

private theorem localSmooth (hb : M.model.boundary M = ∅) {U : M → Ambient m}
    (hu : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ U) (x : M) :
    ContDiffAt ℝ 2 (rep U x) (pt x) :=
  contMDiffAt_iff_contDiffAt.mp (((hu _).comp (pt x) (invSmooth hb x)).of_le (by simp))

theorem normal_rate (hf : hypersurface f) (R : M → Ambient m)
    (hr : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ R)
    (ho : ∀ x v, ⟪differential f x v,R x⟫_ℝ = 0)
    (x : M) (v w : Tangent M x) :
    ⟪differential R x v,differential f x w⟫_ℝ = -flowSecondForm f x (R x) v w := by
  have a := localSmooth hf.2.1 hf.2.2.1 x
  have b := (localSmooth hf.2.1 hr x).differentiableAt (by simp)
  have e : ∀ᶠ z in 𝓝 (pt x), ⟪fderiv ℝ (rep f x) z (components x x w),rep R x z⟫_ℝ = 0 := by
    filter_upwards [invNear (x := x) hf.2.1] with z hz
    exact chartPair hf hz (ho _) _
  have h := pairConst (df a _) b e (components x x v)
  rw [evalD a, real_inner_comm (fderiv ℝ (rep R x) _ _),
    show rep R x (pt x) = R x from congrArg R (center x)] at h
  rw [firstRep (mem_extChartAt_source x) b, firstRep (mem_extChartAt_source x)
    (a.differentiableAt (by simp)), formRep a]
  exact eq_neg_of_add_eq_zero_left h

private theorem product_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g V R : E → Ambient m} {p : E} (hg : DifferentiableAt ℝ g p)
    (hv : DifferentiableAt ℝ V p) (hr : DifferentiableAt ℝ R p)
    (x₀ : Ambient m) (t₀ t : ℝ) (ht : t < t₀) :
    let c := (2 * (t₀ - t))⁻¹
    let W := fun z => V z + c • (g z - x₀)
    let ρ := fun z => huiskenKernel x₀ t₀ t (g z)
    let U := fun z => ρ z • W z - R z
    DifferentiableAt ℝ U p ∧ ∀ u : E, fderiv ℝ U p u =
      ρ p • (fderiv ℝ V p u + c • fderiv ℝ g p u) +
      (-c * ⟪g p - x₀,fderiv ℝ g p u⟫_ℝ * ρ p) • W p - fderiv ℝ R p u := by
  intro c W ρ U
  have a : DifferentiableAt ℝ ρ p := by
    unfold ρ huiskenKernel
    have hd := (((hg.hasFDerivAt.sub_const x₀).norm_sq.neg.mul_const (4 * (t₀ - t))⁻¹).exp).const_mul ((4 * Real.pi * (t₀ - t)) ^ (-(m : ℝ) / 2))
    simp only [div_eq_mul_inv] at hd ⊢
    exact hd.differentiableAt
  have b : DifferentiableAt ℝ W p := hv.add ((hg.sub_const x₀).const_smul c)
  refine ⟨(a.smul b).sub hr, fun u => ?_⟩
  unfold U
  erw [fderiv_fun_sub (a.smul b) hr, fderiv_fun_smul a b]
  have e : fderiv ℝ ρ p u = _ := kernel_spatial hg x₀ t₀ t ht u
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, e]
  unfold W
  erw [fderiv_fun_add hv ((hg.sub_const x₀).const_smul c),
    fderiv_const_smul (hg.sub_const x₀) c, fderiv_sub_const]
  rfl

theorem weighted_rate (hf : hypersurface f) (V : M → Ambient m)
    (hv : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ V)
    (n : M → Ambient m) (hn : ∀ x, unitNormal f x (n x))
    (x₀ : Ambient m) (t₀ t : ℝ) (ht : t < t₀) :
    let c := (2 * (t₀ - t))⁻¹
    let W := fun x => V x + c • (f x - x₀)
    let ρ := fun x => huiskenKernel x₀ t₀ t (f x)
    let R := fun x => (ρ x * ⟪W x,n x⟫_ℝ) • n x
    ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ R → ∀ x,
    areaRate f (fun z => ρ z • W z - R z) x (basis x) =
      (areaRate f V x (basis x) + (m : ℝ) * c - c * ⟪f x - x₀,W x⟫_ℝ +
        (scalarMean f x (n x) + c * ⟪f x - x₀,n x⟫_ℝ) * ⟪W x,n x⟫_ℝ) * ρ x := by
  intro c W ρ R hr x
  refine trace_projected hf V _ x (f x - x₀) (W x) (n x) (hn x) c (ρ x) ?_
  intro v w
  have a := (localSmooth hf.2.1 hf.2.2.1 x).differentiableAt (by simp)
  have b := (localSmooth hf.2.1 hv x).differentiableAt (by simp)
  have d := (localSmooth hf.2.1 hr x).differentiableAt (by simp)
  have h := product_rate a b d x₀ t₀ t ht
  have e : differential (fun z => ρ z • W z - R z) x v =
      ρ x • (differential V x v + c • differential f x v) +
      (-c * ⟪f x - x₀,differential f x v⟫_ℝ * ρ x) • W x - differential R x v := by
    rw [firstRep (f := fun z => ρ z • W z - R z) (mem_extChartAt_source x) h.1,
      firstRep (mem_extChartAt_source x) b, firstRep (mem_extChartAt_source x) a,
      firstRep (mem_extChartAt_source x) d]
    have he := h.2 (components x x v)
    simp only [show rep f x (pt x) = f x from congrArg f (center x),
      show rep V x (pt x) = V x from congrArg V (center x)] at he
    exact he
  have ho (z : M) (u : Tangent M z) : ⟪differential f z u,R z⟫_ℝ = 0 := by
    unfold R
    rw [real_inner_smul_right, (hn z).2, mul_zero]
  rw [e, inner_sub_left, normal_rate hf R hr ho]
  simp only [inner_add_left, real_inner_smul_left, flowSecondForm, R, real_inner_smul_right]
  ring

section Matrices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem smoothDet (A : E → Matrix ι ι ℝ)
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) p) :
    ContDiffAt ℝ ∞ (fun z => (A z).det) p := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ _).mul ih

private theorem smoothInverse (A : E → Matrix ι ι ℝ)
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) p)
    (hp : (A p).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ ∞ (fun z => (A z)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((smoothDet A h).inv hp).mul (smoothDet (fun z => (A z).updateRow j
    (Pi.single i 1)) ?_)
  intro a b
  by_cases he : a = j
  · simp only [Matrix.updateRow_apply, if_pos he]; exact contDiffAt_const
  · simp only [Matrix.updateRow_apply, if_neg he]; exact h a b

private def localGram (B : ι → Ambient m) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ⟪B i,B j⟫_ℝ

private def localProjection (B : ι → Ambient m) (W : Ambient m) :=
  ∑ i, ∑ j, ((localGram B)⁻¹ i j * ⟪W,B j⟫_ℝ) • B i

private theorem smoothProjection (B : E → ι → Ambient m) (W : E → Ambient m)
    (hb : ∀ i, ContDiffAt ℝ ∞ (fun z => B z i) p)
    (hw : ContDiffAt ℝ ∞ W p) (hp : (localGram (B p)).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => localProjection (B z) (W z)) p := by
  have h := smoothInverse (fun z => localGram (B z))
    (fun i j => (hb i).inner ℝ (hb j)) hp
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((h i j).mul (hw.inner ℝ (hb j))).smul (hb i)
end Matrices

private def chartVectors (f : M → Ambient m) (x : M) (z : Model M) (i : Fin M.dim) :=
  fderiv ℝ (rep f x) z (Pi.basisFun ℝ (Fin M.dim) i)

private theorem chartVectors_frame (x y : M) (hy : y ∈ (chart x).source)
    (hd : DifferentiableAt ℝ (rep f x) (chart x y)) :
    ∃ b : Frame M y, chartVectors f x (chart x y) = fun i => differential f y (b i) := by
  obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt hy
  refine ⟨(Pi.basisFun ℝ (Fin M.dim)).map e.symm.toLinearEquiv, ?_⟩
  funext i
  rw [firstRep hy hd]
  unfold components
  rw [← he]
  exact congrArg (fderiv ℝ (rep f x) (chart x y)) (e.apply_symm_apply _).symm

private theorem repSmooth (hb : M.model.boundary M = ∅) {U : M → Ambient m}
    (hu : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ U) (x : M) :
    ContDiffAt ℝ ∞ (rep U x) (pt x) :=
  contMDiffAt_iff_contDiffAt.mp ((hu _).comp (pt x) (invSmooth hb x))

theorem normal_component_smooth (hf : hypersurface f) (W : M → Ambient m)
    (hw : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ W)
    (n : M → Ambient m) (hn : ∀ x, unitNormal f x (n x)) :
    ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ (fun x => ⟪W x,n x⟫_ℝ • n x) := by
  intro x
  have a := repSmooth hf.2.1 hf.2.2.1 x
  have d := a.differentiableAt (by simp)
  have hp : (localGram (chartVectors f x (pt x))).det ≠ 0 := by
    obtain ⟨b,hb⟩ := chartVectors_frame x x (mem_extChartAt_source x) d
    unfold pt
    rw [hb]
    exact (gramPos hf x b).ne'
  have hb (i : Fin M.dim) : ContDiffAt ℝ ∞ (fun z => chartVectors f x z i) (pt x) :=
    (a.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h := smoothProjection (chartVectors f x) (rep W x) hb (repSmooth hf.2.1 hw x) hp
  have ch : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (chart x) x := contMDiffAt_extChartAt
  refine ((hw x).sub ((contMDiffAt_iff_contDiffAt.mpr h).comp (f := chart x) x ch)).congr_of_eventuallyEq ?_
  have a' := a.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x),
    ch.continuousAt.eventually (a'.eventually (by simp))] with y hy hdy
  obtain ⟨b,he⟩ := chartVectors_frame x y hy (hdy.differentiableAt (by simp))
  change _ = W y - localProjection (chartVectors f x (chart x y)) (rep W x (chart x y))
  rw [he, show rep W x (chart x y) = W y from congrArg W ((chart x).left_inv hy)]
  exact (projection_eq hf y b (W y) (n y) (hn y)).symm

theorem tangential_reduction (hf : hypersurface f) (V : M → Ambient m)
    (hv : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ V)
    (n : M → Ambient m) (hn : ∀ x, unitNormal f x (n x))
    (x₀ : Ambient m) (t₀ t : ℝ) (ht : t < t₀) :
    let c := (2 * (t₀ - t))⁻¹
    let W := fun x => V x + c • (f x - x₀)
    let ρ := fun x => huiskenKernel x₀ t₀ t (f x)
    ∃ U : M → Ambient m, ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ U ∧
      (∀ x, ∃ v, differential f x v = U x) ∧ ∀ x,
    areaRate f U x (basis x) =
      (areaRate f V x (basis x) + (m : ℝ) * c - c * ⟪f x - x₀,W x⟫_ℝ +
        (scalarMean f x (n x) + c * ⟪f x - x₀,n x⟫_ℝ) * ⟪W x,n x⟫_ℝ) * ρ x := by
  intro c W ρ
  have hw : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ W :=
    hv.add ((contMDiff_const (c := c) (I := M.model) (I' := 𝓘(ℝ,ℝ))).smul (hf.2.2.1.sub (contMDiff_const (c := x₀))))
  have hk : ContDiff ℝ ∞ (huiskenKernel x₀ t₀ t) := by
    have a : ContDiff ℝ ∞ (fun y : Ambient m => y - x₀) :=
      contDiff_id.sub contDiff_const
    have he : ContDiff ℝ ∞ (fun y : Ambient m => -(‖y - x₀‖ ^ 2) / (4 * (t₀ - t))) :=
      by
        simp only [div_eq_mul_inv, ← real_inner_self_eq_norm_sq]
        exact (a.inner ℝ a).neg.mul contDiff_const
    exact contDiff_const.mul he.exp
  have hz : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ ρ :=
    (contMDiff_iff_contDiff.mpr hk).comp hf.2.2.1
  let R := fun x => (ρ x * ⟪W x,n x⟫_ℝ) • n x
  have hr : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ R := by
    simp only [R, mul_smul]
    exact hz.smul (normal_component_smooth hf W hw n hn)
  refine ⟨_, (hz.smul hw).sub hr, ?_, weighted_rate hf V hv n hn x₀ t₀ t ht hr⟩
  intro x
  change ∃ v, L f x v = ρ x • W x - R x
  change ρ x • W x - R x ∈ LinearMap.range (L f x)
  unfold R
  rw [mul_smul, ← smul_sub, ← projection_eq hf x (basis x) (W x) (n x) (hn x),
    sub_sub_cancel]
  apply Submodule.smul_mem
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ⟨basis x i,rfl⟩


def sliceIntegral (P : ChartPartition M) (f : M → Ambient m) (u : M → ℝ) :=
  Integration.chartSum P fun a x => u x *
    Real.sqrt (inducedGram f x (chartFrame a x)).det

/-- Global divergence theorem in the pushforward description of a tangent field. -/
def TangentIntegral : Prop :=
  ∀ {M : Manifold} {m : ℕ} {f : M → Ambient m}, Closed M → hypersurface f →
    ∀ (P : ChartPartition M) (U : M → Ambient m),
    ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ U → (∀ x, ∃ v, differential f x v = U x) →
    sliceIntegral P f (fun x => areaRate f U x (basis x)) = 0

/-- Additivity for the functions needed below. For a compact slice these
are integrable, but chartSum uses totalized integrals and infinite sums. -/
def RateLinearity : Prop :=
  ∀ {M : Manifold} {m : ℕ} {f : M → Ambient m}, Closed M → hypersurface f →
    ∀ (P : ChartPartition M) (U V : M → Ambient m),
    ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ U →
    ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ V →
    ∀ a b : M → ℝ, Continuous a → Continuous b →
    let q := fun x => (areaRate f V x (basis x) + a x) * b x
    sliceIntegral P f (fun x => areaRate f U x (basis x) - q x) =
      sliceIntegral P f (fun x => areaRate f U x (basis x)) - sliceIntegral P f q

theorem of_tangentIntegral (hz : TangentIntegral) (hl : RateLinearity) :
    FirstVariation := by
  intro M m f hm hf V hv n hn P x₀ t₀ t ht c W
  obtain ⟨U,hu,htan,h⟩ := tangential_reduction hf V hv n hn x₀ t₀ t ht
  let a := fun x => (m : ℝ) * c - c * ⟪f x - x₀,W x⟫_ℝ
  let b := fun x => huiskenKernel x₀ t₀ t (f x)
  have cf := hf.2.2.1.continuous
  have cv := hv.continuous
  have ca : Continuous a := by unfold a W; fun_prop
  have cb : Continuous b := by unfold b huiskenKernel; fun_prop
  have e := hl hm hf P U V hu hv a b ca cb
  dsimp only at e
  rw [hz hm hf P U hu htan, zero_sub] at e
  have eq₁ : (fun x => (areaRate f V x (basis x) + (m : ℝ) * c -
      c * ⟪f x - x₀,W x⟫_ℝ) * b x) =
      fun x => (areaRate f V x (basis x) + a x) * b x := by
    funext x
    unfold a
    ring
  have eq₂ : (fun x => ((scalarMean f x (n x) + c * ⟪f x - x₀,n x⟫_ℝ) *
      ⟪W x,n x⟫_ℝ) * b x) =
      fun x => areaRate f U x (basis x) - (areaRate f V x (basis x) + a x) * b x := by
    funext x
    rw [h x]
    unfold a b W c
    ring
  change sliceIntegral P f (fun x => (areaRate f V x (basis x) + (m : ℝ) * c -
    c * ⟪f x - x₀,W x⟫_ℝ) * b x) =
    -sliceIntegral P f (fun x => ((scalarMean f x (n x) + c * ⟪f x - x₀,n x⟫_ℝ) *
      ⟪W x,n x⟫_ℝ) * b x)
  rw [eq₁, eq₂, e, neg_neg]


open TensorCalculus Transport Transport.Native
open scoped CompactlySupported
open Set

variable {D : Set M} {X Y Z : TangentField M} {V U : M → Ambient m}

private theorem push_smooth (hf : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ f)
    (hx : VectorFieldOn M D X) :
    ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (fun x => differential f x (X x)) D :=
  (contMDiff_snd_tangentBundle_modelSpace (Ambient m) 𝓘(ℝ, Ambient m) (n := ∞)).comp_contMDiffOn
    ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hx)

private theorem pairing_smooth (hf : ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ f D)
    (hu : ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ U D) :
    ScalarOn M D (fun x => ⟪f x,U x⟫_ℝ) := by
  have h : ContDiff ℝ ∞ (fun p : Ambient m × Ambient m => ⟪p.1,p.2⟫_ℝ) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact (contMDiff_iff_contDiff.mpr h).comp_contMDiffOn (hf.prodMk_space hu)

private def mixedForm (V f : M → Ambient m) : BilinearField M := fun x =>
  (innerₗ (Ambient m)).compl₁₂ (L V x) (L f x)

private def inducedMetric (hf : hypersurface f) : RiemannianMetric M where
  g := mixedForm f f
  symm x v w := real_inner_comm (differential f x w) (differential f x v)
  positive x v hv := by
    change 0 < ⟪L f x v,L f x v⟫_ℝ
    exact real_inner_self_pos.mpr ((map_ne_zero_iff (L f x) (hf.2.2.2 x)).mpr hv)
  smooth _ _ _ _ hx hy := pairing_smooth (push_smooth hf.2.2.1 hx) (push_smooth hf.2.2.1 hy)

theorem areaRate_continuous (hf : hypersurface f)
    (hv : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ V) :
    Continuous (fun x => areaRate f V x (basis x)) := by
  have hb : bilinearOn univ (mixedForm V f) := fun _ _ _ _ _ hx hy =>
    pairing_smooth (push_smooth hv hx) (push_smooth hf.2.2.1 hy)
  have h := contraction_smooth (inducedMetric hf) _ isOpen_univ hb
  simp_rw [areaRate_eq]
  exact continuousOn_univ.mp h.continuousOn

private theorem slice_eq (hf : hypersurface f) (P : ChartPartition M) (q : C_c(M, ℝ)) :
    sliceIntegral P f q = P202.VolumeData.integral (metric (inducedMetric hf)) q :=
  (Support.Integration.volumeComparison M (inducedMetric hf) _ (pairing_eq _) P q).symm

theorem rateLinearity : RateLinearity := by
  intro M m f hm hf P U V hu hv a b ha hb q
  letI := hm.1
  let A : C_c(M, ℝ) := ⟨⟨_,areaRate_continuous hf hu⟩, HasCompactSupport.of_compactSpace _⟩
  let B : C_c(M, ℝ) := ⟨⟨q,((areaRate_continuous hf hv).add ha).mul hb⟩,
    HasCompactSupport.of_compactSpace _⟩
  change sliceIntegral P f (A - B : C_c(M, ℝ)) = sliceIntegral P f A - sliceIntegral P f B
  rw [slice_eq hf P (A - B), slice_eq hf P A, slice_eq hf P B,
    P202.Geometry.DivergenceGreen.metric_integral_sub]

private theorem pair_derivative {x : M}
    (hf : MDifferentiableAt M.model 𝓘(ℝ, Ambient m) f x)
    (hu : MDifferentiableAt M.model 𝓘(ℝ, Ambient m) U x) (v : Tangent M x) :
    Geometry.d (fun y => ⟪f y,U y⟫_ℝ) x v =
      ⟪f x,differential U x v⟫_ℝ + ⟪differential f x v,U x⟫_ℝ := by
  let B := fun p : Ambient m × Ambient m => ⟪p.1,p.2⟫_ℝ
  let F := fun y => (f y,U y)
  have hb : DifferentiableAt ℝ B (F x) := differentiableAt_fst.inner ℝ differentiableAt_snd
  have he : (mfderiv M.model 𝓘(ℝ, Ambient m × Ambient m) F x v : Ambient m × Ambient m) =
      (differential f x v,differential U x v) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact DFunLike.congr_fun (mfderiv_prodMk hf hu) v
  change mfderiv M.model 𝓘(ℝ,ℝ) (B ∘ F) x v = _
  rw [mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr hb)
    (hf.prodMk_space hu), mfderiv_eq_fderiv]
  change fderiv ℝ B (F x) (mfderiv M.model 𝓘(ℝ, Ambient m × Ambient m) F x v) = _
  rw [he]
  change fderiv ℝ B (F x) (differential f x v, differential U x v) = _
  unfold B
  rw [fderiv_inner_apply ℝ differentiableAt_fst differentiableAt_snd, fderiv_fst, fderiv_snd]
  rfl

private theorem d_linear {x : M} (hf : MDifferentiableAt M.model 𝓘(ℝ, Ambient m) f x)
    (A : Ambient m →L[ℝ] ℝ) (v : Tangent M x) :
    Geometry.d (A ∘ f) x v = A (differential f x v) := by
  unfold Geometry.d
  rw [mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr A.differentiableAt) hf, mfderiv_eq_fderiv,
    A.fderiv]
  rfl

private def pushField (f : M → Ambient m) (X : TangentField M) (x : M) :=
  differential f x (X x)

private theorem push_diff (hf : hypersurface f) (ho : IsOpen D) {x : M} (hx : x ∈ D)
    (hX : VectorFieldOn M D X) :
    MDifferentiableAt M.model 𝓘(ℝ, Ambient m) (pushField f X) x :=
  ((push_smooth hf.2.2.1 hX).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)

private theorem bracket_pair (hf : hypersurface f) (ho : IsOpen D) {x : M} (hx : x ∈ D)
    (hX : VectorFieldOn M D X) (hY : VectorFieldOn M D Y) (u : Ambient m) :
    ⟪u,differential f x (bracket X Y x)⟫_ℝ =
    ⟪u,differential (pushField f Y) x (X x)⟫_ℝ -
    ⟪u,differential (pushField f X) x (Y x)⟫_ℝ := by
  let A := innerSL ℝ u
  have hs : ScalarOn M D (A ∘ f) :=
    (A.contMDiff.comp hf.2.2.1).contMDiffOn
  have e (Z : TangentField M) : act Z (A ∘ f) = A ∘ pushField f Z := by
    funext z
    exact d_linear ((hf.2.2.1 z).mdifferentiableAt (by simp)) A _
  have h := act_commute ho hx hs hX hY
  rw [e Y,e X,e (bracket X Y),act,act,d_linear (push_diff hf ho hx hY),
    d_linear (push_diff hf ho hx hX)] at h
  exact h.symm

private theorem metric_derivative (hf : hypersurface f) (ho : IsOpen D) {x : M} (hx : x ∈ D)
    (hX : VectorFieldOn M D X) (hY : VectorFieldOn M D Y) (v : Tangent M x) :
    Geometry.d (fun y => (inducedMetric hf).g y (X y) (Y y)) x v =
    ⟪differential f x (X x),differential (pushField f Y) x v⟫_ℝ +
    ⟪differential f x (Y x),differential (pushField f X) x v⟫_ℝ := by
  rw [real_inner_comm (differential (pushField f X) x v)]
  exact pair_derivative (push_diff hf ho hx hX) (push_diff hf ho hx hY) v

private theorem koszul_push (hf : hypersurface f) (ho : IsOpen D) {x : M} (hx : x ∈ D)
    (hX : VectorFieldOn M D X) (hY : VectorFieldOn M D Y) (hZ : VectorFieldOn M D Z) :
    expression (inducedMetric hf) x X Y Z =
    ⟪differential f x (Z x),differential (pushField f Y) x (X x)⟫_ℝ := by
  unfold expression
  rw [metric_derivative hf ho hx hY hZ, metric_derivative hf ho hx hZ hX,
    metric_derivative hf ho hx hX hY]
  have e (v w : Tangent M x) : (inducedMetric hf).g x v w =
      ⟪differential f x v,differential f x w⟫_ℝ := rfl
  rw [e,e,e,bracket_pair hf ho hx hY hZ,bracket_pair hf ho hx hZ hX,
    bracket_pair hf ho hx hX hY]
  ring

theorem divergence_push (hf : hypersurface f) (hY : VectorFieldOn M univ Y) (x : M) :
    divergence (inducedMetric hf) Y x = areaRate f (pushField f Y) x (basis x) := by
  rw [areaRate_eq]
  unfold divergence traceMetric
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [(inducedMetric hf).symm, expression_coord]
  have h := koszul_push hf (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (extend_smooth x (basis x i)) (hY.mono (subset_univ _)) (extend_smooth x (basis x j))
  unfold coordField
  rw [h, extend_self, extend_self, real_inner_comm]
  rfl

private theorem integral_divergence (hm : Closed M) (hf : hypersurface f)
    (P : ChartPartition M) (hY : VectorFieldOn M univ Y) :
    sliceIntegral P f (divergence (inducedMetric hf) Y) = 0 := by
  letI := hm.1
  let g := inducedMetric hf
  let A : P202.ConnectionData.Field M.presentation :=
    ⟨field Y, fun x => (smooth_genome isOpen_univ Y).mp hY x (mem_univ x)⟩
  obtain ⟨F,hF,hzero⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless
    (metric g) (connection g) (isLeviCivita g) ((Support.Integration.boundary_eq M).trans hm.2)
    A isClosed_closure.isCompact
  have he : (F : M → ℝ) = divergence g Y := by
    funext x
    exact (hF x).trans (Support.Integration.divergenceComparison M g (metric g)
      (pairing_eq g) (connection g) A Y
      (fun z => pointDerivative_eq g isOpen_univ hY (mem_univ z)) x)
  change sliceIntegral P f (divergence g Y) = 0
  rw [← he, slice_eq hf P F]
  exact hzero

theorem tangentIntegral : TangentIntegral := by
  intro M m f hm hf P U hu ht
  choose Y hY using ht
  have e : pushField f Y = U := funext hY
  have hs : VectorFieldOn M univ Y := by
    apply smooth_of_metric (inducedMetric hf) isOpen_univ
    intro B _ _ Z hz
    change ScalarOn M B (fun x => ⟪differential f x (Z x),pushField f Y x⟫_ℝ)
    rw [e]
    exact pairing_smooth (push_smooth hf.2.2.1 hz) hu.contMDiffOn
  have he : divergence (inducedMetric hf) Y = fun x => areaRate f U x (basis x) := by
    funext x
    rw [divergence_push hf hs, e]
  rw [← he]
  exact integral_divergence hm hf P hs

theorem firstVariation : FirstVariation :=
  of_tangentIntegral tangentIntegral rateLinearity

end IndexGeometry.GEO12.HuiskenVariation
