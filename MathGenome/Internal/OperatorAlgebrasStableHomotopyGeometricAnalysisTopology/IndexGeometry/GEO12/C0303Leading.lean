import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport
import Mathlib.Analysis.Calculus.Deriv.Star
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Leading
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev
set_option maxHeartbeats 800000
variable {M : Manifold} {E : SmoothBundle M ℂ}
  {A : Data E} {r₀ : ℝ} (N : Normal A.g r₀)

def densityRatio (x y : M) : ℝ :=
  jac A N y ((N.e y).symm x) (frame_exists A.g y).choose

def weight (y x : M) : ℂ := ((Real.sqrt (densityRatio N x y))⁻¹ : ℝ)

variable (μ : Volume A.g)
include μ

theorem tubeOpen (y : M) : IsOpen {z | tube A N z y} :=
  (open_of_joint N (normalGeometry A μ N).joint).preimage
    (continuous_id.prodMk (continuous_const (y := y)))

theorem densityRatio_chart (a d x y : M) (h : tube A N x y)
    (hy : y ∈ (chart a).source) (hx : x ∈ (chart d).source) :
    ContDiffAt ℝ ∞ (fun q : X M × X M =>
      densityRatio N ((chart d).symm q.1) ((chart a).symm q.2)) (chart d x, chart a y) := by
  obtain ⟨b,hb,ho⟩ := chart_orthonormal_frame A.g a
  have G := normalGeometry A μ N
  apply (G.inverseSmooth a b hb ho d x y h hy hx).2.congr_of_eventuallyEq
  filter_upwards [(inverse_of_joint N G.joint a d b hb ho x y h hy hx).2] with q hq
  exact G.independent _ _ hq _ _ (frame_exists A.g _).choose_spec (ho _)

theorem weight_chart (a d x y : M) (h : tube A N x y)
    (hy : y ∈ (chart a).source) (hx : x ∈ (chart d).source) :
    ContDiffAt ℝ ∞ (fun q : X M × X M =>
      weight N ((chart a).symm q.2) ((chart d).symm q.1)) (chart d x, chart a y) := by
  have hp : 0 < densityRatio N ((chart d).symm (chart d x)) ((chart a).symm (chart a y)) := by
    rw [(chart a).left_inv hy,(chart d).left_inv hx]
    exact (normalGeometry A μ N).positive x y h _
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (((densityRatio_chart N μ a d x y h hy hx).sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne')

theorem weight_smooth (y : M) : ScalarOn M {x | tube A N x y} (weight N y) := by
  intro x h
  have hx := mem_extChartAt_source (I := M.model) x
  have hy := mem_extChartAt_source (I := M.model) y
  have hc : ContMDiffAt M.model 𝓘(ℝ, X M × X M) ∞
      (fun z => (chart x z,chart y y)) x :=
    (contMDiffAt_extChartAt (I := M.model) (x := x)).prodMk_space contMDiffAt_const
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_iff_contDiffAt.mpr
    (weight_chart N μ y x x y h hy hx)).comp x hc).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds hx] with z hz
  dsimp only [Function.comp_apply]
  rw [(chart x).left_inv hz,(chart y).left_inv hy]

def weighted (τ : Coeff E) : Coeff E := fun x y => weight N y x • τ x y

theorem weighted_smooth {τ : Coeff E} (ht : smoothCoeff A N τ) :
    smoothCoeff A N (weighted N τ) := by
  intro d a i j p hp
  have hw : ContDiffAt ℝ ∞ (fun q : X M × X M =>
      weight N ((chart a).symm q.2) ((chart d).symm q.1)) p := by
    rcases p with ⟨s,t⟩
    obtain ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,h⟩ := hp
    dsimp only at h
    rw [(chart d).left_inv hx.1.1,(chart a).left_inv hy.1.1] at h
    exact weight_chart N μ a d x y h hy.1.1 hx.1.1
  simpa only [entry,weighted,LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    using hw.contDiffWithinAt.mul (ht d a i j p hp)

theorem densityRatio_smooth (y : M) : ScalarOn M {x | tube A N x y} (fun x => densityRatio N x y) := by
  intro x h
  have hx := mem_extChartAt_source (I := M.model) x
  have hy := mem_extChartAt_source (I := M.model) y
  have hc : ContMDiffAt M.model 𝓘(ℝ, X M × X M) ∞
      (fun z => (chart x z,chart y y)) x :=
    (contMDiffAt_extChartAt (I := M.model) (x := x)).prodMk_space contMDiffAt_const
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_iff_contDiffAt.mpr
    (densityRatio_chart N μ y x x y h hy hx)).comp x hc).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds hx] with z hz
  dsimp only [Function.comp_apply]
  rw [(chart x).left_inv hz,(chart y).left_inv hy]

omit μ in
theorem radial_derivative {K : Type} [RCLike K] {f : M → K} {y : M} {v : X M}
    (hv : v ∈ (N.e y).source) (hf : MDifferentiableAt M.model 𝓘(ℝ,K) f (N.e y v)) :
    HasDerivAt (fun t : ℝ => f (N.e y (t • v)))
      (@id K (mfderiv M.model 𝓘(ℝ,K) f (N.e y v)
        (mfderiv 𝓘(ℝ,X M) M.model (N.e y) v v))) 1 := by
  have he := (normal_differentiable N y).mdifferentiableAt hv
  have hd := mdifferentiableAt_iff_differentiableAt.mp (hf.comp v he)
  have hs : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using! (hasDerivAt_id' (1 : ℝ)).smul_const v
  have ht := hd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hs (one_smul ℝ v).symm
  have e := mfderiv_comp v hf he
  change HasDerivAt _ (@id K (((mfderiv M.model 𝓘(ℝ,K) f (N.e y v)).comp
    (mfderiv 𝓘(ℝ,X M) M.model (N.e y) v)) v)) 1
  rw [← e,mfderiv_eq_fderiv]
  exact ht

omit μ in
theorem sqrt_inv_derivative {J : ℝ → ℝ} (hj : DifferentiableAt ℝ J 1) (hp : 0 < J 1) :
    HasDerivAt (fun t => ((Real.sqrt (J t))⁻¹ : ℝ))
      (-(deriv (fun t => Real.log (J t)) 1 / 2) * (Real.sqrt (J 1))⁻¹) 1 := by
  rw [(hj.hasDerivAt.log hp.ne').deriv]
  have hs := (Real.sqrt_pos.2 hp).ne'
  convert (hj.hasDerivAt.sqrt hp.ne').inv hs using 1
  rw [Real.sq_sqrt hp.le]
  field_simp

theorem weight_derivative {y : M} {v : X M} (hv : radius A.g y v < r₀) :
    let b := (frame_exists A.g y).choose
    let δ := deriv (fun t : ℝ => Real.log (jac A N y (t • v) b)) 1
    (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (weight N y) (N.e y v)
      (mfderiv 𝓘(ℝ,X M) M.model (N.e y) v v))) =
      -((δ / 2 : ℝ) : ℂ) * weight N y (N.e y v) := by
  let J := fun t : ℝ => jac A N y (t • v) (frame_exists A.g y).choose
  have hm := normal_mem N hv
  have ht := (tubeOpen N μ y).mem_nhds (normal_tube N hv)
  have he : J =ᶠ[𝓝 1] fun t : ℝ => densityRatio N (N.e y (t • v)) y := by
    have hc : ContinuousAt (fun t : ℝ => t • v) 1 := by fun_prop
    filter_upwards [hc ((N.e y).open_source.mem_nhds (by simpa using hm))] with t h
    unfold densityRatio
    rw [(N.e y).left_inv h]
  have hd := radial_derivative N hm
    (((densityRatio_smooth N μ y).contMDiffAt ht).mdifferentiableAt (by simp))
  have hp : 0 < J 1 := by simpa [J] using jac_pos N μ hm (frame_exists A.g y).choose
  have hw := (sqrt_inv_derivative (hd.congr_of_eventuallyEq he).differentiableAt hp).ofReal_comp
  have hf := radial_derivative N hm
    (((weight_smooth N μ y).contMDiffAt ht).mdifferentiableAt (by simp))
  have heq := hf.unique (hw.congr_of_eventuallyEq (by
    filter_upwards [he] with t h
    dsimp only [weight]
    rw [h]))
  rw [Complex.ofReal_mul,Complex.ofReal_neg,he.eq_of_nhds,one_smul] at heq
  exact heq

omit μ in
theorem radialVector_exp {y : M} {v : X M} (hv : radius A.g y v < r₀) :
    radialVector A N (normal_tube N hv) =
      mfderiv 𝓘(ℝ,X M) M.model (N.e y) v v := by
  unfold radialVector
  have aux (w : X M) (h : w = v) (e : N.e y w = N.e y v) :
      (e ▸ (show Tangent M (N.e y w) from mfderiv 𝓘(ℝ,X M) M.model (N.e y) w w) :
        Tangent M (N.e y v)) = mfderiv 𝓘(ℝ,X M) M.model (N.e y) v v := by
    subst w
    rfl
  exact aux _ ((N.e y).left_inv (normal_mem N hv)) _

theorem weighted_radial {y : M} {s : Field E}
    (hs : E.SectionOn {x | tube A N x y} s)
    {x : M} (hx : tube A N x y)
    (hp : covD A.D s x (radialVector A N hx) = 0) :
    radialOp A N y (fun z => weight N y z • s z) x = 0 := by
  suffices aux : ∀ v : X M, ∀ hv : radius A.g y v < r₀,
      covD A.D s (N.e y v) (radialVector A N (normal_tube N hv)) = 0 →
      radialOp A N y (fun z => weight N y z • s z) (N.e y v) = 0 by
    have e := (N.e y).right_inv hx.1
    have hh : ∀ h : tube A N (N.e y ((N.e y).symm x)) y,
        covD A.D s _ (radialVector A N h) = 0 →
        radialOp A N y (fun z => weight N y z • s z) (N.e y ((N.e y).symm x)) = 0 :=
      fun _ => aux _ hx.2
    rw [e] at hh
    exact hh hx hp
  intro v hv h
  have hm := normal_tube N hv
  unfold radialOp
  rw [dite_eq_left hm]
  dsimp only [radialFormula,covD]
  rw [A.D.leibniz _ (tubeOpen N μ y) _ _ (weight_smooth N μ y) hs _ hm]
  unfold covD at h
  rw [h,radialVector_exp N hv,weight_derivative N μ hv,(N.e y).left_inv (normal_mem N hv)]
  simp [mul_smul]

theorem weighted_bijective {τ : Coeff E} {x y : M} (h : tube A N x y)
    (ht : Function.Bijective (τ x y)) : Function.Bijective (weighted N τ x y) := by
  have hp : 0 < densityRatio N x y := (normalGeometry A μ N).positive x y h _
  have hn : weight N y x ≠ 0 := by
    unfold weight
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')
  exact (LinearEquiv.smulOfNeZero ℂ (E.fiber x) (weight N y x) hn).bijective.comp ht

theorem weighted_diag {τ : Coeff E} (y : M) (ht : τ y y = LinearMap.id) :
    weighted N τ y y = LinearMap.id := by
  have G := normalGeometry A μ N
  have hz : (N.e y).symm y = 0 := by
    simpa only [G.center y] using (N.e y).left_inv (zero_mem N y)
  simp [weighted,weight,densityRatio,hz,G.normalized y _ (frame_exists A.g y).choose_spec,ht]

omit μ in
theorem endpoints {y x : M} {c : ℝ → M} (h : c 0 = y) (k : c 1 = x)
    {s : Field E} (hs : parallelSection A.D c Geometry.unitInterval (fun t => s (c t))) :
    parallelTransport A.D c 0 1 (h.symm ▸ s y) (k.symm ▸ s x) := by
  subst y x
  exact ⟨fun t => s (c t), by rw [uIcc_of_le zero_le_one]; exact hs, rfl, rfl⟩

theorem leading_of_parallel {τ : Coeff E}
    (hi : ∀ y, τ y y = LinearMap.id)
    (hb : ∀ x y, tube A N x y → Function.Bijective (τ x y))
    (hp : ∀ y v, radius A.g y v < r₀ → ∀ w : E.fiber y,
      let c := fun t : ℝ => N.e y (t • v)
      parallelSection A.D c Geometry.unitInterval (fun t => τ (c t) y w)) :
    leading A N (weighted N τ) := by
  refine ⟨fun y => weighted_diag N μ y (hi y),?_⟩
  intro y v hv
  let c := fun t : ℝ => N.e y (t • v)
  have h : c 0 = y := by simp [c,(normalGeometry A μ N).center]
  have k : c 1 = N.e y v := by simp [c]
  refine ⟨h,k,LinearEquiv.ofBijective _ (hb _ _ (normal_tube N hv)),?_,?_⟩
  · intro w
    have he := endpoints (A := A) (s := fun x => τ x y w) h k (hp y v hv w)
    rw [hi,LinearMap.id_apply] at he
    exact he
  · intro b ho
    unfold weighted weight densityRatio
    rw [(N.e y).left_inv (normal_mem N hv),
      jac_independent N μ (normal_mem N hv) ho (frame_exists A.g y).choose_spec]
    simp only [Complex.ofReal_inv]
    rfl

theorem leading_of_family {τ : Coeff E}
    (hi : ∀ y, τ y y = LinearMap.id)
    (hb : ∀ x y, tube A N x y → Function.Bijective (τ x y))
    (ht : smoothCoeff A N τ)
    (hs : ∀ y (w : E.fiber y), E.SectionOn {x | tube A N x y} (fun x => τ x y w))
    (hp : ∀ y v, radius A.g y v < r₀ → ∀ w : E.fiber y,
      let c := fun t : ℝ => N.e y (t • v)
      parallelSection A.D c Geometry.unitInterval (fun t => τ (c t) y w))
    (hd : ∀ x y (h : tube A N x y) (w : E.fiber y),
      covD A.D (fun z => τ z y w) x (radialVector A N h) = 0) :
    ∃ c : Coeff E, leading A N c ∧ smoothCoeff A N c ∧
      ∀ x y, tube A N x y → Function.Bijective (c x y) ∧
        ∀ w : E.fiber y, radialOp A N y (fun z => c z y w) x = 0 :=
  ⟨weighted N τ, leading_of_parallel N μ hi hb hp, weighted_smooth N μ ht,
    fun x y h => ⟨weighted_bijective N μ h (hb x y h),
      fun w => weighted_radial N μ (hs y w) h (hd x y h w)⟩⟩

omit μ
section Columns
variable {M : Manifold} {E : SmoothBundle M ℂ} {U : Set M}
  (A : Data E) {f : M → ℂ} {u : Field E}
def frameVec (E : SmoothBundle M ℂ) (a : M) (i : Fin E.rank) : Field E :=
  fun x => (E.coord a x).symm (Pi.single i 1)

theorem frameVec_smooth (a : M) (i : Fin E.rank) :
    E.SectionOn (E.patch a) (frameVec E a i) := by
  intro b j
  rw [inter_comm]
  exact E.transition b a _ j

theorem frame_sum (a x : M) (v : E.fiber x) :
    ∑ i, E.coord a x v i • frameVec E a i x = v := by
  apply (E.coord a x).injective
  ext i
  simp [map_sum,frameVec, Finset.sum_apply,Pi.single_apply]

def pairRight (x : M) (w : E.fiber x) : Module.Dual ℂ (E.fiber x) where
  toFun v := A.h.h x v w
  map_add' v u := A.h.add x v u w
  map_smul' c v := A.h.linear x c v w

theorem section_scale (hf : ScalarOn M U f) (hu : E.SectionOn U u) :
    E.SectionOn U (fun z => f z • u z) := by
  intro a i
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := by fun_prop
  exact hm.contMDiff.comp_contMDiffOn ((hf.mono inter_subset_left).prodMk_space (hu a i))

theorem section_sum {v : Field E} (hu : E.SectionOn U u) (hv : E.SectionOn U v) :
    E.SectionOn U (fun z => u z + v z) := by
  intro a i
  simp only [map_add,Pi.add_apply]
  exact (hu a i).add (hv a i)

theorem section_finite {ι : Type} {V : Set M} (s : ι → Field E)
    (hs : ∀ i, E.SectionOn V (s i)) (J : Finset ι) :
    E.SectionOn V (fun z => ∑ i ∈ J, s i z) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro a i
    simp only [Finset.sum_empty,map_zero,Pi.zero_apply]
    exact contMDiffOn_const
  | @insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact section_sum (hs j) ih

variable {r₀ : ℝ} (N : Normal A.g r₀)

theorem coeff_column {c : Coeff E} (hc : smoothCoeff A N c) (a y : M)
    (i j : Fin E.rank) :
    ScalarOn M ({z | tube A N z y} ∩ patch E a)
      (fun z => E.coord a z (c z y (frameVec E y j y)) i) := by
  let W := {z | tube A N z y} ∩ patch E a
  let F := fun z : M => (chart a z,chart y y)
  have hF : ContMDiffOn M.model 𝓘(ℝ, X M × X M) ∞ F W := by
    apply ContMDiffOn.prodMk_space _ contMDiffOn_const
    intro z hz
    exact (contMDiffAt_extChartAt' (I := M.model) (x := a)
      (by simpa only [extChartAt_source] using hz.2.1)).contMDiffWithinAt
  have ht := (chart y).left_inv (mem_extChartAt_source y)
  have h := (contMDiffOn_iff_contDiffOn.mpr (hc a y i j)).comp hF (by
    intro z hz
    refine ⟨⟨z,⟨hz.2,trivial⟩,rfl⟩,⟨y,⟨⟨mem_extChartAt_source _,E.covers _⟩,trivial⟩,rfl⟩,?_⟩
    dsimp only [F]
    rw [(chart a).left_inv hz.2.1,ht]
    exact hz.1)
  apply h.congr
  intro z hz
  dsimp only [Function.comp_apply,F,entry,frameVec]
  rw [(chart a).left_inv hz.2.1,ht]

theorem coeff_section (vol : Volume A.g) {c : Coeff E} (hc : smoothCoeff A N c) (y : M) (w : E.fiber y) :
    E.SectionOn {z | tube A N z y} (fun z => c z y w) := by
  have localSec (a : M) :
      E.SectionOn ({z | tube A N z y} ∩ patch E a) (fun z => c z y w) := by
    let V := {z | tube A N z y} ∩ patch E a
    have hcol (j : Fin E.rank) :
        E.SectionOn V (fun z => c z y (frameVec E y j y)) := by
      let s := fun i : Fin E.rank => fun z =>
        E.coord a z (c z y (frameVec E y j y)) i • frameVec E a i z
      have h : ∀ i, E.SectionOn V (s i) := fun i =>
        section_scale (coeff_column A N hc a y i j)
          (fun b k => (frameVec_smooth a i b k).mono (fun _ hz => ⟨hz.1.2.2,hz.2⟩))
      have hh := section_finite s h Finset.univ
      simp only [s,frame_sum] at hh
      exact hh
    let s := fun j : Fin E.rank => fun z => E.coord y y w j • c z y (frameVec E y j y)
    have h : ∀ j, E.SectionOn V (s j) := fun j =>
      section_scale (f := fun _ => E.coord y y w j) contMDiffOn_const (hcol j)
    have hh := section_finite s h Finset.univ
    simp only [s, ← map_smul, ← map_sum,frame_sum] at hh
    exact hh
  intro b i x hx
  have h : patch E x ∈ 𝓝 x :=
    inter_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
      ((E.opened x).mem_nhds (E.covers x))
  exact ((localSec x b i).contMDiffAt
    (inter_mem (inter_mem ((tubeOpen N vol y).mem_nhds hx.1) h)
      ((E.opened b).mem_nhds hx.2))).contMDiffWithinAt
end Columns
section Parallel
variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
    {c : ℝ → M} {I : Set ℝ} {t : ℝ}
    {s u : ∀ r, E.fiber (c r)}

theorem smooth_pair_deriv (hc : ContMDiffOn 𝓘(ℝ,ℝ) M.model 1 c I)
    (ht : t ∈ I) (hi : UniqueDiffWithinAt ℝ I t)
    {S T : Field E} {U : Set M} (ho : IsOpen U) (hx : c t ∈ U) (hS : E.SectionOn U S)
    (hT : E.SectionOn U T) :
    HasDerivWithinAt (fun r => A.h.h (c r) (S (c r)) (T (c r)))
      (A.h.h (c t) (covD A.D S (c t) (velocity c I t)) (T (c t)) +
        A.h.h (c t) (S (c t)) (covD A.D T (c t) (velocity c I t))) I t := by
  let F := fun x => A.h.h x (S x) (T x)
  have hf : MDifferentiableAt M.model 𝓘(ℝ,ℂ) F (c t) :=
    ((A.h.smooth _ ho _ _ hS hT).contMDiffAt
      (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := (hc t ht).mdifferentiableWithinAt (by simp)
  have h := (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (hf.comp_mdifferentiableWithinAt t hd)).hasDerivWithinAt
  rw [← A.metric _ ho S T hS hT _ hx]
  have he := mfderiv_comp_mfderivWithin t hf hd hi.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  have hh : derivWithin (F ∘ c) I t =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) F (c t) (velocity c I t)) :=
    congrArg (fun D : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) ((F ∘ c) t) => @id ℂ (D (1:ℝ))) he
  rw [hh] at h
  exact h

def frozenSection (E : SmoothBundle M ℂ) (a : M) (v : E.fiber a) : Field E :=
  fun z => (E.coord a z).symm (E.coord a a v)

theorem frozen_smooth (a : M) (v : E.fiber a) :
    E.SectionOn (E.patch a) (frozenSection E a v) := by
  intro b i
  rw [inter_comm]
  exact E.transition b a _ _

theorem pair_expand_left (a x : M) (v w : E.fiber x) :
    A.h.h x v w = ∑ i, E.coord a x v i * A.h.h x (frameVec E a i x) w := by
  change pairRight A x w v = _
  conv_lhs => rw [← frame_sum a x v, map_sum]
  simp only [map_smul,smul_eq_mul]; rfl

theorem pair_moving_left (hs : parallelSection A.D c I s) (ht : t ∈ I)
    (hi : UniqueDiffWithinAt ℝ I t)
    (hu : ∀ i, DifferentiableWithinAt ℝ
      (fun r => A.h.h (c r) (frameVec E (c t) i (c r)) (u r)) I t)
    {q : ℂ} (hq : HasDerivWithinAt
      (fun r => A.h.h (c r) (frozenSection E (c t) (s t) (c r)) (u r)) q I t) :
    HasDerivWithinAt (fun r => A.h.h (c r) (s r) (u r))
      (q - A.h.h (c t) (covD A.D (frozenSection E (c t) (s t)) (c t) (velocity c I t))
        (u t)) I t := by
  let d := covD A.D (frozenSection E (c t) (s t)) (c t) (velocity c I t)
  let G := fun i r => A.h.h (c r) (frameVec E (c t) i (c r)) (u r)
  have h₁ (i : Fin E.rank) := hasDerivWithinAt_pi.mp (hs.2 t ht) i
  have h₂ : HasDerivWithinAt (fun r => ∑ i, E.coord (c t) (c t) (s t) i * G i r)
      (∑ i, E.coord (c t) (c t) (s t) i * derivWithin (G i) I t) I t :=
    HasDerivWithinAt.fun_sum fun i _ => (hu i).hasDerivWithinAt.const_mul _
  have eq : (∑ i, E.coord (c t) (c t) (s t) i * derivWithin (G i) I t) = q := by
    rw [← h₂.derivWithin hi]
    apply HasDerivWithinAt.derivWithin _ hi
    simp_rw [pair_expand_left A (c t) _ (frozenSection E _ _ _)] at hq
    simpa only [frozenSection,LinearEquiv.apply_symm_apply,G] using! hq
  have h₃ := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i _ => (h₁ i).mul (hu i).hasDerivWithinAt)
  rw [← eq, pair_expand_left A (c t) _ d]
  simp_rw [pair_expand_left A (c t) _ (s _)]
  simpa only [Pi.mul_apply,Function.comp_apply,Pi.neg_apply,neg_mul,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm,G,d,frozenSection] using! h₃


@[simp] theorem frozen_at (a : M) (v : E.fiber a) : frozenSection E a v a = v :=
  LinearEquiv.symm_apply_apply _ _

theorem parallel_smooth_pair (hs : parallelSection A.D c I s) (ht : t ∈ I)
    (hi : UniqueDiffWithinAt ℝ I t) {T : Field E} (hT : E.SectionOn (E.patch (c t)) T) :
    HasDerivWithinAt (fun r => A.h.h (c r) (s r) (T (c r)))
      (A.h.h (c t) (s t) (covD A.D T (c t) (velocity c I t))) I t := by
  have h := pair_moving_left A (u := fun r => T (c r)) hs ht hi
    (fun i => (smooth_pair_deriv A hs.1 ht hi (E.opened _) (E.covers _) (frameVec_smooth _ i) hT).differentiableWithinAt)
    (smooth_pair_deriv A hs.1 ht hi (E.opened _) (E.covers _) (frozen_smooth _ _) hT)
  simpa only [frozen_at,add_sub_cancel_left] using h

theorem smooth_parallel_pair (hu : parallelSection A.D c I u) (ht : t ∈ I)
    (hi : UniqueDiffWithinAt ℝ I t) {T : Field E} (hT : E.SectionOn (E.patch (c t)) T) :
    HasDerivWithinAt (fun r => A.h.h (c r) (T (c r)) (u r))
      (A.h.h (c t) (covD A.D T (c t) (velocity c I t)) (u t)) I t := by
  have h := (parallel_smooth_pair A hu ht hi hT).star
  simpa only [← A.h.hermitian] using! h

theorem parallel_pair_deriv (hs : parallelSection A.D c I s)
    (hu : parallelSection A.D c I u) (ht : t ∈ I) (hi : UniqueDiffWithinAt ℝ I t) :
    HasDerivWithinAt (fun r => A.h.h (c r) (s r) (u r)) 0 I t := by
  have h := pair_moving_left A hs ht hi
    (fun i => (smooth_parallel_pair A hu ht hi (frameVec_smooth _ i)).differentiableWithinAt)
    (smooth_parallel_pair A hu ht hi (frozen_smooth _ _))
  simpa only [sub_self] using h

theorem transport_pair {v w : E.fiber (c 0)} {v' w' : E.fiber (c 1)}
    (hv : parallelTransport A.D c 0 1 v v') (hw : parallelTransport A.D c 0 1 w w') :
    A.h.h (c 1) v' w' = A.h.h (c 0) v w := by
  obtain ⟨s,hs,rfl,rfl⟩ := hv
  obtain ⟨u,hu,rfl,rfl⟩ := hw
  rw [uIcc_of_le zero_le_one] at hs hu
  have h (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
    parallel_pair_deriv A hs hu hr (uniqueDiffOn_Icc zero_lt_one r hr)
  refine (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
    (f := fun r => A.h.h (c r) (s r) (u r)) (𝕜 := ℝ)
    (fun r hr => (h r hr).differentiableWithinAt) (fun r hr => ?_)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rw [(h r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
  ext
  simp

theorem parallel_covD {S : Field E} {U : Set M} (ho : IsOpen U)
    (hS : E.SectionOn U S) (hx : c t ∈ U)
    (hs : parallelSection A.D c I (fun r => S (c r))) (ht : t ∈ I)
    (hi : UniqueDiffWithinAt ℝ I t) :
    covD A.D S (c t) (velocity c I t) = 0 := by
  let v := covD A.D S (c t) (velocity c I t)
  have hT := frozen_smooth (E := E) (c t) v
  have h₁ := parallel_smooth_pair A hs ht hi hT
  have h₂ := smooth_pair_deriv A hs.1 ht hi (ho.inter (E.opened _)) ⟨hx,E.covers _⟩
    (S := S) (T := frozenSection E (c t) v)
    (fun a i => (hS a i).mono (fun _ h => ⟨h.1.1,h.2⟩))
    (fun a i => (hT a i).mono (fun _ h => ⟨h.1.2,h.2⟩))
  have hz := add_right_cancel (((h₂.derivWithin hi).symm.trans (h₁.derivWithin hi)).trans (zero_add _).symm)
  rw [frozen_at] at hz
  by_contra h
  have hp := A.h.positive _ _ h
  rw [show A.h.h (c t) v v = 0 from hz] at hp
  simp at hp
end Parallel

theorem family_bijective {τ : Coeff E} {y : M}
    (hi : τ y y = LinearMap.id)
    {c : ℝ → M} (hc : c 0 = y)
    (hp : ∀ w : E.fiber y, parallelSection A.D c Geometry.unitInterval
      (fun t => τ (c t) y w)) : Function.Bijective (τ (c 1) y) := by
  let e := (E.coord y y).trans (E.coord y (c 1)).symm
  let := (E.coord y y).symm.finiteDimensional
  let := (E.coord y (c 1)).symm.finiteDimensional
  suffices hi' : Function.Injective (τ (c 1) y) from
    ⟨hi',(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp hi'⟩
  apply (injective_iff_map_eq_zero _).2
  intro w hw
  have h : parallelTransport A.D c 0 1 (τ (c 0) y w) (τ (c 1) y w) :=
    ⟨_,by rw [uIcc_of_le zero_le_one]; exact hp w,rfl,rfl⟩
  have he := transport_pair A h h
  rw [hw,hc,hi,LinearMap.id_apply] at he
  have hz : A.h.h (c 1) 0 0 = 0 := map_zero (pairRight A (c 1) 0)
  by_contra hn
  have hpos := A.h.positive _ _ hn
  rw [← he,hz] at hpos
  simp at hpos

theorem velocity_one {y : M} {v : X M} (hv : radius A.g y v < r₀) :
    let c := fun t : ℝ => N.e y (t • v)
    ∀ h : tube A N (c 1) y, velocity c Geometry.unitInterval 1 = radialVector A N h := by
  intro c h
  let f := fun t : ℝ => t • v
  have hf : HasDerivAt f v 1 := by simpa using! (hasDerivAt_id' (1 : ℝ)).smul_const v
  have hi : UniqueDiffWithinAt ℝ Geometry.unitInterval 1 :=
    uniqueDiffOn_Icc zero_lt_one _ (right_mem_Icc.mpr zero_le_one)
  have hd := mfderiv_comp_mfderivWithin_of_eq
    ((normal_differentiable N y).mdifferentiableAt (normal_mem N hv))
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
      (hf.differentiableAt.differentiableWithinAt (s := Geometry.unitInterval)))
    hi.uniqueMDiffWithinAt (show f 1 = v from one_smul ℝ v)
  rw [mfderivWithin_eq_fderivWithin] at hd
  have hw : fderivWithin ℝ f Geometry.unitInterval 1 1 = v :=
    hf.hasDerivWithinAt.derivWithin hi
  have he : velocity c Geometry.unitInterval 1 =
      mfderiv 𝓘(ℝ,X M) M.model (N.e y) v (fderivWithin ℝ f Geometry.unitInterval 1 1) :=
    congrArg (fun L : TangentSpace 𝓘(ℝ,ℝ) (1:ℝ) →L[ℝ] TangentSpace M.model (c 1) =>
      @id (X M) (L (1:ℝ))) hd
  rw [he,hw]
  change (@id (X M) (mfderiv 𝓘(ℝ,X M) M.model (N.e y) v v)) = @id (X M) (radialVector A N h)
  have aux (u : X M) (hu : u = v) (hh : tube A N (N.e y u) y) :
      @id (X M) (mfderiv 𝓘(ℝ,X M) M.model (N.e y) v v) = @id (X M) (radialVector A N hh) := by
    subst u
    exact (radialVector_exp N hv).symm
  exact aux _ (one_smul ℝ v) h

/-- The remaining ODE problem, phrased in the original complex fibers. -/
def RadialTransport (τ : Coeff E) : Prop :=
  (∀ y, τ y y = LinearMap.id) ∧ smoothCoeff A N τ ∧
    ∀ y v, radius A.g y v < r₀ → ∀ w : E.fiber y,
      let c := fun t : ℝ => N.e y (t • v)
      parallelSection A.D c Geometry.unitInterval (fun t => τ (c t) y w)

include μ in
theorem leading_of_transport {τ : Coeff E} (ht : RadialTransport N τ) :
    ∃ c : Coeff E, leading A N c ∧ smoothCoeff A N c ∧
      ∀ x y, tube A N x y → Function.Bijective (c x y) ∧
        ∀ w : E.fiber y, radialOp A N y (fun z => c z y w) x = 0 := by
  obtain ⟨hi,hs,hp⟩ := ht
  have hsec := coeff_section A N μ hs
  have H (x y : M) (h : tube A N x y) :
      Function.Bijective (τ x y) ∧ ∀ w : E.fiber y,
        covD A.D (fun z => τ z y w) x (radialVector A N h) = 0 := by
    let v := (N.e y).symm x
    let c := fun t : ℝ => N.e y (t • v)
    have he : c 1 = x := by simpa [c,v] using (N.e y).right_inv h.1
    have hz : c 0 = y := by simp [c,(normalGeometry A μ N).center]
    have hh : ∀ h' : tube A N (c 1) y, Function.Bijective (τ (c 1) y) ∧
        ∀ w : E.fiber y, covD A.D (fun z => τ z y w) (c 1) (radialVector A N h') = 0 := by
      intro h'
      refine ⟨family_bijective (A := A) (hi y) hz (hp y v h.2),?_⟩
      intro w
      rw [← velocity_one N h.2 h']
      exact parallel_covD A (c := c) (tubeOpen N μ y) (hsec y w) h' (hp y v h.2 w)
        (right_mem_Icc.mpr zero_le_one) (unitUnique (right_mem_Icc.mpr zero_le_one))
    rw [he] at hh
    exact hh h
  exact leading_of_family N μ hi (fun x y h => (H x y h).1) hs hsec hp
    (fun x y h => (H x y h).2)

section LocalODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {n : ℕ}

abbrev MatrixEnd (n : ℕ) := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)

/-- Left multiplication on the space of complex-linear maps, restricted to
real scalars only for the parameter-dependent ODE. -/
def leftAction : MatrixEnd n →L[ℝ] MatrixEnd n →L[ℝ] MatrixEnd n := by
  exact (ContinuousLinearMap.restrictScalarsL ℂ (MatrixEnd n) (MatrixEnd n) ℝ ℝ).comp
    ((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).restrictScalars ℝ)

/-- The initial time can move in a uniform interval. Smoothness here is real
smoothness, while every solution operator is complex-linear. -/
theorem localPropagator (B : P × ℝ → MatrixEnd n)
    {D : Set (P × ℝ)} (ho : IsOpen D) (hB : ContDiffOn ℝ ∞ B D)
    {p : P} {t : ℝ} (h : (p,t) ∈ D) :
    ∃ (V : Set P) (T : Set ℝ) (U : ℝ × ℝ × P → MatrixEnd n),
      IsOpen V ∧ p ∈ V ∧ IsOpen T ∧ t ∈ T ∧ OrdConnected T ∧ V ×ˢ T ⊆ D ∧
      ContDiffOn ℝ ∞ U (T ×ˢ T ×ˢ V) ∧
      ∀ q ∈ V, ∀ s ∈ T, U (s,s,q) = ContinuousLinearMap.id ℂ _ ∧
        ∀ r ∈ T, ∀ w : Fin n → ℂ,
          HasDerivAt (fun z => U (z,s,q) w) (B (q,r) (U (r,s,q) w)) r := by
  let e : MatrixEnd n := ContinuousLinearMap.id ℂ _
  have hL : ContDiff ℝ ∞ (leftAction (n := n)) := by exact ContinuousLinearMap.contDiff _
  obtain ⟨J,W,hJ,hj,hord,hW,hw,Y,hY,hsol⟩ :=
    Geo0702.smoothLinearIVP_local (leftAction ∘ B) D ho
      (hL.comp_contDiffOn hB) h e
  let f := fun z : ℝ × P => ((z.1,e),z.2)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨S,V,hS,hs,hV,hv,hsub⟩ :=
    mem_nhds_prod_iff'.mp ((hW.preimage hf).mem_nhds (show (t,p) ∈ f ⁻¹' W from hw))
  let T := J ∩ S
  obtain ⟨a,b,hab,hsmall⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hJ.inter hS).mem_nhds (show t ∈ T from ⟨hj,hs⟩))
  have hm (s) (hs : s ∈ Ioo a b) (q) (hq : q ∈ V) : ((s,e),q) ∈ W :=
    hsub (show (s,q) ∈ S ×ˢ V from ⟨(hsmall hs).2,hq⟩)
  refine ⟨V,Ioo a b,fun z => Y (z.1,f z.2),hV,hv,isOpen_Ioo,hab,ordConnected_Ioo,?_,?_,?_⟩
  · rintro ⟨q,r⟩ ⟨hq,hr⟩
    exact (hsol _ (hm t hab q hq)).2.2 r (hsmall hr).1 |>.1
  · have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ × P => (z.1,f z.2)) := by unfold f; fun_prop
    exact hY.comp hg.contDiffOn (fun z hz => ⟨(hsmall hz.1).1,hm _ hz.2.1 _ hz.2.2⟩)
  intro q hq s hs
  have hy := hsol _ (hm s hs q hq)
  refine ⟨hy.2.1,fun r hr w => ?_⟩
  let ev := (ContinuousLinearMap.apply ℂ (Fin n → ℂ) w).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt r (hy.2.2 r (hsmall hr).1).2

end LocalODE

section LocalConnection
variable (D : E.Connection) {U : Set M} {x : M}

theorem covD_finite (ho : IsOpen U) (hx : x ∈ U) (v : Tangent M x)
    {ι : Type} (s : ι → Field E) (hs : ∀ i, E.SectionOn U (s i)) (J : Finset ι) :
    covD D (fun z => ∑ i ∈ J, s i z) x v = ∑ i ∈ J, covD D (s i) x v := by
  induction J using Finset.induction_on with
  | empty =>
    let z : Field E := fun _ => 0
    have hz : E.SectionOn U z := by
      intro a i
      simp only [z,map_zero,Pi.zero_apply]
      exact contMDiffOn_const
    have h := D.add U ho z z hz hz x hx
    have he : (fun y => z y + z y) = z := by funext y; simp [z]
    rw [he] at h
    have hh : covD D z x v = covD D z x v + covD D z x v :=
      congrArg (fun L : Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ (E.fiber x) => @id (E.fiber x) (L v)) h
    simp only [Finset.sum_empty]
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    unfold covD
    rw [D.add U ho _ _ (hs i) (section_finite s hs J) x hx]
    rfl

def connMatrix (a x : M) (v : Tangent M x) : MatrixEnd E.rank :=
  ∑ j : Fin E.rank, (ContinuousLinearMap.proj j : (Fin E.rank → ℂ) →L[ℂ] ℂ).smulRight
    (E.coord a x (covD D (frameVec E a j) x v))

theorem connMatrix_apply (a x : M) (v : Tangent M x) (w : Fin E.rank → ℂ) :
    connMatrix D a x v w =
      ∑ j, w j • E.coord a x (covD D (frameVec E a j) x v) := by
  simp [connMatrix]

/-- Leibniz expansion in an arbitrary local frame. -/
theorem coord_covD (ho : IsOpen U) (hx : x ∈ U) {S : Field E} (hs : E.SectionOn U S)
    (b : M) (hb : x ∈ E.patch b) (v : Tangent M x) (i : Fin E.rank) :
    E.coord b x (covD D S x v) i =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun y => E.coord b y (S y) i) x v) +
      connMatrix D b x v (E.coord b x (S x)) i := by
  let W := U ∩ E.patch b
  let F := fun j y => E.coord b y (S y) j
  let T := fun j y => F j y • frameVec E b j y
  have hf (j) : ScalarOn M W (F j) := hs b j
  have hu (j) : E.SectionOn W (frameVec E b j) := fun a k =>
    (frameVec_smooth b j a k).mono (fun _ h => ⟨h.1.2,h.2⟩)
  have he : S = (fun y => ∑ j, T j y) := funext fun y => (frame_sum b y (S y)).symm
  have hw := ho.inter (E.opened b)
  have hx' : x ∈ W := ⟨hx,hb⟩
  conv_lhs => rw [he,covD_finite D hw hx' v T (fun j => section_scale (hf j) (hu j))]
  have hterm (j) : covD D (T j) x v =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (F j) x v) • frameVec E b j x +
      F j x • covD D (frameVec E b j) x v :=
    D.leibniz W hw _ _ (hf j) (hu j) _ hx' v
  simp only [hterm,Finset.sum_add_distrib,map_add,map_sum,map_smul,Pi.add_apply,connMatrix_apply]
  congr 1
  simp [frameVec,Finset.sum_apply,Pi.single_apply,F]

variable {c : ℝ → M} {t : ℝ}

def speedAt (c : ℝ → M) (t : ℝ) : Tangent M (c t) :=
  mfderiv 𝓘(ℝ,ℝ) M.model c t (1 : ℝ)

theorem scalar_along {f : M → ℂ} (ho : IsOpen U) (hx : c t ∈ U) (hf : ScalarOn M U f)
    (hc : MDifferentiableAt 𝓘(ℝ,ℝ) M.model c t) :
    HasDerivAt (fun r => f (c r)) (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f (c t) (speedAt c t))) t := by
  have ha := (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := (mdifferentiableAt_iff_differentiableAt.mp (ha.comp t hc)).hasDerivAt
  have he := mfderiv_comp t ha hc
  rw [mfderiv_eq_fderiv] at he
  have hh : deriv (f ∘ c) t =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f (c t) (speedAt c t)) :=
    congrArg (fun L : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) ((f ∘ c) t) =>
      @id ℂ (L (1:ℝ))) he
  rw [hh] at h
  exact h

theorem conn_frozen (a : M) (ha : x ∈ E.patch a) (v : Tangent M x) (w : Fin E.rank → ℂ) :
    E.coord a x (covD D (fun y => (E.coord a y).symm w) x v) = connMatrix D a x v w := by
  have hs : E.SectionOn (E.patch a) (fun y => (E.coord a y).symm w) := by
    intro b i
    rw [inter_comm]
    exact E.transition b a _ _
  ext i
  rw [coord_covD D (E.opened a) ha hs a ha v i]
  have he : (fun y => E.coord a y ((E.coord a y).symm w) i) = fun _ => w i := by funext y; simp
  rw [he,mfderiv_const]
  simp
  rfl

def inFrame (E : SmoothBundle M ℂ) (a b x : M) :=
  (E.coord a x).symm.trans (E.coord b x)

theorem inFrame_sum (a b x : M) (w : Fin E.rank → ℂ) (i : Fin E.rank) :
    inFrame E a b x w i = ∑ j, w j * E.coord b x (frameVec E a j x) i := by
  have h := congrArg (E.coord b x) (frame_sum a x ((E.coord a x).symm w))
  simpa only [map_sum,LinearEquiv.apply_symm_apply,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using! (congrFun h i).symm

/-- The connection ODE is unchanged by a smooth change of frame. Separate the frozen part of the vector from the increment that vanishes at the base time. -/
theorem change_ode (a b : M) (ha : c t ∈ E.patch a) (hb : c t ∈ E.patch b)
    (hc : MDifferentiableAt 𝓘(ℝ,ℝ) M.model c t)
    (w : ℝ → Fin E.rank → ℂ)
    (hw : HasDerivAt w (-(connMatrix D a (c t) (speedAt c t) (w t))) t) :
    HasDerivAt (fun r => inFrame E a b (c r) (w r))
      (-(connMatrix D b (c t) (speedAt c t) (inFrame E a b (c t) (w t)))) t := by
  let S : Field E := fun y => (E.coord a y).symm (w t)
  have hs : E.SectionOn (E.patch a) S := by
    intro d i
    rw [inter_comm]
    exact E.transition d a _ _
  apply hasDerivAt_pi.mpr
  intro i
  let v := speedAt c t
  let d := -(connMatrix D a (c t) v (w t))
  have h₁ : HasDerivAt (fun r => inFrame E a b (c r) (w t) i)
      (E.coord b (c t) (covD D S (c t) v) i -
        connMatrix D b (c t) v (E.coord b (c t) (S (c t))) i) t := by
    rw [coord_covD D (E.opened a) ha hs b hb,add_sub_cancel_right]
    exact scalar_along ((E.opened a).inter (E.opened b)) ⟨ha,hb⟩ (hs b i) hc
  have h₂ : HasDerivAt (fun r => inFrame E a b (c r) (w r - w t) i)
      (inFrame E a b (c t) d i) t := by
    simp_rw [inFrame_sum]
    apply HasDerivAt.fun_sum
    intro j _
    have H := ((hasDerivAt_pi.mp hw j).sub_const (w t j)).mul
      (scalar_along ((E.opened a).inter (E.opened b)) ⟨ha,hb⟩ (frameVec_smooth a j b i) hc)
    simpa only [Pi.sub_apply,sub_self,zero_mul,add_zero] using! H
  have he : inFrame E a b (c t) d = -E.coord b (c t) (covD D S (c t) v) := by
    unfold d
    rw [← conn_frozen D a ha v (w t),map_neg]
    simp [inFrame,S]
  rw [he] at h₂
  have H := h₂.add h₁
  simp only [Pi.neg_apply,neg_add_eq_sub,sub_right_comm] at H
  convert H using 1
  · funext r
    simp [map_sub]
  · simp [inFrame,S]
    abel

def FlatAt (c : ℝ → M) (s : ∀ r, E.fiber (c r)) (t : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ,ℝ) M.model c t ∧
  ∀ b, c t ∈ E.patch b → HasDerivAt (fun r => E.coord b (c r) (s r))
    (-(connMatrix D b (c t) (speedAt c t) (E.coord b (c t) (s t)))) t

theorem flat_in_frame (a : M) (ha : c t ∈ E.patch a)
    (hc : MDifferentiableAt 𝓘(ℝ,ℝ) M.model c t)
    (w : ℝ → Fin E.rank → ℂ)
    (hw : HasDerivAt w (-(connMatrix D a (c t) (speedAt c t) (w t))) t) :
    FlatAt D c (fun r => (E.coord a (c r)).symm (w r)) t := by
  exact ⟨hc,fun b hb => change_ode D a b ha hb hc w hw⟩

local notation "J" => Geometry.unitInterval

theorem flat_parallel {s : ∀ r, E.fiber (c r)}
    (hc : ContMDiffOn 𝓘(ℝ,ℝ) M.model 1 c J)
    (h : ∀ t ∈ J, FlatAt D c s t) : parallelSection D c J s := by
  refine ⟨hc,fun r hr => ?_⟩
  dsimp only
  unfold velocity
  rw [mfderivWithin_eq_mfderiv (unitUnique hr).uniqueMDiffWithinAt (h r hr).1,
    conn_frozen D _ (E.covers _)]
  exact ((h r hr).2 _ (E.covers _)).hasDerivWithinAt

/-- Rescale time, including the constant reparametrization. -/
theorem flat_scale {s : ∀ r, E.fiber (c r)} {a : ℝ}
    (h : FlatAt D c s (a*t)) :
    FlatAt D (fun r => c (a*r)) (fun r => s (a*r)) t := by
  let f := fun r : ℝ => a*r
  have hf : HasDerivAt f a t := by simpa [f] using (hasDerivAt_id' t).const_mul a
  have hd := mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt
  have he := mfderiv_comp t h.1 hd
  rw [mfderiv_eq_fderiv] at he
  have hv : speedAt (c ∘ f) t = a • speedAt c (a*t) := by
    have e : speedAt (c ∘ f) t = mfderiv 𝓘(ℝ,ℝ) M.model c (a*t) (deriv f t) :=
      congrArg (fun L : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ] TangentSpace M.model ((c ∘ f) t) =>
        @id (X M) (L (1:ℝ))) he
    rw [e]
    have hder : deriv f t = a := hf.deriv
    exact (congrArg (fun z : ℝ => mfderiv 𝓘(ℝ,ℝ) M.model c (a*t) z) (hder.trans (mul_one a).symm)).trans
      (map_smul (mfderiv 𝓘(ℝ,ℝ) M.model c (a*t)) a (1 : ℝ))
  refine ⟨h.1.comp t hd,fun b hb => ?_⟩
  have hm (w : Fin E.rank → ℂ) :
      connMatrix D b (c (a*t)) (speedAt (c ∘ f) t) w =
      a • connMatrix D b (c (a*t)) (speedAt c (a*t)) w := by
    rw [hv,connMatrix_apply,connMatrix_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have ht : covD D (frameVec E b i) (c (a*t)) (a • speedAt c (a*t)) =
        (a : ℂ) • covD D (frameVec E b i) (c (a*t)) (speedAt c (a*t)) := by
      unfold covD
      rw [map_smul]
      rfl
    rw [ht,map_smul,smul_comm,Complex.coe_smul]
  erw [hm,← smul_neg]
  exact (h.2 b hb).scomp t hf

end LocalConnection

section Parameter
open TensorCalculus
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (D : E.Connection) (C : P → ℝ → M)

def PathRegular (p : P × ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ,P × ℝ) M.model ∞ (Function.uncurry C) p

theorem regular_time {p : P} {t : ℝ} (h : PathRegular C (p,t)) :
    ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ (C p) t := by
  have h' : ContDiffAt ℝ ∞ (fun s : ℝ => (p,s)) t := by fun_prop
  exact ContMDiffAt.comp (f := fun s : ℝ => (p,s)) (g := Function.uncurry C) t h (contMDiffAt_iff_contDiffAt.mpr h')

theorem chart_speed (a : M) {p : P × ℝ} (h : PathRegular C p)
    (ha : C p.1 p.2 ∈ (chart a).source) :
    components a (C p.1 p.2) (speedAt (C p.1) p.2) =
      fderiv ℝ (fun q : P × ℝ => chart a (C q.1 q.2)) p (0,1) := by
  let F := fun q : P × ℝ => chart a (C q.1 q.2)
  have hg := contMDiffAt_extChartAt' (I := M.model) (x := a) (n := ∞)
    (x' := C p.1 p.2) (by simpa only [extChartAt_source] using ha)
  have hf : ContDiffAt ℝ ∞ F p := contMDiffAt_iff_contDiffAt.mp (hg.comp p h)
  have h₁ : HasDerivAt (fun t : ℝ => (p.1,t)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2 h₁
  have he := mfderiv_comp p.2 (hg.mdifferentiableAt (by simp))
    ((regular_time C h).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  have he' : deriv (chart a ∘ C p.1) p.2 = components a (C p.1 p.2) (speedAt (C p.1) p.2) :=
    congrArg (fun L : TangentSpace 𝓘(ℝ,ℝ) p.2 →L[ℝ] TangentSpace 𝓘(ℝ,X M) (F p) =>
      @id (X M) (L (1:ℝ))) he
  exact he'.symm.trans hd.deriv

theorem smooth_speed (a : M) {p : P × ℝ} (h : ∀ᶠ q in 𝓝 p, PathRegular C q)
    (ha : C p.1 p.2 ∈ (chart a).source) :
    ContDiffAt ℝ ∞ (fun q : P × ℝ =>
      components a (C q.1 q.2) (speedAt (C q.1) q.2)) p := by
  have hc : ContMDiffAt 𝓘(ℝ,P × ℝ) M.model ∞ (Function.uncurry C) p := h.self_of_nhds
  have hg := contMDiffAt_extChartAt' (I := M.model) (x := a) (n := ∞)
    (x' := C p.1 p.2) (by simpa only [extChartAt_source] using ha)
  have hf := contMDiffAt_iff_contDiffAt.mp (hg.comp p hc)
  apply ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0:P),(1:ℝ))))).congr_of_eventuallyEq
  filter_upwards [h,hc.continuousAt ((isOpen_extChartAt_source a).mem_nhds ha)] with q hq hx
  exact chart_speed C a hq hx

theorem coord_expand (a : M) {x : M} (hx : x ∈ (chart a).source) (S : Field E) (v : Tangent M x) :
    E.coord a x (covD D S x v) =
      ∑ i, components a x v i • E.coord a x (covD D S x (coordField a i x)) := by
  let L : Tangent M x →ₗ[ℝ] (Fin E.rank → ℂ) :=
    { toFun := fun u => E.coord a x (covD D S x u)
      map_add' := by
        intro u w
        have he : covD D S x (u+w) = covD D S x u + covD D S x w := map_add (D.D S x) u w
        rw [he,map_add]
      map_smul' := by
        intro r u
        have he : covD D S x (r • u) = (r : ℂ) • covD D S x u := map_smul (D.D S x) r u
        rw [he,map_smul,Complex.coe_smul]
        rfl }
  have h := congrArg L (coframe_span hx v)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

theorem smooth_conn_column (a : M) {p : P × ℝ} (h : ∀ᶠ q in 𝓝 p, PathRegular C q)
    (ha : C p.1 p.2 ∈ patch E a) (j : Fin E.rank) :
    ContDiffAt ℝ ∞ (fun q : P × ℝ => E.coord a (C q.1 q.2)
      (covD D (frameVec E a j) (C q.1 q.2) (speedAt (C q.1) q.2))) p := by
  have hc : ContMDiffAt 𝓘(ℝ,P × ℝ) M.model ∞ (Function.uncurry C) p := h.self_of_nhds
  have hs := smooth_speed C a h ha.1
  let W := patch E a
  have ho : IsOpen W := (isOpen_extChartAt_source a).inter (E.opened a)
  have hu (i) : E.SectionOn W (fun x => covD D (frameVec E a j) x (coordField a i x)) :=
    D.smooth W ho _ _ (fun b k => (frameVec_smooth a j b k).mono
      (fun _ hx => ⟨hx.1.2,hx.2⟩)) ((Transport.Native.extend_smooth a (basis a i)).mono inter_subset_left)
  have hh (i) : ContDiffAt ℝ ∞ (fun q : P × ℝ =>
      E.coord a (C q.1 q.2) (covD D (frameVec E a j) (C q.1 q.2) (coordField a i (C q.1 q.2)))) p :=
    contDiffAt_pi.mpr fun k => contMDiffAt_iff_contDiffAt.mp
      (((hu i a k).contMDiffAt ((ho.inter (E.opened a)).mem_nhds ⟨ha,ha.2⟩)).comp p hc)
  apply (ContDiffAt.sum (s := Finset.univ) (fun i _ => (contDiffAt_pi.mp hs i).smul (hh i))).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt (ho.mem_nhds ha)] with q hq
  exact coord_expand D a hq.1 _ _

def odeMatrix (a : M) (q : P × ℝ) :=
  -(connMatrix D a (C q.1 q.2) (speedAt (C q.1) q.2))

theorem smooth_odeMatrix (a : M) {p : P × ℝ} (h : ∀ᶠ q in 𝓝 p, PathRegular C q)
    (ha : C p.1 p.2 ∈ patch E a) : ContDiffAt ℝ ∞ (odeMatrix D C a) p := by
  unfold odeMatrix connMatrix
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro j _
  let L := (ContinuousLinearMap.smulRightL ℂ (Fin E.rank → ℂ) (Fin E.rank → ℂ)
    (ContinuousLinearMap.proj j)).restrictScalars ℝ
  exact L.contDiff.contDiffAt.comp p (smooth_conn_column D C a h ha j)

def SmoothValue (p : P) (t : ℝ) (w : ∀ q, E.fiber (C q t)) : Prop :=
  ∀ b, C p t ∈ E.patch b → ContDiffAt ℝ ∞ (fun q => E.coord b (C q t) (w q)) p

theorem regular_param (t : ℝ) {p : P} (h : PathRegular C (p,t)) :
    ContMDiffAt 𝓘(ℝ,P) M.model ∞ (fun q => C q t) p := by
  have hf : ContDiffAt ℝ ∞ (fun q : P => (q,t)) p := by fun_prop
  exact ContMDiffAt.comp (f := fun q => (q,t)) (g := Function.uncurry C) p h
    (contMDiffAt_iff_contDiffAt.mpr hf)

theorem smooth_inFrame {p : P} {t : ℝ} (h : PathRegular C (p,t)) (a : M)
    (ha : C p t ∈ E.patch a) {w : P → Fin E.rank → ℂ} (hw : ContDiffAt ℝ ∞ w p) :
    SmoothValue (E := E) C p t (fun q => (E.coord a (C q t)).symm (w q)) := by
  intro b hb
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ ∞ (fun q => inFrame E a b (C q t) (w q) i) p
  simp_rw [inFrame_sum]
  apply ContDiffAt.sum
  intro j _
  apply (contDiffAt_pi.mp hw j).mul
  exact contMDiffAt_iff_contDiffAt.mp (((frameVec_smooth (E := E) a j b i).contMDiffAt
    (((E.opened a).inter (E.opened b)).mem_nhds ⟨ha,hb⟩)).comp p (regular_param C t h))

theorem eval_smooth {n : ℕ} {p : P} {L : P → MatrixEnd n} {w : P → Fin n → ℂ}
    (hL : ContDiffAt ℝ ∞ L p) (hw : ContDiffAt ℝ ∞ w p) :
    ContDiffAt ℝ ∞ (fun q => L q (w q)) p := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ (Fin n → ℂ) (Fin n → ℂ) ℝ ℝ
  exact (R.contDiff.contDiffAt.comp p hL).clm_apply hw

abbrev FamilyMap (E : SmoothBundle M ℂ) (C : P → ℝ → M) (s : ℝ) :=
  ∀ q r, E.fiber (C q s) →ₗ[ℂ] E.fiber (C q r)

def Step (p : P) (T : Set ℝ) : Prop :=
  ∀ s ∈ T, ∃ F : FamilyMap E C s,
    (∀ᶠ q in 𝓝 p, F q s = LinearMap.id ∧
      ∀ r ∈ T, ∀ w : E.fiber (C q s), FlatAt D (C q) (fun z => F q z w) r) ∧
    ∀ r ∈ T, ∀ w : ∀ q, E.fiber (C q s), SmoothValue C p s w →
      SmoothValue C p r (fun q => F q r (w q))

/-- Solve in one frame on a rectangle around the given parameter and time. The frame-change formula gives the equation in all overlapping frames. -/
theorem local_step {p : P} {t : ℝ} (h : ∀ᶠ z in 𝓝 (p,t), PathRegular C z) :
    ∃ T, IsOpen T ∧ t ∈ T ∧ Step D C p T := by
  let a := C p t
  have hc : ContMDiffAt 𝓘(ℝ,P × ℝ) M.model ∞ (Function.uncurry C) (p,t) := h.self_of_nhds
  have ha : patch E a ∈ 𝓝 a := ((isOpen_extChartAt_source a).inter (E.opened a)).mem_nhds
    ⟨mem_extChartAt_source _,E.covers _⟩
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (inter_mem h (hc.continuousAt ha))
  have hreg (z) (hz : z ∈ U) : PathRegular C z ∧ C z.1 z.2 ∈ patch E a := hU hz
  have hs : ContDiffOn ℝ ∞ (odeMatrix D C a) U := by
    intro z hz
    exact (smooth_odeMatrix D C a (Filter.mem_of_superset (ho.mem_nhds hz)
      (fun y hy => (hreg y hy).1)) (hreg z hz).2).contDiffWithinAt
  obtain ⟨V,T,L,hV,hp,hT,ht,_,hsub,hL,hsol⟩ := localPropagator _ ho hs hu
  have good (q) (hq : q ∈ V) (r) (hr : r ∈ T) :
      PathRegular C (q,r) ∧ C q r ∈ patch E a := hreg _ (hsub ⟨hq,hr⟩)
  refine ⟨T,hT,ht,fun s hs => ?_⟩
  let F : FamilyMap E C s := fun q r =>
    (E.coord a (C q r)).symm.toLinearMap.comp
      ((L (r,s,q)).toLinearMap.comp (E.coord a (C q s)).toLinearMap)
  refine ⟨F,?_,?_⟩
  · filter_upwards [hV.mem_nhds hp] with q hq
    refine ⟨?_,fun r hr w => ?_⟩
    · ext w
      simp [F,(hsol q hq s hs).1]
    have hq' := good q hq r hr
    exact flat_in_frame D a hq'.2.2 ((regular_time C hq'.1).mdifferentiableAt (by simp))
      (fun u => L (u,s,q) (E.coord a (C q s) w)) ((hsol q hq s hs).2 r hr _)
  · intro r hr w hw
    have hl : ContDiffAt ℝ ∞ (fun q => L (r,s,q)) p :=
      (hL.contDiffAt ((hT.prod (hT.prod hV)).mem_nhds ⟨hr,hs,hp⟩)).comp p
        (f := fun q => (r,s,q)) (by fun_prop)
    exact smooth_inFrame C (good p hp r hr).1 a (good p hp r hr).2.2
      (eval_smooth hl (hw a (good p hp s hs).2.2))

theorem flat_join {c : ℝ → M} {f g u : ∀ r, E.fiber (c r)} {s t : ℝ}
    (hl : ∀ r ≤ s, u r = f r) (hr : ∀ r ≥ s, u r = g r)
    (hf : t ≤ s → FlatAt D c f t) (hg : s ≤ t → FlatAt D c g t) :
    FlatAt D c u t := by
  rcases lt_trichotomy t s with h|h|h
  · refine ⟨(hf h.le).1,fun b hb => ?_⟩
    rw [hl t h.le]
    apply ((hf h.le).2 b hb).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with r hr'
    rw [hl r (le_of_lt hr')]
  · subst t
    refine ⟨(hf le_rfl).1,fun b hb => ?_⟩
    apply HasDerivWithinAt.hasDerivAt (s := Iic s ∪ Ici s)
    · apply HasDerivWithinAt.union
      · rw [hl s le_rfl]
        exact ((hf le_rfl).2 b hb).hasDerivWithinAt.congr_of_mem
          (fun r h => congrArg _ (hl r h)) (mem_Iic.mpr le_rfl)
      · rw [hr s le_rfl]
        exact ((hg le_rfl).2 b hb).hasDerivWithinAt.congr_of_mem
          (fun r h => congrArg _ (hr r h)) (mem_Ici.mpr le_rfl)
    · rw [Iic_union_Ici]; exact univ_mem
  · refine ⟨(hg h.le).1,fun b hb => ?_⟩
    rw [hr t h.le]
    apply ((hg h.le).2 b hb).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with r hr'
    rw [hr r (le_of_lt hr')]

def Reach (p : P) (t : ℝ) : Prop :=
  ∃ F : FamilyMap E C 0,
    (∀ᶠ q in 𝓝 p, F q 0 = LinearMap.id ∧
      ∀ r ∈ Icc 0 t, ∀ w : E.fiber (C q 0), FlatAt D (C q) (fun z => F q z w) r) ∧
    ∀ w : ∀ q, E.fiber (C q 0), SmoothValue C p 0 w →
      SmoothValue C p t (fun q => F q t (w q))

theorem reach_extend {p : P} {s t : ℝ} {T : Set ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hT : Icc s t ⊆ T) (step : Step D C p T) (h : Reach D C p s) :
    Reach D C p t := by
  obtain ⟨F,hF,hF'⟩ := h
  obtain ⟨G,hG,hG'⟩ := step s (hT (left_mem_Icc.mpr hst))
  let H : FamilyMap E C 0 := fun q r => if r ≤ s then F q r else (G q r).comp (F q s)
  refine ⟨H,?_,?_⟩
  · filter_upwards [hF,hG] with q hq hq'
    refine ⟨by simp [H,hs,hq.1],fun r hr w => ?_⟩
    apply flat_join D (s := s) (f := fun z => F q z w) (g := fun z => G q z (F q s w))
    · intro z hz
      simp [H,hz]
    · intro z hz
      rcases hz.eq_or_lt with rfl | hz
      · simp [H,hq'.1]
      simp [H,not_le.mpr hz]
    · exact fun h => hq.2 r ⟨hr.1,h⟩ w
    · exact fun h => hq'.2 r (hT ⟨h,hr.2⟩) _
  intro w hw
  rcases hst.eq_or_lt with rfl | hlt
  · simpa only [H,ite_true,le_refl] using hF' w hw
  simpa only [H,not_le.mpr hlt,ite_false,LinearMap.comp_apply] using
    hG' t (hT (right_mem_Icc.mpr hst)) _ (hF' w hw)

local notation "J" => Geometry.unitInterval

/-- A finite partition subordinate to the time neighborhoods gives transport for the whole segment, smooth in a neighborhood of the selected parameter. -/
theorem reach_one (p : P) (hc : ∀ t ∈ J, ∀ᶠ z in 𝓝 (p,t), PathRegular C z) :
    Reach D C p 1 := by
  choose T ho ht hs using fun i : J => local_step D C (hc i i.property)
  let V := fun i : J => (Subtype.val : J → ℝ) ⁻¹' T i
  obtain ⟨u,h0,hm,⟨m,hend⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    zero_le_one (c := V) (fun i => (ho i).preimage continuous_subtype_val)
      (fun i _ => mem_iUnion.mpr ⟨i,ht i⟩)
  have aux (n : ℕ) : Reach D C p (u n) := by
    induction n with
    | zero =>
      rw [h0]
      let i : J := ⟨0,left_mem_Icc.mpr zero_le_one⟩
      obtain ⟨F,hF,hF'⟩ := hs i 0 (ht i)
      refine ⟨F,?_,hF' 0 (ht i)⟩
      filter_upwards [hF] with q hq
      refine ⟨hq.1,fun r hr => hq.2 _ ?_⟩
      rw [le_antisymm hr.2 hr.1]
      exact ht i
    | succ n ih =>
      obtain ⟨i,hi⟩ := hsub n
      apply reach_extend D C (u n).property.1 (hm (Nat.le_succ n)) _ (hs i) ih
      intro r hr
      exact hi (a := ⟨r,(u n).property.1.trans hr.1,hr.2.trans (u (n+1)).property.2⟩)
        ⟨hr.1,hr.2⟩
  simpa only [hend m le_rfl] using aux m

end Parameter

local notation "J" => Geometry.unitInterval

theorem short_scale {g : RiemannianMetric M} {y : M} {v : X M} {t : ℝ}
    (ht : t ∈ J) (hv : radius g y v < r₀) : radius g y (t • v) < r₀ := by
  have he : radius g y (t • v) = t * radius g y v := by
    have aux (u : Tangent M y) : Real.sqrt (g.g y (t • u) (t • u)) = t * Real.sqrt (g.g y u u) := by
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← sq]
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.1]
    exact aux v
  rw [he]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2).trans_lt hv

def ray (x y : M) (t : ℝ) := N.e y (t • (N.e y).symm x)
def paths (d a : M) (p : Flat M) := ray N ((chart d).symm p.1) ((chart a).symm p.2)

theorem ray_zero (x y : M) : ray N x y 0 = y := by simp [ray,center_eq N]
theorem ray_one {x y : M} (h : tube A N x y) : ray N x y 1 = x := by
  simpa [ray] using (N.e y).right_inv h.1

theorem ray_smooth {x y : M} (h : tube A N x y) :
    ContMDiffOn 𝓘(ℝ,ℝ) M.model 1 (ray N x y) J := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => t • (N.e y).symm x) := by fun_prop
  exact ((N.smooth y).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp hf.contMDiff.contMDiffOn
    (fun _ ht => normal_mem N (short_scale ht h.2))

theorem ray_at {x y : M} (h : tube A N x y) {t : ℝ} (ht : t ∈ J) :
    tube A N (ray N x y t) y ∧ ray N (ray N x y t) y = fun r => ray N x y (t*r) := by
  have hv := short_scale ht h.2
  refine ⟨normal_tube N hv,?_⟩
  funext r
  unfold ray
  rw [(N.e y).left_inv (normal_mem N hv),smul_smul,mul_comm]

/-- Use the joint logarithm in an orthonormal frame, scale its coordinates by time, and apply the joint exponential. The larger normal ball gives room at both endpoints. -/
theorem paths_regular (d a : M) {p : Flat M}
    (hx : p.1 ∈ (chart d).target) (hy : p.2 ∈ (chart a).target)
    (h : tube A N ((chart d).symm p.1) ((chart a).symm p.2))
    (t : ℝ) (ht : t ∈ J) :
    ∀ᶠ z in 𝓝 (p,t), PathRegular (paths N d a) z := by
  obtain ⟨b,hb,ho⟩ := chart_orthonormal_frame A.g a
  let B : Gauge A.g := ⟨a,b,hb,ho⟩
  let L := coordLog N a d b
  let G := fun q : Flat M × ℝ => (q.1.2,q.2 • L q.1)
  have hh (q : Flat M) (hq : q.1 ∈ (chart d).target) (hq' : q.2 ∈ (chart a).target)
      (htube : tube A N ((chart d).symm q.1) ((chart a).symm q.2)) :
      ContDiffAt ℝ ∞ L q ∧ ∀ᶠ r : Flat M in 𝓝 q,
        tube A N ((chart d).symm r.1) ((chart a).symm r.2) := by
    have he := inverse_of_joint N (joint_exp N) a d b hb ho _ _ htube
      ((chart a).map_target hq') ((chart d).map_target hq)
    rwa [(chart a).right_inv hq',(chart d).right_inv hq,Prod.mk.eta] at he
  have hG (q : Flat M × ℝ) (hl : ContDiffAt ℝ ∞ L q.1) :
      ContDiffAt ℝ ∞ G q :=
    contDiffAt_fst.snd.prodMk (contDiffAt_snd.smul (hl.comp q contDiffAt_fst))
  have hs : sizeVector (M := M) (G (p,t)).2 < N.R := by
    dsimp only [G,L,coordLog]
    rw [← radius_frame A.g _ (ho ((chart a).symm p.2)),map_smul]
    erw [LinearEquiv.symm_apply_apply]
    exact (short_scale ht h.2).trans N.lt
  have cs : Continuous (sizeVector (M := M)) := by unfold sizeVector; fun_prop
  have he := hh p hx hy h
  have hm := target_nhds A.closed d _ ((chart d).map_target hx)
  have hn := target_nhds A.closed a _ ((chart a).map_target hy)
  rw [(chart d).right_inv hx] at hm
  rw [(chart a).right_inv hy] at hn
  have hq : ∀ᶠ q : Flat M in 𝓝 p, q.1 ∈ (chart d).target ∧ q.2 ∈ (chart a).target ∧
      tube A N ((chart d).symm q.1) ((chart a).symm q.2) :=
    inter_mem (continuousAt_fst hm) (inter_mem (continuousAt_snd hn) he.2)
  filter_upwards [continuousAt_fst.eventually hq,
    (cs.continuousAt.comp (hG (p,t) he.1).continuousAt.snd) (gt_mem_nhds hs)] with q hq' hs'
  have hg := hG q (hh q.1 hq'.1 hq'.2.1 hq'.2.2).1
  have hcomp := (chart_family N B (G q) hq'.2.1 hs').comp q
    (contMDiffAt_iff_contDiffAt.mpr hg)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards with r
  simp only [Function.comp_apply,Function.uncurry,paths,ray,centeredExp,G,B,L,coordLog,
    map_smul]
  erw [LinearEquiv.symm_apply_apply]
  rfl

section Endpoints
variable (A : Data E) {c : ℝ → M}
theorem transport_unique {v : E.fiber (c 0)} {w z : E.fiber (c 1)}
    (hw : parallelTransport A.D c 0 1 v w) (hz : parallelTransport A.D c 0 1 v z) :
    w = z := by
  have h₁ : pairRight A (c 1) w (w-z) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr ((transport_pair A hw hw).trans (transport_pair A hz hw).symm)
  have h₂ : pairRight A (c 1) z (w-z) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr ((transport_pair A hw hz).trans (transport_pair A hz hz).symm)
  have he : A.h.h (c 1) (w-z) (w-z) = 0 := by
    rw [A.h.hermitian (c 1) (w-z) (w-z)]
    have h : pairRight A (c 1) (w-z) (w-z) = 0 := by
      rw [map_sub]
      change A.h.h _ _ _ - A.h.h _ _ _ = 0
      rw [A.h.hermitian (c 1) (w-z) w,A.h.hermitian (c 1) (w-z) z]
      change star (pairRight A (c 1) w (w-z)) - star (pairRight A (c 1) z (w-z)) = 0
      rw [h₁,h₂,sub_self]
    exact (congrArg star h).trans (star_zero ℂ)
  by_contra hn
  have hp := A.h.positive _ _ (sub_ne_zero.mpr hn)
  rw [he,map_zero] at hp
  exact lt_irrefl _ hp

def Carries (c : ℝ → M) {y x : M} (w : E.fiber y) (v : E.fiber x) : Prop :=
  ∃ s : ∀ r, E.fiber (c r), (∀ r ∈ J, FlatAt A.D c s r) ∧
    (∀ b, E.coord b (c 0) (s 0) = E.coord b y w) ∧
    (∀ b, E.coord b (c 1) (s 1) = E.coord b x v)

theorem carries_unique {y x : M} {w : E.fiber y} {v : E.fiber x}
    (hc : ContMDiffOn 𝓘(ℝ,ℝ) M.model 1 c J)
    (h : Carries A c w v) {u : ∀ r, E.fiber (c r)} (hu : ∀ r ∈ J, FlatAt A.D c u r)
    (a b : M) (he : E.coord b (c 0) (u 0) = E.coord b y w) :
    E.coord a (c 1) (u 1) = E.coord a x v := by
  obtain ⟨s,hs,h0,h1⟩ := h
  have he' := (E.coord b (c 0)).injective (he.trans (h0 b).symm)
  have ht : u 1 = s 1 :=
    transport_unique A (c := c) (v := s 0)
      ⟨u,by rw [uIcc_of_le zero_le_one]; exact flat_parallel A.D hc hu,he',rfl⟩
      ⟨s,by rw [uIcc_of_le zero_le_one]; exact flat_parallel A.D hc hs,rfl,rfl⟩
  rw [ht,h1]

theorem carries_exists {x y : M} (hc : c 0 = y) (hd : c 1 = x)
    (F : ∀ t, E.fiber (c 0) →ₗ[ℂ] E.fiber (c t)) (h0 : F 0 = LinearMap.id)
    (hf : ∀ r ∈ J, ∀ w, FlatAt A.D c (fun z => F z w) r) :
    ∃ L : E.fiber y →ₗ[ℂ] E.fiber x, ∀ w, Carries A c w (L w) := by
  subst x y
  exact ⟨F 1,fun w => ⟨fun z => F z w,fun r hr => hf r hr w,
    fun b => by simp [h0],fun _ => rfl⟩⟩
end Endpoints

def Transports (τ : Coeff E) : Prop :=
  ∀ x y, tube A N x y → ∀ w : E.fiber y, Carries A (ray N x y) w (τ x y w)

theorem transports_exists : ∃ τ : Coeff E, Transports N τ := by
  have H (x y : M) : ∃ L : E.fiber y →ₗ[ℂ] E.fiber x, tube A N x y →
      ∀ w, Carries A (ray N x y) w (L w) := by
    by_cases h : tube A N x y
    · let p : Flat M := (chart x x,chart y y)
      have hx := mem_extChartAt_source (I := M.model) x
      have hy := mem_extChartAt_source (I := M.model) y
      have hp : tube A N ((chart x).symm p.1) ((chart y).symm p.2) := by
        simpa only [p,(chart x).left_inv hx,(chart y).left_inv hy] using h
      obtain ⟨F,hF,_⟩ := reach_one A.D (paths N x y) p (paths_regular N x y
        ((chart x).map_source hx) ((chart y).map_source hy) hp)
      have he : paths N x y p = ray N x y := by
        simp only [paths,p,(chart x).left_inv hx,(chart y).left_inv hy]
      have hf := hF.self_of_nhds
      have hh := carries_exists A (c := paths N x y p)
        (y := y) (x := x) (by rw [he,ray_zero]) (by rw [he,ray_one N h]) (F p) hf.1 hf.2
      rw [he] at hh
      exact ⟨hh.choose,fun _ => hh.choose_spec⟩
    exact ⟨0,fun ht => (h ht).elim⟩
  choose τ hτ using H
  exact ⟨τ,hτ⟩

/-- By uniqueness the chosen endpoint map agrees locally with the smooth family constructed along a common subdivision. -/
theorem transports_smooth {τ : Coeff E} (hh : Transports N τ) : smoothCoeff A N τ := by
  intro d a i j p hp
  have hx := target_domain d hp.1
  have hy := target_domain a hp.2.1
  have h := hp.2.2
  let C := paths N d a
  have hc := paths_regular N d a hx hy h
  obtain ⟨F,hF,hsm⟩ := reach_one A.D C p hc
  let w := fun q => (E.coord a (C q 0)).symm (Pi.single j 1)
  have patch_mem (b : M) (v : X M) (hv : v ∈ domain E b univ) :
      (chart b).symm v ∈ E.patch b := by
    obtain ⟨x,hx,rfl⟩ := hv
    rw [(chart b).left_inv hx.1.1]
    exact hx.1.2
  have h0 : C p 0 ∈ E.patch a := by
    unfold C paths
    rw [ray_zero]
    exact patch_mem _ _ hp.2.1
  have h1 : C p 1 ∈ E.patch d := by
    unfold C paths
    rw [ray_one N h]
    exact patch_mem _ _ hp.1
  have hw : SmoothValue C p 0 w := smooth_inFrame C
    (hc 0 (left_mem_Icc.mpr zero_le_one)).self_of_nhds a h0 contDiffAt_const
  have H := contDiffAt_pi.mp (hsm w hw d h1) i
  obtain ⟨b,hb,ho⟩ := chart_orthonormal_frame A.g a
  have he := (inverse_of_joint N (joint_exp N) a d b hb ho _ _ h
    ((chart a).map_target hy) ((chart d).map_target hx)).2
  rw [(chart d).right_inv hx,(chart a).right_inv hy,Prod.mk.eta] at he
  apply ContDiffAt.contDiffWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [he,hF] with q hq hf
  let u := fun r => F q r (w q)
  have Hq := carries_unique A (ray_smooth N hq)
    (hh _ _ hq ((E.coord a ((chart a).symm q.2)).symm (Pi.single j 1)))
    (u := u) (fun r hr => hf.2 r hr (w q)) d a (by
      change E.coord a (C q 0) (F q 0 (w q)) = _
      rw [hf.1,LinearMap.id_apply]
      simp only [w,LinearEquiv.apply_symm_apply])
  exact (congrFun Hq i).symm

/-- Reparametrization and uniqueness identify the value at each intermediate time with transport along the shorter ray. -/
theorem transports_ray {τ : Coeff E} (hh : Transports N τ) {x y : M}
    (h : tube A N x y) (w : E.fiber y) :
    let c := ray N x y
    τ y y w = w ∧ parallelSection A.D c J (fun r => τ (c r) y w) := by
  let c := ray N x y
  obtain ⟨s,hs,h0,h1⟩ := hh x y h w
  have he (t : ℝ) (ht : t ∈ J) : s t = τ (c t) y w := by
    obtain ⟨htube,hcurve⟩ := ray_at N h ht
    have htr := hh _ _ htube w
    have hr := ray_smooth N htube
    rw [hcurve] at htr hr
    have hu : ∀ r ∈ J, FlatAt A.D (fun r => c (t*r)) (fun r => s (t*r)) r := by
      intro r hr
      exact flat_scale A.D (a := t) (t := r) (s := s) (hs (t*r)
        ⟨mul_nonneg ht.1 hr.1,(mul_le_of_le_one_left hr.1 ht.2).trans hr.2⟩)
    have hv := carries_unique A hr htr (u := fun r => s (t*r)) hu x y (by
      rw [mul_zero]
      exact h0 y)
    rw [mul_one] at hv
    exact (E.coord x (c t)).injective hv
  have hd (t : ℝ) (ht : t ∈ J) : E.coord y (c t) (s t) = E.coord y (c t) (τ (c t) y w) :=
    congrArg _ (he t ht)
  have hd0 := (hd 0 (left_mem_Icc.mpr zero_le_one)).symm.trans (h0 y)
  unfold c at hd0
  rw [ray_zero] at hd0
  refine ⟨(E.coord y y).injective hd0,(ray_smooth N h),?_⟩
  intro t ht
  have H := (flat_parallel A.D (ray_smooth N h) hs).2 t ht
  dsimp only at H ⊢
  rw [he t ht] at H
  exact H.congr_of_mem (fun r hr => congrArg _ (he r hr).symm) ht

theorem radial_transport {τ : Coeff E} (hh : Transports N τ) : RadialTransport N τ := by
  refine ⟨?_,transports_smooth N hh,?_⟩
  · intro y
    have h : tube A N y y := by
      have hz := normal_tube N (y := y) (v := 0) (by
        change Real.sqrt (A.g.g y (0 : Tangent M y) 0) < r₀
        simpa using N.pos)
      rwa [center_eq N y] at hz
    exact LinearMap.ext fun w => (transports_ray N hh h w).1
  intro y v hv w
  have H := (transports_ray N hh (normal_tube N hv) w).2
  unfold ray at H
  rw [(N.e y).left_inv (normal_mem N hv)] at H
  exact H

theorem leadingExists : leadingExistsType := by
  intro M E A μ r₀ N
  obtain ⟨τ,hτ⟩ := transports_exists N
  exact leading_of_transport N μ (radial_transport N hτ)

end IndexGeometry.GEO12.Heat.Radial.C0303
