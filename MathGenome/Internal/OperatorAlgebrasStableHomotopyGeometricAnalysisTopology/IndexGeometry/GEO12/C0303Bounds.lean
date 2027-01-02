import Mathlib.Analysis.Complex.RealDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Geometry
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Bounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev
set_option maxHeartbeats 600000
namespace Bounds
variable {M : Manifold} {E : SmoothBundle M ℂ}
  (A : Data E) {r₀ : ℝ} (N : Normal A.g r₀)

def metricForm (g : RiemannianMetric M) (y : M) : X M →L[ℝ] X M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (show X M →ₗ[ℝ] X M →L[ℝ] ℝ from
      { toFun := fun v => (show X M →ₗ[ℝ] ℝ from g.g y v).toContinuousLinearMap
        map_add' := by intro v w; ext u; exact congrArg (fun f : Tangent M y →ₗ[ℝ] ℝ => f u) (map_add (g.g y) v w)
        map_smul' := by intro t v; ext u; exact congrArg (fun f : Tangent M y →ₗ[ℝ] ℝ => f u) (map_smul (g.g y) t v) })

theorem radius_continuous (g : RiemannianMetric M) (y : M) :
    Continuous (radius g y) :=
  ((metricForm g y).continuous.clm_apply continuous_id).sqrt

theorem covD_zero_on {U : Set M} (ho : IsOpen U) {s : Field E}
    (hs : ∀ z ∈ U, s z = 0) {x : M} (hx : x ∈ U) (v : Tangent M x) :
    covD A.D s x v = 0 := by
  have hz : E.SectionOn U (fun _ => 0) := by
    intro a i
    simp only [map_zero,Pi.zero_apply]
    exact contMDiffOn_const
  have h : E.SectionOn U s := by
    intro a i
    exact (hz a i).congr (fun z h => by rw [hs z h.1])
  unfold covD
  rw [A.D.locality U ho _ _ h hz hs x hx]
  have ha := A.D.add U ho _ _ hz hz x hx
  simp only [zero_add] at ha
  apply left_eq_add.mp
  exact congrArg (fun f : Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ (E.fiber x) => (f v : E.fiber x)) ha

theorem size_zero (x : M) : size A x 0 = 0 := by
  have h := A.h.add x 0 0 0
  rw [zero_add] at h
  simp [size,left_eq_add.mp h]

@[instance_reducible]
def fiberCore (x : M) : PreInnerProductSpace.Core ℂ (E.fiber x) where
  inner v w := star (A.h.h x v w)
  conj_inner_symm v w := by
    change star (star (A.h.h x w v)) = _
    rw [star_star,A.h.hermitian x v w]
  re_inner_nonneg v := by
    change 0 ≤ (A.h.h x v v).re
    by_cases h : v = 0
    · rw [h]
      have hz := A.h.add x 0 0 0
      rw [zero_add] at hz
      simp [left_eq_add.mp hz]
    exact (A.h.positive x v h).le
  add_left v w z := by rw [A.h.add, star_add]
  smul_left v w r := by rw [A.h.linear,star_mul,mul_comm]; rfl

theorem size_scale (x : M) (v : E.fiber x) {c : ℝ} (hc : 0 ≤ c) :
    size A x ((c : ℂ) • v) = c * size A x v := by
  let : Norm (E.fiber x) := ⟨size A x⟩
  have h := (InnerProductSpace.Core.toSeminormedSpaceCore (fiberCore A x)).norm_smul (c:ℂ) v
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] at h
  exact h

theorem size_nonneg (x : M) (v : E.fiber x) : 0 ≤ size A x v := Real.sqrt_nonneg _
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

theorem pair_expansion (a x : M) (v : E.fiber x) :
    A.h.h x v v = ∑ i, E.coord a x v i *
      star (∑ j, E.coord a x v j * A.h.h x (frameVec E a j x) (frameVec E a i x)) := by
  have e (w : E.fiber x) : A.h.h x v w =
      ∑ i, E.coord a x v i * A.h.h x (frameVec E a i x) w := by
    change pairRight A x w v = _
    conv_lhs => rw [← frame_sum a x v, map_sum]
    simp only [map_smul,smul_eq_mul]; rfl
  rw [e v]
  apply Finset.sum_congr rfl
  intro i _
  rw [A.h.hermitian x v (frameVec E a i x), e]

section
variable {U : Set M} {f : M → ℂ} {u : Field E}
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

theorem tube_open (y : M) : IsOpen {x | tube A N x y} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have ht := (N.e y).open_target.mem_nhds hx.1
  have hc := (radius_continuous A.g y).continuousAt.comp
    ((N.e y).continuousOn_symm.continuousAt ht)
  exact inter_mem ht (hc (gt_mem_nhds hx.2))

theorem radius_sq_smooth (g : RiemannianMetric M) (y : M) :
    ContDiff ℝ ∞ (fun v => (radius g y v)^2) := by
  have h : (fun v => (radius g y v)^2) = fun v => metricForm g y v v := by
    funext v
    apply Real.sq_sqrt
    by_cases hv : v = 0
    · change 0 ≤ metricForm g y v v
      simp [hv]
    exact (g.positive y v hv).le
  rw [h]
  exact (metricForm g y).contDiff.clm_apply contDiff_id

variable {χ : ℝ → ℝ}

def cut (χ : ℝ → ℝ) (y z : M) : ℂ := χ (radius A.g y ((N.e y).symm z))

theorem cut_smooth (hχ : cutoff r₀ χ) (y : M) :
    ScalarOn M {x | tube A N x y} (cut A N χ y) := by
  have h : ContDiff ℝ ∞ (χ ∘ radius A.g y) := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    by_cases hz : radius A.g y v = 0
    · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      exact (radius_continuous A.g y).continuousAt.tendsto.eventually (hz.symm ▸ hχ.2.1)
    have hr := (radius_sq_smooth A.g y).contDiffAt.sqrt (pow_ne_zero 2 hz)
    have he (w : X M) : Real.sqrt (radius A.g y w ^ 2) = radius A.g y w := Real.sqrt_sq (Real.sqrt_nonneg _)
    simp only [he] at hr
    exact hχ.1.contDiffAt.comp v hr
  intro x hx
  have hi := (N.inverse y).contMDiffAt ((N.e y).open_target.mem_nhds hx.1)
  exact ((Complex.ofRealCLM.contDiff.comp h).contMDiff.contMDiffAt.comp x hi).contMDiffWithinAt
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

theorem coeff_section {c : Coeff E} (hc : smoothCoeff A N c) (y : M) (w : E.fiber y) :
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
    (inter_mem (inter_mem ((tube_open A N y).mem_nhds hx.1) h)
      ((E.opened b).mem_nhds hx.2))).contMDiffWithinAt

end

abbrev Input (E : SmoothBundle M ℂ) := (M × M) × (Fin E.rank → ℂ)

def readVec (b : M) (q : Input E) := (E.coord b q.1.2).symm q.2

theorem readSize_cont (b : M) (q : Input E) (hb : q.1.2 ∈ E.patch b) :
    ContinuousAt (fun z : Input E => size A z.1.2 (readVec b z)) q := by
  have hy : ContinuousAt (fun z : Input E => z.1.2) q :=
    continuousAt_snd.comp continuousAt_fst
  have hc (i j : Fin E.rank) : ContinuousAt
      (fun z : Input E => A.h.h z.1.2 (frameVec E b i z.1.2) (frameVec E b j z.1.2)) q :=
    ((A.h.smooth _ (E.opened b) _ _ (frameVec_smooth b i) (frameVec_smooth b j)
      ).continuousOn.continuousAt ((E.opened b).mem_nhds hb)).comp (f := fun z : Input E => z.1.2) hy
  have hv (i : Fin E.rank) : ContinuousAt (fun z : Input E => z.2 i) q :=
    (continuous_apply i).continuousAt.comp continuousAt_snd
  have he : ContinuousAt (fun z : Input E => A.h.h z.1.2 (readVec b z) (readVec b z)) q := by
    simp_rw [pair_expansion A b, readVec, LinearEquiv.apply_symm_apply]
    exact tendsto_finsetSum _ fun i _ =>
      (hv i).tendsto.mul (tendsto_finsetSum _ fun j _ => (hv j).tendsto.mul (hc j i).tendsto).star
  exact (Complex.continuous_re.continuousAt.comp he).sqrt

/-- Local coordinate spheres suffice even when the bundle has rank zero. -/
 
theorem compact_bound (K : Set (M × M)) (hK : IsCompact K)
    (F : ∀ p : M × M, E.fiber p.2 → ℝ)
    (hom : ∀ p ∈ K, ∀ w (r : ℝ), 0 ≤ r → F p ((r : ℂ) • w) = r * F p w)
    (cont : ∀ b (q : Input E), q.1 ∈ K → q.1.2 ∈ patch E b →
      ContinuousAt (fun z : Input E => F z.1 (readVec b z)) q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ w, F p w ≤ B * size A p.2 w := by
  let : CompactSpace M := A.closed.1
  let P := fun S : Set (M × M) =>
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ∀ w, F p w ≤ B * size A p.2 w
  refine hK.induction_on (p := P) ⟨0,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro S T h ⟨B,hB,H⟩
    exact ⟨B,hB,fun p hp => H p (h hp)⟩
  · rintro S T ⟨B,hB,H⟩ ⟨C,_,G⟩
    refine ⟨max B C, hB.trans (le_max_left _ _),fun p hp w => ?_⟩
    rcases hp with hp|hp
    · exact (H p hp w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (size_nonneg A _ _))
    · exact (G p hp w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (size_nonneg A _ _))
  intro p _
  let b := p.2
  obtain ⟨U,hU,hcl,sub⟩ := exists_mem_nhds_isClosed_subset
    (continuousAt_snd (p := p) (show patch E b ∈ 𝓝 b from inter_mem
      ((isOpen_extChartAt_source b).mem_nhds (mem_extChartAt_source b))
      ((E.opened b).mem_nhds (E.covers b))))
  refine ⟨K ∩ U, inter_mem_nhdsWithin _ hU, ?_⟩
  let S : Set (Input E) := (K ∩ U) ×ˢ Metric.sphere 0 1
  have hs : IsCompact S := (hK.inter_right hcl).prod (isCompact_sphere _ _)
  let R := fun q : Input E => F q.1 (readVec b q) / size A q.1.2 (readVec b q)
  have pos (q : Input E) (hq : q ∈ S) : 0 < size A q.1.2 (readVec b q) := by
    apply Real.sqrt_pos.mpr
    apply A.h.positive
    intro h
    have hv := congrArg (E.coord b q.1.2) h
    simp only [readVec,LinearEquiv.apply_symm_apply,map_zero] at hv
    have hn : ‖q.2‖ = 1 := by simpa [Metric.mem_sphere] using hq.2
    simp [hv] at hn
  have hr : ContinuousOn R S := fun q hq =>
    ((cont b q hq.1.1 (sub hq.1.2)).div (readSize_cont A b q (sub hq.1.2).2)
      (pos q hq).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := (hs.image_of_continuousOn hr).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun z hz w => ?_⟩
  let v := E.coord b z.2 w
  by_cases hv : v = 0
  · have hw : w = 0 := (E.coord b z.2).map_eq_zero_iff.mp hv
    have h := hom z hz.1 w 0 le_rfl
    simp only [Complex.ofReal_zero,zero_smul,zero_mul] at h
    simp [hw,h,size_zero]
  have hn := norm_pos_iff.mpr hv
  let q : Input E := (z, (‖v‖⁻¹ : ℂ) • v)
  have hq : q ∈ S := by
    refine ⟨hz,?_⟩
    simp [q,norm_smul,hn.ne']
  have e : readVec b q = ((‖v‖⁻¹ : ℝ) : ℂ) • w := by
    simp [readVec,q,v]
  have h := (div_le_iff₀ (pos q hq)).mp
    ((show R q ≤ C from hC (mem_image_of_mem R hq)).trans (le_max_left C 0))
  rw [e,hom z hz.1 _ _ (inv_pos.mpr hn).le,size_scale A _ _ (inv_pos.mpr hn).le,
    mul_left_comm (max C 0)] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr hn)

section Local
variable {U : Set M} {s t : Field E} {x y : M}

theorem D_local_scale (ho : IsOpen U) (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (k : ℂ) (he : ∀ z ∈ U, t z = k • s z) (hx : x ∈ U) (v : Tangent M x) :
    covD A.D t x v = k • covD A.D s x v := by
  have hk : ScalarOn M U (fun _ => k) := contMDiffOn_const
  unfold covD
  rw [A.D.locality U ho _ _ ht (section_scale hk hs) he x hx]
  have h := A.D.leibniz U ho _ _ hk hs x hx v
  rw [mfderiv_const] at h
  change _ = (0 : ℂ) • s x + k • covD A.D s x v at h
  rw [zero_smul,zero_add] at h
  exact h

theorem local_scale (ho : IsOpen U) (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (k : ℂ) (he : ∀ z ∈ U, t z = k • s z) (hx : x ∈ U) (h : tube A N x y) :
    L A t x = k • L A s x ∧ radialOp A N y t x = k • radialOp A N y s x := by
  have hD := D_local_scale A ho hs ht k he hx
  constructor
  · have h2 (j : Fin M.dim) (v : Tangent M x) :
        covD A.D (bundleNabla A.D (coordField x j) t) x v =
          k • covD A.D (bundleNabla A.D (coordField x j) s) x v := by
      let W := U ∩ (extChartAt M.model x).source
      have hw : IsOpen W := ho.inter (isOpen_extChartAt_source _)
      have hX : VectorFieldOn M W (coordField x j) :=
        (Transport.Native.extend_smooth x (basis x j)).mono inter_subset_right
      have hn (u : Field E) (hu : E.SectionOn U u) :
          E.SectionOn W (bundleNabla A.D (coordField x j) u) :=
        A.D.smooth W hw _ _ (fun a i => (hu a i).mono
          (inter_subset_inter_left _ inter_subset_left)) hX
      exact D_local_scale A hw (hn s hs) (hn t ht) k
        (fun z hz => D_local_scale A ho hs ht k he hz.1 _) ⟨hx,mem_extChartAt_source _⟩ v
    simp only [L,roughLaplacian,h2,hD,he x hx,map_smul,smul_add,smul_neg,
      Finset.smul_sum,← smul_sub]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _
  · simp only [radialOp,dite_eq_left h,radialFormula,hD,he x hx,smul_add]
    rw [smul_comm k]

end Local

variable {χ : ℝ → ℝ} {c : Coeff E}

def err (χ : ℝ → ℝ) (c : Coeff E) (p : M × M) (w : E.fiber p.2) : ℝ :=
  let s : Field E := fun z => c z p.2 w
  let f := cut A N χ p.2
  let fs : Field E := fun z => f z • s z
  let T := radialOp A N p.2
  let u := f p.1 • L A s p.1
  max (size A p.1 u) (max (size A p.1 (L A fs p.1 - u))
    (size A p.1 (T fs p.1 - f p.1 • T s p.1)))

theorem err_hom (hχ : cutoff r₀ χ) (hc : smoothCoeff A N c)
    (p : M × M) (hp : tube A N p.1 p.2) (w : E.fiber p.2) (r : ℝ) (hr : 0 ≤ r) :
    err A N χ c p ((r : ℂ) • w) = r * err A N χ c p w := by
  have hs := coeff_section A N hc p.2
  have ht := fun u => section_scale (cut_smooth A N hχ p.2) (hs u)
  have H := local_scale A N (tube_open A N p.2) (hs w) (hs ((r : ℂ) • w)) (r:ℂ)
    (fun z _ => map_smul _ _ _) hp hp
  have G := local_scale A N (tube_open A N p.2) (ht w) (ht ((r : ℂ) • w)) (r:ℂ)
    (fun z _ => by rw [map_smul,smul_comm]) hp hp
  unfold err
  dsimp only
  simp only [G.1,G.2,H.1,H.2,smul_comm (cut A N χ p.2 p.1) (r : ℂ),← smul_sub,
    size_scale A _ _ hr,mul_max_of_nonneg _ _ hr]

theorem cut_radii (hχ : cutoff r₀ χ) :
    ∃ a d : ℝ, 0 < a ∧ 0 ≤ d ∧ d < r₀ ∧
      (∀ r : ℝ, 0 ≤ r → r < a → χ r = 1) ∧ (∀ r : ℝ, d < r → χ r = 0) := by
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp hχ.2.1
  have h0 : r₀ ∉ tsupport χ := fun h => (lt_irrefl r₀) (hχ.2.2 h)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport χ).isOpen_compl.mem_nhds h0)
  have hp := hχ.2.1.self_of_nhds
  have hpos : 0 < r₀ := hχ.2.2 (subset_closure (show 0 ∈ Function.support χ from
    by simp [Function.mem_support,hp]))
  refine ⟨a,max 0 (r₀ - d),ha,le_max_left _ _,max_lt hpos (sub_lt_self _ hd),?_,?_⟩
  · intro r hr hr'
    exact ha' (by simpa [Real.dist_eq,abs_of_nonneg hr] using hr')
  · intro r hr
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hlt : r < r₀ := hχ.2.2 h
    apply hd' _ h
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hlt)]
    linarith [(max_lt_iff.mp hr).2]

theorem cut_local (y x : M) (hx : tube A N x y) {k : ℂ}
    (he : ∀ᶠ r in 𝓝 (radius A.g y ((N.e y).symm x)), (χ r : ℂ) = k)
    (hχ : cutoff r₀ χ) (hc : smoothCoeff A N c) (w : E.fiber y) :
    let s : Field E := fun z => c z y w
    let fs : Field E := fun z => cut A N χ y z • s z
    cut A N χ y x = k ∧ L A fs x = k • L A s x ∧
      radialOp A N y fs x = k • radialOp A N y s x := by
  have hr := (radius_continuous A.g y).continuousAt.comp
    ((N.e y).continuousOn_symm.continuousAt ((N.e y).open_target.mem_nhds hx.1))
  obtain ⟨U,hu,ho,hxU⟩ := mem_nhds_iff.mp
    (inter_mem ((tube_open A N y).mem_nhds hx) (hr.tendsto.eventually he))
  have hs : E.SectionOn U (fun z => c z y w) := fun a i =>
    (coeff_section A N hc y w a i).mono (fun _ h => ⟨(hu h.1).1,h.2⟩)
  have hf := (cut_smooth A N hχ y).mono (show U ⊆ _ from fun _ h => (hu h).1)
  exact ⟨he.self_of_nhds,local_scale A N ho hs (section_scale hf hs) k
    (fun z hz => by rw [show cut A N χ y z = k from (hu hz).2]) hxU hx⟩

theorem bounds_of_continuity (G : Properties A N) (hχ : cutoff r₀ χ)
    (hc : smoothCoeff A N c)
    (reg : ∀ b (q : Input E), tube A N q.1.1 q.1.2 → q.1.2 ∈ patch E b →
      ContinuousAt (fun z : Input E => err A N χ c z.1 (readVec b z)) q) :
    ∃ a B : ℝ, 0 < a ∧ 0 ≤ B ∧ ∀ (y : M) (w : E.fiber y),
      let s : Field E := fun z => c z y w
      let r := fun z => radius A.g y ((N.e y).symm z)
      let f := fun z => (χ (r z) : ℂ)
      let fs : Field E := fun z => f z • s z
      let T := radialOp A N y
      E.SectionOn {z | tube A N z y} s ∧ E.SectionOn {z | tube A N z y} fs ∧
      ∀ x, tube A N x y →
        let u := f x • L A s x
        let v := L A fs x - u
        let d := T fs x - f x • T s x
        size A x u ≤ B * size A y w ∧
        size A x v ≤ B * size A y w ∧
        size A x d ≤ B * size A y w ∧
        (r x < a → v = 0 ∧ d = 0) := by
  obtain ⟨a,d,ha,hd,hlt,one,zero⟩ := cut_radii hχ
  obtain ⟨B,hB,H⟩ := compact_bound A _ (G.compact d hd hlt) (err A N χ c)
    (fun p hp => err_hom A N hχ hc p hp.1) (fun b q hq => reg b q hq.1)
  refine ⟨a,B,ha,hB,fun y w => ?_⟩
  have hs := coeff_section A N hc y w
  refine ⟨hs,section_scale (cut_smooth A N hχ y) hs,fun x hx => ?_⟩
  have bound : err A N χ c (x,y) w ≤ B * size A y w := by
    rcases le_or_gt (radius A.g y ((N.e y).symm x)) d with h|h
    · exact H (x,y) ⟨hx,h⟩ w
    have he : ∀ᶠ r in 𝓝 (radius A.g y ((N.e y).symm x)), (χ r : ℂ) = 0 := by
      filter_upwards [lt_mem_nhds h] with r hr
      rw [zero r hr,Complex.ofReal_zero]
    obtain ⟨e,l,t⟩ := cut_local A N y x hx he hχ hc w
    simp only [err,e,l,t,zero_smul,sub_zero,size_zero,max_self]
    exact mul_nonneg hB (size_nonneg A _ _)
  obtain ⟨hu,hv,ht⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp bound
  refine ⟨hu,hv,ht,fun hr => ?_⟩
  have he : ∀ᶠ r in 𝓝 (radius A.g y ((N.e y).symm x)), (χ r : ℂ) = 1 := by
    by_cases h : radius A.g y ((N.e y).symm x) = 0
    · rw [h]
      filter_upwards [hχ.2.1] with r er
      simp [er]
    filter_upwards [lt_mem_nhds (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)),
      gt_mem_nhds hr] with r h₁ h₂
    rw [one r (le_of_lt h₁) h₂,Complex.ofReal_one]
  obtain ⟨e,l,t⟩ := cut_local A N y x hx he hχ hc w
  exact ⟨sub_eq_zero.mpr (l.trans (by rw [← e]; rfl)),sub_eq_zero.mpr (t.trans (by rw [← e]; rfl))⟩
theorem radius_smul (g : RiemannianMetric M) (y : M) (v : X M) (t : ℝ) :
    radius g y (t • v) = |t| * radius g y v := by
  change Real.sqrt (metricForm g y (t • v) (t • v)) = _
  simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rfl


theorem radial_cut_derivative (hχ : cutoff r₀ χ) (x y : M) (hx : tube A N x y) :
    let r := radius A.g y ((N.e y).symm x)
    @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (cut A N χ y) x (radialVector A N hx)) =
      ((deriv χ r * r : ℝ) : ℂ) := by
  let v := (N.e y).symm x
  let r := radius A.g y v
  let F := cut A N χ y ∘ (N.e y)
  have hv := (N.e y).map_target hx.1
  have e : N.e y v = x := (N.e y).right_inv hx.1
  have hf := ((cut_smooth A N hχ y).contMDiffAt
    ((tube_open A N y).mem_nhds hx)).mdifferentiableAt (by simp)
  have hg := ((N.smooth y).contMDiffAt
    ((N.e y).open_source.mem_nhds hv)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ F v := mdifferentiableAt_iff_differentiableAt.mp
    (hf.comp_of_eq v hg e)
  have hu : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const v
  have hl := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hu (one_smul ℝ v).symm
  have hr : HasDerivAt (fun t : ℝ => F (t • v)) ((deriv χ r * r : ℝ) : ℂ) 1 := by
    have hdχ := (hχ.1.differentiable (by simp) r).hasDerivAt
    have ht := (hasDerivAt_id' (1:ℝ)).mul_const r
    have h : HasDerivAt (fun t : ℝ => χ (t * r)) (deriv χ r * r) 1 := by
      simpa using! hdχ.comp_of_eq 1 ht (one_mul r).symm
    apply h.ofReal_comp.congr_of_eventuallyEq
    have hm : (1:ℝ) • v ∈ (N.e y).source := by rwa [one_smul]
    filter_upwards [lt_mem_nhds zero_lt_one,
      hu.continuousAt ((N.e y).open_source.mem_nhds hm)] with t ht' htv
    change (χ (radius A.g y ((N.e y).symm (N.e y (t • v)))) : ℂ) = _
    rw [(N.e y).left_inv htv,radius_smul,abs_of_pos ht']
  have hh : fderiv ℝ F v v = ((deriv χ r * r : ℝ) : ℂ) := hl.unique hr
  have hcomp := mfderiv_comp_apply_of_eq v hf hg e v
  rw [mfderiv_eq_fderiv] at hcomp
  have castEq (a b : M) (h : a = b) (u : Tangent M a) :
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (cut A N χ y) b (h ▸ u)) =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (cut A N χ y) b u) := by subst b; rfl
  exact (castEq _ _ e _).trans ((congrArg (@id ℂ) hcomp.symm).trans hh)

theorem radial_error (hχ : cutoff r₀ χ) (hc : smoothCoeff A N c)
    (x y : M) (hx : tube A N x y) (w : E.fiber y) :
    let r := radius A.g y ((N.e y).symm x)
    let s : Field E := fun z => c z y w
    radialOp A N y (fun z => cut A N χ y z • s z) x -
      cut A N χ y x • radialOp A N y s x = ((deriv χ r * r : ℝ) : ℂ) • s x := by
  simp only [radialOp,dite_eq_left hx,radialFormula]
  have h := A.D.leibniz _ (tube_open A N y) _ _ (cut_smooth A N hχ y)
    (coeff_section A N hc y w) x hx (radialVector A N hx)
  rw [radial_cut_derivative A N hχ x y hx] at h
  have h' : covD A.D (fun z => cut A N χ y z • c z y w) x (radialVector A N hx) =
      ((deriv χ (radius A.g y ((N.e y).symm x)) * radius A.g y ((N.e y).symm x) : ℝ) : ℂ) •
        c x y w + cut A N χ y x • covD A.D (fun z => c z y w) x (radialVector A N hx) := h
  rw [h',smul_add,smul_comm (cut A N χ y x) _ (c x y w)]
  abel

section Families
abbrev Param (E : SmoothBundle M ℂ) := M × (Fin E.rank → ℂ)
abbrev parModel (E : SmoothBundle M ℂ) := M.model.prod 𝓘(ℝ,Fin E.rank → ℂ)
abbrev JointScalar (W : Set (M × Param E)) (f : M × Param E → ℂ) :=
  ContMDiffOn (M.model.prod (parModel E)) 𝓘(ℝ,ℂ) ∞ f W

variable {W : Set (M × Param E)} {U : Set M} {a : M}
  {Y : TangentField M} {f : M × Param E → ℂ}
  {s : Param E → Field E}

def partialX (Y : TangentField M) (f : M × Param E → ℂ) (p : M × Param E) : ℂ :=
  mfderiv M.model 𝓘(ℝ,ℂ) (fun x => f (x,p.2)) p.1 (Y p.1)

theorem smooth_partialX (ho : IsOpen W) (hf : JointScalar W f)
    (hu : IsOpen U) (hy : VectorFieldOn M U Y) (sub : ∀ p ∈ W, p.1 ∈ U) :
    JointScalar W (partialX Y f) := by
  intro p hp
  let I := M.model.prod (parModel E)
  let Z := fun q : M × Param E =>
    (⟨q,(Y q.1,0)⟩ : TangentBundle I (M × Param E))
  have hz : ContMDiffAt I (I.prod 𝓘(ℝ, X M × (X M × (Fin E.rank → ℂ)))) ∞ Z p := by
    exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp p
      ((((hy.contMDiffAt (hu.mem_nhds (sub p hp))).comp p contMDiffAt_fst)).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (parModel E) : Param E → Type)
          ).contMDiffAt.comp p contMDiffAt_snd))
  have ht := (hf.contMDiffAt (ho.mem_nhds hp)).contMDiffAt_tangentMap
    (X := Z p) (m := ∞) (by simp)
  have H := (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).contMDiffAt.comp p
    (ht.comp p hz)
  apply ContMDiffAt.contMDiffWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hp] with q hq
  have hd := (hf.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt M.model I (fun z => (z,q.2)) q.1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have e := mfderiv_comp_apply q.1 hd hg (Y q.1)
  rw [mfderiv_prod_left] at e
  exact e

theorem js_mul {g : M × Param E → ℂ} (hf : JointScalar W f) (hg : JointScalar W g) :
    JointScalar W (fun p => f p * g p) := by
  have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := by fun_prop
  exact hm.contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

def slice (W : Set (M × Param E)) (p : Param E) := {z | (z,p) ∈ W}

theorem slice_open (ho : IsOpen W) (p : Param E) : IsOpen (slice W p) :=
  ho.preimage (continuous_id.prodMk continuous_const)

theorem js_slice (hf : JointScalar W f) (p : Param E) :
    ScalarOn M (slice W p) (fun z => f (z,p)) :=
  hf.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ h => h)

/-- Smooth sections in the spatial variable with jointly smooth components
    in one fixed bundle frame. Parameters include the input vector coordinates. -/
structure Family (W : Set (M × Param E)) (a : M) (s : Param E → Field E) : Prop where
  sec : ∀ p, E.SectionOn (slice W p) (s p)
  joint : ∀ i, JointScalar W (fun q => E.coord a q.1 (s q.2 q.1) i)

theorem Family.add {t : Param E → Field E} (hs : Family W a s) (ht : Family W a t) :
    Family W a (fun p z => s p z + t p z) := by
  refine ⟨fun p => section_sum (hs.sec p) (ht.sec p), fun i => ?_⟩
  simp only [map_add,Pi.add_apply]
  exact (hs.joint i).add (ht.joint i)

theorem Family.scale (hf : JointScalar W f) (hs : Family W a s) :
    Family W a (fun p z => f (z,p) • s p z) := by
  refine ⟨fun p => section_scale (js_slice hf p) (hs.sec p), fun i => ?_⟩
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  exact js_mul hf (hs.joint i)

theorem Family.fixed (u : Field E) (h : E.SectionOn U u)
    (sub : ∀ q ∈ W, q.1 ∈ U) (ha : U ⊆ E.patch a) :
    Family W a (fun _ => u) :=
  ⟨fun _ d i => (h d i).mono (fun _ hx => ⟨sub _ hx.1,hx.2⟩),
   fun i => (h a i).comp contMDiffOn_fst (fun q hq => ⟨sub q hq,ha (sub q hq)⟩)⟩

theorem Family.sum {ι : Type} (J : Finset ι) (t : ι → Param E → Field E)
    (h : ∀ i, Family W a (t i)) : Family W a (fun p z => ∑ i ∈ J, t i p z) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    constructor
    · exact fun p => section_finite (fun i => t i p) (fun i => (h i).sec p) ∅
    · intro i
      simp only [Finset.sum_empty,map_zero,Pi.zero_apply]
      exact contMDiffOn_const
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem D_sum {ι : Type} (J : Finset ι) (t : ι → Field E) (hu : IsOpen U)
    (h : ∀ i, E.SectionOn U (t i)) {x : M} (hx : x ∈ U) (v : Tangent M x) :
    covD A.D (fun z => ∑ i ∈ J, t i z) x v = ∑ i ∈ J, covD A.D (t i) x v := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact covD_zero_on A hu (fun _ _ => rfl) hx _
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    unfold covD
    rw [A.D.add U hu _ _ (h i) (section_finite t h J) x hx]
    rfl

theorem Family.diff (ho : IsOpen W) (hs : Family W a s)
    (hu : IsOpen U) (ha : U ⊆ E.patch a) (sub : ∀ q ∈ W, q.1 ∈ U)
    (hy : VectorFieldOn M U Y) :
    Family W a (fun p => bundleNabla A.D Y (s p)) := by
  let u := frameVec E a
  let f := fun i (q : M × Param E) => E.coord a q.1 (s q.2 q.1) i
  have he (i) : E.SectionOn U (u i) := fun b j =>
    (frameVec_smooth a i b j).mono (fun _ h => ⟨ha h.1,h.2⟩)
  have hd (i) : E.SectionOn U (bundleNabla A.D Y (u i)) :=
    A.D.smooth U hu _ _ (he i) hy
  have H := Family.sum Finset.univ _ (fun i =>
    (Family.scale (smooth_partialX ho (hs.joint i) hu hy sub)
      (Family.fixed _ (he i) sub ha)).add
    (Family.scale (hs.joint i) (Family.fixed _ (hd i) sub ha)))
  refine ⟨fun p => A.D.smooth _ (slice_open ho p) _ _ (hs.sec p)
    (hy.mono (fun _ h => sub _ h)), fun j => (H.joint j).congr ?_⟩
  rintro ⟨x,p⟩ hx
  let t := fun i z => f i (z,p) • u i z
  have h (i) := section_scale (js_slice (hs.joint i) p) ((Family.fixed _ (he i) sub ha).sec p)
  have e := D_sum A Finset.univ t (slice_open ho p) h (show x ∈ slice W p from hx) (Y x)
  have eq : (fun z => ∑ i, t i z) = s p := funext fun z => frame_sum a z _
  rw [eq] at e
  dsimp only [bundleNabla]
  rw [e]
  apply congrArg (fun v => E.coord a x v j)
  apply Finset.sum_congr rfl
  intro i _
  exact A.D.leibniz _ (slice_open ho p) _ _ (js_slice (hs.joint i) p)
    ((Family.fixed _ (he i) sub ha).sec p) x hx _

theorem Family.potential (hs : Family W a s) (hu : IsOpen U)
    (ha : U ⊆ E.patch a) (sub : ∀ q ∈ W, q.1 ∈ U) :
    Family W a (fun p z => A.V z (s p z)) := by
  have he (i) : E.SectionOn U (frameVec E a i) := fun b j =>
    (frameVec_smooth a i b j).mono (fun _ h => ⟨ha h.1,h.2⟩)
  have H := Family.sum Finset.univ _ (fun i => Family.scale (hs.joint i)
    (Family.fixed _ (A.smooth U hu _ (he i)) sub ha))
  simp only [← map_smul,← map_sum,frame_sum] at H
  exact H

end Families

section Trace
open TensorCalculus Transport.Native
variable {x a : M} {U : Set M} {s : Field E} {Y Z : TangentField M}

def Hess (s : Field E) (Y : TangentField M) (x : M) (v : Tangent M x) :=
  covD A.D (bundleNabla A.D Y s) x v - covD A.D s x (leviCivita A.g Y x v)

theorem D_real (s : Field E) (x : M) (r : ℝ) (v : Tangent M x) :
    covD A.D s x (r • v) = (r : ℂ) • covD A.D s x v := by
  unfold covD
  rw [map_smul]
  rfl

theorem Hess_sum (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    {ι : Type} (t : ι → TangentField M) (ht : ∀ i, VectorFieldOn M U (t i))
    (J : Finset ι) (v : Tangent M x) :
    VectorFieldOn M U (∑ i ∈ J, t i) ∧
    Hess A s (∑ i ∈ J, t i) x v = ∑ i ∈ J, Hess A s (t i) x v := by
  classical
  have hl (Y : TangentField M) :
      leviCivita A.g Y x v = nabla A.g (extend x v) Y x := by rw [nabla,extend_self]
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have hz : VectorFieldOn M U (0 : TangentField M) := (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace M.model : M → Type)).contMDiffOn
    refine ⟨hz,?_⟩
    have hd := diff_of_smooth ho hx hz
    have h := nabla_add_right A.g (diff_extend v) hd hd
    rw [zero_add] at h
    have h0 : ∀ z ∈ U, bundleNabla A.D 0 s z = 0 := by
      intro z _
      exact map_zero (A.D.D s z)
    rw [Hess,hl,left_eq_add.mp h,covD_zero_on A ho h0 hx]
    exact sub_eq_zero.mpr (map_zero (A.D.D s x)).symm
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih.2]
    refine ⟨(ht i).add_section ih.1,?_⟩
    let B := (∑ j ∈ J, t j)
    have e : bundleNabla A.D (t i + B) s =
        fun z => bundleNabla A.D (t i) s z + bundleNabla A.D B s z := by
      funext z
      exact map_add (A.D.D s z) _ _
    unfold Hess
    rw [e,hl,hl (t i),hl B,nabla_add_right A.g (diff_extend v)
      (diff_of_smooth ho hx (ht i)) (diff_of_smooth ho hx ih.1)]
    have e1 : covD A.D (fun z => bundleNabla A.D (t i) s z + bundleNabla A.D B s z) x v =
        covD A.D (bundleNabla A.D (t i) s) x v + covD A.D (bundleNabla A.D B s) x v := by
      unfold covD
      rw [A.D.add U ho (bundleNabla A.D (t i) s) (bundleNabla A.D B s) (A.D.smooth U ho _ _ hs (ht i)) (A.D.smooth U ho _ _ hs ih.1) x hx]
      rfl
    have e2 (u w : Tangent M x) : covD A.D s x (u+w) = covD A.D s x u + covD A.D s x w :=
      map_add (A.D.D s x) u w
    rw [e1,e2]
    abel

theorem Hess_scale (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    {f : M → ℝ} (hf : ScalarOn M U f) (hy : VectorFieldOn M U Y) (v : Tangent M x) :
    Hess A s (f • Y) x v = (f x : ℂ) • Hess A s Y x v := by
  have he : bundleNabla A.D (f • Y) s =
      fun z => (f z : ℂ) • bundleNabla A.D Y s z := funext fun z => D_real A _ _ _ _
  have he' : leviCivita A.g (f • Y) x v =
      d f x v • Y x + f x • leviCivita A.g Y x v := by
    simpa only [nabla,extend_self,act] using nabla_leibniz A.g (diff_scalar_on ho hx hf)
      (diff_extend v) (diff_of_smooth ho hx hy)
  have hf' : ScalarOn M U (fun z => (f z : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hf
  have de : @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun z => (f z : ℂ)) x v) = (d f x v : ℂ) := by
    have h := mfderiv_comp_apply x (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt
      (n := ∞) |>.mdifferentiableAt (by simp)) (diff_scalar_on ho hx hf) v
    rw [mfderiv_eq_fderiv,Complex.ofRealCLM.fderiv] at h
    exact h
  have e := A.D.leibniz U ho _ _ hf' (A.D.smooth U ho _ _ hs hy) x hx v
  rw [de] at e
  have e1 : covD A.D (fun z => (f z : ℂ) • bundleNabla A.D Y s z) x v =
      (d f x v : ℂ) • covD A.D s x (Y x) +
      (f x : ℂ) • covD A.D (bundleNabla A.D Y s) x v := e
  have e2 (u w : Tangent M x) : covD A.D s x (u+w) = covD A.D s x u + covD A.D s x w :=
    map_add (A.D.D s x) u w
  rw [Hess,he,he',e1,e2,D_real,D_real,Hess,smul_sub]
  abel

/-- Expand the second Hessian argument in a fixed chart. The two derivatives of
    the scalar coefficient cancel in `Hess_scale`. -/
theorem Hess_expand (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (hy : VectorFieldOn M U Y) (ha : U ⊆ (chart a).source) (v : Tangent M x) :
    Hess A s Y x v = ∑ i, (coframe a i x (Y x) : ℂ) • Hess A s (coordField a i) x v := by
  let f := fun i z => coframe a i z (Y z)
  let t := fun i => f i • coordField a i
  have hf (i) : ScalarOn M U (f i) := coframe_smooth i U ho ha Y hy
  have hX (i) : VectorFieldOn M U (coordField a i) := (extend_smooth a _).mono ha
  have ht (i) : VectorFieldOn M U (t i) := (hf i).smul_section (hX i)
  obtain ⟨hz,h⟩ := Hess_sum A ho hx hs t ht Finset.univ v
  have eq : ∀ z ∈ U, Y z = (∑ i, t i) z := by
    intro z hz
    rw [Finset.sum_apply]
    exact (coframe_span (ha hz) (Y z)).symm
  have e : Hess A s Y x v = Hess A s (∑ i, t i) x v := by
    have el := nabla_congr A.g (extend x v) (eventuallyEq_of_mem (ho.mem_nhds hx) eq)
    simp only [nabla,extend_self] at el
    have ed := A.D.locality U ho (bundleNabla A.D Y s) (bundleNabla A.D (∑ i, t i) s)
      (A.D.smooth U ho _ _ hs hy) (A.D.smooth U ho _ _ hs hz)
      (fun z hz => by simp only [bundleNabla,eq z hz]) x hx
    unfold Hess covD
    rw [el,ed]
  rw [e,h]
  exact Finset.sum_congr rfl fun i _ => Hess_scale A ho hx hs (hf i) (hX i) v

theorem Hess_sharp (ho : IsOpen U) (hx : x ∈ U) (s : Field E)
    (hy : VectorFieldOn M U Y) (α : Cotangent M x) :
    Hess A s Y x (sharp A.g x α) = ∑ i, ∑ j,
      ((gram A.g x (basis x))⁻¹ i j : ℂ) • (α (basis x j) : ℂ) • Hess A s Y x (basis x i) := by
  let T := leviLinear A.g (diff_of_smooth ho hx hy)
  have h (v : Tangent M x) : leviCivita A.g Y x v = T v := rfl
  have ds (t : Field E) {ι : Type} (J : Finset ι) (w : ι → Tangent M x) :
      covD A.D t x (∑ i ∈ J, w i) = ∑ i ∈ J, covD A.D t x (w i) := by
    exact map_sum (A.D.D t x) w J
  simp only [Hess,h,sharp,map_sum,map_smul,ds,D_real,
    mul_smul,smul_sub,Finset.sum_sub_distrib]

/-- Contract against the coordinate fields and the metric duals of their coframe. -/
theorem rough_chart (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (ha : x ∈ (chart a).source) :
    roughLaplacian A.g A.D s x =
      -∑ k, Hess A s (coordField a k) x (raised A.g (coframe a k) x) := by
  have h (j : Fin M.dim) (v : Tangent M x) :
      Hess A s (coordField x j) x v =
        ∑ k, (coframe a k x (basis x j) : ℂ) • Hess A s (coordField a k) x v := by
    let V := (U ∩ (chart a).source) ∩ (chart x).source
    have hv : IsOpen V := (ho.inter (isOpen_extChartAt_source a)).inter
      (isOpen_extChartAt_source x)
    have hm : x ∈ V := ⟨⟨hx,ha⟩,mem_extChartAt_source _⟩
    have ht : E.SectionOn V s := fun b i => (hs b i).mono (fun _ hz => ⟨hz.1.1.1,hz.2⟩)
    have hY : VectorFieldOn M V (coordField x j) := (extend_smooth x _).mono inter_subset_right
    have he := Hess_expand A hv hm ht hY (a := a) (fun _ hz => hz.1.2) v
    rwa [show coordField x j x = basis x j from extend_self _ _] at he
  have hh (k : Fin M.dim) := Hess_sharp A (isOpen_extChartAt_source a) ha s
    (show VectorFieldOn M (chart a).source (coordField a k) from extend_smooth a _)
    (coframe a k x)
  change -(∑ i, ∑ j, ((gram A.g x (basis x))⁻¹ i j : ℂ) •
    Hess A s (coordField x j) x (basis x i)) = _
  simp only [h,raised,hh,Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm (f := fun k i => ∑ j, ((gram A.g x (basis x))⁻¹ i j : ℂ) •
    (coframe a k x (basis x j) : ℂ) • Hess A s (coordField a k) x (basis x i))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end Trace

section Assembly
variable {W : Set (M × Param E)} {a b : M} {s t : Param E → Field E}

theorem Family.neg (hs : Family W a s) : Family W a (fun p z => -s p z) := by
  simpa only [neg_one_smul] using
    Family.scale (f := fun _ => (-1:ℂ)) contMDiffOn_const hs

theorem Family.sub (hs : Family W a s) (ht : Family W a t) :
    Family W a (fun p z => s p z - t p z) := by
  simpa only [sub_eq_add_neg] using hs.add ht.neg

theorem Family.applyL (ho : IsOpen W) (hs : Family W a s)
    (sub : ∀ q ∈ W, q.1 ∈ patch E a) :
    Family W a (fun p => L A (s p)) := by
  let U := patch E a
  have hu : IsOpen U := (isOpen_extChartAt_source a).inter (E.opened a)
  have ha : U ⊆ E.patch a := inter_subset_right
  let X := fun k => TensorCalculus.raised A.g (TensorCalculus.coframe a k)
  let Y := coordField a
  have hX (k) : VectorFieldOn M U (X k) :=
    (TensorCalculus.raised_smooth A.g (isOpen_extChartAt_source a)
      (TensorCalculus.coframe_smooth (x := a) k)).mono inter_subset_left
  have hY (k) : VectorFieldOn M U (Y k) :=
    (Transport.Native.extend_smooth a _).mono inter_subset_left
  have H (k) : Family W a (fun p z => Hess A (s p) (Y k) z (X k z)) :=
    (Family.diff A ho (Family.diff A ho hs hu ha sub (hY k)) hu ha sub (hX k)).sub
      (Family.diff A ho hs hu ha sub (TensorCalculus.nabla_smooth A.g hu (hX k) (hY k)))
  have h := (Family.sum Finset.univ _ H).neg.add (Family.potential A hs hu ha sub)
  have e (z : M) (p : Param E) (hz : (z,p) ∈ W) :=
    rough_chart A (slice_open ho p) (show z ∈ slice W p from hz) (hs.sec p) (sub _ hz).1
  constructor
  · intro p d i
    apply (h.sec p d i).congr
    intro z hz
    rw [L,e z p hz.1]
  · intro i
    apply (h.joint i).congr
    intro q hq
    rw [L,e _ _ hq]

def window (a b : M) : Set (M × Param E) :=
  {q | q.1 ∈ patch E a ∧ q.2.1 ∈ patch E b ∧ tube A N q.1 q.2.1}

theorem window_open (G : Properties A N) (a b : M) : IsOpen (window A N a b) := by
  have h (z : M) : IsOpen (patch E z) := (isOpen_extChartAt_source z).inter (E.opened z)
  exact ((h a).preimage continuous_fst).inter
    (((h b).preimage (continuous_fst.comp continuous_snd)).inter
      ((open_of_joint N G.joint).preimage
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

def localSec (c : Coeff E) (b : M) (p : Param E) : Field E :=
  fun z => c z p.1 ((E.coord b p.1).symm p.2)

theorem chart_joint (a b : M) :
    ContMDiffOn (M.model.prod (parModel E)) 𝓘(ℝ,X M × X M) ∞
      (fun q : M × Param E => (chart a q.1,chart b q.2.1)) (window A N a b) := by
  apply ContMDiffOn.prodMk_space
  · intro q hq
    exact ((contMDiffAt_extChartAt' (I := M.model) (x := a)
      (by simpa only [extChartAt_source] using hq.1.1)).comp q contMDiffAt_fst).contMDiffWithinAt
  · intro q hq
    exact ((contMDiffAt_extChartAt' (I := M.model) (x := b)
      (by simpa only [extChartAt_source,Function.comp_apply] using hq.2.1.1)).comp q
        (contMDiffAt_fst.comp q contMDiffAt_snd)).contMDiffWithinAt

theorem coeff_family (hc : smoothCoeff A N c) (a b : M) :
    Family (window A N a b) a (localSec c b) := by
  have hu (j : Fin E.rank) : Family (window A N a b) a
      (fun p z => c z p.1 (frameVec E b j p.1)) := by
    refine ⟨fun p d i => (coeff_section A N hc p.1 (frameVec E b j p.1) d i).mono
      (fun _ h => ⟨h.1.2.2,h.2⟩),fun i => ?_⟩
    have h := (contMDiffOn_iff_contDiffOn.mpr (hc a b i j)).comp (chart_joint A N a b) (by
      intro q hq
      refine ⟨⟨q.1,⟨hq.1,trivial⟩,rfl⟩,⟨q.2.1,⟨hq.2.1,trivial⟩,rfl⟩,?_⟩
      dsimp only
      rw [(chart a).left_inv hq.1.1,(chart b).left_inv hq.2.1.1]
      exact hq.2.2)
    apply h.congr
    intro q hq
    dsimp only [Function.comp_apply,entry,frameVec]
    rw [(chart a).left_inv hq.1.1,(chart b).left_inv hq.2.1.1]
  have hv (j : Fin E.rank) : JointScalar (window A N a b) (fun q => q.2.2 j) :=
    (ContinuousLinearMap.proj j : (Fin E.rank → ℂ) →L[ℝ] ℂ).contDiff.contMDiff.comp_contMDiffOn
      (contMDiff_snd.comp contMDiff_snd).contMDiffOn
  have H := Family.sum Finset.univ _ (fun j => Family.scale (hv j) (hu j))
  have e (p : Param E) (z : M) : ∑ j, p.2 j • c z p.1 (frameVec E b j p.1) =
      localSec c b p z := by
    simp only [← map_smul,← map_sum,localSec]
    have h := frame_sum b p.1 ((E.coord b p.1).symm p.2)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h]
  simp only [e] at H
  exact H

def rad (q : M × Param E) := radius A.g q.2.1 ((N.e q.2.1).symm q.1)

theorem rad_reg (G : Properties A N) (a b : M) :
    ContinuousOn (rad A N) (window A N a b) ∧
    ContMDiffOn (M.model.prod (parModel E)) 𝓘(ℝ,ℝ) ∞
      (fun q => rad A N q ^ 2) (window A N a b) := by
  let F := fun q : M × Param E => ((1:ℝ),chart a q.1,chart b q.2.1)
  let R := extendedRadius A N a b
  have hF : ContMDiffOn (M.model.prod (parModel E)) 𝓘(ℝ,SpaceTime M) ∞ F (window A N a b) :=
    contMDiffOn_const.prodMk_space (chart_joint A N a b)
  have hm : MapsTo F (window A N a b) (patchTime E a b) := fun q hq =>
    ⟨(show (0:ℝ) < 1 from zero_lt_one),⟨q.1,⟨hq.1,trivial⟩,rfl⟩,⟨q.2.1,⟨hq.2.1,trivial⟩,rfl⟩⟩
  have e (q) (hq : q ∈ window A N a b) : rad A N q = R (F q) := by
    dsimp only [F,R,extendedRadius,rad]
    rw [(chart a).left_inv hq.1.1,(chart b).left_inv hq.2.1.1,ite_eq_left hq.2.2]
  refine ⟨((G.continuous a b).comp hF.continuousOn hm).congr e,?_⟩
  have hd : ContDiffOn ℝ ∞ (fun p => R p ^ 2) (patchTime E a b ∩ {p | R p < r₀}) :=
    fun p hp => (G.square a b p hp.1 hp.2).mono inter_subset_left
  apply ((contMDiffOn_iff_contDiffOn.mpr hd).comp hF (fun q hq =>
    ⟨hm hq,show R (F q) < r₀ by rw [← e q hq]; exact hq.2.2.2⟩)).congr
  intro q hq
  exact congrArg (· ^ 2) (e q hq)

theorem cut_joint (G : Properties A N) (hχ : cutoff r₀ χ) (a b : M) :
    JointScalar (window A N a b) (fun q => cut A N χ q.2.1 q.1) := by
  obtain ⟨hr,hs⟩ := rad_reg A N G a b
  have h : ContMDiffOn (M.model.prod (parModel E)) 𝓘(ℝ,ℝ) ∞
      (χ ∘ rad A N) (window A N a b) := by
    intro q hq
    by_cases hz : rad A N q = 0
    · apply (contMDiffWithinAt_const (c := (1:ℝ))).congr_of_eventuallyEq_of_mem _ hq
      exact (show Tendsto _ _ _ from hr q hq).eventually (hz.symm ▸ hχ.2.1)
    have ht : ContDiffAt ℝ ∞ Real.sqrt (rad A N q ^ 2) :=
      contDiffAt_id.sqrt (pow_ne_zero 2 hz)
    have hd := ht.contMDiffAt.comp_contMDiffWithinAt q (hs q hq)
    have he : Real.sqrt ∘ (fun z => rad A N z ^ 2) = rad A N :=
      funext fun _ => Real.sqrt_sq (Real.sqrt_nonneg _)
    rw [he] at hd
    exact hχ.1.contMDiff.contMDiffAt.comp_contMDiffWithinAt q hd
  exact Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn h

theorem Family.size_cont (hs : Family W a s) (sub : ∀ q ∈ W, q.1 ∈ E.patch a) :
    ContinuousOn (fun q => size A q.1 (s q.2 q.1)) W := by
  have hc (i j : Fin E.rank) : ContinuousOn
      (fun q => A.h.h q.1 (frameVec E a i q.1) (frameVec E a j q.1)) W :=
    (A.h.smooth _ (E.opened a) _ _ (frameVec_smooth a i) (frameVec_smooth a j)
      ).continuousOn.comp continuous_fst.continuousOn (fun _ h => sub _ h)
  have he : ContinuousOn (fun q => A.h.h q.1 (s q.2 q.1) (s q.2 q.1)) W := by
    simp_rw [pair_expansion A a]
    intro q hq
    have h (i) := (hs.joint i).continuousOn q hq
    exact tendsto_finsetSum _ fun i _ =>
      (h i).tendsto.mul (tendsto_finsetSum _ fun j _ => (h j).tendsto.mul (hc j i q hq).tendsto).star
  exact (Complex.continuous_re.comp_continuousOn he).sqrt

theorem size_mul (x : M) (w : E.fiber x) (k : ℂ) :
    size A x (k • w) = ‖k‖ * size A x w := by
  let : Norm (E.fiber x) := ⟨size A x⟩
  exact (InnerProductSpace.Core.toSeminormedSpaceCore (fiberCore A x)).norm_smul k w

theorem err_cont (G : Properties A N) (hχ : cutoff r₀ χ) (hc : smoothCoeff A N c)
    (a b : M) :
    ContinuousOn (fun q : M × Param E =>
      err A N χ c (q.1,q.2.1) ((E.coord b q.2.1).symm q.2.2)) (window A N a b) := by
  let W := window A N a b
  have ho := window_open A N G a b
  have sub : ∀ q ∈ W, q.1 ∈ patch E a := fun _ h => h.1
  have sub' : ∀ q ∈ W, q.1 ∈ E.patch a := fun _ h => h.1.2
  have hs := coeff_family A N hc a b
  have hf := cut_joint A N G hχ a b
  have hu := Family.scale hf (Family.applyL A ho hs sub)
  have hv := (Family.applyL A ho (Family.scale hf hs) sub).sub hu
  have hr := (rad_reg A N G a b).1
  have ht : ContinuousOn (fun q => ‖((deriv χ (rad A N q) * rad A N q : ℝ) : ℂ)‖ *
      size A q.1 (localSec c b q.2 q.1)) W :=
    (Complex.continuous_ofReal.comp_continuousOn
      (((hχ.1.continuous_deriv (by simp)).comp_continuousOn hr).mul hr)).norm.mul
        (Family.size_cont A hs sub')
  apply ((Family.size_cont A hu sub').sup ((Family.size_cont A hv sub').sup ht)).congr
  intro q hq
  dsimp only [err,localSec,rad]
  rw [radial_error A N hχ hc q.1 q.2.1 hq.2.2, size_mul A _ _ ((deriv χ _ * _ : ℝ) : ℂ)]
  rfl

end Assembly

end Bounds

open Bounds in
theorem cutoffBounds : cutoffBoundsType := by
  intro M E A μ r₀ N χ hχ c hc
  have G := normalGeometry A μ N
  apply bounds_of_continuity A N G hχ hc
  intro b q hq hb
  let F := fun z : Input E => (z.1.1,z.1.2,z.2)
  have hf : Continuous F :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hm : F q ∈ window A N q.1.1 b :=
    ⟨⟨mem_extChartAt_source _,E.covers _⟩,hb,hq⟩
  exact ((err_cont A N G hχ hc q.1.1 b).continuousAt
    ((window_open A N G q.1.1 b).mem_nhds hm)).comp (f := F) hf.continuousAt

end IndexGeometry.GEO12.Heat.Radial.C0303
end
