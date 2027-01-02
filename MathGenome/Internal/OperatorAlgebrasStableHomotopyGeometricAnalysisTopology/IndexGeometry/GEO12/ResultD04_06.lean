import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HuiskenTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HuiskenFirstVariation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow Filter
namespace IndexGeometry.GEO12.Huisken
open MeanVariation
open HuiskenTransport (weightedArea)
open HuiskenVariation (metricRate areaRate)
open private normalEx intNE temporal smoothRep center mixed firstRep sliceRep
  jacobi gramPos from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

variable {M : Manifold} {m : ℕ} {F : ℝ → M → Ambient m} {I : Set ℝ} {t t₀ : ℝ}

def velocity (I : Set ℝ) (F : ℝ → M → Ambient m) (t : ℝ) (x : M) :=
  derivWithin (fun s => F s x) I t

theorem velocity_deriv (h : smoothMCF I F) (ht : t ∈ I) (x : M) :
    HasDerivWithinAt (fun s => F s x) (velocity I F t x) I t := by
  have a := temporal ((smoothRep h ht x).differentiableWithinAt (by simp))
  have b := a.differentiableWithinAt
  simp only [Function.comp_apply, center] at b
  exact b.hasDerivWithinAt

def drift (I : Set ℝ) (F : ℝ → M → Ambient m) (t : ℝ) (x₀ : Ambient m)
    (τ : ℝ) (x : M) := velocity I F t x + (2 * τ)⁻¹ • (F t x - x₀)

theorem defect_pair (h : smoothMCF I F) (ht : t ∈ I) (x₀ : Ambient m) (τ : ℝ) (x : M) :
    ⟪defect (F t) x₀ τ x, drift I F t x₀ τ x⟫_ℝ = ‖defect (F t) x₀ τ x‖ ^ 2 := by
  have hn := normalEx (h.2.2.2 t ht).1 x
  have hv : ⟪velocity I F t x,hn.choose⟫_ℝ = scalarMean (F t) x hn.choose :=
    (h.2.2.2 t ht).2 x _ hn.choose_spec
  rw [← real_inner_self_eq_norm_sq, real_inner_comm]
  simp only [defect, drift, perp, meanVector, dite_eq_left hn, inner_add_right,
    real_inner_smul_right, inner_add_left, real_inner_smul_left, hv,
    real_inner_self_eq_norm_sq hn.choose, hn.choose_spec.1, one_pow, mul_one]

theorem kernel_deriv {f : ℝ → Ambient m} {v : Ambient m}
    (hf : HasDerivWithinAt f v I t) (ht : t < t₀) (x₀ : Ambient m) :
    let c := (2 * (t₀ - t))⁻¹
    HasDerivWithinAt (fun s => huiskenKernel x₀ t₀ s (f s))
      (((m : ℝ) * c - c * ⟪f t - x₀, v + c • (f t - x₀)⟫_ℝ) *
        huiskenKernel x₀ t₀ t (f t)) I t := by
  have ht' := sub_pos.mpr ht
  have a : HasDerivWithinAt (fun s => t₀ - s) (-1) I t :=
    (hasDerivWithinAt_id t I).const_sub t₀
  have hp : 4 * Real.pi * (t₀ - t) ≠ 0 := by positivity
  have b := (a.const_mul (4 * Real.pi)).rpow_const (p := -(m : ℝ) / 2) (Or.inl hp)
  have d := ((hf.sub_const x₀).norm_sq.neg.div (a.const_mul 4)
    (show 4 * (t₀ - t) ≠ 0 by positivity)).exp
  dsimp only [huiskenKernel]
  convert b.mul d using 1
  rw [Real.rpow_sub_one hp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [Pi.div_apply, Pi.neg_apply]
  have := Real.pi_pos
  field_simp
  ring

theorem differential_deriv (h : smoothMCF I F) (ht : t ∈ I) (x : M) (v : Tangent M x) :
    HasDerivWithinAt (fun s => differential (F s) x v)
      (differential (velocity I F t) x v) I t := by
  let e := extChartAt M.model x
  have a := mixed h.1 h.2.1 ht (smoothRep h ht x) (velocity I F t ∘ e.symm)
    (fun z => velocity_deriv h ht (e.symm z))
  rw [firstRep (x := x) (y := x) (f := velocity I F t) (mem_extChartAt_source x)
    (a.1.differentiableAt (by simp))]
  have eq (s) (hs : s ∈ I) := firstRep (x := x) (y := x) (f := F s) (mem_extChartAt_source x)
    ((sliceRep h hs x).differentiableAt (by simp)) v
  exact (a.2.1 (components x x v)).congr_of_eventuallyEq
    (eventually_mem_nhdsWithin.mono eq) (eq t ht)

theorem area_deriv (h : smoothMCF I F) (ht : t ∈ I) (x : M) (b : Frame M x) :
    HasDerivWithinAt (fun s => Real.sqrt (inducedGram (F s) x b).det)
      (areaRate (F t) (velocity I F t) x b * Real.sqrt (inducedGram (F t) x b).det) I t := by
  have pos := gramPos (h.2.2.2 t ht).1 x b
  have d := jacobi (B := fun s => inducedGram (F s) x b)
    (C := metricRate (F t) (velocity I F t) x b) (isUnit_iff_ne_zero.mpr pos.ne')
    (fun i j => (differential_deriv h ht x (b i)).inner ℝ (differential_deriv h ht x (b j)))
  convert d.sqrt pos.ne' using 1
  unfold areaRate
  have hv := Real.sqrt_pos.mpr pos
  field_simp
  rw [Real.sq_sqrt pos.le]

/-- Logarithmic rate of the Gaussian times the area density. -/
def rate (I : Set ℝ) (F : ℝ → M → Ambient m) (t : ℝ) (x₀ : Ambient m)
    (τ : ℝ) (x : M) :=
  let c := (2 * τ)⁻¹
  areaRate (F t) (velocity I F t) x (basis x) + (m : ℝ) * c -
    c * ⟪F t x - x₀, drift I F t x₀ τ x⟫_ℝ

theorem weighted_deriv (h : smoothMCF I F) (ht : t ∈ I) (h₀ : t < t₀)
    (x₀ : Ambient m) (x : M) :
    HasDerivWithinAt (weightedArea F x₀ t₀ x (basis x))
      (rate I F t x₀ (t₀ - t) x * weightedArea F x₀ t₀ x (basis x) t) I t := by
  have a := kernel_deriv (velocity_deriv h ht x) h₀ x₀
  convert a.mul (area_deriv h ht x (basis x)) using 1
  · rfl
  unfold weightedArea rate drift
  ring

open private gramChange from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

theorem weighted_deriv_frame (h : smoothMCF I F) (ht : t ∈ I) (h₀ : t < t₀)
    (x₀ : Ambient m) (x : M) (b : Frame M x) :
    HasDerivWithinAt (weightedArea F x₀ t₀ x b)
      (rate I F t x₀ (t₀ - t) x * weightedArea F x₀ t₀ x b t) I t := by
  have eq : weightedArea F x₀ t₀ x b =
      fun s => |((basis x).toMatrix b).det| * weightedArea F x₀ t₀ x (basis x) s := by
    funext s
    unfold weightedArea
    rw [gramChange (F s) x (basis x) b, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    ring
  rw [eq, mul_left_comm]
  exact (weighted_deriv h ht h₀ x₀ x).const_mul _

/-- A pointwise normal for use in the integrated first variation. -/
def normal (f : M → Ambient m) (x : M) : Ambient m := by
  classical
  exact if h : ∃ n, unitNormal f x n then h.choose else 0

theorem normal_unit {f : M → Ambient m} (hf : hypersurface f) (x : M) :
    unitNormal f x (normal f x) := by
  have he := normalEx hf x
  rw [normal, dite_eq_left he]
  exact he.choose_spec

theorem defect_scalar (h : smoothMCF I F) (ht : t ∈ I) (x₀ : Ambient m) (τ : ℝ) (x : M) :
    let n := normal (F t) x
    (scalarMean (F t) x n + (2 * τ)⁻¹ * ⟪F t x - x₀,n⟫_ℝ) *
      ⟪drift I F t x₀ τ x,n⟫_ℝ = ‖defect (F t) x₀ τ x‖ ^ 2 := by
  rw [← defect_pair h ht, real_inner_comm]
  have he := normalEx (h.2.2.2 t ht).1 x
  simp only [normal, defect, meanVector, perp, dite_eq_left he, inner_add_right,
    real_inner_smul_right]
  ring

open private invSmooth slice from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

theorem velocity_smooth (h : smoothMCF I F) (ht : t ∈ I) :
    ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ (velocity I F t) := by
  intro x
  let e := extChartAt M.model x
  let p := e x
  let S : Set (ℝ × Model M) := I ×ˢ Set.univ
  let f := fun q : ℝ × Model M => F q.1 (e.symm q.2)
  have hi := invSmooth (h.2.2.2 t ht).1.2.1 x
  have ha : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun q : ℝ × Model M => (q.1,e.symm q.2)) (t,p) :=
    contMDiffAt_fst.prodMk (hi.comp (f := Prod.snd) (t,p) contMDiffAt_snd)
  have hf : ContDiffWithinAt ℝ ∞ f S (t,p) := by
    apply contMDiffWithinAt_iff_contDiffWithinAt.mp
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (h.2.2.1 (t,e.symm p) ⟨ht,trivial⟩).comp (t,p) (ha.contMDiffWithinAt (s := S))
      (by intro q hq; exact And.intro hq.1 (Set.mem_univ _))
  have ui := uniqueDiffOn_convex h.1.convex (intNE h.1 h.2.1)
  have hu : UniqueDiffOn ℝ S := ui.prod uniqueDiffOn_univ
  have hd : ContDiffWithinAt ℝ ∞ (fun q => fderivWithin ℝ f S q (1,0)) S (t,p) :=
    (hf.fderivWithin_right hu (by simp) ⟨ht,trivial⟩).clm_apply contDiffWithinAt_const
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  apply ContDiffAt.contDiffWithinAt
  apply (slice ht hd).congr_of_eventuallyEq
  have he : ∀ᶠ q in 𝓝[S] (t,p), ContDiffWithinAt ℝ 1 f S q := by
    have hp : (t,p) ∈ S := ⟨ht,trivial⟩
    simpa only [Set.insert_eq_of_mem hp] using
      (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hz : Tendsto (fun z => (t,z)) (𝓝 p) (𝓝[S] (t,p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩
  filter_upwards [hz.eventually he] with z hz'
  exact (temporal (f := f) (p := z) (hz'.differentiableWithinAt (by simp))).derivWithin (ui _ ht)

end IndexGeometry.GEO12.Huisken

namespace IndexGeometry.GEO12
open Huisken

/-- Huisken's Gaussian monotonicity identity for closed flows, including
parametrizations with tangential velocity. The weighted first variation
integrates out the tangential component of the drift. -/
theorem huiskenMonotonicity : Specs.IndexGeometry.GEO12.huiskenMonotonicity := by
  intro M m I F h P x₀ t₀ t ht h₀
  have d := HuiskenTransport.transport h P x₀ t₀ t ht h₀ (rate I F t x₀ (t₀ - t))
    (weighted_deriv_frame h.2 ht h₀ x₀)
  have hs := (h.2.2.2.2 t ht).1
  have e := HuiskenVariation.firstVariation h.1 hs _ (velocity_smooth h.2 ht)
    _ (normal_unit hs) P x₀ t₀ t h₀
  have eq : HuiskenTransport.weightedIntegral P (F t) x₀ t₀ t (rate I F t x₀ (t₀ - t)) =
      -dissipation P (F t) x₀ t₀ t := by
    refine e.trans (congrArg Neg.neg ?_)
    exact congrArg (HuiskenVariation.weightedIntegral P (F t) x₀ t₀ t)
      (funext (defect_scalar h.2 ht x₀ (t₀ - t)))
  rw [eq] at d
  exact d

end IndexGeometry.GEO12
