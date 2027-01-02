import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SobolevProductAndChainRules
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SharpSobolev
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeAttain
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D03_06

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.YamabeAttain
open Conformal Geometry

lemma no_loss {Y S t r : ℝ} (hs : 0 < S) (hy : Y < S)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (h : Y * t ^ r + S * (1 - t) ^ r ≤ Y) : t = 1 := by
  by_contra! hne
  have hpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht' hne)
  have aux (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ x ^ r := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hx hx' hr.le hr'
  rcases le_total 0 Y with hY | hY
  · have h₁ := mul_le_mul_of_nonneg_left (aux t ht ht') hY
    have h₂ := mul_le_mul_of_nonneg_left (aux (1-t) hpos.le (by linarith)) hs.le
    linarith [mul_pos (sub_pos.mpr hy) hpos]
  · have h₁ := mul_le_mul_of_nonpos_left (Real.rpow_le_one ht ht' hr.le) hY
    linarith [mul_pos hs (Real.rpow_pos_of_pos hpos r)]

section Mass
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {q : ℝ}

def mass (μ : Measure X) (q : ℝ) (f : X → ℝ) := ∫ x, |f x| ^ q ∂μ

lemma mass_split (hq : 1 < q) {f : ℕ → X → ℝ} {u : X → ℝ}
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (hm : ∀ j, AEStronglyMeasurable (f j) μ)
    (hi : ∀ j, Integrable (fun x => |f j x| ^ q) μ)
    (hu : Integrable (fun x => |u x| ^ q) μ)
    (hn : ∀ j, mass μ q (f j) = 1) :
    Tendsto (fun j => mass μ q (f j - u)) atTop (𝓝 (1 - mass μ q u)) := by
  have hq0 : 0 < q := by linarith
  have hp : ENNReal.ofReal q ≠ 0 := by positivity
  have hf (j) : MemLp (f j) (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff (hm j) hp ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using hi j
  have hb (j) : eLpNorm (f j) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal 1 := by
    rw [← ENNReal.ofReal_toReal (hf j).eLpNorm_ne_top, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hp ENNReal.ofReal_ne_top (hm j)]
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le]
    rw [← mass, hn, Real.one_rpow]
  have hz := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hz' : MemLp u (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff hz hp ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using hu
  have hv (j) : Integrable (fun x => |f j x - u x| ^ q) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le, Pi.sub_apply] using
      ((hf j).sub hz').integrable_norm_rpow hp ENNReal.ofReal_ne_top
  obtain ⟨_,hlim⟩ := FourVolumeAnalysis.AN17.brezisLieb μ q hq f u ht hf ⟨1,hb⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hlim
  have h := norm_integral_le_integral_norm
    (μ := μ) (fun x => |f j x| ^ q - |f j x - u x| ^ q - |u x| ^ q)
  have hd : Integrable (fun x => |f j x| ^ q - |f j x - u x| ^ q) μ := (hi j).sub (hv j)
  rw [integral_sub hd hu, integral_sub (hi j) (hv j), ← mass, hn] at h
  simp only [Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs, ← abs_neg, show -(mass μ q (f j - u) - (1 - mass μ q u)) =
      1 - mass μ q (f j - u) - mass μ q u by ring]
  exact h

end Mass

lemma defect_bound {S A r d t : ℝ} (hs : 0 < S) (hr : 0 ≤ r)
    {v b c : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 t))
    (hb : Tendsto b atTop (𝓝 d)) (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ j, v j ^ r ≤ (A / S + ε) * b j + C * c j) :
    S * t ^ r ≤ A * d := by
  have hε (ε : ℝ) (he : 0 < ε) : t ^ r ≤ (A / S + ε) * d := by
    obtain ⟨C,hC⟩ := h ε he
    simpa using le_of_tendsto_of_tendsto' (hv.rpow_const (Or.inr hr))
      ((hb.const_mul (A / S + ε)).add (hc.const_mul C)) hC
  have hh : t ^ r ≤ (A / S + 0) * d := by
    have ht : Tendsto (fun ε : ℝ => (A / S + ε) * d) (𝓝[>] 0) (𝓝 ((A / S + 0) * d)) :=
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const d
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono hε)
  rw [add_zero, div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm] at hh
  exact hh

local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {g : RiemannianMetric M} {μ : Measure M}

def dirichlet (g : RiemannianMetric M) (μ : Measure M) (G : TangentField M) :=
  ∫ x, g.g x (G x) (G x) ∂μ

def energy (g : RiemannianMetric M) (μ : Measure M) (u : M → ℝ) (G : TangentField M) :=
  ∫ x, a M.dim * g.g x (G x) (G x) + scalar g x * u x ^ 2 ∂μ

lemma critical_gt_two {n : ℕ} (hn : 3 ≤ n) : 2 < p n := by
  have h : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  exact (lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)).mpr (by linarith)

lemma attain_limit (sharp : Specs.IndexGeometry.GEO12.SharpSobolev.sharp)
    (positive : Specs.IndexGeometry.GEO12.SharpSobolev.positive)
    (hc : Closed M) (hn : 3 ≤ M.dim) (hm : Volume g μ) (hy : yamabe g μ < sphereY M.dim)
    (hl : ∀ u G, H1 g μ u G →
      yamabe g μ * mass μ (p M.dim) u ^ (2 / p M.dim) ≤ energy g μ u G)
    {f : ℕ → M → ℝ} {F : ℕ → TangentField M} {u : M → ℝ} {G : TangentField M}
    (hf : ∀ j, H1 g μ (f j) (F j)) (hu : H1 g μ u G)
    (hd : ∀ j, H1 g μ (f j - u) (F j - G))
    (hunit : ∀ j, mass μ (p M.dim) (f j) = 1)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (h₂ : Tendsto (fun j => ∫ x, (f j - u) x ^ 2 ∂μ) atTop (𝓝 0))
    {d : ℝ} (hD : Tendsto (fun j => dirichlet g μ (F j - G)) atTop (𝓝 d))
    (he : energy g μ u G + a M.dim * d = yamabe g μ) :
    mass μ (p M.dim) u = 1 ∧ quotient g μ u G = yamabe g μ := by
  have hp := critical_gt_two hn
  have hpos : 0 < p M.dim := by linarith
  have hr : 0 < 2 / p M.dim := by positivity
  have hs := positive _ hn
  obtain ⟨_,hi⟩ := sharp M hc hn g μ hm 1 one_pos
  have hv := mass_split (by linarith : 1 < p M.dim) hae (fun j => (hf j).1.aestronglyMeasurable)
    (fun j => (hi _ _ (hf j)).1) (hi _ _ hu).1 hunit
  have hnn (v : M → ℝ) : 0 ≤ mass μ (p M.dim) v :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have ht := sub_nonneg.mp (ge_of_tendsto' hv (fun j => hnn _))
  have hb := defect_bound (A := a M.dim) hs hr.le hv hD h₂ (by
    intro ε hε
    obtain ⟨C,hC⟩ := sharp M hc hn g μ hm ε hε
    exact ⟨C, fun j => (hC _ _ (hd j)).2⟩)
  have hlow := hl _ _ hu
  have hone := no_loss hs hy (hnn u) ht hr ((div_le_one hpos).mpr hp.le)
    (by linarith only [hlow,hb,he])
  refine ⟨hone, ?_⟩
  rw [hone, Real.one_rpow, mul_one] at hlow
  have hd0 := (mul_nonneg hs.le (Real.rpow_nonneg (sub_nonneg.mpr ht) (2 / p M.dim))).trans hb
  change energy g μ u G / mass μ (p M.dim) u ^ (2 / p M.dim) = _
  rw [hone, Real.one_rpow, div_one]
  linarith only [hd0,hlow,he]


lemma mass_pos {X : Type} [MeasurableSpace X] {ν : Measure X} {q : ℝ} {u : X → ℝ}
    (hi : Integrable (fun x => |u x| ^ q) ν) (hz : ¬ u =ᵐ[ν] 0) : 0 < mass ν q u := by
  have hnn : 0 ≤ (fun x => |u x| ^ q) := fun _ => Real.rpow_nonneg (abs_nonneg _) _
  refine (integral_nonneg hnn).lt_of_ne (Ne.symm ?_)
  intro hzero
  apply hz
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hi).mp hzero] with x hx
  by_contra hnz
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hnz) q).ne' hx

lemma square_bound {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {q : ℝ} (hq : 2 < q) {u : X → ℝ} (hu : MemLp u 2 ν)
    (hi : Integrable (fun x => |u x| ^ q) ν) (hz : ¬ u =ᵐ[ν] 0) :
    (∫ x, u x ^ 2 ∂ν) ≤ (ν.real Set.univ + 1) * mass ν q u ^ (2 / q) := by
  let t := mass ν q u
  let r := 2 / q
  have ht : 0 < t := mass_pos hi hz
  have hq0 : 0 < q := by linarith
  have hr : 0 < r := div_pos two_pos hq0
  have hr1 : r ≤ 1 := (div_le_one hq0).mpr hq.le
  have hb (x : X) : u x ^ 2 ≤ (1 + |u x| ^ q / t) * t ^ r := by
    have h0 : 0 ≤ |u x| ^ q := by positivity
    have h1 : 0 ≤ |u x| ^ q / t := by positivity
    have hh : (|u x| ^ q / t) ^ r ≤ 1 + |u x| ^ q / t := by
      rcases le_total (|u x| ^ q / t) 1 with h | h
      · exact (Real.rpow_le_one h1 h hr.le).trans (le_add_of_nonneg_right h1)
      · have h' := Real.rpow_le_rpow_of_exponent_le h hr1
        rw [Real.rpow_one] at h'
        exact h'.trans (le_add_of_nonneg_left zero_le_one)
    rw [Real.div_rpow h0 ht.le, ← Real.rpow_mul (abs_nonneg _),
      show q * r = 2 from mul_div_cancel₀ _ hq0.ne', Real.rpow_two, sq_abs] at hh
    exact (div_le_iff₀ (Real.rpow_pos_of_pos ht r)).mp hh
  have hsum : Integrable (fun x => 1 + |u x| ^ q / t) ν :=
    (integrable_const (1 : ℝ)).add (hi.div_const t)
  refine (integral_mono hu.integrable_sq (hsum.mul_const (t ^ r)) hb).trans_eq ?_
  rw [integral_mul_const, integral_add (integrable_const _) (hi.div_const t),
    integral_div, integral_const, smul_eq_mul, mul_one, ← mass, div_self ht.ne']

lemma energy_lower [IsFiniteMeasure μ] {B : ℝ} (hB : 0 ≤ B)
    (hR : ∀ x, |scalar g x| ≤ B) (hn : 3 ≤ M.dim)
    {u : M → ℝ} {G : TangentField M} (hu : H1 g μ u G)
    (hi : Integrable (fun x => |u x| ^ p M.dim) μ) (hz : ¬ u =ᵐ[μ] 0)
    (hI : Integrable (fun x => scalar g x * u x ^ 2) μ) :
    -(B * (μ.real Set.univ + 1)) * mass μ (p M.dim) u ^ (2 / p M.dim) ≤ energy g μ u G := by
  have hn' : (2 : ℝ) < M.dim := by exact_mod_cast (show 2 < M.dim from hn)
  have ha : 0 < a M.dim := div_pos (by linarith) (by linarith)
  have hb := mul_le_mul_of_nonpos_left
    (square_bound (critical_gt_two hn) hu.1 hi hz) (neg_nonpos.mpr hB)
  rw [← mul_assoc, neg_mul B (μ.real Set.univ + 1)] at hb
  refine hb.trans ?_
  rw [← integral_const_mul]
  apply integral_mono (hu.1.integrable_sq.const_mul _) ((hu.2.1.const_mul _).add hI)
  intro x
  have hG : 0 ≤ g.g x (G x) (G x) := by
    by_cases h : G x = 0
    · simp [h]
    exact (g.positive x (G x) h).le
  exact (mul_le_mul_of_nonneg_right (abs_le.mp (hR x)).1 (sq_nonneg (u x))).trans
    (le_add_of_nonneg_left (mul_nonneg ha.le hG))


section Bounds
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable [CompactSpace M] [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma scalar_integrable (hR : Continuous (scalar g)) {u : M → ℝ} (hu : MemLp u 2 μ) :
    Integrable (fun x => scalar g x * u x ^ 2) μ := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  exact hu.integrable_sq.bdd_mul hR.aestronglyMeasurable
    (Eventually.of_forall fun x => hB x (Set.mem_univ _))

lemma values_bounded (hR : Continuous (scalar g)) (hn : 3 ≤ M.dim)
    (hi : ∀ u G, H1 g μ u G → Integrable (fun x => |u x| ^ p M.dim) μ) :
    BddBelow (yamabeValues g μ) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  have hB' (x : M) : |scalar g x| ≤ |B| :=
    (hB x (Set.mem_univ _)).trans (le_abs_self _)
  refine ⟨-(|B| * (μ.real Set.univ + 1)), ?_⟩
  rintro _ ⟨u,G,hu,hz,rfl⟩
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (mass_pos (hi _ _ hu) hz) (2 / p M.dim))).mpr
    (energy_lower (abs_nonneg B) hB' hn hu (hi _ _ hu) hz (scalar_integrable hR hu.1))

lemma yamabe_lower (hR : Continuous (scalar g)) (hn : 3 ≤ M.dim)
    (hi : ∀ u G, H1 g μ u G → Integrable (fun x => |u x| ^ p M.dim) μ)
    (u G) (hu : H1 g μ u G) :
    yamabe g μ * mass μ (p M.dim) u ^ (2 / p M.dim) ≤ energy g μ u G := by
  by_cases hz : u =ᵐ[μ] 0
  · have hp : 0 < p M.dim := lt_trans two_pos (critical_gt_two hn)
    have h0 : mass μ (p M.dim) u = 0 := by
      unfold mass
      rw [← integral_zero M ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      simp [hx,Real.zero_rpow hp.ne']
    rw [h0, Real.zero_rpow (by positivity : (2 / p M.dim) ≠ 0), mul_zero]
    have hn' : (2 : ℝ) < M.dim := by exact_mod_cast (show 2 < M.dim from hn)
    have ha : 0 < a M.dim := div_pos (by linarith) (by linarith)
    apply integral_nonneg_of_ae
    filter_upwards [hz] with x hx
    have hG : 0 ≤ g.g x (G x) (G x) := by
      by_cases h : G x = 0
      · simp [h]
      exact (g.positive x (G x) h).le
    simpa [hx] using mul_nonneg ha.le hG
  · exact (le_div_iff₀ (Real.rpow_pos_of_pos (mass_pos (hi _ _ hu) hz) _)).mp
      (csInf_le (values_bounded hR hn hi) (show quotient g μ u G ∈ yamabeValues g μ from
        ⟨u,G,hu,hz,rfl⟩))

lemma least_of_unit (hR : Continuous (scalar g)) (hn : 3 ≤ M.dim)
    (hi : ∀ u G, H1 g μ u G → Integrable (fun x => |u x| ^ p M.dim) μ)
    {u G} (hu : H1 g μ u G) (hunit : mass μ (p M.dim) u = 1)
    (he : quotient g μ u G = yamabe g μ) :
    IsLeast (yamabeValues g μ) (quotient g μ u G) := by
  refine ⟨⟨u,G,hu,?_,rfl⟩, ?_⟩
  · intro hz
    have hp : 0 < p M.dim := lt_trans two_pos (critical_gt_two hn)
    have h0 : mass μ (p M.dim) u = 0 := by
      unfold mass
      rw [← integral_zero M ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      simp [hx,Real.zero_rpow hp.ne']
    exact zero_ne_one (h0.symm.trans hunit)
  · rw [he]
    exact fun _ h => csInf_le (values_bounded hR hn hi) h

end Bounds

lemma power_majorant {u v s q : ℝ} (hq : 2 < q) (hs : |s| ≤ 1) :
    ‖q * |u + s * v| ^ (q - 2) * (u + s * v) * v‖ ≤ q * (|u| + |v|) ^ q := by
  have hq0 : 0 < q := by linarith
  have h : |u + s * v| ≤ |u| + |v| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hq0,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _ ≤ q * (|u| + |v|) ^ (q - 2) * (|u| + |v|) * (|u| + |v|) := by
      have hv : |v| ≤ |u| + |v| := le_add_of_nonneg_left (abs_nonneg _)
      have hh := Real.rpow_le_rpow (abs_nonneg _) h (sub_nonneg.mpr hq.le)
      gcongr
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add_of_nonneg
        (by positivity) (by linarith) (by norm_num), sub_add_cancel]

lemma mass_deriv {X : Type} [MeasurableSpace X] {ν : Measure X}
    {q : ℝ} (hq : 2 < q) {u v : X → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) ν) (hv : MemLp v (ENNReal.ofReal q) ν)
    (hn : ∀ᵐ x ∂ν, 0 ≤ u x) :
    Integrable (fun x => u x ^ (q - 1) * v x) ν ∧
    HasDerivAt (fun s : ℝ => mass ν q (u + s • v))
      (q * ∫ x, u x ^ (q - 1) * v x ∂ν) 0 := by
  have hq0 : 0 < q := by linarith
  have hp : ENNReal.ofReal q ≠ 0 := by positivity
  let f (s : ℝ) (x : X) := |u x + s * v x| ^ q
  let D (s : ℝ) (x : X) := q * |u x + s * v x| ^ (q - 2) * (u x + s * v x) * v x
  have hfu : Integrable (f 0) ν := by
    simpa [f, Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      hu.integrable_norm_rpow hp ENNReal.ofReal_ne_top
  have hb : Integrable (fun x => q * (|u x| + |v x|) ^ q) ν := by
    have hi := (hu.norm.add hv.norm).integrable_norm_rpow hp ENNReal.ofReal_ne_top
    simp only [Pi.add_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le,
      show ∀ a b : ℝ, abs (|a| + |b|) = |a| + |b| from fun a b => abs_of_nonneg (by positivity)] at hi
    exact hi.const_mul q
  have hu' := hu.aestronglyMeasurable
  have hv' := hv.aestronglyMeasurable
  have hf (s) : AEStronglyMeasurable (f s) ν := by unfold f; fun_prop
  have hd : AEStronglyMeasurable (D 0) ν := by unfold D; fun_prop
  have hbound : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖D s x‖ ≤ q * (|u x| + |v x|) ^ q := by
    filter_upwards with x s hs
    exact power_majorant hq (by simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp hs).le)
  have hdiff : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (f · x) (D s x) s := by
    filter_upwards with x s _
    have h : HasDerivAt (fun t : ℝ => u x + t * v x) (v x) s := by
      simpa using ((hasDerivAt_id' s).mul_const (v x)).const_add (u x)
    exact (hasDerivAt_abs_rpow _ (show 1 < q by linarith)).comp s h
  obtain ⟨hi,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 one_pos) (Eventually.of_forall hf) hfu hd hbound hb hdiff
  have he : D 0 =ᵐ[ν] fun x => q * (u x ^ (q - 1) * v x) := by
    filter_upwards [hn] with x hx
    simp only [D, zero_mul, add_zero, abs_of_nonneg hx]
    rw [mul_assoc q, ← Real.rpow_add_one' hx (by linarith : q - 2 + 1 ≠ 0),
      show q - 2 + 1 = q - 1 by ring, mul_assoc]
  rw [integral_congr_ae he, integral_const_mul] at hder
  refine ⟨?_,hder⟩
  simpa [← mul_assoc, hq0.ne'] using (hi.congr he).const_mul q⁻¹


lemma stationary {q Y B C J : ℝ} {m : ℝ → ℝ} (hq : 2 < q)
    (h0 : m 0 = 1) (hm : HasDerivAt m (q * J) 0)
    (h : ∀ s : ℝ, Y * m s ^ (2 / q) ≤ Y + s * (2 * B) + s ^ 2 * C) :
    B = Y * J := by
  have hmin : IsLocalMin (fun s : ℝ =>
      Y + s * (2 * B) + s ^ 2 * C - Y * m s ^ (2 / q)) 0 := by
    filter_upwards with s
    simpa [h0] using sub_nonneg.mpr (h s)
  have hm' := (hm.rpow_const (p := 2 / q) (Or.inl (by simp [h0]))).const_mul Y
  have hd := ((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * B)).const_add Y).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const C)).sub hm'
  have hz := hmin.hasDerivAt_eq_zero hd
  simp [h0] at hz
  have hq0 : q ≠ 0 := by linarith
  field_simp at hz
  linarith

def form (g : RiemannianMetric M) (u : M → ℝ) (G : TangentField M)
    (v : M → ℝ) (F : TangentField M) (x : M) :=
  a M.dim * g.g x (G x) (F x) + scalar g x * u x * v x

lemma expand_energy {u v : M → ℝ} {G F : TangentField M}
    (hu : H1 g μ u G) (hv : H1 g μ v F)
    (hI : Integrable (fun x => scalar g x * u x ^ 2) μ)
    (hJ : Integrable (fun x => scalar g x * v x ^ 2) μ)
    (hB : Integrable (form g u G v F) μ) (s : ℝ) :
    energy g μ (u + s • v) (G + s • F) =
      energy g μ u G + s * (2 * ∫ x, form g u G v F x ∂μ) + s ^ 2 * energy g μ v F := by
  have hi : Integrable (fun x => a M.dim * g.g x (G x) (G x) + scalar g x * u x ^ 2) μ :=
    (hu.2.1.const_mul _).add hI
  have hj : Integrable (fun x => a M.dim * g.g x (F x) (F x) + scalar g x * v x ^ 2) μ :=
    (hv.2.1.const_mul _).add hJ
  unfold energy
  rw [← mul_assoc s, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hi (hB.const_mul (s * 2))]
  erw [← integral_add (hi.add (hB.const_mul (s * 2))) (hj.const_mul (s ^ 2))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [form, Pi.add_apply, Pi.smul_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, g.symm x (F x) (G x)]
  ring

section Variation
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable [CompactSpace M] [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma cross_integrals (hR : Continuous (scalar g))
    {u v : M → ℝ} {G F : TangentField M} (hu : H1 g μ u G) (hv : H1 g μ v F)
    (hs : H1 g μ (u + (1 : ℝ) • v) (G + (1 : ℝ) • F)) :
    Integrable (fun x => g.g x (G x) (F x)) μ ∧
    Integrable (fun x => scalar g x * u x * v x) μ ∧ Integrable (form g u G v F) μ := by
  have hcross : Integrable (fun x => g.g x (G x) (F x)) μ := by
    apply (((hs.2.1.sub hu.2.1).sub hv.2.1).div_const 2).congr
    filter_upwards with x
    simp only [one_smul, Pi.sub_apply, Pi.add_apply, map_add, LinearMap.add_apply,
      g.symm x (F x) (G x)]
    ring
  have hsc : Integrable (fun x => scalar g x * u x * v x) μ := by
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
    simp_rw [mul_assoc]
    exact (hu.1.integrable_mul hv.1).bdd_mul hR.aestronglyMeasurable
      (Eventually.of_forall fun x => hB x (Set.mem_univ _))
  exact ⟨hcross,hsc,(hcross.const_mul _).add hsc⟩

lemma weak_euler (hR : Continuous (scalar g)) (hn : 3 ≤ M.dim)
    (hi : ∀ u G, H1 g μ u G → Integrable (fun x => |u x| ^ p M.dim) μ)
    (hadd : ∀ u G v F, H1 g μ u G → H1 g μ v F →
      ∀ s : ℝ, H1 g μ (u + s • v) (G + s • F))
    {u G} (hu : H1 g μ u G) (hnn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hunit : mass μ (p M.dim) u = 1) (he : quotient g μ u G = yamabe g μ) :
    WeakEuler g μ (yamabe g μ) u G := by
  intro v F hv
  have hp := critical_gt_two hn
  have hp0 : 0 < p M.dim := by linarith
  have hmem (w H) (hw : H1 g μ w H) : MemLp w (ENNReal.ofReal (p M.dim)) μ := by
    apply (integrable_norm_rpow_iff hw.1.aestronglyMeasurable (by positivity)
      ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hi w H hw
  obtain ⟨hint,hder⟩ := mass_deriv hp (hmem _ _ hu) (hmem _ _ hv) hnn
  obtain ⟨hcross,hsc,hB⟩ := cross_integrals hR hu hv (hadd u G v F hu hv 1)
  refine ⟨hcross,hsc,hint,?_⟩
  change energy g μ u G / mass μ (p M.dim) u ^ (2 / p M.dim) = _ at he
  rw [hunit, Real.one_rpow, div_one] at he
  apply stationary (C := energy g μ v F) hp (by simpa using hunit) hder
  intro s
  have h := yamabe_lower hR hn hi _ _ (hadd u G v F hu hv s)
  rw [expand_energy hu hv (scalar_integrable hR hu.1) (scalar_integrable hR hv.1) hB,he] at h
  exact h


omit [IsFiniteMeasure μ] in
lemma potential_limit (hR : Continuous (scalar g))
    {v : ℕ → M → ℝ} (hv : ∀ j, MemLp (v j) 2 μ)
    (h₂ : Tendsto (fun j => ∫ x, v j x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, scalar g x * v j x ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (show Tendsto (fun j => B * ∫ x, v j x ^ 2 ∂μ) atTop (𝓝 0) by
      simpa using h₂.const_mul B)
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (scalar_integrable hR (hv j)).norm ((hv j).integrable_sq.const_mul B) ?_)
  intro x
  dsimp only
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hB x (Set.mem_univ _)) (sq_nonneg _)

omit [IsFiniteMeasure μ] in
lemma defect_limit (hR : Continuous (scalar g)) (hn : 3 ≤ M.dim)
    (hadd : ∀ u G v F, H1 g μ u G → H1 g μ v F →
      ∀ s : ℝ, H1 g μ (u + s • v) (G + s • F))
    {f : ℕ → M → ℝ} {F : ℕ → TangentField M} {u : M → ℝ} {G : TangentField M}
    (hf : ∀ j, H1 g μ (f j) (F j)) (hu : H1 g μ u G)
    (hmin : Tendsto (fun j => energy g μ (f j) (F j)) atTop (𝓝 (yamabe g μ)))
    (hw : Tendsto (fun j => ∫ x, form g (f j) (F j) u G x ∂μ) atTop (𝓝 (energy g μ u G)))
    (h₂ : Tendsto (fun j => ∫ x, (f j - u) x ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ d : ℝ, Tendsto (fun j => dirichlet g μ (F j - G)) atTop (𝓝 d) ∧
      energy g μ u G + a M.dim * d = yamabe g μ := by
  have hd (j) : H1 g μ (f j - u) (F j - G) := by
    simpa [sub_eq_add_neg] using hadd _ _ _ _ (hf j) hu (-1)
  have hn' : (2 : ℝ) < M.dim := by exact_mod_cast (show 2 < M.dim from hn)
  have ha : 0 < a M.dim := div_pos (by linarith) (by linarith)
  have hv := potential_limit (v := fun j => f j - u) hR (fun j => (hd j).1) h₂
  have hlim := (((hmin.sub (hw.const_mul 2)).add_const (energy g μ u G)).sub hv).div_const (a M.dim)
  refine ⟨_, hlim.congr (fun j => ?_), ?_⟩
  · have hb := (cross_integrals hR (hf j) hu (hadd _ _ _ _ (hf j) hu 1)).2.2
    have h := expand_energy (hf j) hu (scalar_integrable hR (hf j).1)
      (scalar_integrable hR hu.1) hb (-1)
    rw [neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg] at h
    unfold energy at h
    erw [integral_add ((hd j).2.1.const_mul _) (scalar_integrable hR (hd j).1),
      integral_const_mul] at h
    apply (div_eq_iff ha.ne').mpr
    unfold energy dirichlet
    linarith only [h]
  · rw [mul_div_cancel₀ _ ha.ne']
    ring


/-- The concentration and first variation arguments on a subsequence
with strong L² convergence, a.e. convergence and weak energy pairing. -/
lemma attain_of_subsequence (sharp : Specs.IndexGeometry.GEO12.SharpSobolev.sharp)
    (positive : Specs.IndexGeometry.GEO12.SharpSobolev.positive)
    (hc : Closed M) (hn : 3 ≤ M.dim) (hm : Volume g μ) (hy : yamabe g μ < sphereY M.dim)
    (hR : Continuous (scalar g))
    (hadd : ∀ u G v F, H1 g μ u G → H1 g μ v F →
      ∀ s : ℝ, H1 g μ (u + s • v) (G + s • F))
    {f : ℕ → M → ℝ} {F : ℕ → TangentField M} {u : M → ℝ} {G : TangentField M}
    (hf : ∀ j, H1 g μ (f j) (F j)) (hu : H1 g μ u G)
    (hnn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hunit : ∀ j, mass μ (p M.dim) (f j) = 1)
    (hmin : Tendsto (fun j => energy g μ (f j) (F j)) atTop (𝓝 (yamabe g μ)))
    (hw : Tendsto (fun j => ∫ x, form g (f j) (F j) u G x ∂μ) atTop (𝓝 (energy g μ u G)))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (h₂ : Tendsto (fun j => ∫ x, (f j - u) x ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ w H, H1 g μ w H ∧ (∀ᵐ x ∂μ, 0 ≤ w x) ∧
      (∫ x, |w x| ^ p M.dim ∂μ) = 1 ∧
      IsLeast (yamabeValues g μ) (quotient g μ w H) ∧
      quotient g μ w H = yamabe g μ ∧ WeakEuler g μ (yamabe g μ) w H := by
  obtain ⟨_,hs⟩ := sharp M hc hn g μ hm 1 one_pos
  have hi (w H) (h : H1 g μ w H) := (hs w H h).1
  have hd (j) : H1 g μ (f j - u) (F j - G) := by
    simpa [sub_eq_add_neg] using hadd _ _ _ _ (hf j) hu (-1)
  obtain ⟨d,hD,he⟩ := defect_limit hR hn hadd hf hu hmin hw h₂
  obtain ⟨h1,hq⟩ := attain_limit sharp positive hc hn hm hy (yamabe_lower hR hn hi)
    hf hu hd hunit hae h₂ hD he
  have hnnu : ∀ᵐ x ∂μ, 0 ≤ u x := by
    filter_upwards [ae_all_iff.mpr hnn,hae] with x hx ht
    exact ge_of_tendsto' ht hx
  exact ⟨u,G,hu,hnnu,h1,least_of_unit hR hn hi hu h1 hq,hq,
    weak_euler hR hn hi hadd hu hnnu h1 hq⟩

end Variation

lemma h1_scale {u G} (hu : H1 g μ u G) (s : ℝ) : H1 g μ (s • u) (s • G) := by
  refine ⟨hu.1.const_smul s, ?_, ?_⟩
  · simpa only [Pi.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] using
      (hu.2.1.const_mul s).const_mul s
  intro X hX
  obtain ⟨hi,he⟩ := hu.2.2 X hX
  simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_assoc,
    integral_const_mul,he,mul_neg]
  exact ⟨hi.const_mul s,trivial⟩

lemma normalize (hn : 3 ≤ M.dim) {u G} (hu : H1 g μ u G)
    (hi : Integrable (fun x => |u x| ^ p M.dim) μ) (hz : ¬ u =ᵐ[μ] 0) :
    ∃ v F, H1 g μ v F ∧ mass μ (p M.dim) v = 1 ∧ energy g μ v F = quotient g μ u G := by
  let t := mass μ (p M.dim) u
  let q := p M.dim
  have ht : 0 < t := mass_pos hi hz
  have hq : 0 < q := two_pos.trans (critical_gt_two hn)
  let s := t ^ (-q⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  refine ⟨s • u,s • G,h1_scale hu s,?_,?_⟩
  · have he : s ^ q = t⁻¹ := by
      unfold s
      rw [← Real.rpow_mul ht.le, neg_mul, inv_mul_cancel₀ hq.ne', Real.rpow_neg_one]
    calc
      _ = s ^ q * t := by
        unfold t mass
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs,Real.mul_rpow hs.le (abs_nonneg _)]
      _ = 1 := by rw [he,inv_mul_cancel₀ ht.ne']
  · have he : s ^ 2 = (t ^ (2 / q))⁻¹ := by
      unfold s
      rw [← Real.rpow_two, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
      congr 1
      ring
    calc
      _ = s ^ 2 * energy g μ u G := by
        unfold energy
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [he,mul_comm,← div_eq_mul_inv]; rfl

lemma minimizing_sequence [CompactSpace M] [IsFiniteMeasure μ]
    (hR : Continuous (scalar g)) (hn : 3 ≤ M.dim)
    (hi : ∀ u G, H1 g μ u G → Integrable (fun x => |u x| ^ p M.dim) μ)
    (hne : (yamabeValues g μ).Nonempty) :
    ∃ (f : ℕ → M → ℝ) (F : ℕ → TangentField M),
      (∀ j, H1 g μ (f j) (F j)) ∧ (∀ j, mass μ (p M.dim) (f j) = 1) ∧
      Antitone (fun j => energy g μ (f j) (F j)) ∧
      Tendsto (fun j => energy g μ (f j) (F j)) atTop (𝓝 (yamabe g μ)) := by
  obtain ⟨b,hb,ht,hm⟩ := exists_seq_tendsto_sInf hne (values_bounded hR hn hi)
  have H (j) : ∃ v F, H1 g μ v F ∧ mass μ (p M.dim) v = 1 ∧ energy g μ v F = b j := by
    obtain ⟨u,G,hu,hz,he⟩ := hm j
    rw [he]
    exact normalize hn hu (hi _ _ hu) hz
  choose f F hf using H
  refine ⟨f,F,fun j => (hf j).1,fun j => (hf j).2.1,?_⟩
  rw [show (fun j => energy g μ (f j) (F j)) = b from funext fun j => (hf j).2.2]
  exact ⟨hb,ht⟩


lemma uniform_bound [CompactSpace M] [IsFiniteMeasure μ]
    (hR : Continuous (scalar g)) (hn : 3 ≤ M.dim)
    (hi : ∀ u G, H1 g μ u G → Integrable (fun x => |u x| ^ p M.dim) μ)
    (C : ℝ) : ∃ L : ℝ, ∀ u G, H1 g μ u G → mass μ (p M.dim) u = 1 →
      energy g μ u G ≤ C → (∫ x, u x ^ 2 ∂μ) ≤ L ∧ dirichlet g μ G ≤ L := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  have hn' : (2 : ℝ) < M.dim := by exact_mod_cast (show 2 < M.dim from hn)
  have ha : 0 < a M.dim := div_pos (by linarith) (by linarith)
  let T := μ.real Set.univ + 1
  refine ⟨max T ((C + |B| * T) / a M.dim), ?_⟩
  intro u G hu h1 he
  have hz : ¬ u =ᵐ[μ] 0 := by
    intro hz
    have hp : 0 < p M.dim := two_pos.trans (critical_gt_two hn)
    have hzero : mass μ (p M.dim) u = 0 := by
      unfold mass
      rw [← integral_zero M ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      simp [hx, Real.zero_rpow hp.ne']
    exact zero_ne_one (hzero.symm.trans h1)
  have h2 := square_bound (critical_gt_two hn) hu.1 (hi _ _ hu) hz
  rw [h1, Real.one_rpow,mul_one] at h2
  refine ⟨h2.trans (le_max_left _ _),le_trans ?_ (le_max_right _ _)⟩
  have hpot := scalar_integrable hR hu.1
  have hb : -|B| * T ≤ ∫ x, scalar g x * u x ^ 2 ∂μ := by
    refine (mul_le_mul_of_nonpos_left h2 (neg_nonpos.mpr (abs_nonneg B))).trans ?_
    rw [← integral_const_mul]
    apply integral_mono (hu.1.integrable_sq.const_mul _) hpot
    intro x
    have h : |scalar g x| ≤ |B| := (hB x (Set.mem_univ _)).trans (le_abs_self B)
    exact mul_le_mul_of_nonneg_right (abs_le.mp h).1 (sq_nonneg _)
  unfold energy at he
  erw [integral_add (hu.2.1.const_mul _) hpot, integral_const_mul] at he
  rw [le_div_iff₀ ha,mul_comm]
  unfold dirichlet
  linarith only [he,hb]

section Spanning
open TensorCalculus Transport.Native TopologicalSpace
open scoped _root_.Manifold ContDiff
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma spanning (M : Manifold) [CompactSpace M] :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → TangentField M),
      (∀ i, VectorFieldOn M Set.univ (W i)) ∧
      ∀ x (v : Tangent M x), ∃ c : ι → ℝ, ∑ i, c i • W i x = v := by
  obtain ⟨s,χ,hχ,hs,h1⟩ := SharpSobolev.square_cover (M := M)
    (fun x => (Sobolev.chart x).source) (fun x => isOpen_extChartAt_source x)
    (fun x => mem_extChartAt_source x)
  let W : (s × Fin M.dim) → TangentField M := fun p => χ p.1 • coordField p.1 p.2
  refine ⟨s × Fin M.dim,inferInstance,W,fun p => ?_,fun x v => ?_⟩
  · exact smul_patch ((hχ p.1).mono (Set.subset_univ _)) (hs p.1)
      (extend_smooth _ (basis _ p.2))
  refine ⟨fun p => χ p.1 x * coframe p.1 p.2 x v, ?_⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : s, χ i x ^ 2 • v := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hx : x ∈ tsupport (χ i)
      · simp only [W,Pi.smul_apply',← mul_smul,
          show ∀ y : ℝ, χ i x * y * χ i x = χ i x ^ 2 * y by intro y; ring]
        simp_rw [mul_smul, ← Finset.smul_sum, coframe_span (hs i hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    _ = v := by rw [← Finset.sum_smul,h1,one_smul]

/-- The squared length is the supremum of 2g(V,T) − g(T,T) over a countable family of smooth test fields T whose values are dense in every fiber. -/
lemma metric_measurable [CompactSpace M] {V : TangentField M}
    (hm : ∀ X, VectorFieldOn M Set.univ X →
      AEStronglyMeasurable (fun x => g.g x (V x) (X x)) μ) :
    AEStronglyMeasurable (fun x => g.g x (V x) (V x)) μ := by
  obtain ⟨ι,inst,W,hW,hspan⟩ := spanning M
  let T (c : ι → ℝ) (x : M) := ∑ i, c i • W i x
  let L (c : ι → ℝ) (x : M) :=
    2 * g.g x (V x) (T c x) - g.g x (T c x) (T c x)
  have hL (c : ι → ℝ) : AEMeasurable (L c) μ := by
    have h1 (i) := (hm _ (hW i)).aemeasurable
    have h2 (i j) := (smooth_cont (g.smooth _ isOpen_univ _ _ (hW i) (hW j))).aemeasurable (μ := μ)
    unfold L T
    simp only [map_sum, LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    fun_prop
  let e := denseSeq (ι → ℝ)
  have he (x : M) : g.g x (V x) (V x) = ⨆ n : ℕ, L (e n) x := by
    have hle (c) : L c x ≤ g.g x (V x) (V x) := by
      have h := metric_nonneg g x (V x - T c x)
      simp only [map_sub,LinearMap.sub_apply,g.symm x (T c x) (V x)] at h
      unfold L
      linarith
    refine le_antisymm ?_ (ciSup_le fun n => hle _)
    have hb : BddAbove (Set.range (fun n => L (e n) x)) :=
      ⟨_, Set.forall_mem_range.mpr fun n => hle _⟩
    have hC : Continuous (fun c => L c x) := by
      unfold L T
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      fun_prop
    obtain ⟨c,hc⟩ := hspan x (V x)
    have hh : L c x ≤ ⨆ n, L (e n) x :=
      (denseRange_denseSeq (ι → ℝ)).induction_on
        (p := fun d => L d x ≤ ⨆ n, L (e n) x) c (isClosed_le hC continuous_const)
        (fun n => le_ciSup hb n)
    change T c x = V x at hc
    unfold L at hh
    rw [hc] at hh
    linarith
  simp_rw [he]
  exact (AEMeasurable.iSup fun n => hL (e n)).aestronglyMeasurable


lemma h1_add [CompactSpace M] [IsFiniteMeasure μ] {u v G F}
    (hu : H1 g μ u G) (hv : H1 g μ v F) : H1 g μ (u + v) (G + F) := by
  refine ⟨hu.1.add hv.1, ?_, ?_⟩
  · have hm : AEStronglyMeasurable (fun x => g.g x ((G + F) x) ((G + F) x)) μ := by
      apply metric_measurable
      intro X hX
      simp only [Pi.add_apply,map_add,LinearMap.add_apply]
      exact ((hu.2.2 X hX).1.add (hv.2.2 X hX).1).aestronglyMeasurable
    apply ((hu.2.1.add hv.2.1).const_mul 2).mono' hm
    filter_upwards with x
    rw [Real.norm_of_nonneg (metric_nonneg g x _)]
    have hh := metric_nonneg g x (G x - F x)
    simp only [Pi.add_apply,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at hh ⊢
    linarith
  intro X hX
  obtain ⟨hi,he⟩ := hu.2.2 X hX
  obtain ⟨hj,he'⟩ := hv.2.2 X hX
  have hd (w : M → ℝ) (hw : MemLp w 2 μ) :
      Integrable (fun x => w x * divergence g X x) μ :=
    (bounded_times (smooth_cont (div_smooth g hX)) (hw.integrable (by norm_num))).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  simp only [Pi.add_apply,map_add,LinearMap.add_apply,add_mul]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_add (hd _ hu.1) (hd _ hv.1),he,he']
  ring

lemma h1_affine [CompactSpace M] [IsFiniteMeasure μ] (u G v F)
    (hu : H1 g μ u G) (hv : H1 g μ v F) (s : ℝ) : H1 g μ (u + s • v) (G + s • F) :=
  h1_add hu (h1_scale hv s)

end Spanning

section Chain
open ExpandedFA.Sobolev ExpandedFA.Distributions TopologicalSpace
open scoped ContDiff

def signum (r : ℝ) : ℝ := if 0 < r then 1 else if r < 0 then -1 else 0

lemma compact_abs {n : ℕ} {w : E n → ℝ} {A : E n → E n} (hw : CompactH1 w A) :
    CompactH1 (fun x => |w x|) (fun x i => signum (w x) * A x i) := by
  let ν := volume.restrict ((⊤ : Opens (E n)) : Set (E n))
  have hν : ν = volume := Measure.restrict_univ
  have hu : MemLp w 2 ν := hν.symm ▸ hw.2.1
  have hg (i : Fin n) : MemLp (fun x => A x i) 2 ν := by rw [hν]; exact (hw.2.2 i).1
  let u := hu.toLp w
  let H := fun i => (hg i).toLp _
  have eu : u =ᵐ[volume] w := hν ▸ hu.coeFn_toLp
  have eg (i) : H i =ᵐ[volume] fun x => A x i := hν ▸ (hg i).coeFn_toLp
  have hd : Lines.HasWeakCoordinateDerivatives (Ω := ⊤) (p := 2) (𝕜 := ℝ) u H := by
    intro i
    ext φ
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      lpDistribution_apply, Opens.coe_top, Measure.restrict_univ]
    refine Eq.trans (integral_congr_ae ?_) (((hw.2.2 i).2 φ φ.contDiff φ.hasCompactSupport).trans
      (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [eg i] with x hx
      rw [hx,mul_comm]
    · filter_upwards [eu] with x hx
      rw [hx,testPartial_single_apply,mul_comm]
      rfl
  obtain ⟨v,K,hk,ev,eK⟩ := Calculus.absolute_value_rule n ⊤ 2 u H hd
  simp only [Opens.coe_top,Measure.restrict_univ] at ev eK
  have ev' : v =ᵐ[volume] fun x => |w x| := by
    filter_upwards [ev,eu] with x hv hx
    rw [hv,hx]
  refine ⟨hw.1.mono (fun x hx h => hx (by simp [h])),?_,fun i => ?_⟩
  · simpa only [Real.norm_eq_abs] using hw.2.1.norm
  have eK' : K i =ᵐ[volume] fun x => signum (w x) * A x i := by
    filter_upwards [eK i,eu,eg i] with x hk' hx hg'
    rw [hk',hx,hg']
    unfold signum
    split_ifs <;> simp
  have hi := Lp.memLp (K i)
  simp only [Opens.coe_top,Measure.restrict_univ] at hi
  refine ⟨hi.ae_eq eK', fun φ hφ hc => ?_⟩
  let ψ : Tests ℝ (⊤ : Opens (E n)) := ⟨φ,hφ,hc,Set.subset_univ _⟩
  have h := DFunLike.congr_fun (hk i) ψ
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    lpDistribution_apply, Opens.coe_top, Measure.restrict_univ] at h
  refine (integral_congr_ae ?_).trans (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [eK'] with x hx
    rw [hx,mul_comm]
    rfl
  · filter_upwards [ev'] with x hx
    rw [hx,testPartial_single_apply,mul_comm]
    rfl

end Chain

section Localization
open TensorCalculus Transport.Native WeakEmbedding Sobolev
open scoped _root_.Manifold ContDiff
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {D : PositiveDensity M} {a : M} {b : M → ℝ}

lemma chart_open (hc : Closed M) (a : M) : IsOpen (chart a).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hx := (chart a).map_target hy
  have hi : M.model.IsInteriorPoint ((chart a).symm y) := by
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    change _ ∉ M.model.boundary M
    simp [hc.2]
  have h : chart a ((chart a).symm y) ∈ interior (chart a).target :=
    (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ a)
      (by simpa [chart] using hx)).mp hi
  rw [(chart a).right_inv hy] at h
  exact mem_interior_iff_mem_nhds.mp h

lemma rep_outside (D : PositiveDensity M) [CompactSpace M]
    (hs : tsupport b ⊆ (chart a).source) :
    tsupport (localRep D a b) ⊆ (chart a).target := by
  have hk := (isClosed_tsupport b).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt a).mono hs)
  refine Set.Subset.trans (b := chart a '' tsupport b) (closure_minimal ?_ hk.isClosed)
    (Set.image_subset_iff.mpr (fun x hx => (chart a).map_source (hs hx)))
  intro y hy
  have ht : y ∈ (chart a).target := by
    by_contra h
    exact hy (rep_zero h _)
  refine ⟨_,?_,(chart a).right_inv ht⟩
  by_contra hz
  apply hy
  rw [localRep,Set.indicator_of_mem ht,image_eq_zero_of_notMem_tsupport hz,mul_zero]

lemma rep_smooth (D : PositiveDensity M) (hc : Closed M)
    (hb : ScalarOn M (chart a).source b) (hs : tsupport b ⊆ (chart a).source) :
    ContDiff ℝ ∞ (localRep D a b) := by
  let := hc.1
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ (chart a).target
  · have hcomp := ((rho_smooth D a).mul hb).comp
      (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a) (chart a).mapsTo_symm
    have h := (chart_open hc a).mem_nhds hy
    apply ((contMDiffOn_iff_contDiffOn.mp hcomp).contDiffAt h).congr_of_eventuallyEq
    filter_upwards [h] with z hz
    exact Set.indicator_of_mem hz _
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (rep_outside D hs h)))

lemma rep_constant (hc : Closed M) (hD : D.value = volumeDensity g)
    (hb : ScalarOn M (chart a).source b) (hs : tsupport b ⊆ (chart a).source) :
    CompactH1 (localRep D a b)
      (fun y i => localRep D a (divergence g (b • coordField a i)) y) := by
  let := hc.1
  have hf := rep_smooth D hc hb hs
  have hk : HasCompactSupport (localRep D a b) :=
    rep_support (isClosed_tsupport b).isCompact hs (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  suffices he : (fun y i => localRep D a (divergence g (b • coordField a i)) y) =
      (fun y i => fderiv ℝ (localRep D a b) y (Pi.single i 1)) by
    rw [he]
    exact SharpSobolev.smooth_compact hf hk
  funext y i
  by_cases hy : y ∈ (chart a).target
  · obtain ⟨x,hx,rfl⟩ : y ∈ chart a '' (chart a).source :=
      ⟨_,(chart a).map_target hy,(chart a).right_inv hy⟩
    have ho : IsOpen (chart a).source := isOpen_extChartAt_source a
    have he : localRep D a b ∘ chart a =ᶠ[𝓝 x] rho D a * b := by
      filter_upwards [ho.mem_nhds hx] with z hz
      exact rep_eq hz _
    have hr := diff_scalar_on ho hx (rho_smooth D a)
    have hb' := diff_scalar_on ho hx hb
    have hy' : DiffField x (coordField a i) := diff_of_smooth ho hx (extend_smooth a _)
    rw [rep_eq hx,← d_pull hx i hf,d_congr he]
    erw [d_mul hr hb',div_mul g hb' hy',div_coord hD hx]
    have hp := rho_positive D a _ hx
    field_simp
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (rep_outside D hs h))
    rw [rep_zero hy, hz.fderiv_eq]
    simp


variable {u : M → ℝ} {G : TangentField M} {m : DensityMeasure D}

def localWeak (D : PositiveDensity M) (g : RiemannianMetric M) (u : M → ℝ)
    (G : TangentField M) : Prop :=
  ∀ (a : M) (t : M → ℝ), ScalarOn M (chart a).source t → tsupport t ⊆ (chart a).source →
    (∀ x, 0 ≤ t x) → (∀ x, t x = 0 → ∀ v, d t x v = 0) → CompactH1 (localRep D a (t * u))
      (fun y i => localRep D a (flux g u G (t • coordField a i)) y)

lemma local_one (hc : Closed M) (hD : D.value = volumeDensity g) :
    localWeak D g 1 0 := by
  intro a t ht hs _ _
  have he (X : TangentField M) : flux g 1 0 X = divergence g X := by funext x; simp [flux]
  simp only [he,mul_one]
  exact rep_constant hc hD ht hs

lemma signum_smul (r s : ℝ) : signum r * r = |r| ∧
    (0 < s → signum (s*r) = signum r) := by
  rcases lt_trichotomy r 0 with h|h|h
  · exact ⟨by simp [signum,h,not_lt.mpr h.le,abs_of_neg h],fun hs => by
      have h' := mul_neg_of_pos_of_neg hs h
      simp [signum,h,h',not_lt.mpr h.le,not_lt.mpr h'.le]⟩
  · simp [h,signum]
  · exact ⟨by simp [signum,h,abs_of_pos h],fun hs => by simp [signum,h,mul_pos hs h]⟩

lemma local_abs [CompactSpace M] [IsFiniteMeasure m.μ] (hu : H1 g m.μ u G) :
    localWeak D g (fun x => |u x|) (fun x => signum (u x) • G x) := by
  intro a t ht hs hn hzder
  have hl := compact_abs (rep_h1 hu ht hs)
  have he : (fun y => |localRep D a (t * u) y|) =
      localRep D a (t * (fun x => |u x|)) := by
    funext y
    by_cases hy : y ∈ (chart a).target
    · obtain ⟨x,hx,rfl⟩ : y ∈ chart a '' (chart a).source :=
        ⟨_,(chart a).map_target hy,(chart a).right_inv hy⟩
      rw [rep_eq hx,rep_eq hx,Pi.mul_apply,Pi.mul_apply,abs_mul,abs_mul,
        abs_of_pos (rho_positive D a _ hx),abs_of_nonneg (hn x)]
    · simp only [rep_zero hy,abs_zero]
  rw [he] at hl
  convert hl using 1
  funext y i
  by_cases hy : y ∈ (chart a).target
  · obtain ⟨x,hx,rfl⟩ : y ∈ chart a '' (chart a).source :=
      ⟨_,(chart a).map_target hy,(chart a).right_inv hy⟩
    have hp := rho_positive D a _ hx
    rw [rep_eq hx,rep_eq hx,rep_eq hx,Pi.mul_apply,← mul_assoc (rho D a x) (t x)]
    rcases (hn x).eq_or_lt with hz|htp
    · have hzero := hzder x hz.symm (coordField a i x)
      have hd := diff_scalar_on (isOpen_extChartAt_source a) hx ht
      have hX : DiffField x (coordField a i) :=
        diff_of_smooth (isOpen_extChartAt_source a) hx (extend_smooth a _)
      simp [flux,div_mul g hd hX,hzero,← hz]
    rw [(signum_smul _ _).2 (mul_pos hp htp)]
    simp only [flux,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [← (signum_smul (u x) 1).1]
    ring
  · simp only [rep_zero hy,mul_zero]


lemma flux_factor (hD : D.value = volumeDensity g) {x : M}
    (hx : x ∈ (chart a).source) (i : Fin M.dim)
    {t : M → ℝ} (hb : DiffScalar x b) (ht : DiffScalar x t) :
    flux g u G ((fun z => rho D a z * b z * t z) • coordField a i) x =
    rho D a x * (flux g u G (t • coordField a i) x * b x +
      (t * u) x * divergence g (b • coordField a i) x) := by
  have hr := diff_scalar_on (isOpen_extChartAt_source a) hx (rho_smooth D a)
  have hy : DiffField x (coordField a i) :=
    diff_of_smooth (isOpen_extChartAt_source a) hx (extend_smooth a _)
  have hp := rho_positive D a x hx
  unfold flux
  erw [div_mul g ((hr.mul hb).mul ht) hy,d_mul (hr.mul hb) ht,d_mul hr hb,
    div_mul g ht hy,div_mul g hb hy,div_coord hD hx]
  simp only [Pi.smul_apply',map_smul,smul_eq_mul,Pi.mul_apply]
  field_simp
  ring

lemma test_product (hc : Closed M) (hD : D.value = volumeDensity g)
    {t : M → ℝ} (hb : ScalarOn M (chart a).source b) (hs : tsupport b ⊆ (chart a).source)
    (ht : ScalarOn M (chart a).source t) (hs' : tsupport t ⊆ (chart a).source)
    (hw : CompactH1 (localRep D a (t * u))
      (fun y i => localRep D a (flux g u G (t • coordField a i)) y))
    (i : Fin M.dim) :
    (∫ x, flux g u G ((fun z => rho D a z * b z * t z) • coordField a i) x ∂m.μ) = 0 := by
  have h1 := rep_constant hc hD hb hs
  let P := fun y => localRep D a (flux g u G (t • coordField a i)) y * localRep D a b y +
    localRep D a (t * u) y * localRep D a (divergence g (b • coordField a i)) y
  have hi : Integrable P :=
    ((hw.2.2 i).1.integrable_mul h1.2.1).add (hw.2.1.integrable_mul (h1.2.2 i).1)
  have hp : (∫ y, P y) = 0 := by
    unfold P
    erw [integral_add ((hw.2.2 i).1.integrable_mul h1.2.1)
      (hw.2.1.integrable_mul (h1.2.2 i).1), weak_ibp hw h1 i,neg_add_cancel]
  let q := fun z => rho D a z * b z * t z
  let F := flux g u G (q • coordField a i)
  have hz (x) (hx : x ∉ (chart a).source) : F x = 0 := by
    have hq : tsupport q ⊆ (chart a).source :=
      (tsupport_mul_subset_right (f := fun z => rho D a z * b z)).trans hs'
    exact flux_zero (vanish_smul (mt (@hq x) hx) _)
  have he (x) (hx : x ∈ (chart a).source) : P (chart a x) = rho D a x * F x := by
    have ho : IsOpen (chart a).source := isOpen_extChartAt_source a
    unfold P F q
    simp only [rep_eq hx]
    rw [flux_factor hD hx i (diff_scalar_on ho hx hb) (diff_scalar_on ho hx ht)]
    ring
  refine Eq.trans (chart_integral m a (SharpSobolev.chart_back m hi hz he) hz ?_ he).2.symm hp
  intro y hy
  simp only [P,rep_zero hy,zero_mul,add_zero]


lemma local_test (hc : Closed M) (hD : D.value = volumeDensity g)
    (hw : localWeak D g u G) (hb : ScalarOn M (chart a).source b)
    (hs : tsupport b ⊆ (chart a).source) (i : Fin M.dim) :
    (∫ x, flux g u G (b • coordField a i) x ∂m.μ) = 0 := by
  let := hc.1
  have ho : IsOpen (chart a).source := isOpen_extChartAt_source a
  obtain ⟨K,hK,hbK,hKs⟩ := exists_compact_between (isClosed_tsupport b).isCompact ho hs
  obtain ⟨f,hf,hfK,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior M.model
    (n := ⊤) (isClosed_tsupport b) hbK
  let t := fun x => f x * f x
  have ht : ScalarOn M (chart a).source t :=
    f.contMDiff.contMDiffOn.mul f.contMDiff.contMDiffOn
  have htK : tsupport t ⊆ (chart a).source := by
    refine (closure_minimal (Function.support_subset_iff'.mpr ?_) hK.isClosed).trans hKs
    intro x hx
    simp [t,hfK x hx]
  have ht0 (x : M) (hz : t x = 0) (v : Tangent M x) : d t x v = 0 := by
    have hx : f x = 0 := mul_self_eq_zero.mp hz
    have h : DiffScalar x f := diff_scalar_on isOpen_univ (Set.mem_univ x) f.contMDiff.contMDiffOn
    unfold t
    rw [d_mul h h,hx,zero_mul,zero_add]
  let q := fun x => b x * (rho D a x)⁻¹
  have hq : ScalarOn M (chart a).source q := by
    apply hb.mul
    intro x hx
    have hi : ContDiffAt ℝ ∞ (fun y : ℝ => y⁻¹) (rho D a x) :=
      contDiffAt_id.inv (rho_positive D a _ hx).ne'
    exact (hi.comp_contMDiffAt ((rho_smooth D a).contMDiffAt (ho.mem_nhds hx))).contMDiffWithinAt
  have hqs : tsupport q ⊆ (chart a).source :=
    (tsupport_mul_subset_left (g := fun x => (rho D a x)⁻¹)).trans hs
  have he : (fun z => rho D a z * q z * t z) = b := by
    funext x
    by_cases hx : x ∈ tsupport b
    · have hp := rho_positive D a x (hs hx)
      simp only [q,t,hf.self_of_nhdsSet x hx,mul_one]
      field_simp
    simp [q,image_eq_zero_of_notMem_tsupport hx]
  have H := test_product (m := m) hc hD hq hqs ht htK
    (hw a t ht htK (fun _ => mul_self_nonneg _) ht0) i
  rwa [he] at H

def annihilates (g : RiemannianMetric M) (μ : Measure M) (u : M → ℝ)
    (G X : TangentField M) : Prop :=
  VectorFieldOn M Set.univ X ∧ Integrable (flux g u G X) μ ∧ (∫ x, flux g u G X x ∂μ) = 0

lemma annihilates_add {X Y : TangentField M} (hX : annihilates g μ u G X)
    (hY : annihilates g μ u G Y) : annihilates g μ u G (X + Y) := by
  have he : flux g u G (X + Y) = flux g u G X + flux g u G Y := by
    funext x
    have h (v : Tangent M x) : leviCivita g (X + Y) x v =
        leviCivita g X x v + leviCivita g Y x v := by
      simpa only [nabla,extend_self] using nabla_add_right g (diff_extend v)
        (diff_of_smooth isOpen_univ (Set.mem_univ x) hX.1)
        (diff_of_smooth isOpen_univ (Set.mem_univ x) hY.1)
    simp only [flux,divergence,h,Pi.add_apply,map_add,LinearMap.add_apply,tr_add]
    ring
  refine ⟨hX.1.add_section hY.1,he.symm ▸ hX.2.1.add hY.2.1,?_⟩
  rw [he,integral_add' hX.2.1 hY.2.1,hX.2.2,hY.2.2,zero_add]

lemma annihilates_sum {ι : Type} (s : Finset ι) (W : ι → TangentField M)
    (hw : ∀ i, annihilates g μ u G (W i)) : annihilates g μ u G (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨(Bundle.contMDiff_zeroSection ℝ (Tangent M)).contMDiffOn,?_⟩
    have he : flux g u G 0 = 0 := funext fun _ => flux_zero EventuallyEq.rfl
    simp [he]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact annihilates_add (hw i) ih


/-- Use the square partition to decompose a global test field into a finite sum of supported coordinate fields. The density factors in local_test account for the divergence. -/
lemma local_to_h1 (hc : Closed M) (hD : D.value = volumeDensity g)
    [IsFiniteMeasure m.μ] (hw : localWeak D g u G) (hu : MemLp u 2 m.μ)
    (hG : Integrable (fun x => g.g x (G x) (G x)) m.μ)
    (hp : ∀ X, VectorFieldOn M Set.univ X →
      Integrable (fun x => g.g x (G x) (X x)) m.μ) : H1 g m.μ u G := by
  let := hc.1
  have hd (X) (hX : VectorFieldOn M Set.univ X) :
      Integrable (fun x => u x * divergence g X x) m.μ :=
    (bounded_times (smooth_cont (div_smooth g hX)) (hu.integrable (by norm_num))).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  refine ⟨hu,hG,fun X hX => ⟨hp X hX,?_⟩⟩
  obtain ⟨s,χ,hχ,hs,h1⟩ := SharpSobolev.square_cover (M := M)
    (fun x => (chart x).source) (fun x => isOpen_extChartAt_source x)
    (fun x => mem_extChartAt_source x)
  let q (j : s) (i : Fin M.dim) (x : M) := χ j x * (χ j x * coframe j i x (X x))
  let W (j : s) (i : Fin M.dim) := q j i • coordField j i
  have hW (j : s) (i : Fin M.dim) : annihilates g m.μ u G (W j i) := by
    have hj := (hχ j).mono (Set.subset_univ (chart j).source)
    have hq : ScalarOn M (chart j).source (q j i) :=
      hj.mul (hj.mul (coframe_smooth i _ (isOpen_extChartAt_source _) (Set.Subset.refl _)
        X (hX.mono (Set.subset_univ _))))
    have ht : tsupport (q j i) ⊆ (chart j).source :=
      (tsupport_mul_subset_left (g := fun x => χ j x * coframe j i x (X x))).trans (hs j)
    have hy : VectorFieldOn M Set.univ (W j i) := smul_patch hq ht (extend_smooth _ _)
    exact ⟨hy,(hp _ hy).add (hd _ hy),local_test hc hD hw hq ht i⟩
  have he : ∑ j : s, ∑ i, W j i = X := by
    funext x
    rw [Finset.sum_apply]
    calc
      _ = ∑ j : s, χ j x ^ 2 • X x := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_apply,W,q,Pi.smul_apply',mul_smul,← Finset.smul_sum]
        by_cases hx : x ∈ tsupport (χ j)
        · rw [coframe_span (hs j hx),sq,mul_smul]
        simp [image_eq_zero_of_notMem_tsupport hx]
      _ = X x := by rw [← Finset.sum_smul,h1,one_smul]
  have hz := (annihilates_sum Finset.univ (fun j => ∑ i, W j i)
    (fun j => annihilates_sum Finset.univ (W j) (hW j))).2.2
  rw [he] at hz
  unfold flux at hz
  rw [integral_add (hp X hX) (hd X hX)] at hz
  exact eq_neg_of_add_eq_zero_left hz

lemma h1_one (hc : Closed M) (hm : Volume g μ) : H1 g μ 1 0 := by
  let := hc.1
  let := finite_volume hm
  obtain ⟨D,hD,m,rfl⟩ := hm
  exact local_to_h1 hc hD (local_one hc hD) (memLp_const 1) (by simp) (by intros; simp)


lemma sign_bound (r : ℝ) : ‖signum r‖ ≤ 1 := by
  unfold signum
  split_ifs <;> norm_num

lemma sign_meas : Measurable signum :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

def absGrad (u : M → ℝ) (G : TangentField M) : TangentField M :=
  fun x => signum (u x) • G x

lemma h1_abs (hc : Closed M) (hm : Volume g μ) (hu : H1 g μ u G) :
    H1 g μ (fun x => |u x|) (absGrad u G) := by
  let := hc.1
  let := finite_volume hm
  obtain ⟨D,hD,m,rfl⟩ := hm
  have hs : AEStronglyMeasurable (fun x => signum (u x)) m.μ :=
    (sign_meas.comp_aemeasurable hu.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hmul {f : M → ℝ} (hf : Integrable f m.μ) :
      Integrable (fun x => signum (u x) * f x) m.μ :=
    hf.bdd_mul hs (Eventually.of_forall fun _ => sign_bound _)
  refine local_to_h1 hc hD (local_abs hu) ?_ ?_ ?_
  · simpa only [Real.norm_eq_abs] using hu.1.norm
  · simp only [absGrad,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact hmul (hmul hu.2.1)
  · intro X hX
    simp only [absGrad,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact hmul (hu.2.2 X hX).1

lemma abs_energy (hc : Closed M) (hn : 3 ≤ M.dim) (hm : Volume g μ) (hu : H1 g μ u G) :
    energy g μ (fun x => |u x|) (absGrad u G) ≤ energy g μ u G := by
  let := hc.1
  have hR := smooth_cont (scalar_smooth g)
  have hv := h1_abs hc hm hu
  apply integral_mono ((hv.2.1.const_mul _).add (scalar_integrable hR hv.1))
    ((hu.2.1.const_mul _).add (scalar_integrable hR hu.1))
  intro x
  simp only [Pi.add_apply,sq_abs]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (SharpSobolev.a_pos hn).le
  simp only [absGrad,map_smul,LinearMap.smul_apply,smul_eq_mul]
  unfold signum
  split_ifs <;> simp [metric_nonneg]


lemma volume_ne_zero [Nonempty M] (hc : Closed M) (hm : Volume g μ) : μ ≠ 0 := by
  obtain ⟨D,_,m,rfl⟩ := hm
  intro hz
  obtain ⟨a⟩ := ‹Nonempty M›
  let e := chart a
  let r := fun y => ENNReal.ofReal (rho D a (e.symm y))
  have ht := target_meas a
  have hr : AEMeasurable r (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((rho_smooth D a).continuousOn.comp (continuousOn_extChartAt_symm a)
        e.mapsTo_symm)).aemeasurable ht
  have hn : ∀ᵐ y ∂volume.restrict e.target, r y ≠ 0 := by
    filter_upwards [ae_restrict_mem ht] with y hy
    exact (ENNReal.ofReal_pos.mpr (rho_positive D a _ (e.map_target hy))).ne'
  have hs : (volume.restrict e.target).withDensity r Set.univ = 0 := by
    rw [show (volume.restrict e.target).withDensity r = _ from (m.formula a).symm,hz]
    simp
  have h := withDensity_absolutelyContinuous' hr hn hs
  rw [Measure.restrict_apply_univ] at h
  exact ((chart_open hc a).measure_pos volume
    ⟨_, e.map_source (mem_extChartAt_source a)⟩).ne' h

lemma values_nonempty [Nonempty M] (hc : Closed M) (hm : Volume g μ) :
    (yamabeValues g μ).Nonempty := by
  have : NeZero μ := ⟨volume_ne_zero hc hm⟩
  refine ⟨_,1,0,h1_one hc hm,?_,rfl⟩
  intro hz
  obtain ⟨x,hx⟩ := hz.exists
  exact one_ne_zero (α := ℝ) hx

end Localization

lemma bounded_minimizing_sequence [Nonempty M] (hc : Closed M) (hn : 3 ≤ M.dim)
    (hm : Volume g μ) :
    ∃ (f : ℕ → M → ℝ) (F : ℕ → TangentField M) (L : ℝ),
      (∀ j, H1 g μ (f j) (F j)) ∧ (∀ j x, 0 ≤ f j x) ∧
      (∀ j, mass μ (p M.dim) (f j) = 1) ∧
      (∀ j, (∫ x, f j x ^ 2 ∂μ) ≤ L ∧ dirichlet g μ (F j) ≤ L) ∧
      Tendsto (fun j => energy g μ (f j) (F j)) atTop (𝓝 (yamabe g μ)) := by
  let := hc.1
  let := finite_volume hm
  have hR := smooth_cont (scalar_smooth g)
  have hi (u G) (hu : H1 g μ u G) := SharpSobolev.critical_integrable hc hn hm hu
  obtain ⟨f,F,hf,h1,hanti,hlim⟩ := minimizing_sequence hR hn hi (values_nonempty hc hm)
  obtain ⟨L,hL⟩ := uniform_bound hR hn hi (energy g μ (f 0) (F 0))
  let v (j : ℕ) (x : M) := |f j x|
  let H (j : ℕ) := absGrad (f j) (F j)
  have hv (j) : H1 g μ (v j) (H j) := h1_abs hc hm (hf j)
  have hunit (j) : mass μ (p M.dim) (v j) = 1 := by
    simpa only [mass,v,abs_abs] using h1 j
  have hle (j) : energy g μ (v j) (H j) ≤ energy g μ (f j) (F j) :=
    abs_energy hc hn hm (hf j)
  refine ⟨v,H,L,hv,fun _ _ => abs_nonneg _,hunit,fun j =>
    hL _ _ (hv j) (hunit j) ((hle j).trans (hanti (Nat.zero_le j))),?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun j => ?_) hle
  simpa only [hunit,Real.one_rpow,mul_one] using yamabe_lower hR hn hi _ _ (hv j)


section Frame
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- A field is measurable if its contractions with all smooth fields are. -/
def weakMeas (g : RiemannianMetric M) (μ : Measure M) (V : TangentField M) :=
  ∀ X, VectorFieldOn M Set.univ X → AEMeasurable (fun x => g.g x (V x) (X x)) μ

lemma weakMeas.sub {V W : TangentField M} (hV : weakMeas g μ V) (hW : weakMeas g μ W) :
    weakMeas g μ (V - W) := by
  intro X hX
  simp only [Pi.sub_apply,map_sub,LinearMap.sub_apply]
  exact (hV X hX).sub (hW X hX)

lemma weakMeas.pair [CompactSpace M] {V W : TangentField M}
    (hV : weakMeas g μ V) (hW : weakMeas g μ W) :
    AEMeasurable (fun x => g.g x (V x) (W x)) μ := by
  have H (U : TangentField M) (hU : weakMeas g μ U) :=
    (metric_measurable (g := g) (V := U) (μ := μ)
      (fun X hX => (hU X hX).aestronglyMeasurable)).aemeasurable
  apply (((H V hV).add (H W hW) |>.sub (H _ (hV.sub hW))).div_const 2).congr
  filter_upwards with x
  simp only [Pi.sub_apply,Pi.add_apply,map_sub,LinearMap.sub_apply,g.symm x (W x) (V x)]
  ring

lemma smooth_meas {V : TangentField M} (h : VectorFieldOn M Set.univ V) : weakMeas g μ V :=
  fun X hX => (smooth_cont (g.smooth _ isOpen_univ V X h hX)).aemeasurable

lemma grad_meas {u G} (hu : H1 g μ u G) : weakMeas g μ G :=
  fun X hX => (hu.2.2 X hX).1.aestronglyMeasurable.aemeasurable

def projSum {ι : Type} [Fintype ι] (g : RiemannianMetric M)
    (Z : ι → TangentField M) (x : M) (v : Tangent M x) :=
  ∑ i, g.g x v (Z i x) • Z i x

lemma proj_symm {ι : Type} [Fintype ι] (Z : ι → TangentField M) (x : M) (v w : Tangent M x) :
    g.g x v (projSum g Z x w) = g.g x (projSum g Z x v) w := by
  simp only [projSum,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [g.symm x (Z i x) w,mul_comm]

lemma proj_meas [CompactSpace M] {ι : Type} [Fintype ι] {Z : ι → TangentField M}
    (hZ : ∀ i, weakMeas g μ (Z i)) {V : TangentField M} (hV : weakMeas g μ V) :
    weakMeas g μ (fun x => projSum g Z x (V x)) := by
  intro X hX
  simp only [projSum,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.aemeasurable_fun_sum _ fun i _ => (hV.pair (hZ i)).mul (hZ i X hX)

def unitField (g : RiemannianMetric M) (R : TangentField M) : TangentField M :=
  fun x => (Real.sqrt (g.g x (R x) (R x)))⁻¹ • R x

lemma unit_meas [CompactSpace M] {R : TangentField M} (hR : weakMeas g μ R) :
    weakMeas g μ (unitField g R) := by
  intro X hX
  simp only [unitField,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact (hR.pair hR).sqrt.inv.mul (hR X hX)

lemma unit_span (R : TangentField M) (x : M) :
    g.g x (R x) (unitField g R x) • unitField g R x = R x := by
  by_cases hz : R x = 0
  · simp [hz]
  have hp := g.positive x (R x) hz
  simp only [unitField,map_smul,smul_eq_mul,← mul_smul]
  have he : (Real.sqrt (g.g x (R x) (R x)))⁻¹ * g.g x (R x) (R x) *
      (Real.sqrt (g.g x (R x) (R x)))⁻¹ = 1 := by
    have hs := Real.sqrt_pos.mpr hp
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  rw [he,one_smul]


/-- Orthogonalize a finite family pointwise, keeping zero residuals as zero vectors. The resulting measurable fields reconstruct every vector in the original span. -/
lemma partial_frame [CompactSpace M] {J : Type} (W : J → TangentField M)
    (hw : ∀ j, weakMeas g μ (W j)) (s : Finset J) :
    ∃ (ι : Type) (_ : Fintype ι) (Z : ι → TangentField M),
      (∀ i, weakMeas g μ (Z i)) ∧
      (∀ x i, projSum g Z x (Z i x) = Z i x) ∧
      ∀ x j, j ∈ s → projSum g Z x (W j x) = W j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Empty,inferInstance,fun i => i.elim,fun i => i.elim,
      fun _ i => i.elim,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨ι,inst,Z,hZ,hP,hW⟩ := ih
    let R : TangentField M := fun x => W j x - projSum g Z x (W j x)
    let U := unitField g R
    let Y : Option ι → TangentField M := fun i => i.elim U Z
    have add (x : M) (v : Tangent M x) :
        projSum g Y x v = g.g x v (U x) • U x + projSum g Z x v := by
      unfold projSum
      rw [Fintype.sum_option]
      rfl
    have perp (x : M) (v : Tangent M x) (h : projSum g Z x v = v) :
        g.g x v (U x) = 0 := by
      unfold U unitField
      rw [map_smul]
      have he : g.g x v (R x) = 0 := by
        unfold R
        rw [map_sub,proj_symm,h,sub_self]
      rw [he,smul_zero]
    have keep (x : M) (v : Tangent M x) (h : projSum g Z x v = v) :
        projSum g Y x v = v := by rw [add,perp x v h,zero_smul,zero_add,h]
    have ho (x : M) (i : ι) : g.g x (Z i x) (U x) = 0 := perp x _ (hP x i)
    have hz (x : M) : g.g x (projSum g Z x (W j x)) (U x) = 0 := by
      simp only [projSum,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,ho,
        smul_zero,Finset.sum_const_zero]
    have hr (x : M) : g.g x (W j x) (U x) • U x = R x := by
      have h : g.g x (R x) (U x) = g.g x (W j x) (U x) := by
        dsimp only [R]
        rw [map_sub,LinearMap.sub_apply,hz,sub_zero]
      rw [← h]
      exact unit_span R x
    refine ⟨Option ι,inferInstance,Y,?_,?_,?_⟩
    · rintro (_|i)
      · exact unit_meas ((hw j).sub (proj_meas hZ (hw j)))
      · exact hZ i
    · rintro x (_|i)
      · change projSum g Y x (U x) = U x
        rw [add]
        have h0 : projSum g Z x (U x) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [g.symm,ho,zero_smul]
        rw [h0,add_zero]
        let r := (Real.sqrt (g.g x (R x) (R x)))⁻¹
        have e : U x = r • R x := rfl
        have gg := congrArg (fun v => g.g x v (U x)) e
        rw [map_smul,LinearMap.smul_apply,smul_eq_mul] at gg
        rw [gg,mul_smul,show g.g x (R x) (U x) • U x = R x from unit_span R x]
        exact e.symm
      · exact keep x _ (hP x i)
    · intro x k hk
      rcases Finset.mem_insert.mp hk with rfl|h
      · rw [add,hr]
        exact sub_add_cancel _ _
      exact keep x _ (hW x k h)


lemma parseval_frame (g : RiemannianMetric M) (μ : Measure M) [CompactSpace M] :
    ∃ (ι : Type) (_ : Fintype ι) (Z : ι → TangentField M),
      (∀ i, weakMeas g μ (Z i)) ∧ ∀ x (v : Tangent M x), projSum g Z x v = v := by
  obtain ⟨J,inst,W,hW,hs⟩ := spanning M
  obtain ⟨ι,inst',Z,hZ,_,he⟩ := partial_frame (g := g) (μ := μ) W
    (fun j => smooth_meas (hW j)) Finset.univ
  refine ⟨ι,inst',Z,hZ,fun x v => ?_⟩
  obtain ⟨c,rfl⟩ := hs x v
  calc
    _ = ∑ j, c j • projSum g Z x (W j x) := by
      simp only [projSum,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
        Finset.sum_smul,Finset.smul_sum,smul_eq_mul,mul_smul]
      rw [Finset.sum_comm]
    _ = _ := by simp only [he x _ (Finset.mem_univ _)]

end Frame
section Extraction
open ExpandedFA.P1 ExpandedFA.Sobolev TopologicalSpace
open scoped InnerProductSpace

lemma square_norm {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ}
    {z : Lp ℝ 2 ν} (hz : z =ᵐ[ν] f) :
    ‖z‖ ^ 2 = ∫ x, f x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

lemma l2_pair_eq {X : Type} [MeasurableSpace X] {ν : Measure X} {u v : X → ℝ}
    {z w : Lp ℝ 2 ν} (hz : z =ᵐ[ν] u) (hw : w =ᵐ[ν] v) :
    innerSL ℝ w z = ∫ x, u x * v x ∂ν := by
  rw [innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz,hw] with x hx hy
  rw [hx,hy]
  simp

lemma weak_extract {X : Type} [MeasurableSpace X] {ν : Measure X}
    {ι : Type} [Fintype ι] {V : ℕ → ι → X → ℝ}
    (hv : ∀ j i, MemLp (V j i) 2 ν) (L : ℝ)
    (hb : ∀ j i, (∫ x, (V j i x) ^ 2 ∂ν) ≤ L) :
    ∃ (σ : ℕ → ℕ) (W : ι → X → ℝ), StrictMono σ ∧ (∀ i, MemLp (W i) 2 ν) ∧
      ∀ i (v : X → ℝ), MemLp v 2 ν →
        Tendsto (fun j => ∫ x, V (σ j) i x * v x ∂ν) atTop (𝓝 (∫ x, W i x * v x ∂ν)) := by
  let Y := ι → Lp ℝ 2 ν
  let T : ℕ → Y := fun j i => (hv j i).toLp _
  have he (j i) : T j i =ᵐ[ν] V j i := (hv j i).coeFn_toLp
  have hB : Bornology.IsBounded (Set.range T) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨Real.sqrt L,?_⟩
    rintro _ ⟨j,rfl⟩
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact Real.le_sqrt_of_sq_le ((square_norm (he j i)).trans_le (hb j i))
  have hR : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) :=
    finitePi_reflexive fun _ => C14ReflexiveExamples.hilbert_reflexive ℝ (Lp ℝ 2 ν)
  obtain ⟨σ,hσ,W,ht⟩ := C14WeakSubsequence.reflexive_weak_subsequence ℝ Y hR T hB
  rw [dualPairTopology_evaluation ℝ _, nhds_iInf] at ht
  simp only [tendsto_iInf,nhds_induced,tendsto_comap_iff,Function.comp_def] at ht
  refine ⟨σ,fun i => W i,hσ,fun i => Lp.memLp _,?_⟩
  intro i v h
  have H := ht ((innerSL ℝ (h.toLp v)).comp (ContinuousLinearMap.proj i))
  change Tendsto (fun j => innerSL ℝ (h.toLp v) (T (σ j) i)) atTop
    (𝓝 (innerSL ℝ (h.toLp v) (W i))) at H
  simp_rw [l2_pair_eq (he _ _) h.coeFn_toLp,
    l2_pair_eq (z := W i) (u := W i) EventuallyEq.rfl h.coeFn_toLp] at H
  exact H

variable {ι : Type} [Fintype ι] {Z : ι → TangentField M}

def synthesis (Z : ι → TangentField M) (w : ι → M → ℝ) : TangentField M :=
  fun x => ∑ i, w i x • Z i x

lemma pair_synthesis (Z : ι → TangentField M) (w : ι → M → ℝ)
    (X : TangentField M) (x : M) :
    g.g x (synthesis Z w x) (X x) = ∑ i, w i x * g.g x (X x) (Z i x) := by
  simp only [synthesis,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [g.symm x (Z i x)]

def coeff (g : RiemannianMetric M) (Z : ι → TangentField M) (X : TangentField M)
    (i : ι) (x : M) := g.g x (X x) (Z i x)

lemma reconstruct (he : ∀ x (v : Tangent M x), projSum g Z x v = v)
    (X : TangentField M) : synthesis Z (coeff g Z X) = X := funext fun x => he x _

lemma parseval (he : ∀ x (v : Tangent M x), projSum g Z x v = v)
    (X : TangentField M) (x : M) :
    (∑ i, coeff g Z X i x ^ 2) = g.g x (X x) (X x) := by
  have h := pair_synthesis (g := g) Z (coeff g Z X) X x
  rw [reconstruct he] at h
  simpa only [sq,coeff] using h.symm

lemma coeff_mem [CompactSpace M] (hZ : ∀ i, weakMeas g μ (Z i))
    (he : ∀ x (v : Tangent M x), projSum g Z x v = v)
    {X : TangentField M} (hm : weakMeas g μ X)
    (hi : Integrable (fun x => g.g x (X x) (X x)) μ) (i : ι) :
    MemLp (coeff g Z X i) 2 μ ∧ (∫ x, coeff g Z X i x ^ 2 ∂μ) ≤ dirichlet g μ X := by
  have h : ∀ x, coeff g Z X i x ^ 2 ≤ g.g x (X x) (X x) := by
    intro x
    rw [← parseval he X x]
    exact Finset.single_le_sum (f := fun j => coeff g Z X j x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)
  have hm' : AEStronglyMeasurable (coeff g Z X i) μ := (hm.pair (hZ i)).aestronglyMeasurable
  have h2 : Integrable (fun x => coeff g Z X i x ^ 2) μ := by
    apply hi.mono' (hm'.pow 2)
    filter_upwards with x
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact h x
  exact ⟨(memLp_two_iff_integrable_sq hm').mpr h2,integral_mono h2 hi h⟩

lemma synthesis_integrable [CompactSpace M] (hZ : ∀ i, weakMeas g μ (Z i))
    (he : ∀ x (v : Tangent M x), projSum g Z x v = v)
    {w : ι → M → ℝ} (hw : ∀ i, MemLp (w i) 2 μ) :
    weakMeas g μ (synthesis Z w) ∧
      Integrable (fun x => g.g x (synthesis Z w x) (synthesis Z w x)) μ := by
  have hm : weakMeas g μ (synthesis Z w) := by
    intro X hX
    simp only [synthesis,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      (hw i).aestronglyMeasurable.aemeasurable.mul (hZ i X hX)
  refine ⟨hm,?_⟩
  apply (integrable_finsetSum Finset.univ fun i _ => (hw i).integrable_sq).mono'
    (hm.pair hm).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (metric_nonneg _ _ _)]
  let X := synthesis Z w
  have hb : ∑ i, 2 * (w i x * coeff g Z X i x) ≤
      ∑ i, (w i x ^ 2 + coeff g Z X i x ^ 2) := by
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i x - coeff g Z X i x)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,parseval he X x] at hb
  have hp : g.g x (X x) (X x) = ∑ i, w i x * coeff g Z X i x := pair_synthesis Z w X x
  change g.g x (X x) (X x) ≤ ∑ i, w i x ^ 2
  linarith


lemma synthesis_pair {w : ι → M → ℝ} {X : TangentField M}
    (hw : ∀ i, MemLp (w i) 2 μ) (hX : ∀ i, MemLp (coeff g Z X i) 2 μ) :
    Integrable (fun x => g.g x (synthesis Z w x) (X x)) μ ∧
    (∫ x, g.g x (synthesis Z w x) (X x) ∂μ) =
      ∑ i, ∫ x, w i x * coeff g Z X i x ∂μ := by
  simp only [pair_synthesis]
  exact ⟨integrable_finsetSum _ fun i _ => (hw i).integrable_mul (hX i),
    integral_finsetSum _ fun i _ => (hw i).integrable_mul (hX i)⟩

/-- Extract weak limits of scalar frame coefficients in a finite product of L² spaces. Synthesis gives a tangent field with the correct pairings, even when the frame is redundant. -/
lemma gradient_extract [CompactSpace M] {f : ℕ → M → ℝ} {F : ℕ → TangentField M}
    (hf : ∀ j, H1 g μ (f j) (F j)) (L : ℝ) (hb : ∀ j, dirichlet g μ (F j) ≤ L) :
    ∃ (σ : ℕ → ℕ) (G : TangentField M), StrictMono σ ∧ weakMeas g μ G ∧
      Integrable (fun x => g.g x (G x) (G x)) μ ∧
      ∀ X, weakMeas g μ X → Integrable (fun x => g.g x (X x) (X x)) μ →
        Integrable (fun x => g.g x (G x) (X x)) μ ∧
        Tendsto (fun j => ∫ x, g.g x (F (σ j) x) (X x) ∂μ) atTop
          (𝓝 (∫ x, g.g x (G x) (X x) ∂μ)) := by
  obtain ⟨I,inst,Y,hY,he⟩ := parseval_frame g μ
  let V := fun j => coeff g Y (F j)
  have hm (j i) := coeff_mem hY he (grad_meas (hf j)) (hf j).2.1 i
  have hv (j i) : MemLp (V j i) 2 μ := (hm j i).1
  obtain ⟨σ,w,hσ,hw,ht⟩ := weak_extract hv L (fun j i => (hm j i).2.trans (hb j))
  obtain ⟨hG,hGi⟩ := synthesis_integrable hY he hw
  refine ⟨σ,synthesis Y w,hσ,hG,hGi,?_⟩
  intro X hx hi
  have hX (i) := (coeff_mem hY he hx hi i).1
  obtain ⟨hI,hP⟩ := synthesis_pair hw hX
  refine ⟨hI,?_⟩
  have hq (j) : (∫ x, g.g x (F j x) (X x) ∂μ) =
      ∑ i, ∫ x, V j i x * coeff g Y X i x ∂μ := by
    have h := (synthesis_pair (hv j) hX).2
    unfold V at h
    rw [reconstruct he] at h
    exact h
  simp_rw [hq,hP]
  exact tendsto_finsetSum _ fun i _ => ht i _ (hX i)

end Extraction
section Rellich
open ExpandedFA.Sobolev ExpandedFA.Distributions TopologicalSpace

lemma compact_to_space {n : ℕ} {w : E n → ℝ} {A : E n → E n} (hw : CompactH1 w A)
    (B : ℝ) (hb : (∫ y, w y ^ 2) ≤ B) (hd : ∀ i, (∫ y, (A y i) ^ 2) ≤ B) :
    ∃ v : SobolevSpace ℝ n ⊤ 1 2, Rellich.wholeUnderlying v =ᵐ[volume] w ∧
      ‖v‖ ≤ Fintype.card (DerivativeIndex n 1) * Real.sqrt B := by
  let ν := volume.restrict ((⊤ : Opens (E n)) : Set (E n))
  have hν : ν = volume := Measure.restrict_univ
  have hu : MemLp w 2 ν := hν.symm ▸ hw.2.1
  have hg (i : Fin n) : MemLp (fun x => A x i) 2 ν := by rw [hν]; exact (hw.2.2 i).1
  let u := hu.toLp w
  let H := fun i => (hg i).toLp _
  have eu : u =ᵐ[volume] w := hν ▸ hu.coeFn_toLp
  have eg (i) : H i =ᵐ[volume] fun x => A x i := hν ▸ (hg i).coeFn_toLp
  obtain ⟨v,hv,hvj⟩ := Translation.exists_sobolev_of_coordinate_derivatives
    (d := n) (p := 2) (𝕜 := ℝ) u H (by
      intro i φ
      refine Eq.trans (integral_congr_ae ?_) (((hw.2.2 i).2 φ φ.contDiff φ.hasCompactSupport).trans
        (congrArg Neg.neg (integral_congr_ae ?_)))
      · filter_upwards [eg i] with x hx
        rw [hx,mul_comm]
      · filter_upwards [eu] with x hx
        rw [hx,testPartial_single_apply,mul_comm]
        rfl)
  refine ⟨v,(Rellich.wholeUnderlying_coe v).trans (by rw [hv]; exact eu),?_⟩
  have h (α : DerivativeIndex n 1) : ‖v.val α‖ ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    rcases Translation.derivativeIndex_one_cases α with rfl|⟨j,rfl⟩
    · rw [hv,square_norm hu.coeFn_toLp]
      simpa only [hν] using hb
    · rw [hvj,square_norm (hg j).coeFn_toLp]
      simpa only [hν] using hd j
  change ‖v.val‖ ≤ _
  rw [PiLp.norm_eq_of_L1]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma dist_integral {X : Type} [MeasurableSpace X] {ν : Measure X}
    {z w : Lp ℝ 2 ν} {u v : X → ℝ} (hz : z =ᵐ[ν] u) (hw : w =ᵐ[ν] v) :
    dist z w ^ 2 = ∫ x, (u x - v x) ^ 2 ∂ν := by
  rw [dist_eq_norm]
  apply square_norm (z := z - w)
  filter_upwards [Lp.coeFn_sub z w,hz,hw] with x hx hu hv
  rw [hx,Pi.sub_apply,hu,hv]

lemma chart_subsequence {n : ℕ} {J : Type} [Fintype J] (S : J → Set (E n))
    (hs : ∀ a, IsCompact (S a)) (w : ℕ → J → E n → ℝ) (A : ℕ → J → E n → E n)
    (hw : ∀ j a, CompactH1 (w j a) (A j a)) (hz : ∀ j a x, x ∉ S a → w j a x = 0)
    (hb : ∀ a, ∃ B : ℝ, ∀ j, (∫ x, w j a x ^ 2) ≤ B ∧
      ∀ i, (∫ x, (A j a x i) ^ 2) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a,
      Tendsto (fun k : ℕ × ℕ => ∫ x, (w (σ k.1) a x - w (σ k.2) a x) ^ 2)
        atTop (𝓝 0) := by
  classical
  choose B hB using hb
  choose V he hV using fun j a => compact_to_space (hw j a) (B a) (hB a j).1 (hB a j).2
  let C := fun a => (Fintype.card (DerivativeIndex n 1) : ℝ) * Real.sqrt (B a)
  have hC (a) : 0 ≤ C a := by unfold C; positivity
  have hv : Bornology.IsBounded (Set.range V) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨∑ a, C a,?_⟩
    rintro _ ⟨j,rfl⟩
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => hC a)).mpr
    exact fun a => (hV j a).trans (Finset.single_le_sum (f := C) (fun i _ => hC i)
      (Finset.mem_univ a))
  obtain ⟨σ,hσ,⟨_,ht⟩,_⟩ := WeakEmbedding.finite_rellich (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    S hs V hv
  refine ⟨σ,hσ,fun a => ?_⟩
  let U := fun j => lpRestrict 2 volume (S a) (Rellich.wholeUnderlying (V (σ j) a))
  have hU (j) : U j =ᵐ[volume.restrict (S a)] w (σ j) a :=
    (lpRestrict_representative _ _).trans (ae_restrict_of_ae (he _ _))
  have h := (cauchySeq_iff_tendsto_dist_atTop_0.mp (ht a).cauchySeq).pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  apply h.congr
  intro k
  refine (dist_integral (hU k.1) (hU k.2)).trans ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp only [hz _ a x hx,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]


open Sobolev WeakEmbedding TensorCalculus Transport.Native
open scoped ContDiff
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {a : M} {D : PositiveDensity M} {m : DensityMeasure D} {χ : M → ℝ}

/-- The coordinate representative includes a full density factor. Cancel half of it so that the Euclidean L² integral equals the Riemannian L² integral with cutoff. -/
def halfWeight (D : PositiveDensity M) (a : M) (χ : M → ℝ) (x : M) :=
  χ x * (Real.sqrt (rho D a x))⁻¹

def piece (D : PositiveDensity M) (a : M) (χ u : M → ℝ) :=
  localRep D a (halfWeight D a χ * u)

def pieceGrad (D : PositiveDensity M) (a : M) (χ : M → ℝ) (g : RiemannianMetric M)
    (u : M → ℝ) (G : TangentField M) (y : E M.dim) (i : Fin M.dim) :=
  localRep D a (flux g u G (halfWeight D a χ • coordField a i)) y

lemma half_smooth (hχ : ScalarOn M Set.univ χ) :
    ScalarOn M (chart a).source (halfWeight D a χ) := by
  apply (hχ.mono (Set.subset_univ _)).mul
  intro x hx
  have hp := rho_positive D a _ hx
  have h : ContDiffAt ℝ ∞ (fun t => (Real.sqrt t)⁻¹) (rho D a x) :=
    (Real.contDiffAt_sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  exact (h.comp_contMDiffAt ((rho_smooth D a).contMDiffAt
    ((isOpen_extChartAt_source a).mem_nhds hx))).contMDiffWithinAt

lemma half_support (D : PositiveDensity M) (a : M) (χ : M → ℝ) :
    tsupport (halfWeight D a χ) ⊆ tsupport χ :=
  tsupport_mul_subset_left (g := fun x => (Real.sqrt (rho D a x))⁻¹)

lemma piece_h1 [CompactSpace M] [IsFiniteMeasure m.μ] (hχ : ScalarOn M Set.univ χ)
    (hs : tsupport χ ⊆ (chart a).source) {u G} (hu : H1 g m.μ u G) :
    CompactH1 (piece D a χ u) (pieceGrad D a χ g u G) :=
  rep_h1 hu (half_smooth hχ) ((half_support D a χ).trans hs)

lemma piece_zero (D : PositiveDensity M) (a : M) (χ u : M → ℝ) (y : E M.dim)
    (hy : y ∉ chart a '' tsupport χ) : piece D a χ u y = 0 := by
  by_cases ht : y ∈ (chart a).target
  · have hx : (chart a).symm y ∉ tsupport χ := fun h => hy ⟨_,h,(chart a).right_inv ht⟩
    simp only [piece,localRep,Set.indicator_of_mem ht,Pi.mul_apply,halfWeight,image_eq_zero_of_notMem_tsupport hx,zero_mul,mul_zero]
  exact rep_zero ht _

lemma piece_sq [CompactSpace M] (hχ : ScalarOn M Set.univ χ)
    (hs : tsupport χ ⊆ (chart a).source) {u : M → ℝ} (hu : MemLp u 2 m.μ) :
    (∫ y, piece D a χ u y ^ 2) = ∫ x, χ x ^ 2 * u x ^ 2 ∂m.μ := by
  have hi := bounded_times ((smooth_cont hχ).pow 2) hu.integrable_sq
  refine (chart_integral m a hi ?_ ?_ ?_).2
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
  · intro y hy
    simp [piece,rep_zero hy]
  intro x hx
  have hp := rho_positive D a x hx
  have hr := Real.sqrt_pos.mpr hp
  rw [piece,rep_eq hx,Pi.mul_apply,halfWeight]
  simp only [mul_pow,inv_pow,Real.sq_sqrt hp.le]
  simp only [Pi.pow_apply]
  field_simp

lemma piece_sub (D : PositiveDensity M) (a : M) (χ u v : M → ℝ) (y : E M.dim) :
    piece D a χ (u - v) y = piece D a χ u y - piece D a χ v y := by
  by_cases hy : y ∈ (chart a).target
  · simp only [piece,localRep,Set.indicator_of_mem hy,Pi.mul_apply,Pi.sub_apply,mul_sub]
  simp [piece,rep_zero hy]


lemma flux_estimate [CompactSpace M] (g : RiemannianMetric M) {X : TangentField M}
    (hx : VectorFieldOn M Set.univ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : M → ℝ) (G : TangentField M) x,
      flux g u G X x ^ 2 ≤ C * (g.g x (G x) (G x) + u x ^ 2) := by
  have hv := smooth_cont (g.smooth _ isOpen_univ _ _ hx hx)
  have hd := (smooth_cont (div_smooth g hx)).pow 2
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hv.add hd).continuousOn
  refine ⟨2 * |B|,by positivity,?_⟩
  intro u G x
  have h : g.g x (X x) (X x) + divergence g X x ^ 2 ≤ |B| :=
    (le_abs_self _).trans ((hB x (Set.mem_univ _)).trans (le_abs_self _))
  have h1 := (metric_cs g x (G x) (X x)).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (sq_nonneg _)).trans h) (metric_nonneg g x (G x)))
  have h2 := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (metric_nonneg g x (X x))).trans h) (sq_nonneg (u x))
  unfold flux
  nlinarith only [h1,h2,sq_nonneg (g.g x (G x) (X x) - u x * divergence g X x)]

lemma piece_grad_bound [CompactSpace M] [IsFiniteMeasure m.μ]
    (hχ : ScalarOn M Set.univ χ) (hs : tsupport χ ⊆ (chart a).source)
    {f : ℕ → M → ℝ} {F : ℕ → TangentField M} (hf : ∀ j, H1 g m.μ (f j) (F j))
    (L : ℝ) (hb : ∀ j, (∫ x, f j x ^ 2 ∂m.μ) ≤ L ∧ dirichlet g m.μ (F j) ≤ L)
    (i : Fin M.dim) :
    ∃ B : ℝ, ∀ j, (∫ y, pieceGrad D a χ g (f j) (F j) y i ^ 2) ≤ B := by
  let X := halfWeight D a χ • coordField a i
  have hx : VectorFieldOn M Set.univ X :=
    smul_patch (half_smooth hχ) ((half_support D a χ).trans hs) (extend_smooth a _)
  obtain ⟨C,hC,h⟩ := flux_estimate g hx
  obtain ⟨R,hR⟩ := (isClosed_tsupport χ).isCompact.exists_bound_of_continuousOn
    ((rho_smooth D a).continuousOn.mono hs)
  refine ⟨(|R| * C) * (L + L),fun j => ?_⟩
  let P := fun y => pieceGrad D a χ g (f j) (F j) y i ^ 2
  let V := fun x => rho D a x * flux g (f j) (F j) X x ^ 2
  have hi : Integrable P := ((piece_h1 hχ hs (hf j)).2.2 i).1.integrable_sq
  have hz (x : M) (hh : x ∉ tsupport χ) : V x = 0 := by
    have hy : X =ᶠ[𝓝 x] 0 := vanish_smul (mt (@half_support M D a χ x) hh) _
    simp [V,flux_zero hy]
  have h0 (x) (hh : x ∉ (chart a).source) := hz x (mt (@hs x) hh)
  have he (x) (hh : x ∈ (chart a).source) : P (chart a x) = rho D a x * V x := by
    unfold P pieceGrad V X
    rw [rep_eq hh]
    ring
  have hv := SharpSobolev.chart_back m hi h0 he
  have ht (y) (hy : y ∉ (chart a).target) : P y = 0 := by simp [P,pieceGrad,rep_zero hy]
  change (∫ y, P y) ≤ _
  rw [(chart_integral m a hv h0 ht he).2]
  have hsum : Integrable (fun x => g.g x (F j x) (F j x) + f j x ^ 2) m.μ :=
    (hf j).2.1.add (hf j).1.integrable_sq
  refine (integral_mono hv (hsum.const_mul (|R| * C)) ?_).trans ?_
  · intro x
    have hn := add_nonneg (metric_nonneg g x (F j x)) (sq_nonneg (f j x))
    by_cases hχx : x ∈ tsupport χ
    · dsimp only
      rw [mul_assoc]
      exact mul_le_mul ((le_abs_self _).trans ((hR x hχx).trans (le_abs_self _)))
        (h _ _ x) (sq_nonneg _) (abs_nonneg _)
    rw [hz x hχx]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hC) hn
  · rw [integral_const_mul,integral_add (hf j).2.1 (hf j).1.integrable_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add (hb j).2 (hb j).1) (by positivity)


lemma scalar_extract (hc : Closed M) (hm : Volume g μ)
    {f : ℕ → M → ℝ} {F : ℕ → TangentField M} (hf : ∀ j, H1 g μ (f j) (F j))
    (L : ℝ) (hb : ∀ j, (∫ x, f j x ^ 2 ∂μ) ≤ L ∧ dirichlet g μ (F j) ≤ L) :
    ∃ (σ : ℕ → ℕ) (z : Lp ℝ 2 μ), StrictMono σ ∧
      Tendsto (fun j => (hf (σ j)).1.toLp _) atTop (𝓝 z) ∧
      ∀ᵐ x ∂μ, Tendsto (fun j => f (σ j) x) atTop (𝓝 (z x)) := by
  let := hc.1
  let := finite_volume hm
  obtain ⟨D,_,m,rfl⟩ := hm
  obtain ⟨s,φ,hφ,hs,h1⟩ := SharpSobolev.square_cover (M := M)
    (fun x => (chart x).source) (fun x => isOpen_extChartAt_source x)
    (fun x => mem_extChartAt_source x)
  let S := fun i : s => chart i '' tsupport (φ i)
  have hS (i : s) : IsCompact (S i) := (isClosed_tsupport (φ i)).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt _).mono (hs i))
  let w (j : ℕ) (i : s) := piece D i (φ i) (f j)
  let A (j : ℕ) (i : s) := pieceGrad D i (φ i) g (f j) (F j)
  have hw (j i) : CompactH1 (w j i) (A j i) := piece_h1 (hφ i) (hs i) (hf j)
  have eq (u : M → ℝ) (hu : MemLp u 2 m.μ) :
      (∑ i : s, ∫ y, piece D i (φ i) u y ^ 2) = ∫ x, u x ^ 2 ∂m.μ := by
    have hi (i) : Integrable (fun x => φ i x ^ 2 * u x ^ 2) m.μ :=
      bounded_times ((smooth_cont (hφ i)).pow 2) hu.integrable_sq
    simp_rw [fun i => piece_sq (hφ i) (hs i) hu]
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.sum_mul,h1,one_mul]
  have hB (i : s) : ∃ B : ℝ, ∀ j, (∫ y, w j i y ^ 2) ≤ B ∧
      ∀ k, (∫ y, (A j i y k) ^ 2) ≤ B := by
    choose C hC using piece_grad_bound (hφ i) (hs i) hf L hb
    obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
    refine ⟨max L B, fun j => ⟨?_,fun k => (hC k j).trans
      ((hB (Set.mem_range_self k)).trans (le_max_right _ _))⟩⟩
    refine le_trans ?_ ((hb j).1.trans (le_max_left _ _))
    rw [← eq _ (hf j).1]
    exact Finset.single_le_sum (f := fun k => ∫ y, w j k y ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
  obtain ⟨σ,hσ,ht⟩ := chart_subsequence S hS w A hw
    (fun j i => piece_zero D i (φ i) (f j)) hB
  let T (j) := (hf (σ j)).1.toLp _
  have hT (j) : T j =ᵐ[m.μ] f (σ j) := (hf (σ j)).1.coeFn_toLp
  have hC : CauchySeq T := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have h := (tendsto_finsetSum Finset.univ (fun i _ => ht i)).sqrt
    simp only [Finset.sum_const_zero,Real.sqrt_zero] at h
    apply h.congr
    intro k
    have hdist := dist_integral (hT k.1) (hT k.2)
    have hsum := eq _ ((hf (σ k.1)).1.sub (hf (σ k.2)).1)
    simp only [piece_sub,Pi.sub_apply] at hsum
    exact (congrArg Real.sqrt (hsum.trans hdist.symm)).trans (Real.sqrt_sq dist_nonneg)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨τ,hτ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  refine ⟨σ ∘ τ,z,hσ.comp hτ,hz.comp hτ.tendsto_atTop,?_⟩
  filter_upwards [ae_all_iff.mpr hT,ha] with x hx h
  exact h.congr (fun j => hx (τ j))

end Rellich

section Limits
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {z : Lp ℝ 2 μ} {f : ℕ → M → ℝ} {F : ℕ → TangentField M}

lemma scalar_pair_limit (hf : ∀ j, MemLp (f j) 2 μ)
    (ht : Tendsto (fun j => (hf j).toLp _) atTop (𝓝 z))
    {v : M → ℝ} (hv : MemLp v 2 μ) :
    Tendsto (fun j => ∫ x, f j x * v x ∂μ) atTop (𝓝 (∫ x, z x * v x ∂μ)) := by
  have h := ((innerSL ℝ (hv.toLp v)).continuous.tendsto z).comp ht
  change Tendsto (fun j => innerSL ℝ (hv.toLp v) ((hf j).toLp _)) atTop
    (𝓝 (innerSL ℝ (hv.toLp v) z)) at h
  simp_rw [fun j => l2_pair_eq (hf j).coeFn_toLp hv.coeFn_toLp,
    l2_pair_eq (z := z) (u := z) EventuallyEq.rfl hv.coeFn_toLp] at h
  exact h

lemma scalar_sq_limit (hf : ∀ j, MemLp (f j) 2 μ)
    (ht : Tendsto (fun j => (hf j).toLp _) atTop (𝓝 z)) :
    Tendsto (fun j => ∫ x, (f j - z) x ^ 2 ∂μ) atTop (𝓝 0) := by
  have h := (ht.dist (tendsto_const_nhds (x := z))).pow 2
  rw [dist_self,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact h.congr (fun j => dist_integral (hf j).coeFn_toLp (w := z) (v := z) EventuallyEq.rfl)

lemma continuous_times [CompactSpace M] {v b : M → ℝ} (hb : Continuous b) (hv : MemLp v 2 μ) :
    MemLp (fun x => b x * v x) 2 μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  apply hv.of_le_mul (c := C) (hb.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (Set.mem_univ _)) (norm_nonneg _)

lemma weak_limit [CompactSpace M] [IsFiniteMeasure μ]
    (hf : ∀ j, H1 g μ (f j) (F j))
    (ht : Tendsto (fun j => (hf j).1.toLp _) atTop (𝓝 z))
    {G : TangentField M} (hi : Integrable (fun x => g.g x (G x) (G x)) μ)
    (h : ∀ X, weakMeas g μ X → Integrable (fun x => g.g x (X x) (X x)) μ →
      Integrable (fun x => g.g x (G x) (X x)) μ ∧
      Tendsto (fun j => ∫ x, g.g x (F j x) (X x) ∂μ) atTop
        (𝓝 (∫ x, g.g x (G x) (X x) ∂μ))) : H1 g μ z G := by
  refine ⟨Lp.memLp z,hi,fun X hX => ?_⟩
  have hX' : Integrable (fun x => g.g x (X x) (X x)) μ := by
    simpa using bounded_times (smooth_cont (g.smooth _ isOpen_univ _ _ hX hX))
      (integrable_const (μ := μ) (1 : ℝ))
  obtain ⟨hx,hl⟩ := h X (smooth_meas hX) hX'
  have hd : MemLp (divergence g X) 2 μ := by
    simpa using continuous_times (smooth_cont (div_smooth g hX)) (memLp_const (μ := μ) 1)
  have hh := (scalar_pair_limit (fun j => (hf j).1) ht hd).neg
  exact ⟨hx,tendsto_nhds_unique hl (hh.congr fun j => ((hf j).2.2 X hX).2.symm)⟩


lemma form_limit [CompactSpace M] [IsFiniteMeasure μ]
    (hf : ∀ j, H1 g μ (f j) (F j))
    (ht : Tendsto (fun j => (hf j).1.toLp _) atTop (𝓝 z))
    {G : TangentField M} (hz : H1 g μ z G)
    (hw : Tendsto (fun j => ∫ x, g.g x (F j x) (G x) ∂μ) atTop
        (𝓝 (∫ x, g.g x (G x) (G x) ∂μ))) :
    Tendsto (fun j => ∫ x, form g (f j) (F j) z G x ∂μ) atTop (𝓝 (energy g μ z G)) := by
  have hr := smooth_cont (scalar_smooth g)
  have hv := continuous_times hr hz.1
  have hp := (hw.const_mul (a M.dim)).add (scalar_pair_limit (fun j => (hf j).1) ht hv)
  have eq (v H) (h : H1 g μ v H) :
      (∫ x, form g v H z G x ∂μ) = a M.dim * (∫ x, g.g x (H x) (G x) ∂μ) +
        ∫ x, v x * (scalar g x * z x) ∂μ := by
    obtain ⟨hi,hj,_⟩ := cross_integrals hr h hz (h1_affine _ _ _ _ h hz 1)
    unfold form
    erw [integral_add (hi.const_mul _) hj,integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    ring
  have he : energy g μ z G = ∫ x, form g z G z G x ∂μ := by
    simp only [energy,form,sq,mul_assoc]
  rw [he,eq _ _ hz]
  simp_rw [fun j => eq _ _ (hf j)]
  exact hp

end Limits

/-- Weak attainment of the Yamabe quotient strictly below the round sphere threshold, including the variational identity for every H¹ test function. -/
theorem attain : Specs.IndexGeometry.GEO12.YamabeAttain.attain := by
  intro M hc hconn hn g μ hm hy
  let := hc.1
  let := finite_volume hm
  obtain ⟨f,F,L,hf,hnn,h1,hb,hmin⟩ := bounded_minimizing_sequence hc hn hm
  obtain ⟨σ,z,hσ,ht,hae⟩ := scalar_extract hc hm hf L hb
  obtain ⟨τ,G,hτ,hG,hi,hw⟩ := gradient_extract (fun j => hf (σ j)) L
    (fun j => (hb (σ j)).2)
  let k := σ ∘ τ
  have hv (j) := hf (k j)
  have hz : Tendsto (fun j => (hv j).1.toLp _) atTop (𝓝 z) := ht.comp hτ.tendsto_atTop
  have hu := weak_limit hv hz hi hw
  refine attain_of_subsequence SharpSobolev.sharp SharpSobolev.positive hc hn hm hy
    (smooth_cont (scalar_smooth g)) h1_affine hv hu
    (fun j => Eventually.of_forall (hnn (k j))) (fun j => h1 (k j))
    (hmin.comp (hσ.comp hτ).tendsto_atTop) (form_limit hv hz hu (hw G hG hi).2) ?_
    (scalar_sq_limit (fun j => (hv j).1) hz)
  filter_upwards [hae] with x hx
  exact hx.comp hτ.tendsto_atTop

end IndexGeometry.GEO12.YamabeAttain
