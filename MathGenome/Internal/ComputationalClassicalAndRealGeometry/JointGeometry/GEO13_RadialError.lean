import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaultCharts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UnarySmooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_GenericClosure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RadialError
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Baire.CompleteMetrizable

namespace JointGeometry.GEO13

open Set Filter MvPolynomial
open scoped Topology InnerProductSpace
open Specs.JointGeometry.GEO13_RadialError Specs.JointGeometry.GEO13_Definability
open private dCongr dPull dAnd dEx dFiniteAll dLt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dPolynomialEq dProjectionGraph
  coordinateMatrix apply_coordinateMatrix coordinateTopology_real from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaultCharts
open private stableRight_definable from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
open private full_iff_interior_real from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaultCharts

attribute [-instance] Specs.JointGeometry.GEO13_UnarySmooth.realIsRealClosed

noncomputable section

universe v w
variable {E : Expansion.{0,v,w} ℝ}

local notation "Coords" => fun n : ℕ => Fin n → ℝ
local notation "Euc" => fun n : ℕ => EuclideanSpace ℝ (Fin n)

private theorem definable_polynomial_pos {ι : Type} (p : MvPolynomial ι ℝ) :
    Definable E {z | 0 < p.eval z} := by
  let j : Fin 1 → ι ⊕ Fin 1 := Sum.inr
  apply dCongr (dEx (κ := Fin 1)
    (dAnd (dPolynomialEq (rename Sum.inl p) (X (j 0)))
      (show Definable E {z | 0 < z (j 0)} from
        dCongr (dEx (κ := Fin 1)
          (dAnd (dPolynomialEq (X (Sum.inr (0 : Fin 1))) 0)
            (dLt (Sum.inr 0) (Sum.inl (j 0))))) (fun z => by
              constructor
              · intro hz
                exact ⟨0, by simpa [j] using hz⟩
              · rintro ⟨x, hx⟩
                have he : x 0 = 0 := by simpa using hx.1
                simpa [j, he] using hx.2))))
  intro z
  constructor
  · intro hz
    exact ⟨fun _ => p.eval z, by simpa [j, eval_rename] using hz⟩
  · rintro ⟨x, hx⟩
    have he : p.eval z = x 0 := by simpa [j, eval_rename] using hx.1
    simpa [j, ← he] using hx.2

private theorem unary_eventually_or (ho : IsOMinimal E) {s : Set ℝ}
    (hs : Definable₁ E s) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ s) ∨ (∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s) := by
  obtain ⟨b, hb, h | h⟩ := stableRight_definable ho hs 0
  · exact Or.inl (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b, hb, h⟩)
  · exact Or.inr (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b, hb, h⟩)

/-- A positive lower bound on the scaled derivative forces the function below
every lower bound by comparison with the logarithm. -/
private theorem no_positive_scaled_derivative {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hd : ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ f r)
    (hbound : ∀ r ∈ Ioo 0 b, -1 ≤ f r)
    (hder : ∀ r ∈ Ioo 0 b, c ≤ r * deriv f r) : False := by
  let g := fun r => f r - c * Real.log r
  have hg (r : ℝ) (hr : r ∈ Ioo 0 b) :
      HasDerivAt g (deriv f r - c * r⁻¹) r :=
    (hd r hr).hasDerivAt.sub ((Real.hasDerivAt_log hr.1.ne').const_mul c)
  have hmono : MonotoneOn g (Ioo 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo ..)
    · exact fun r hr => (hg r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hg r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hg r hr').deriv, sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hr'.1]
      simpa [mul_comm] using hder r hr'
  obtain ⟨s, hs⟩ := exists_between hb
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r < (-1 - g s) / c :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  have htail : Ioo 0 s ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs.1
  obtain ⟨r, hr, hlog⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 s from htail).and hsmall).exists
  have hrb : r ∈ Ioo 0 b := ⟨hr.1, hr.2.trans hs.2⟩
  have hle := hmono hrb hs hr.2.le
  have hlog' := (lt_div_iff₀ hc).mp hlog
  dsimp [g] at hle ⊢
  change f r - c * Real.log r ≤ g s at hle
  nlinarith [hbound r hrb]

private theorem eventually_Ioo {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 b := Ioo_mem_nhdsGT hb

private abbrev ScalarGraph (E : Expansion.{0,v,w} ℝ) (D : Set ℝ) (f : ℝ → ℝ) :=
  Definable E {z : Fin 2 → ℝ | z 0 ∈ D ∧ f (z 0) = z 1}

private theorem scaled_derivative_tendsto (ho : IsOMinimal E) {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hd : ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ f r)
    (hbound : ∀ r ∈ Ioo 0 b, |f r| ≤ 1)
    (hgraph : ScalarGraph E (Ioo 0 b) (deriv f)) :
    Tendsto (fun r => r * deriv f r) (𝓝[>] 0) (𝓝 0) := by
  have hmake (c : ℝ) (s : ℝ) :
      Definable₁ E {r | r ∈ Ioo 0 b ∧ 0 < s * (r * deriv f r) - c} := by
    apply dCongr (dEx (κ := Fin 1) (dAnd
      (dPull hgraph (![Sum.inl (0 : Fin 1), Sum.inr 0]))
      (definable_polynomial_pos (E := E)
        (C s * (X (Sum.inl (0 : Fin 1)) * X (Sum.inr (0 : Fin 1))) - C c))))
    intro z
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, eval_X]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨fun _ => deriv f (z 0), ⟨hr, rfl⟩, h⟩
    · rintro ⟨y, ⟨hr, hy⟩, h⟩
      exact ⟨hr, hy.symm ▸ h⟩
  have hsmall (c : ℝ) (hc : 0 < c) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), s * (r * deriv f r) ≤ c := by
    rcases unary_eventually_or ho (hmake c s) with h | h
    · obtain ⟨a, ha, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
      let b' := min a b
      have hb' : 0 < b' := lt_min ha hb
      have hrs (r : ℝ) (hr : r ∈ Ioo 0 b') : r ∈ Ioo 0 b := ⟨hr.1, hr.2.trans_le (min_le_right ..)⟩
      exfalso
      apply no_positive_scaled_derivative hb' hc (f := fun r => s * f r)
      · exact fun r hr => (hd r (hrs r hr)).const_mul s
      · intro r hr
        have hh := abs_le.mp (hbound r (hrs r hr))
        rcases hs with rfl | rfl <;> linarith
      · intro r hr
        rw [((hd r (hrs r hr)).hasDerivAt.const_mul s).deriv]
        have ht := (htail ⟨hr.1, hr.2.trans_le (min_le_left ..)⟩).2
        linarith only [ht, mul_left_comm r s (deriv f r)]
    · filter_upwards [h, Ioo_mem_nhdsGT hb] with r hr hrb
      exact le_of_not_gt (fun ht => hr ⟨hrb, sub_pos.mpr ht⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsmall (ε/2) (by positivity) 1 (Or.inl rfl),
    hsmall (ε/2) (by positivity) (-1) (Or.inr rfl)] with r h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

private theorem definable_scalar_interval {b : ℝ} :
    Definable₁ E (Ioo 0 b) := by
  exact dCongr (dAnd (definable_polynomial_pos (X (0 : Fin 1)))
    (definable_polynomial_pos (C b - X (0 : Fin 1)))) (fun z => by simp)

private theorem smooth_scalar_tail (ho : IsOMinimal E) {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : ScalarGraph E (Ioo 0 b) f) :
    ∃ a ∈ Ioo 0 b, (∀ r ∈ Ioo 0 a, DifferentiableAt ℝ f r) ∧
      ScalarGraph E (Ioo 0 a) (deriv f) := by
  obtain ⟨cuts, hc, hopen, hdiff, hgraph⟩ :=
    unary_smooth E ho (ordConnected_Ioo (a := (0 : ℝ)) (b := b)) hf
  have h0 : (0 : ℝ) ∉ (cuts : Set ℝ) := fun h => lt_irrefl _ (hc h).1
  have htail : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 b \ (cuts : Set ℝ) :=
    (eventually_Ioo hb).and
      (mem_nhdsWithin_of_mem_nhds (cuts.finite_toSet.isClosed.isOpen_compl.mem_nhds h0))
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htail
  let c := min a b / 2
  have hcp : 0 < c := half_pos (lt_min ha hb)
  have hca : c < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left ..)
  have hcb : c < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right ..)
  have hsub' : Ioo 0 c ⊆ Ioo 0 b \ (cuts : Set ℝ) :=
    fun _ hr => hsub ⟨hr.1, hr.2.trans hca⟩
  refine ⟨c, ⟨hcp,hcb⟩, fun r hr => ?_, ?_⟩
  · exact (hdiff.differentiableOn (by decide) r (hsub' hr)).differentiableAt
      (hopen.mem_nhds (hsub' hr))
  · exact dCongr (dAnd (dPull (definable_scalar_interval (E := E) (b := c)) (fun _ => (0 : Fin 2)))
      hgraph) (fun z => ⟨fun h => ⟨h.1, hsub' h.1, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩)

private theorem radial_error_of_curve {n : ℕ} (ho : IsOMinimal E)
    {S : Set (Coords n)} {y : Coords n} {b η : ℝ} (hb : 0 < b) (hη : 0 < η)
    (u : ℝ → Coords n)
    (hu : ∀ j, ScalarGraph E (Ioo 0 b) (fun r => u r j))
    (hunit : ∀ r ∈ Ioo 0 b, ‖toEuclidean n (u r)‖ = 1)
    (hS : ∀ r ∈ Ioo 0 b, y + r • u r ∈ S)
    (herr : ∀ r ∈ Ioo 0 b, η < radialError S (y + r • u r) y) : False := by
  classical
  let du : ℝ → Coords n := fun r j => deriv (fun t => u t j) r
  have hcoord (j : Fin n) :
      (∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt (fun t => u t j) (du r j) r) ∧
      Tendsto (fun r => r * du r j) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨a, ha, hd, hgraph⟩ := smooth_scalar_tail ho hb (hu j)
    refine ⟨(eventually_Ioo ha.1).mono (fun r hr => (hd r hr).hasDerivAt), ?_⟩
    exact scaled_derivative_tendsto ho ha.1 hd
      (fun r hr => by
        have h := PiLp.norm_apply_le (toEuclidean n (u r)) j
        change ‖u r j‖ ≤ ‖toEuclidean n (u r)‖ at h
        simpa only [hunit r ⟨hr.1, hr.2.trans ha.2⟩, Real.norm_eq_abs] using h)
      hgraph
  have hdu : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt u (du r) r :=
    (eventually_all.2 fun j => (hcoord j).1).mono fun _ h => hasDerivAt_pi.mpr h
  have hlim : Tendsto (fun r => r • du r) (𝓝[>] 0) (𝓝 (0 : Coords n)) :=
    tendsto_pi_nhds.2 fun j => (hcoord j).2
  have hnorm : Tendsto (fun r => ‖toEuclidean n (r • du r)‖) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (toEuclidean n) (𝓝 (0 : Coords n)) (𝓝 (0 : Euc n)) := by
      simpa only [map_zero] using ((toEuclidean n).continuous.continuousAt (x := 0)).tendsto
    simpa only [Function.comp_apply, norm_zero] using (he.comp hlim).norm
  have hsmall := hnorm.eventually (gt_mem_nhds hη)
  obtain ⟨r, hr, hd, hlt⟩ := ((eventually_Ioo hb).and (hdu.and hsmall)).exists
  let x : ℝ → Coords n := fun t => y + t • u t
  have hx : HasDerivAt x (u r + r • du r) r := by
    change HasDerivAt (fun t => y + ((id : ℝ → ℝ) • u) t) (u r + r • du r) r
    simpa only [one_smul, id_eq, add_comm] using ((hasDerivAt_id r).smul hd).const_add y
  have htan : toEuclidean n (u r + r • du r) ∈ embeddedTangentSpace S (x r) := by
    apply Submodule.subset_span
    refine ⟨fun t => x (t + r), by simp, ?_, ?_⟩
    · have hh : ContinuousAt (fun t : ℝ => t + r) 0 := by fun_prop
      have hh' : Tendsto (fun t : ℝ => t + r) (𝓝 0) (𝓝 r) := by simpa using hh.tendsto
      exact (hh'.eventually (isOpen_Ioo.mem_nhds hr)).mono fun t ht => hS (t+r) ht
    · have hshift : HasDerivAt (fun t : ℝ => t + r) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).add_const r
      have hx' : HasDerivAt x (u r + r • du r) (0 + r) := by rwa [zero_add]
      change HasDerivAt (x ∘ fun t : ℝ => t + r)
        ((toEuclidean n).symm (toEuclidean n (u r + r • du r))) 0
      simpa only [ContinuousLinearEquiv.symm_apply_apply, one_smul] using hx'.scomp 0 hshift
  have hsec : secantDirection (x r) y = toEuclidean n (u r) := by
    unfold secantDirection
    change ‖toEuclidean n (y + r • u r - y)‖⁻¹ • _ = _
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hunit r hr,
      mul_one, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
  let P := (embeddedTangentSpace S (x r))ᗮ.starProjection
  have hzero : P (toEuclidean n (u r) + toEuclidean n (r • du r)) = 0 := by
    rw [← map_add]
    exact Submodule.starProjection_orthogonal_apply_eq_zero htan
  have hle : radialError S (x r) y ≤ ‖toEuclidean n (r • du r)‖ := by
    change ‖P (secantDirection (x r) y)‖ ≤ _
    rw [map_add] at hzero
    rw [hsec]
    rw [eq_neg_of_add_eq_zero_left hzero, norm_neg]
    exact Submodule.norm_starProjection_apply_le _ _
  exact (not_lt_of_ge (hle.trans hlt.le)) (herr r hr)

private theorem not_mem_closure_of_radial_error {n : ℕ} (ho : IsOMinimal E)
    {S A : Set (Coords n)} (hA : Definable E A) (hAS : A ⊆ S)
    {y : Coords n} (hy : y ∉ A) {η : ℝ} (hη : 0 < η)
    (herr : ∀ x ∈ A, η < radialError S x y) : y ∉ closure A := by
  classical
  intro hyc
  let R : Set (Fin 1 ⊕ Fin n → ℝ) := {z |
    0 < z (Sum.inl 0) ∧ ‖toEuclidean n (z ∘ Sum.inr)‖ = 1 ∧
      y + z (Sum.inl 0) • (z ∘ Sum.inr) ∈ A}
  have hR : Definable E R := by
    let j : Fin 1 ⊕ Fin n → (Fin 1 ⊕ Fin n) ⊕ Fin n := Sum.inl
    apply dCongr (dEx (κ := Fin n) (dAnd
      (definable_polynomial_pos (X (j (Sum.inl 0))))
      (dAnd (dPolynomialEq (∑ i : Fin n, X (j (Sum.inr i)) ^ 2) 1)
        (dAnd (dPull hA Sum.inr)
          (dFiniteAll fun i : Fin n => dPolynomialEq (X (Sum.inr i))
            (C (y i) + X (j (Sum.inl 0)) * X (j (Sum.inr i))))))))
    intro z
    have hn : (‖toEuclidean n (z ∘ Sum.inr)‖ = 1) ↔
        ∑ i : Fin n, (z (Sum.inr i)) ^ 2 = 1 := by
      have he : ‖toEuclidean n (z ∘ Sum.inr)‖ ^ 2 =
          ∑ i : Fin n, (z (Sum.inr i)) ^ 2 :=
        EuclideanSpace.real_norm_sq_eq _
      rw [← he]
      simpa only [one_pow] using
        (sq_eq_sq₀ (norm_nonneg (toEuclidean n (z ∘ Sum.inr))) zero_le_one).symm
    simp only [j, hn, Sum.elim_inl, Sum.elim_inr, map_sum, map_pow,
      eval_X, map_one, map_add, map_mul, eval_C]
    constructor
    · rintro ⟨hp, hnorm, hz⟩
      exact ⟨y + z (Sum.inl 0) • (z ∘ Sum.inr), hp, hnorm, hz, fun _ => rfl⟩
    · rintro ⟨x, hp, hnorm, hx, he⟩
      have he' : x = y + z (Sum.inl 0) • (z ∘ Sum.inr) := funext he
      exact ⟨hp, hnorm, he' ▸ hx⟩
  let D : Set (Fin 1 → ℝ) := {r | ∃ u : Coords n, Sum.elim r u ∈ R}
  have hD : Definable E D := dEx hR
  let D₁ : Set ℝ := {r | (fun _ : Fin 1 => r) ∈ D}
  have hD₁ : Definable₁ E D₁ := by
    apply dCongr hD
    intro z
    change ((fun _ : Fin 1 => z 0) ∈ D) ↔ z ∈ D
    have hz : (fun _ : Fin 1 => z 0) = z := funext fun j => by rw [Fin.eq_zero j]
    rw [hz]
  have hnbr : 0 ∈ closure D₁ := by
    have hcont : Continuous (fun x : Coords n => ‖toEuclidean n (x - y)‖) := by fun_prop
    have hh := hcont.continuousAt.continuousWithinAt.mem_closure_image hyc
    simp only [sub_self, map_zero, norm_zero] at hh
    apply closure_mono ?_ hh
    rintro r ⟨x, hx, rfl⟩
    let l := ‖toEuclidean n (x - y)‖
    have hl : 0 < l := norm_pos_iff.mpr (fun h =>
      hy ((sub_eq_zero.mp ((toEuclidean n).map_eq_zero_iff.mp h)) ▸ hx))
    refine ⟨l⁻¹ • (x-y), hl, ?_, ?_⟩
    · change ‖toEuclidean n (l⁻¹ • (x-y))‖ = 1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl),
        inv_mul_cancel₀ hl.ne']
    · change y + l • (l⁻¹ • (x-y)) ∈ A
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_sub_cancel]
      exact hx
  obtain ⟨b, hb, htail | htail⟩ := stableRight_definable ho hD₁ 0
  swap
  · obtain ⟨r, hr, hrD⟩ := mem_closure_iff.mp hnbr (Iio b) isOpen_Iio hb
    have hr0 : 0 < r := by
      obtain ⟨u, hu⟩ := hrD
      exact hu.1
    exact htail ⟨hr0, hr⟩ hrD
  obtain ⟨g, hg, hrel⟩ := definable_choice E ho hD hR (fun r hr => hr)
  let u : ℝ → Coords n := fun r => if h : (fun _ : Fin 1 => r) ∈ D then g ⟨_,h⟩ else 0
  have hvalue (r : ℝ) (hr : r ∈ Ioo 0 b) : u r = g ⟨_, htail hr⟩ := dite_eq_left (htail hr)
  have hR' (r : ℝ) (hr : r ∈ Ioo 0 b) :
      ‖toEuclidean n (u r)‖ = 1 ∧ y + r • u r ∈ A := by
    rw [hvalue r hr]
    exact (hrel ⟨_, htail hr⟩).2
  apply radial_error_of_curve ho hb hη u _ (fun r hr => (hR' r hr).1)
    (fun r hr => hAS (hR' r hr).2) (fun r hr => herr _ (hR' r hr).2)
  intro i
  apply dCongr (dAnd
    (dPull (definable_scalar_interval (E := E) (b := b)) (fun _ => (0 : Fin 2)))
    (dEx (κ := Fin n) (dAnd
      (dPull hg (Sum.elim (fun _ => Sum.inl (0 : Fin 2)) Sum.inr))
      (dPolynomialEq (X (Sum.inr i)) (X (Sum.inl (1 : Fin 2)))))))
  intro z
  simp only [eval_X, Sum.elim_inr, Sum.elim_inl, Function.comp_apply]
  change (_ ∧ _) ↔ (z 0 ∈ Ioo 0 b ∧ ∃ w : Coords n,
    (∃ t : D, (fun _ : Fin 1 => z 0) = t.val ∧ w = g t) ∧ w i = z 1)
  constructor
  · rintro ⟨hr, hz⟩
    exact ⟨hr, u (z 0), ⟨⟨_, htail hr⟩, rfl, hvalue _ hr⟩, hz⟩
  · rintro ⟨hr, w, ⟨t, ht, rfl⟩, hz⟩
    have ht' : t = ⟨_, htail hr⟩ := Subtype.ext ht.symm
    rw [ht'] at hz
    exact ⟨hr, by rw [hvalue _ hr, hz]⟩

private theorem radialError_lt_iff {n : ℕ} {S : Set (Coords n)} {x z : Coords n}
    {η : ℝ} (hη : 0 < η) :
    η < radialError S x z ↔
      η ^ 2 * (∑ i : Fin n, (x i - z i) ^ 2) <
        ∑ i : Fin n, ((x i - z i) - ∑ j : Fin n,
          coordinateMatrix n (tangentProjection S x) (i,j) * (x j - z j)) ^ 2 := by
  let u := toEuclidean n (x - z)
  let P := (embeddedTangentSpace S x)ᗮ.starProjection
  have huv : ‖u‖ ^ 2 = ∑ i : Fin n, (x i - z i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq u
  have hPu : ‖P u‖ ^ 2 = ∑ i : Fin n, ((x i - z i) - ∑ j : Fin n,
      coordinateMatrix n (tangentProjection S x) (i,j) * (x j - z j)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have he : P u = u - tangentProjection S x u := by
      change (embeddedTangentSpace S x)ᗮ.starProjection u =
        u - (embeddedTangentSpace S x).starProjection u
      rw [Submodule.starProjection_orthogonal]
      rfl
    rw [he]
    change (x i - z i) - (tangentProjection S x u) i = _
    rw [apply_coordinateMatrix]
    rfl
  rw [← huv, ← hPu]
  change η < ‖P (‖u‖⁻¹ • u)‖ ↔ η ^ 2 * ‖u‖ ^ 2 < ‖P u‖ ^ 2
  by_cases h : u = 0
  · simp [h, not_lt_of_ge hη.le]
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr h
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      ← div_eq_inv_mul, lt_div_iff₀ hn, ← mul_pow,
      sq_lt_sq₀ (mul_nonneg hη.le hn.le) (norm_nonneg _)]

private theorem definable_affine_graph {ι κ ρ : Type} [Fintype κ] [Fintype ρ]
    (L : (κ → ℝ) →ₗ[ℝ] (ρ → ℝ)) (a : ρ → ℝ) (i : κ → ι) (j : ρ → ι) :
    Definable E {z | z ∘ j = a + L (z ∘ i)} := by
  classical
  let M := LinearMap.toMatrix' L
  apply dCongr (dFiniteAll fun s : ρ =>
    dPolynomialEq (X (j s)) (C (a s) + ∑ t, C (M s t) * X (i t)))
  intro z
  have hm := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ κ) (Pi.basisFun ℝ ρ) L (z ∘ i)
  change M.mulVec (z ∘ i) = L (z ∘ i) at hm
  rw [← hm, funext_iff]
  simp only [map_add, map_sum, map_mul, eval_X, eval_C]
  rfl

private theorem definable_affine_preimage {κ ρ : Type} [Fintype κ] [Fintype ρ]
    (L : (κ → ℝ) →ₗ[ℝ] (ρ → ℝ)) (a : ρ → ℝ)
    {A : Set (ρ → ℝ)} (hA : Definable E A) :
    Definable E {z | a + L z ∈ A} := by
  apply dCongr (dEx (κ := ρ) (dAnd (dPull hA Sum.inr)
    (definable_affine_graph L a Sum.inl Sum.inr)))
  intro z
  change (_ ∈ A) ↔ ∃ x : ρ → ℝ, x ∈ A ∧ x = a + L z
  simp

private theorem definable_radial_levels {n dS p : ℕ} {S : Set (Coords n)}
    (hS : IsDefinableManifold E p dS S) (L : Coords n →ₗ[ℝ] Coords n) (a : Coords n) :
    Definable E {z : Fin 1 ⊕ Fin n → ℝ | 0 < z (Sum.inl 0) ∧ z ∘ Sum.inr ∈ S ∧
      z (Sum.inl 0) < radialError S (z ∘ Sum.inr) (a + L (z ∘ Sum.inr))} := by
  classical
  let ι := Fin 1 ⊕ Fin n
  let μ := (Fin n × Fin n) ⊕ Fin n
  let x : Fin n → ι ⊕ μ := fun i => Sum.inl (Sum.inr i)
  let z : Fin n → ι ⊕ μ := fun i => Sum.inr (Sum.inr i)
  let m : (Fin n × Fin n) → ι ⊕ μ := fun ij => Sum.inr (Sum.inl ij)
  let η : ι ⊕ μ := Sum.inl (Sum.inl 0)
  let v : Fin n → MvPolynomial (ι ⊕ μ) ℝ := fun i => X (x i) - X (z i)
  let polynomial := (∑ i : Fin n, (v i - ∑ j : Fin n, X (m (i,j)) * v j)^2) -
    X η ^ 2 * (∑ i : Fin n, (v i)^2)
  apply dCongr (dEx (κ := μ) (dAnd (definable_polynomial_pos (X η))
    (dAnd (dPull (dProjectionGraph hS) (Sum.elim x m))
      (dAnd (definable_affine_graph L a x z) (definable_polynomial_pos polynomial)))))
  intro t
  simp only [polynomial, v, x, z, m, η, map_sub, map_mul, map_sum, map_pow,
    eval_X, Sum.elim_inl, Sum.elim_inr]
  change (_ ∧ _ ∧ _) ↔ ∃ b : μ → ℝ, _ ∧
    (t ∘ Sum.inr ∈ S ∧ b ∘ Sum.inl = coordinateMatrix n (tangentProjection S (t ∘ Sum.inr))) ∧
    b ∘ Sum.inr = a + L (t ∘ Sum.inr) ∧ _
  constructor
  · rintro ⟨hp, ht, hq⟩
    refine ⟨Sum.elim (coordinateMatrix n (tangentProjection S (t ∘ Sum.inr)))
      (a + L (t ∘ Sum.inr)), hp, ⟨ht, rfl⟩, rfl, ?_⟩
    exact sub_pos.mpr ((radialError_lt_iff hp).mp hq)
  · rintro ⟨b, hp, ⟨ht, hm⟩, hz, hq⟩
    refine ⟨hp, ht, (radialError_lt_iff hp).mpr ?_⟩
    have hm' (i j : Fin n) : b (Sum.inl (i,j)) = _ := congrFun hm (i,j)
    have hz' (i : Fin n) : b (Sum.inr i) = _ := congrFun hz i
    simpa only [hm', hz', Function.comp_apply] using sub_pos.mp hq

private def sumLinear {V ι κ : Type} [AddCommMonoid V] [Module ℝ V]
    (L : V →ₗ[ℝ] (ι → ℝ)) (M : V →ₗ[ℝ] (κ → ℝ)) : V →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
  LinearMap.pi (Sum.elim (fun i => (LinearMap.proj i).comp L)
    (fun j => (LinearMap.proj j).comp M))

private theorem sumLinear_apply {V ι κ : Type} [AddCommMonoid V] [Module ℝ V]
    (L : V →ₗ[ℝ] (ι → ℝ)) (M : V →ₗ[ℝ] (κ → ℝ)) (v : V) :
    sumLinear L M v = Sum.elim (L v) (M v) := by
  funext i
  cases i <;> rfl

/-- The affine projection in the flat-patch coordinates is the orthogonal
projection onto the horizontal subspace, translated by the patch origin. -/
theorem flatProjection_eq_starProjection {n d k : ℕ} (a x : Coords n)
    (e : (Fin d ⊕ Fin k → ℝ) ≃L[ℝ] Coords n)
    (horth : ∀ (y : Coords d) (z : Coords k),
      ⟪toEuclidean n (e (Sum.elim y 0)), toEuclidean n (e (Sum.elim 0 z))⟫_ℝ = 0) :
    let L : Coords d →ₗ[ℝ] Euc n := (toEuclidean n).toLinearEquiv.toLinearMap.comp
      (e.toLinearEquiv.toLinearMap.comp (sumLinear LinearMap.id 0))
    toEuclidean n (flatProjection a e x - a) = L.range.starProjection (toEuclidean n (x - a)) := by
  intro L
  let q := e.symm (x - a)
  have hl (v : Coords d) : L v = toEuclidean n (e (Sum.elim v 0)) := by
    change toEuclidean n (e (sumLinear LinearMap.id 0 v)) = _
    rw [sumLinear_apply, LinearMap.id_apply, LinearMap.zero_apply]
  have hs : Sum.elim (q ∘ Sum.inl) (0 : Coords k) + Sum.elim (0 : Coords d) (q ∘ Sum.inr) = q := by
    ext i
    cases i <;> simp
  have hsplit : toEuclidean n (x - a) = L (q ∘ Sum.inl) +
      toEuclidean n (e (Sum.elim 0 (q ∘ Sum.inr))) := by
    rw [hl, ← map_add, ← map_add, hs, e.apply_symm_apply]
  have hflat : toEuclidean n (flatProjection a e x - a) = L (q ∘ Sum.inl) := by
    rw [hl, flatProjection, add_sub_cancel_left]
  rw [hflat]
  symm
  have hm : L (q ∘ Sum.inl) ∈ L.range := ⟨_, rfl⟩
  apply Submodule.eq_starProjection_of_mem_orthogonal' hm _ hsplit
  refine (Submodule.mem_orthogonal _ _).mpr ?_
  rintro _ ⟨v, rfl⟩
  rw [hl]
  exact horth v (q ∘ Sum.inr)

private def leftCoordinates (d k : ℕ) : (Fin d ⊕ Fin k → ℝ) →ₗ[ℝ] Coords d :=
  LinearMap.pi (fun i => LinearMap.proj (Sum.inl i))

private theorem not_tendsto_iff_radial_levels {n : ℕ} {f : Coords n → ℝ} {S : Set (Coords n)}
    {y : Coords n} (hf : ∀ x, 0 ≤ f x) :
    ¬ Tendsto f (𝓝[S] y) (𝓝 0) ↔
      ∃ η > 0, y ∈ closure {x | x ∈ S ∧ η < f x} := by
  have he :
      Tendsto f (𝓝[S] y) (𝓝 0) ↔ ∀ η > 0, ∀ᶠ x in 𝓝[S] y, f x ≤ η := by
    simp only [Metric.tendsto_nhds, Real.dist_eq, sub_zero, abs_of_nonneg (hf _)]
    exact ⟨fun h η hp => (h η hp).mono (fun _ hlt => hlt.le),
      fun h η hp => (h (η/2) (half_pos hp)).mono
        (fun _ hle => hle.trans_lt (half_lt_self hp))⟩
  rw [he]
  push Not
  simp only [mem_closure_iff_frequently, frequently_nhdsWithin_iff, mem_ofPred_eq, and_comm]

private theorem fixed_radial_level_has_empty_interior {n d k : ℕ} (ho : IsOMinimal E)
    {S A : Set (Coords n)} (hA : Definable E A) (hAS : A ⊆ S)
    (a : Coords n) (e : (Fin d ⊕ Fin k → ℝ) ≃L[ℝ] Coords n)
    {U : Set (Coords d)} (hU : ∀ y ∈ U, a + e (Sum.elim y 0) ∉ S)
    {η : ℝ} (hη : 0 < η) (hbad : ∀ x ∈ A, η < radialError S x (flatProjection a e x)) :
    interior (U ∩ {y | a + e (Sum.elim y 0) ∈ closure A}) = ∅ := by
  let T := e.toHomeomorph.trans (Homeomorph.addLeft a)
  let A' : Set (Fin d ⊕ Fin k → ℝ) := T ⁻¹' A
  have hA' : Definable E A' :=
    definable_affine_preimage e.toLinearEquiv.toLinearMap a hA
  have hgc := generic_fiber_closure E ho hA'
  change Definable E {y | @closure _ (Pi.topologicalSpace (t₂ := fun _ => Preorder.topology ℝ))
    (fiber A' y) ≠ fiber (@closure _ (Pi.topologicalSpace (t₂ := fun _ => Preorder.topology ℝ)) A') y} ∧ _ at hgc
  rw [← (OrderTopology.topology_eq_generate_intervals (α := ℝ))] at hgc
  let B := {y | closure (fiber A' y) ≠ fiber (closure A') y}
  have hc : U ∩ {y | a + e (Sum.elim y 0) ∈ closure A} ⊆ B := by
    rintro y ⟨hyU, hy⟩ he
    let y₀ := a + e (Sum.elim y (0 : Coords k))
    have hmem : (0 : Coords k) ∈ fiber (closure A') y := by
      change Sum.elim y 0 ∈ closure A'
      rw [show A' = T ⁻¹' A from rfl, ← T.preimage_closure]
      exact hy
    rw [← he] at hmem
    let L := (leftCoordinates d k).comp e.symm.toLinearEquiv.toLinearMap
    let D : Set (Coords n) := {x ∈ A | -L a + L x = y}
    have hydef : Definable E {w | w = y} := by
      apply dCongr (dFiniteAll fun i : Fin d => dPolynomialEq (X i) (C (y i)))
      intro w
      simpa only [eval_X, eval_C] using funext_iff
    have hD : Definable E D := dAnd hA (definable_affine_preimage L (-L a) hydef)
    have hDsub : D ⊆ S := fun _ h => hAS h.1
    have hproj (x : Coords n) (hx : x ∈ D) : flatProjection a e x = y₀ := by
      have hL : L (x - a) = y := by rw [map_sub, sub_eq_neg_add, hx.2]
      unfold flatProjection
      change a + e (Sum.elim (L (x - a)) 0) = _
      rw [hL]
    have hcont : Continuous (fun w : Coords k => a + e (Sum.elim y w)) := by
      apply continuous_const.add (e.continuous.comp ?_)
      apply continuous_pi
      intro j
      cases j with
      | inl i => exact continuous_const
      | inr i => exact continuous_apply i
    have hclos : y₀ ∈ closure D := by
      apply closure_mono _ (hcont.continuousAt.continuousWithinAt.mem_closure_image hmem)
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨hw, ?_⟩
      change -L a + L (a + e (Sum.elim y w)) = y
      rw [map_add, ← add_assoc, neg_add_cancel, zero_add]
      change e.symm (e (Sum.elim y w)) ∘ Sum.inl = y
      rw [e.symm_apply_apply]
      rfl
    exact not_mem_closure_of_radial_error ho hD hDsub (fun hy => hU y hyU (hDsub hy)) hη
      (fun x hx => by simpa only [hproj x hx] using hbad x hx.1) hclos
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact (not_lt_of_ge ((full_iff_interior_real ho hgc.1).mpr
    ⟨y, interior_mono hc hy⟩).ge) hgc.2

theorem radialError_generic : radialErrorStatement.{v,w} := by
  intro n d k dS p E ho S hS a e _ U hU hUopen hplane
  classical
  let P := e.toLinearEquiv.toLinearMap.comp
    ((sumLinear (LinearMap.id (R := ℝ) (M := Coords d)) 0).comp
      ((leftCoordinates d k).comp e.symm.toLinearEquiv.toLinearMap))
  let y₀ : Coords d → Coords n := fun y => a + e (Sum.elim y 0)
  let q : Coords n → ℝ := fun x => radialError S x (flatProjection a e x)
  let A : ℝ → Set (Coords n) := fun η => {x ∈ S | η < q x}
  let C : ℝ → Set (Coords d) := fun η => {y | y₀ y ∈ closure (A η)}
  let B : Set (Coords d) := {y ∈ U | ¬ Tendsto q (𝓝[S] (y₀ y)) (𝓝 0)}
  change Definable E B ∧ intrinsicDimension E B < (d : WithBot ℕ)
  have hπ (x : Coords n) : flatProjection a e x = (a - P a) + P x := by
    unfold flatProjection
    have hP : P (x-a) = e (Sum.elim (e.symm (x-a) ∘ Sum.inl) 0) := by
      dsimp only [P, LinearMap.comp_apply]
      rw [sumLinear_apply, LinearMap.zero_apply, LinearMap.id_apply]
      rfl
    rw [← hP, map_sub]
    abel
  let Fam : Set (Fin 1 ⊕ Fin n → ℝ) := {z | 0 < z (Sum.inl 0) ∧ z ∘ Sum.inr ∈ A (z (Sum.inl 0))}
  have hFam : Definable E Fam := by
    apply dCongr (definable_radial_levels hS P (a - P a))
    intro z
    simp only [A, q, mem_ofPred_eq, hπ]
  have hfiber (η : ℝ) (hη : 0 < η) :
      fiber Fam (fun _ : Fin 1 => η) = A η := by
    ext x
    change (0 < η ∧ x ∈ A η) ↔ x ∈ A η
    simp [hη]
  have hA (η : ℝ) (hη : 0 < η) : Definable E (A η) := by
    let L : Coords n →ₗ[ℝ] (Fin 1 ⊕ Fin n → ℝ) := sumLinear 0 LinearMap.id
    apply dCongr (definable_affine_preimage L (Sum.elim (fun _ => η) 0) hFam)
    intro x
    have he : Sum.elim (fun _ => η) 0 + L x = Sum.elim (fun _ => η) x := by
      ext j
      cases j <;> simp [L, sumLinear]
    rw [he]
    change x ∈ A η ↔ x ∈ fiber Fam (fun _ => η)
    rw [hfiber η hη]
  have hBlevel (y : Coords d) : y ∈ B ↔ y ∈ U ∧ ∃ η > 0, y ∈ C η := by
    change (_ ∧ _) ↔ _
    rw [not_tendsto_iff_radial_levels (f := q) (fun _ => norm_nonneg _)]
    rfl
  have hB : Definable E B := by
    have hclos := definable_closure_family E (s := Fam) hFam
    change Definable E {z | z ∘ Sum.inr ∈ @closure _ (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n)
      (fiber Fam (z ∘ Sum.inl))} at hclos
    rw [coordinateTopology_real] at hclos
    let L : (Fin d ⊕ Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 ⊕ Fin n → ℝ) :=
      sumLinear (LinearMap.pi (fun i => LinearMap.proj (Sum.inr i)))
        (e.toLinearEquiv.toLinearMap.comp
          ((sumLinear (LinearMap.id (R := ℝ) (M := Coords d)) 0).comp (leftCoordinates d 1)))
    have hx := definable_affine_preimage L (Sum.elim (0 : Fin 1 → ℝ) a) hclos
    apply dCongr (dAnd hU (dEx (κ := Fin 1)
      (dAnd (definable_polynomial_pos (X (Sum.inr (0 : Fin 1)))) hx)))
    intro y
    simp only [eval_X, Sum.elim_inr]
    change y ∈ B ↔ y ∈ U ∧ ∃ r : Fin 1 → ℝ, 0 < r 0 ∧
      (Sum.elim (0 : Fin 1 → ℝ) a + L (Sum.elim y r)) ∘ Sum.inr ∈
        closure (fiber Fam ((Sum.elim (0 : Fin 1 → ℝ) a + L (Sum.elim y r)) ∘ Sum.inl))
    rw [hBlevel y]
    refine and_congr_right fun _ => ?_
    have hl (r : Fin 1 → ℝ) : Sum.elim (0 : Fin 1 → ℝ) a + L (Sum.elim y r) = Sum.elim r (y₀ y) := by
      ext i
      cases i with
      | inl i => simp [L, sumLinear_apply]
      | inr i =>
        simp [L, sumLinear_apply, leftCoordinates, y₀]
        rfl
    change (∃ η > 0, y ∈ C η) ↔ ∃ r : Fin 1 → ℝ, 0 < r 0 ∧
      (Sum.elim (0 : Fin 1 → ℝ) a + L (Sum.elim y r)) ∘ Sum.inr ∈
        closure (fiber Fam ((Sum.elim (0 : Fin 1 → ℝ) a + L (Sum.elim y r)) ∘ Sum.inl))
    constructor
    · rintro ⟨η,hη,h⟩
      refine ⟨fun _ => η,hη,?_⟩
      rw [hl]
      change y₀ y ∈ closure (fiber Fam (fun _ => η))
      rw [hfiber η hη]
      exact h
    · rintro ⟨r,hr,h⟩
      refine ⟨r 0,hr,?_⟩
      have hr' : r = fun _ => r 0 := funext fun j => by rw [Fin.eq_zero j]
      rw [hl] at h
      change y₀ y ∈ closure (fiber Fam r) at h
      rw [hr', hfiber (r 0) hr] at h
      exact h
  refine ⟨hB, lt_of_le_of_ne (intrinsic_dimension_le_ambient E ho B) fun he => ?_⟩
  obtain ⟨y, hy⟩ := (full_iff_interior_real ho hB).mp he
  let V := interior B
  have hVo : IsOpen V := isOpen_interior
  let : BaireSpace V := hVo.baireSpace
  let : Nonempty V := ⟨⟨y, hy⟩⟩
  -- Positive rational thresholds cover the failure locus. Baire applies on its
  -- open interior, where each fixed-level closure is relatively closed.
  let F : ℕ → Set V := fun j => Subtype.val ⁻¹' C (1 / ((j : ℝ) + 1))
  have hclosed (j : ℕ) : IsClosed (F j) := by
    apply IsClosed.preimage continuous_subtype_val
    apply IsClosed.preimage (f := y₀) _ isClosed_closure
    apply continuous_const.add (e.continuous.comp ?_)
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact continuous_apply i
    | inr i => exact continuous_const
  have hcover : ⋃ j, F j = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨_, η, hp, hz⟩ := (hBlevel z.val).mp (interior_subset z.property)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hp
    have hs : A η ⊆ A (1 / ((j : ℝ) + 1)) := fun _ hx => ⟨hx.1, hj.trans hx.2⟩
    exact mem_iUnion.mpr ⟨j, closure_mono hs hz⟩
  obtain ⟨j, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hη : 0 < (1 : ℝ) / ((j : ℝ) + 1) := by positivity
  have hempty := fixed_radial_level_has_empty_interior ho (hA _ hη) (fun _ h => h.1)
    a e hplane hη (fun _ h => h.2)
  have hsub : Subtype.val '' interior (F j) ⊆ U ∩ C (1 / ((j : ℝ) + 1)) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzF : z ∈ F j := interior_subset hz
    exact ⟨(interior_subset z.property).1, hzF⟩
  have hopen : IsOpen (Subtype.val '' interior (F j)) :=
    hVo.isOpenMap_subtype_val _ isOpen_interior
  have hmem := interior_maximal hsub hopen (mem_image_of_mem Subtype.val hz)
  rw [hempty] at hmem
  exact hmem

end

end JointGeometry.GEO13
