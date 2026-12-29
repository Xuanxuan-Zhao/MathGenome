import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerShellTails
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerShellLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open scoped ContDiff
open Topology Filter MeasureTheory Module
namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Mixed Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

namespace Tails
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {f : ℕ → V → ℂ}

/-- Normal convergence on compact sets, in every fixed list of directions. -/
def NormalSeries (f : ℕ → V → ℂ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (f j)) ∧ ∀ (K : Set V), IsCompact K → ∀ ds : List V,
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ j x, x ∈ K → ‖partials ds (f j) x‖ ≤ u j

omit [FiniteDimensional ℝ V] in
lemma NormalSeries.sums (h : NormalSeries f) (ds : List V) (x : V) :
    Summable (fun j => partials ds (f j) x) := by
  obtain ⟨u,hu,b⟩ := h.2 _ (isCompact_singleton (x := x)) ds
  exact .of_norm_bounded hu (fun j => b j x rfl)

omit [FiniteDimensional ℝ V] in
lemma smooth_partials {g : V → ℂ} (hg : ContDiff ℝ ∞ g) (ds : List V) :
    ContDiff ℝ ∞ (partials ds g) := by
  induction ds with
  | nil => exact hg
  | cons z ds ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma NormalSeries.diff (h : NormalSeries f) (ds : List V) (x : V) :
    DifferentiableAt ℝ (fun y => ∑' j, partials ds (f j) y) x ∧
    ∀ v, fderiv ℝ (fun y => ∑' j, partials ds (f j) y) x v =
      ∑' j, partials (v :: ds) (f j) x := by
  let e := finBasis ℝ V
  let K := Metric.closedBall x 1
  have hk : IsCompact K := isCompact_closedBall _ _
  choose u hu b using fun i => h.2 K hk (e i :: ds)
  let a := fun j => ∑ i, u i j
  obtain ⟨C,hC,bd⟩ := e.exists_opNorm_le (F := ℂ)
  have ha : Summable a := summable_sum (fun i _ => hu i)
  have hu0 (i j) : 0 ≤ u i j :=
    (norm_nonneg _).trans (b i j x (Metric.mem_closedBall_self zero_le_one))
  let g := fun j => fderiv ℝ (partials ds (f j))
  have bound (j) (y) (hy : y ∈ Metric.ball x 1) : ‖g j y‖ ≤ C * a j := by
    apply bd (Finset.sum_nonneg (fun i _ => hu0 i j))
    intro i
    exact (b i j y (Metric.ball_subset_closedBall hy)).trans
      (Finset.single_le_sum (f := fun i => u i j) (fun i _ => hu0 i j) (Finset.mem_univ i))
  have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self zero_lt_one
  have hd := hasFDerivAt_tsum_of_isPreconnected (f := fun j => partials ds (f j))
    (f' := g) (ha.mul_left C) Metric.isOpen_ball (convex_ball x 1).isPreconnected
    (fun j y _ => ((smooth_partials (h.1 j) ds).differentiable (by simp) y).hasFDerivAt)
    bound hx (h.sums ds x) hx
  refine ⟨hd.differentiableAt, fun v => ?_⟩
  rw [hd.fderiv]
  have hs : Summable (fun j => g j x) :=
    .of_norm_bounded (ha.mul_left C) (fun j => bound j x hx)
  exact (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hs

lemma NormalSeries.smooth (h : NormalSeries f) (ds : List V) :
    ContDiff ℝ ∞ (fun y => ∑' j, partials ds (f j) y) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing ds with
  | zero =>
    exact contDiff_zero.mpr (Differentiable.continuous (𝕜 := ℝ) (fun x => (h.diff ds x).1))
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (h.diff ds x).1, by simp, fun v => ?_⟩
    simp_rw [fun x => (h.diff ds x).2 v]
    exact ih (v :: ds)

lemma NormalSeries.partials_tsum (h : NormalSeries f) (ds : List V) :
    partials ds (fun y => ∑' j, f j y) = fun y => ∑' j, partials ds (f j) y := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext x
    change fderiv ℝ (partials ds _) x v = _
    rw [ih]
    exact (h.diff ds x).2 v

lemma sum_bounds {F : ℝ → V → ℂ} {A : ℝ → ℕ → V → ℂ} {K : Set V} {t : ℝ}
    (hs : ∀ R : ℝ, 1 ≤ R → NormalSeries (A R))
    (he : ∀ R : ℝ, 1 ≤ R → F R = fun p => ∑' j, A R j p)
    (ds : List V)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j p, p ∈ K →
      ‖partials ds (A R j) p‖ ≤ C * R ^ t * ((2:ℝ)⁻¹)^j) :
    (∀ R : ℝ, 1 ≤ R → ∀ p ∈ K, ContDiffAt ℝ ∞ (partials ds (F R)) p) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K, ‖partials ds (F R) p‖ ≤ C * R ^ t := by
  obtain ⟨C,hC,b⟩ := h
  constructor
  · intro R hr p _
    rw [he R hr, (hs R hr).partials_tsum]
    exact ((hs R hr).smooth ds).contDiffAt
  have hg := summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  refine ⟨C * ∑' j : ℕ, ((2:ℝ)⁻¹)^j, mul_nonneg hC (tsum_nonneg fun j => by positivity), ?_⟩
  intro R hr p hp
  rw [he R hr, (hs R hr).partials_tsum]
  have hs := ((hs R hr).sums ds p).norm
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum (fun j => b R hr j p hp) (hg.mul_left (C * R ^ t))).trans
  rw [tsum_mul_left]
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ V] in
lemma jet_iff_lists {K : Set V} {s : ℝ} {F : ℝ → V → ℂ} :
    (∀ d, Jet K s F d) ↔ ∀ ds : List V,
      (∀ r : ℝ, 1 ≤ r → ∀ p ∈ K, ContDiffAt ℝ ∞ (partials ds (F r)) p) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ p ∈ K, ‖partials ds (F r) p‖ ≤ C * r ^ s := by
  constructor
  · intro h ds
    refine ⟨?_, Jet.bound ds (h _)⟩
    intro r hr p hp
    induction ds with
    | nil => exact (h 0).smooth hr hp
    | cons z ds ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  · intro h d
    induction d generalizing F with
    | zero => rw [Jet]; exact h []
    | succ d ih =>
      rw [Jet, Jet]
      refine ⟨h [], fun v => ih (fun ds => ?_)⟩
      simpa only [partials, List.foldr_append, List.foldr_cons, List.foldr_nil, dir]
        using! h (ds ++ [v])

/-- A single plateau for all shells whose radius divided by the external
frequency lies in the closed interval. -/
lemma plateau {N : ℕ} {T : Set (E N)} (hT : IsCompact T) (hz : (0 : E N) ∉ T)
    {l : ℝ} (hl : 0 < l) (u : ℝ) :
    ∃ ψ : E N → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
      ∀ r ∈ Set.Icc l u, ∀ w ∈ T, ψ (r • w) = 1 := by
  let K := (fun p : ℝ × E N => p.1 • p.2) '' (Set.Icc l u ×ˢ T)
  have hk : IsCompact K := (isCompact_Icc.prod hT).image (by fun_prop)
  have hn : K ⊆ ({0} : Set (E N))ᶜ := by
    rintro _ ⟨⟨r,w⟩,⟨hr,hw⟩,rfl⟩
    exact smul_ne_zero (hl.trans_le hr.1).ne' (fun e => hz (e ▸ hw))
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball (0 : E N)
  obtain ⟨U,hU,hKU,hcl⟩ := hk.exists_isOpen_closure_subset
    ((Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl).mem_nhdsSet.mpr
      (Set.subset_inter hR hn))
  obtain ⟨b,hb,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hk.isClosed hKU
  let ψ := fun w => (b w : ℂ)
  have hsub : tsupport ψ ⊆ closure U := by
    rw [← hs]
    exact closure_mono (fun w hw => Complex.ofReal_ne_zero.mp hw)
  refine ⟨ψ, Complex.ofRealCLM.contDiff.comp hb,
    (isCompact_closedBall (0 : E N) R).of_isClosed_subset (isClosed_tsupport _)
      (fun w hw => Metric.ball_subset_closedBall (hcl (hsub hw)).1),
    fun h => (hcl (hsub h)).2 rfl, ?_⟩
  intro r hr w hw
  have e : b (r • w) = 1 := (he _).mp ⟨(r,w),⟨hr,hw⟩,rfl⟩
  simp [ψ,e]

omit [FiniteDimensional ℝ V] in
 
lemma slice_partials {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : V × Z → ℂ} {p : V} {z : Z}
    (hg : ContDiffAt ℝ ∞ g (p,z)) (ds : List V) :
    partials ds (fun y => g (y,z)) p =
      partials (ds.map (fun v => (v,(0:Z)))) g (p,z) := by
  induction ds using List.reverseRecOn generalizing g with
  | nil => rfl
  | append_singleton ds v ih =>
    let G := dir (v,(0:Z)) g
    have sm : ContDiffAt ℝ ∞ G (p,z) :=
      (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have eq : dir v (fun y => g (y,z)) =ᶠ[𝓝 p] (fun y => G (y,z)) := by
      have ev := (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
      have ct : ContinuousAt (fun y : V => (y,z)) p := by fun_prop
      filter_upwards [ct.eventually ev] with y hy
      have h := (hy.differentiableAt (by simp)).hasFDerivAt
      have hc := h.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const z y))
      exact DFunLike.congr_fun hc.fderiv v
    have aux (l : List V) : partials l (dir v (fun y => g (y,z))) =ᶠ[𝓝 p]
        partials l (fun y => G (y,z)) := by
      induction l with
      | nil => exact eq
      | cons w l a =>
        filter_upwards [a.fderiv (𝕜 := ℝ)] with y hy using DFunLike.congr_fun hy w
    simp only [List.map_append, List.map_singleton, partials, List.foldr_append,
      List.foldr_cons, List.foldr_nil]
    exact (aux ds).eq_of_nhds.trans (ih sm)

omit [FiniteDimensional ℝ V] in
lemma slice_bound {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : ℝ → V × Z → ℂ} {K : Set V} {I : Set Z} {s : ℝ}
    (h : ∀ d, Jet (K ×ˢ I) s F d) (ds : List V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z ∈ I, ∀ p ∈ K,
      ‖partials ds (fun y => F L (y,z)) p‖ ≤ C * L ^ s := by
  obtain ⟨C,hC,b⟩ := Jet.bound (ds.map (fun v => (v,(0:Z)))) (h _)
  refine ⟨C,hC,?_⟩
  intro L hL z hz p hp
  have hm : (p,z) ∈ K ×ˢ I := ⟨hp,hz⟩
  rw [slice_partials ((h 0).smooth hL hm)]
  exact b L hL _ hm

/-- At either extreme the larger scale L pays for the shell Jacobian,
one geometric factor, and any requested negative order. -/
lemma jacobian_bound {C R L : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ R) (hrl : R ≤ L)
    (N j : ℕ) (hj : (2:ℝ)^j ≤ L) (t : ℝ) :
    ((2:ℝ)^j)^N * (C * L ^ (min t 0 - (N:ℝ) - 1)) ≤
      C * R ^ t * ((2:ℝ)⁻¹)^j := by
  have rp : 0 < R := by linarith
  have lp := rp.trans_le hrl
  have e : L ^ min t 0 ≤ R ^ t :=
    (Real.rpow_le_rpow_of_nonpos rp hrl (min_le_right t 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hr (min_le_left t 0))
  rw [Real.rpow_sub lp, Real.rpow_sub lp, Real.rpow_natCast, Real.rpow_one, inv_pow]
  calc
    _ ≤ L^N * (C * (R ^ t / L^N / L)) := by gcongr
    _ = C * R ^ t * L⁻¹ := by field_simp
    _ ≤ _ := by gcongr

variable {n N : ℕ} (D : E (n+n) ≃L[ℝ] E n × E n)
  (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ)

/-- The shell of the difference uses the complementary window at scale H/R. -/
def remainderShell (χ ψ : E N → ℂ) (R : ℝ) (j : ℕ) : Sym n :=
  fun p => phaseFactor (n+n) N *
    term D φ a (annulus χ) (fun w => 1 - ψ w) R⁻¹ p.1 (R • p.2) j

lemma middle_zero {χ ψ : E N → ℂ} {R : ℝ} {j : ℕ}
    (h : ∀ w ∈ tsupport (annulus χ), ψ ((R⁻¹ * 2^j) • w) = 1) :
    remainderShell D φ a χ ψ R j = 0 := by
  funext p
  have e (q : ShellPoint n N) (hq : q.1.2 = R⁻¹ * 2^j) :
      shellAmplitude D a (annulus χ) (fun w => 1 - ψ w) (2^j) q = 0 := by
    by_cases hw : annulus χ q.2.2 = 0
    · simp [shellAmplitude,hw]
    · simp [shellAmplitude,hq,h _ (subset_tsupport _ hw)]
  unfold remainderShell term Nonstationary.integralPhase
  have ez (w : E n × E N) :
      shellAmplitude D a (annulus χ) (fun w => 1 - ψ w) (2^j)
        (scaledParam p.1 (R • p.2) (2^j) (R⁻¹ * 2^j),w) = 0 := by
    exact e _ rfl
  simp [ez]

omit [FiniteDimensional ℝ V] in
lemma partials_const_mul {g : V → ℂ} {p : V} (hg : ContDiffAt ℝ ∞ g p)
    (ds : List V) (c : ℂ) :
    partials ds (fun y => c * g y) p = c * partials ds g p := by
  induction ds using List.reverseRecOn generalizing g with
  | nil => rfl
  | append_singleton ds v ih =>
    have sm : ContDiffAt ℝ ∞ (dir v g) p :=
      (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have eq : dir v (fun y => c * g y) =ᶠ[𝓝 p] (fun y => c * dir v g y) := by
      filter_upwards [(hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)]
        with y hy
      exact DFunLike.congr_fun (((hy.differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv) v
    have aux (l : List V) : partials l (dir v (fun y => c * g y)) =ᶠ[𝓝 p]
        partials l (fun y => c * dir v g y) := by
      induction l with
      | nil => exact eq
      | cons w l a =>
        filter_upwards [a.fderiv (𝕜 := ℝ)] with y hy using DFunLike.congr_fun hy w
    simp only [partials, List.foldr_append, List.foldr_cons, List.foldr_nil]
    exact (aux ds).eq_of_nhds.trans (ih sm)

omit [FiniteDimensional ℝ V] in
lemma weighted_slice {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : ℝ → V × Z → ℂ} {K : Set V} {I : Set Z}
    (c : ℂ) (N : ℕ) (t : ℝ)
    (h : ∀ d, Jet (K ×ˢ I) (min t 0 - (N:ℝ) - 1) F d) (ds : List V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R L : ℝ), 1 ≤ R → R ≤ L → ∀ j : ℕ, (2:ℝ)^j ≤ L →
      ∀ z ∈ I, ∀ p ∈ K,
      ‖partials ds (fun y => c * (((2:ℝ)^j)^N • F L (y,z))) p‖ ≤
        C * R ^ t * ((2:ℝ)⁻¹)^j := by
  obtain ⟨C,hC,b⟩ := slice_bound h ds
  refine ⟨‖c‖ * C, by positivity, ?_⟩
  intro R L hr hrl j hj z hz p hp
  have hl := hr.trans hrl
  have sm : ContDiffAt ℝ ∞ (fun y => F L (y,z)) p :=
    ((h 0).smooth hl (show (p,z) ∈ K ×ˢ I from ⟨hp,hz⟩)).comp p
      (contDiffAt_id.prodMk contDiffAt_const)
  simp only [Complex.real_smul, ← mul_assoc]
  rw [partials_const_mul sm, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖c‖ * ((2:ℝ)^j)^N * (C * L ^ (min t 0 - (N:ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (b L hl z hz p hp) (by positivity)
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [mul_assoc] using jacobian_bound hC hr hrl N j hj t

open Nonstationary

/-- Apply the small-covector jet estimate on a compact parameter rectangle.
The two extra coordinates are R/H and the argument scale of the cutoff. -/
lemma high_terms {κ τ : E N → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (high : ∀ B : Set (ShellParam n), IsCompact B →
      (∀ p ∈ B, ‖p.1.2‖ < δ) → ∀ t : ℝ, ∀ d : ℕ,
        Jet B t (integralPhase (shellPhase D φ) (shellAmplitude D a κ τ)) d)
    {K : Set (E n × E n)} (hk : IsCompact K) (M : ℝ) :
    ∀ L : ℝ, (∀ p ∈ K, ‖p.2‖ ≤ L) → ∀ (t : ℝ) (ds : List (E n × E n)),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, R ≤ (2:ℝ)^j →
      ((2:ℝ)^j)⁻¹ * R ≤ δ / (|L| + 1) → ∀ ε : ℝ, ‖ε * 2^j‖ ≤ M → ∀ p ∈ K,
      ‖partials ds (fun y => phaseFactor (n+n) N *
        term D φ a κ τ ε y.1 (R • y.2) j) p‖ ≤ C * R ^ t * ((2:ℝ)⁻¹)^j := by
  intro L hL
  let b := δ / (|L| + 1)
  have hb : 0 < b := by unfold b; positivity
  let I := Set.Icc 0 b ×ˢ Metric.closedBall (0 : ℝ) M
  have hi : IsCompact I := isCompact_Icc.prod (isCompact_closedBall _ _)
  let u : (E n × E n) × (ℝ × ℝ) → ShellParam n :=
    fun q => ((q.1.1,q.2.1 • InnerProductSpace.toDual ℝ (E n) q.1.2),q.2.2)
  have su : ContDiff ℝ ∞ u := by
    have hd := (InnerProductSpace.toDual ℝ (E n)).toContinuousLinearEquiv.contDiff (n := ∞)
    exact (contDiff_fst.fst.prodMk (contDiff_snd.fst.smul
      (hd.comp contDiff_fst.snd))).prodMk contDiff_snd.snd
  have small : ∀ p ∈ u '' (K ×ˢ I), ‖p.1.2‖ < δ := by
    rintro _ ⟨⟨p,z,w⟩,⟨hp,hz,hw⟩,rfl⟩
    change ‖z • InnerProductSpace.toDual ℝ (E n) p.2‖ < δ
    rw [norm_smul, Real.norm_of_nonneg hz.1, LinearIsometryEquiv.norm_map]
    calc
      _ ≤ b * |L| := mul_le_mul hz.2 ((hL p hp).trans (le_abs_self _)) (norm_nonneg _) hb.le
      _ < b * (|L| + 1) := by linarith
      _ = δ := div_mul_cancel₀ _ (by positivity)
  intro t ds
  have jets := fun d => Jet.comp (u := u) (hk.prod hi) (fun _ _ => su.contDiffAt)
    (high _ ((hk.prod hi).image su.continuous) small (min t 0 - (N:ℝ) - 1) d)
  obtain ⟨C,hC,bd⟩ := weighted_slice (phaseFactor (n+n) N) N t jets ds
  refine ⟨C,hC,?_⟩
  intro R hr j hj hz ε he p hp
  have hmem : (((2:ℝ)^j)⁻¹ * R, ε * 2^j) ∈ I :=
    ⟨⟨by have : 0 < R := by linarith
         positivity, hz⟩, by simpa [Metric.mem_closedBall] using he⟩
  simpa only [Function.comp_def,u,term,scaledParam,map_smul,smul_smul] using!
    bd R (2^j) hr hj j le_rfl _ hmem p hp

omit [FiniteDimensional ℝ V] in
lemma of_eventual_bound (sm : ∀ j, ContDiff ℝ ∞ (f j))
    (b : ∀ K : Set V, IsCompact K → ∀ ds : List V, ∃ C : ℝ,
      ∀ᶠ j in atTop, ∀ p ∈ K, ‖partials ds (f j) p‖ ≤ C * ((2:ℝ)⁻¹)^j) :
    NormalSeries f := by
  refine ⟨sm,?_⟩
  intro K hk ds
  obtain ⟨C,hC⟩ := b K hk ds
  choose M hM using fun j =>
    hk.exists_bound_of_continuousOn (smooth_partials (sm j) ds).continuous.continuousOn
  classical
  let u := fun j : ℕ => C * ((2:ℝ)⁻¹)^j
  let P := fun j => ∀ p ∈ K, ‖partials ds (f j) p‖ ≤ u j
  let v := fun j => if P j then u j else M j
  have he : u =ᶠ[atTop] v := by
    filter_upwards [hC] with j hj using (ite_eq_left (show P j from hj)).symm
  refine ⟨v, (summable_congr_atTop he).mp
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C), ?_⟩
  intro j p hp
  unfold v
  split
  · exact ‹P j› p hp
  · exact hM j p hp

lemma smooth_symbol {χ τ : E N → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (high : ∀ B : Set (ShellParam n), IsCompact B →
      (∀ p ∈ B, ‖p.1.2‖ < δ) → ∀ t : ℝ, ∀ d : ℕ,
        Jet B t (integralPhase (shellPhase D φ) (shellAmplitude D a (annulus χ) τ)) d)
    (sm : ∀ j, ContDiff ℝ ∞ (fun p : E n × E n =>
      term D φ a (annulus χ) τ 0 p.1 p.2 j)) :
    ContDiff ℝ ∞ (shellSymbol D φ a χ τ) := by
  let f := fun j (p : E n × E n) => phaseFactor (n+n) N *
    term D φ a (annulus χ) τ 0 p.1 p.2 j
  have h : NormalSeries f := by
    refine of_eventual_bound (fun j => contDiff_const.mul (sm j)) ?_
    intro K hk ds
    obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn continuous_snd.continuousOn
    let b := δ / (|L| + 1)
    have hb : 0 < b := by unfold b; positivity
    obtain ⟨C,_,bound⟩ := high_terms D φ a hδ high hk 0 L hL 0 ds
    refine ⟨C,?_⟩
    have ev := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).inv_tendsto_atTop
    filter_upwards [ev.eventually (gt_mem_nhds hb)] with j hj
    intro p hp
    simpa [f] using bound 1 le_rfl j (one_le_pow₀ (by norm_num))
      (by simpa using (show ((2:ℝ)^j)⁻¹ < b from hj).le) 0 (by simp) p hp
  have he : shellSymbol D φ a χ τ = fun p => ∑' j, f j p := by
    funext p
    exact (tsum_mul_left).symm
  rw [he]
  exact h.smooth []

/-- Beyond the support of the outer window the complementary cutoff can be
evaluated at zero. Thus only bounded cutoff parameters are needed. -/
lemma high_remainder {χ ψ : E N → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : (0 : E N) ∉ tsupport ψ)
    (high : ∀ B : Set (ShellParam n), IsCompact B →
      (∀ p ∈ B, ‖p.1.2‖ < δ) → ∀ t : ℝ, ∀ d : ℕ,
        Jet B t (integralPhase (shellPhase D φ)
          (shellAmplitude D a (annulus χ) (fun w => 1 - ψ w))) d)
    {M : ℝ} (hM : 0 ≤ M)
    (cut : ∀ z : ℝ, ∀ w, annulus χ w * ψ (z • w) ≠ 0 → ‖z‖ ≤ M)
    {K : Set (E n × E n)} (hk : IsCompact K) (L : ℝ) (hL : ∀ p ∈ K, ‖p.2‖ ≤ L)
    (t : ℝ) (ds : List (E n × E n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, R ≤ (2:ℝ)^j →
      ((2:ℝ)^j)⁻¹ * R ≤ δ / (|L| + 1) → ∀ p ∈ K,
      ‖partials ds (remainderShell D φ a χ ψ R j) p‖ ≤ C * R ^ t * ((2:ℝ)⁻¹)^j := by
  obtain ⟨C,hC,bd⟩ := high_terms D φ a hδ high hk M L hL t ds
  refine ⟨C,hC,?_⟩
  intro R hr j hj hb p hp
  by_cases he : ‖R⁻¹ * 2^j‖ ≤ M
  · exact bd R hr j hj hb _ he p hp
  have h0 : ψ 0 = 0 := by_contra fun hn => hz (subset_tsupport _ hn)
  have eq : remainderShell D φ a χ ψ R j = fun y => phaseFactor (n+n) N *
      term D φ a (annulus χ) (fun w => 1 - ψ w) 0 y.1 (R • y.2) j := by
    funext y
    unfold remainderShell term integralPhase
    congr 2
    apply integral_congr_ae
    filter_upwards with w
    have e : annulus χ w.2 * ψ ((R⁻¹ * 2^j) • w.2) = 0 :=
      by_contra fun hn => he (cut _ _ hn)
    rcases mul_eq_zero.mp e with h|h <;>
      simp [shellAmplitude,shellPhase,osc,scaledParam,shellMap,h,h0]
  rw [eq]
  exact bd R hr j hj hb 0 (by simpa using hM) p hp

lemma normal_remainder {χ ψ : E N → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : (0 : E N) ∉ tsupport ψ)
    (high : ∀ B : Set (ShellParam n), IsCompact B →
      (∀ p ∈ B, ‖p.1.2‖ < δ) → ∀ t : ℝ, ∀ d : ℕ,
        Jet B t (integralPhase (shellPhase D φ)
          (shellAmplitude D a (annulus χ) (fun w => 1 - ψ w))) d)
    {M : ℝ} (hM : 0 ≤ M)
    (cut : ∀ z : ℝ, ∀ w, annulus χ w * ψ (z • w) ≠ 0 → ‖z‖ ≤ M)
    (R : ℝ) (hr : 1 ≤ R)
    (sm : ∀ j, ContDiff ℝ ∞ (remainderShell D φ a χ ψ R j)) :
    NormalSeries (remainderShell D φ a χ ψ R) := by
  refine of_eventual_bound sm ?_
  intro K hk ds
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn continuous_snd.continuousOn
  obtain ⟨C,_,b⟩ := high_remainder D φ a hδ hz high hM cut hk L hL 0 ds
  refine ⟨C,?_⟩
  have ev := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have ev' : Tendsto (fun j : ℕ => ((2:ℝ)^j)⁻¹ * R) atTop (𝓝 0) := by
    simpa using ev.inv_tendsto_atTop.mul_const R
  filter_upwards [ev.eventually (eventually_ge_atTop R),
    ev'.eventually (gt_mem_nhds (show 0 < δ / (|L| + 1) by positivity))] with j hj h
  simpa using b R hr j hj (le_of_lt h)

lemma combine_shells {χ ψ : E N → ℂ} {l u : ℝ} (hu : 0 < u)
    (plate : ∀ r ∈ Set.Icc l u, ∀ w ∈ tsupport (annulus χ), ψ (r • w) = 1)
    {K : Set (E n × E n)} (t : ℝ) (ds : List (E n × E n))
    (lo : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, R⁻¹ * 2^j ≤ l →
      ∀ p ∈ K, ‖partials ds (remainderShell D φ a χ ψ R j) p‖ ≤ C * R ^ t * ((2:ℝ)⁻¹)^j)
    (hi : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, ((2:ℝ)^j)⁻¹ * R ≤ u⁻¹ →
      ∀ p ∈ K, ‖partials ds (remainderShell D φ a χ ψ R j) p‖ ≤ C * R ^ t * ((2:ℝ)⁻¹)^j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ,
      ∀ p ∈ K, ‖partials ds (remainderShell D φ a χ ψ R j) p‖ ≤ C * R ^ t * ((2:ℝ)⁻¹)^j := by
  obtain ⟨A,hA,bA⟩ := lo
  obtain ⟨B,hB,bB⟩ := hi
  refine ⟨max A B,le_max_of_le_left hA,?_⟩
  intro R hr j p hp
  have rp : 0 < R := by linarith
  by_cases h : R⁻¹ * 2^j ≤ l
  · exact (bA R hr j h p hp).trans (by gcongr; exact le_max_left _ _)
  by_cases h' : R⁻¹ * 2^j ≤ u
  · rw [middle_zero D φ a (plate _ ⟨(not_le.mp h).le,h'⟩)]
    have zero (d : List (E n × E n)) : partials d (0 : Sym n) = 0 := by
      induction d with
      | nil => rfl
      | cons v d ih =>
        funext x
        change fderiv ℝ (partials d (0 : Sym n)) x v = 0
        simp [ih]
    rw [zero,Pi.zero_apply,norm_zero]
    positivity
  · have inv : ((2:ℝ)^j)⁻¹ * R ≤ u⁻¹ := by
      simpa only [one_div,mul_inv_rev,inv_inv] using one_div_le_one_div_of_le hu (not_le.mp h').le
    exact (bB R hr j inv p hp).trans (by gcongr; exact le_max_right _ _)

variable {Ω : Set (E (n+n) × E N)} {m : ℝ} {φ : E (n+n) × E N → ℝ}
  {a : E (n+n) × E N → ℂ} {χ τ ψ : E N → ℂ}
lemma smooth_term (h : IsPhase Ω φ) (ha : phaseSymbol Set.univ m a)
    (hl : angularLocalization Ω a) (hχ : FrequencyCutoff χ)
    (ht : ContDiff ℝ ∞ τ) (ε : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : E n × E n => term D φ a (annulus χ) τ ε p.1 p.2 j) := by
  obtain ⟨hp,hc,hz⟩ := annulus_good hχ
  obtain ⟨T,hT,hs,hsup⟩ := shell_compact hl h.1 hc hz
  let A := shellAmplitude D a (annulus χ) τ
  have hr : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have sm : ContDiff ℝ ∞ (integralPhase (shellPhase D φ) A (2^j)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    obtain ⟨f,he,hf,_⟩ := (Metric.isOpen_ball (x := p) (ε := 1)).exists_contDiff_support_eq (n := ⊤)
    let g := fun x => (f x : ℂ)
    have gs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
    have gn : g p ≠ 0 := Complex.ofReal_ne_zero.mpr (by
      change p ∈ Function.support f
      rw [he]
      exact Metric.mem_ball_self one_pos)
    let F := fun r (q : ShellPoint n N) => A r q * g q.1
    have hk := shell_domain D hT (isCompact_closedBall p 1)
    have reg : Regular (shellPhase D φ) F := by
      intro r hr
      have sub : tsupport (F r) ⊆ {q | q.1 ∈ Metric.closedBall p 1 ∧ shellMap D q ∈ T} := by
        apply closure_minimal _ hk.isClosed
        intro q hq
        have ne : A r q ≠ 0 := left_ne_zero_of_mul hq
        refine ⟨Metric.ball_subset_closedBall ?_,hsup r hr _ (left_ne_zero_of_mul ne)
          (left_ne_zero_of_mul (right_ne_zero_of_mul ne))⟩
        rw [← he]
        exact Complex.ofReal_ne_zero.mp (show g q.1 ≠ 0 from right_ne_zero_of_mul hq)
      have jet := shell_jet D ha hp ht hk (fun q hq => (h.1.2 _ (hs hq.2)).1) 0
      exact ⟨hk.of_isClosed_subset (isClosed_tsupport _) sub,fun q hq =>
        ⟨shellPhase_smooth D h (hs (sub hq).2),
          (jet.smooth hr (sub hq)).mul (gs.comp contDiff_fst).contDiffAt⟩⟩
    let _ : (volume : Measure (E n × E N)).IsAddHaarMeasure :=
      inferInstanceAs ((volume : Measure (E n)).prod (volume : Measure (E N))).IsAddHaarMeasure
    apply ((reg.integral hr).1.contDiffAt.mul (gs.contDiffAt.inv gn)).congr_of_eventuallyEq
    filter_upwards [gs.continuous.continuousAt.eventually_ne gn] with x hx
    simp only [integralPhase,F,← mul_assoc,integral_mul_const]
    rw [mul_assoc,Pi.inv_apply,mul_inv_cancel₀ hx,mul_one]
  have hd := (InnerProductSpace.toDual ℝ (E n)).toContinuousLinearEquiv.contDiff (n := ∞)
  exact (contDiff_const (c := ((2:ℝ)^j)^N)).smul (sm.comp (contDiff_fst.prodMk
    ((contDiff_const (c := ((2:ℝ)^j)⁻¹)).smul (hd.comp contDiff_snd)) |>.prodMk (contDiff_const (c := ε*(2:ℝ)^j))))

lemma difference (h : IsPhase Ω φ) (ha : phaseSymbol Set.univ m a)
    (hl : angularLocalization Ω a) (hχ : FrequencyCutoff χ)
    (hz : ∀ q, a q * χ q.2 = 0) (ht : FrequencyCutoff τ)
    (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hn : 0 ∉ tsupport ψ)
    {R : ℝ} (hr : 1 ≤ R) (x η : E n)
    (hs : Summable (term D φ a (annulus χ) τ 0 x (R • η)))
    (hs' : NormalSeries (remainderShell D φ a χ ψ R)) :
    shellSymbol D φ a χ τ (x,R • η) - comparableIntegral D φ a ψ R (x,η) =
      ∑' j, remainderShell D φ a χ ψ R j (x,η) := by
  have rp : 0 < R := by linarith
  let c := phaseFactor (n+n) N
  let b := term D φ a (annulus χ) τ 0 x (R • η)
  let d := term D φ a (annulus χ) (fun w => 1 - ψ w) R⁻¹ x (R • η)
  have sd : Summable (fun j => c * d j) := hs'.sums [] (x,η)
  change c * ∑' j, b j - _ = ∑' j, c * d j
  rw [sub_eq_iff_eq_add,add_comm,← sub_eq_iff_eq_add,← tsum_mul_left,← (hs.mul_left c).tsum_sub sd]
  symm
  apply tendsto_nhds_unique _ ((hs.mul_left c).sub sd).hasSum.tendsto_sum_nat
  apply tendsto_const_nhds.congr'
  have ev : Tendsto (fun k : ℕ => ((2:ℝ)^k)⁻¹ * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < 2 by norm_num)).inv_tendsto_atTop.mul_const R
  filter_upwards [ev.eventually (window_uniform hχ hc)] with k hk
  obtain ⟨hsmo,hco,hno⟩ := annulus_good hχ
  let G := original D φ a τ 0 x (R • η)
  let F := fun (j : ℕ) (w : E n × E N) =>
    G w * ψ (R⁻¹ • w.2) * annulus χ (((2:ℝ)^j)⁻¹ • w.2)
  have step (j) : Integrable (F j) ∧ (∫ w, F j w) = b j - d j := by
    obtain ⟨i,e⟩ := term_eq D h ha hl hsmo hco hno ht.1 0 x (R • η) j
    obtain ⟨i',e'⟩ := term_eq D h ha hl hsmo hco hno (contDiff_const.sub hp) R⁻¹ x (R • η) j
    have eq : F j = (fun w => G w * annulus χ (((2:ℝ)^j)⁻¹ • w.2)) -
        (fun w => original D φ a (fun v => 1 - ψ v) R⁻¹ x (R • η) w *
          annulus χ (((2:ℝ)^j)⁻¹ • w.2)) := by
      funext w
      simp only [F,G,Pi.sub_apply,original,zero_smul,ht.2.2.self_of_nhds]
      ring
    rw [eq]
    exact ⟨i.sub i',(integral_sub i i').trans (congrArg₂ (· - ·) e e')⟩
  let g := rescaled D φ a ψ τ R (scaledParam x (R • η) R (0*R))
  have eq : (fun w : E n × E N => g (w.1,R⁻¹ • w.2)) =
      fun w => ∑ j ∈ Finset.range k, F j w := by
    funext w
    unfold g F G
    rw [rescaled_eq D h hl hc hn τ 0 x (R • η) hr w,← Finset.mul_sum,telescope]
    by_cases hw : ψ (R⁻¹ • w.2) = 0
    · simp [hw]
    have ew := hk _ hw
    rw [mul_smul,smul_inv_smul₀ rp.ne'] at ew
    rw [ew]
    have z : a (embedY D x w) * χ w.2 = 0 := hz _
    rcases mul_eq_zero.mp z with z|z <;> simp [original,z]
  have hi (j) (_ : j ∈ Finset.range k) := (step j).1
  have int := integrable_finsetSum _ hi
  rw [← eq] at int
  have sum := integral_finsetSum _ hi
  erw [← eq,integral_prod _ int] at sum
  obtain ⟨cg,kg⟩ := rescaled_good D h ha hl hp hc hn ht.1 hr (scaledParam x (R • η) R (0*R))
  have sc : (∫ y, ∫ w, g (y,R⁻¹ • w)) = R^N • ∫ w, g w := by
    erw [integral_prod _ (cg.integrable_of_hasCompactSupport kg),← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    simpa [g,finrank_euclideanSpace_fin,abs_of_pos (pow_pos rp N),E] using!
      Measure.integral_comp_inv_smul volume (fun t => g (y,t)) R
  change comparableIntegral D φ a ψ R (x,η) = ∑ j ∈ Finset.range k, (c*b j - c*d j)
  simp_rw [← mul_sub,← (step _).2]
  rw [← Finset.mul_sum,← sum,sc,Complex.real_smul,Complex.ofReal_pow,← mul_assoc]
  simp [comparableIntegral,g,rescaled,scaledParam,shellPhase,shellAmplitude,osc,
    shellMap,embedY,map_smul,inv_smul_smul₀ rp.ne',ht.2.2.self_of_nhds,c]

lemma localized_jet (h : IsPhase Ω φ) (ha : phaseSymbol Set.univ m a)
    (hp : ContDiff ℝ ∞ ψ) (ht : ContDiff ℝ ∞ τ)
    {T : Set (E (n+n) × E N)} (hk : IsCompact T) (hs : T ⊆ Ω)
    (support : ∀ r : ℝ, 1 ≤ r → ∀ q, a (dilate r q) ≠ 0 → ψ q.2 ≠ 0 → q ∈ T)
    {U B : Set (ShellParam n)} (hu : IsOpen U) (hb : IsCompact B) (sub : B ⊆ U)
    {f : ShellPoint n N → ℝ}
    (smooth : ∀ q, shellMap D q ∈ T → ContDiffAt ℝ ∞ f q)
    (nz : ∀ q : ShellPoint n N, q.1 ∈ U → shellMap D q ∈ T →
      ∃ w : E n × E N, fderiv ℝ f q (0,w) ≠ 0)
    {H : ℝ → ℝ} (hH : ∀ R, 1 ≤ R → 1 ≤ H R ∧ H R ≤ R)
    (t : ℝ) (d : ℕ) :
    Jet B t (integralPhase f (fun R => shellAmplitude D a ψ τ (H R))) d := by
  obtain ⟨M,hM⟩ := hb.isBounded.subset_ball (0 : ShellParam n)
  obtain ⟨V,hv,hbv,hcl⟩ := hb.exists_isOpen_closure_subset
    ((hu.inter Metric.isOpen_ball).mem_nhdsSet.mpr (Set.subset_inter sub hM))
  have hc := (isCompact_closedBall (0 : ShellParam n) M).of_isClosed_subset
    isClosed_closure (fun q hq => Metric.ball_subset_closedBall (hcl hq).2)
  have k := shell_domain D hk hc
  let _ : (volume : Measure (E n × E N)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (E n)).prod (volume : Measure (E N))).IsAddHaarMeasure
  refine rapid_local (s := max m 0) hv hb hbv k (fun q hq => smooth q hq.2)
    (fun q hq => nz q (hcl hq.1).1 hq.2) ?_ ?_ t d
  · intro r hr q hq ne
    exact ⟨subset_closure hq,support _ (hH r hr).1 _ (left_ne_zero_of_mul ne)
      (left_ne_zero_of_mul (right_ne_zero_of_mul ne))⟩
  apply jet_iff_lists.mpr
  intro ds
  obtain ⟨sm,C,hC,b⟩ := jet_iff_lists.mp (fun d =>
    (shell_jet D ha hp ht k (fun q hq => (h.1.2 _ (hs hq.2)).1) d).up
      (le_max_left m 0)) ds
  refine ⟨fun r hr => sm _ (hH r hr).1,C,hC,?_⟩
  intro r hr q hq
  exact (b _ (hH r hr).1 q hq).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zero_le_one.trans (hH r hr).1) (hH r hr).2 (le_max_right _ _)) hC)

def lowPhase (φ : E (n+n) × E N → ℝ) (q : ShellPoint n N) :=
  q.1.2 * φ (shellMap D q) + q.1.1.2 (q.2.1 - q.1.1.1)

lemma low_smooth (h : IsPhase Ω φ) {q : ShellPoint n N} (hq : shellMap D q ∈ Ω) :
    ContDiffAt ℝ ∞ (lowPhase D φ) q := by
  have b := (h.2.1.contDiffAt (h.1.1.mem_nhds hq)).comp q (shellMap_smooth D).contDiffAt
  exact (contDiffAt_fst.snd.mul b).add
    (show ContDiffAt ℝ ∞ (fun z : ShellPoint n N => z.1.1.2 (z.2.1 - z.1.1.1)) q by fun_prop)

lemma low_range (h : IsPhase Ω φ) {T : Set (E (n+n) × E N)}
    (hk : IsCompact T) (hs : T ⊆ Ω) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ q : ShellPoint n N, 1/4 < ‖q.1.1.2‖ →
      |q.1.2| < 2*l → shellMap D q ∈ T →
      ∃ w : E n × E N, fderiv ℝ (lowPhase D φ) q (0,w) ≠ 0 := by
  let G := fun q => (fderiv ℝ φ q).comp (varyY D N)
  have hg : ContinuousOn G T := by
    intro q hq
    have hf := (h.2.1.contDiffAt (h.1.1.mem_nhds (hs hq))).fderiv_right (m := 1) (by simp)
    exact (hf.continuousAt.clm_comp continuousAt_const).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hg
  let l := 1 / (8*(|M|+1))
  refine ⟨l,by unfold l; positivity,(div_le_iff₀ (by positivity : 0 < 8*(|M|+1))).mpr
    (by linarith [abs_nonneg M]),?_⟩
  rintro ⟨⟨⟨x,ξ⟩,z⟩,w⟩ hx hz hw
  change 1/4 < ‖ξ‖ at hx
  change |z| < 2*l at hz
  change embedY D x w ∈ T at hw
  have df := ((h.2.1.contDiffAt (h.1.1.mem_nhds (hs hw))).differentiableAt
    (by simp)).hasFDerivAt
  have der := ((df.comp w (embedY_deriv D x w)).const_mul z).add
    (ξ.hasFDerivAt.comp w ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).sub_const x))
  let p : ShellParam n := ((x,ξ),z)
  have de := (((low_smooth D h (q := (p,w)) (hs hw)).differentiableAt
    (by simp)).hasFDerivAt.comp (f := fun v => (p,v)) w
      ((hasFDerivAt_const (𝕜 := ℝ) p w).prodMk (hasFDerivAt_id w)))
  by_contra! zero
  have bound : ‖ξ‖ ≤ |z| * (|M|+1) := by
    apply ξ.opNorm_le_bound (by positivity)
    intro y
    have eq : z * G (embedY D x w) (y,0) + ξ y = 0 :=
      (DFunLike.congr_fun (der.unique de) (y,0)).trans (zero (y,0))
    rw [show ξ y = -(z * G (embedY D x w) (y,0)) from eq_neg_of_add_eq_zero_left
      ((add_comm _ _).trans eq),norm_neg,norm_mul,Real.norm_eq_abs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine ((G _).le_opNorm (y,0)).trans ?_
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hM _ hw).trans (by linarith [le_abs_self M])) (norm_nonneg _)
  have e : 2*l*(|M|+1) = 1/4 := by unfold l; field_simp; ring
  linarith [mul_lt_mul_of_pos_right hz (by positivity : 0 < |M|+1)]

lemma worst_index {K : Set (E n × E n)} (hk : IsCompact K)
    (f : ℝ → ℕ → E n × E n → ℂ) (sm : ∀ R j, Continuous (f R j))
    (l : ℝ) (hl : l ≤ 1) :
    ∃ J : ℝ → ℕ, ∀ R : ℝ, 1 ≤ R → (2:ℝ)^(J R) ≤ R ∧
      (∀ j : ℕ, R⁻¹ * 2^j ≤ l → ∀ p ∈ K,
        R⁻¹ * 2^(J R) ≤ l ∧ ∃ q ∈ K, ‖f R j p‖ * 2^j ≤ ‖f R (J R) q‖ * 2^(J R)) := by
  classical
  suffices ∀ R : ℝ, ∃ i : ℕ, 1 ≤ R → (2:ℝ)^i ≤ R ∧
      (∀ j : ℕ, R⁻¹ * 2^j ≤ l → ∀ p ∈ K,
        R⁻¹ * 2^i ≤ l ∧ ∃ q ∈ K, ‖f R j p‖ * 2^j ≤ ‖f R i q‖ * 2^i) from
    Classical.axiomOfChoice this
  intro R
  by_cases ne : K.Nonempty ∧ ∃ j : ℕ, R⁻¹ * 2^j ≤ l
  · by_cases hr : 1 ≤ R
    · have rp : 0 < R := by linarith
      obtain ⟨k,hk'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually (eventually_gt_atTop R)).exists
      let S := (Finset.range k).filter fun j => R⁻¹ * 2^j ≤ l
      have mem (j : ℕ) (h : R⁻¹ * 2^j ≤ l) : j ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,h⟩
        have b := (inv_mul_le_iff₀ rp).mp (h.trans hl)
        by_contra! e
        linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e]
      choose q hq b using fun j => hk.exists_isMaxOn ne.1 (sm R j).norm.continuousOn
      obtain ⟨i,hi,bi⟩ := S.exists_max_image (fun j => ‖f R j (q j)‖ * 2^j)
        (by obtain ⟨j,hj⟩ := ne.2; exact ⟨j,mem j hj⟩)
      have hi' := (Finset.mem_filter.mp hi).2
      refine ⟨i,fun _ => ⟨by simpa using (inv_mul_le_iff₀ rp).mp (hi'.trans hl),
        fun j hj p hp => ⟨hi',q i,hq i,?_⟩⟩⟩
      exact (mul_le_mul_of_nonneg_right (show ‖f R j p‖ ≤ ‖f R j (q j)‖ from b j hp)
        (by positivity : 0 ≤ (2:ℝ)^j)).trans (bi j (mem j hj))
    exact ⟨0,fun h => (hr h).elim⟩
  exact ⟨0,fun h => ⟨by simpa using h,fun j hj p hp => (ne ⟨⟨p,hp⟩,j,hj⟩).elim⟩⟩

def lowParam (p : (E n × E n) × ℝ) : ShellParam n :=
  ((p.1.1,InnerProductSpace.toDual ℝ (E n) p.1.2),p.2)

lemma low_eq (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ)
    (χ ψ : E N → ℂ) {R : ℝ} (hr : 1 ≤ R) (j : ℕ) :
    remainderShell D φ a χ ψ R j = fun y => phaseFactor (n+n) N *
      (((2:ℝ)^j)^N • integralPhase (lowPhase D φ)
        (fun _ => shellAmplitude D a (annulus χ) (fun w => 1 - ψ w) (2^j))
        R (lowParam (y,R⁻¹*2^j))) := by
  funext y
  unfold remainderShell term integralPhase
  congr 2
  apply integral_congr_ae
  filter_upwards with w
  simp only [osc,lowParam,lowPhase,shellPhase,shellAmplitude,shellMap,scaledParam,
    jointPhase,map_smul,smul_apply,smul_eq_mul]
  congr 2
  have rp : (R : ℂ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by linarith)
  push_cast
  field_simp

lemma low_terms (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ)
    {l : ℝ} (hl : 0 < l) (hle : l ≤ 1)
    {K : Set (E n × E n)} (hk : IsCompact K) (hK : ∀ p ∈ K, 1/2 ≤ ‖p.2‖)
    (sm : ∀ R j, ContDiff ℝ ∞ (remainderShell D φ a χ ψ R j))
    (low : ∀ B : Set (ShellParam n), IsCompact B →
      (∀ p ∈ B, 1/4 < ‖p.1.2‖ ∧ |p.2| < 2*l) →
      ∀ H : ℝ → ℝ, (∀ R, 1 ≤ R → 1 ≤ H R ∧ H R ≤ R) → ∀ t : ℝ, ∀ d : ℕ,
        Jet B t (integralPhase (lowPhase D φ)
          (fun R => shellAmplitude D a (annulus χ) (fun w => 1 - ψ w) (H R))) d)
    (t : ℝ) (ds : List (E n × E n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, R⁻¹ * 2^j ≤ l →
      ∀ p ∈ K, ‖partials ds (remainderShell D φ a χ ψ R j) p‖ ≤ C * R ^ t * ((2:ℝ)⁻¹)^j := by
  obtain ⟨J,hJ⟩ := worst_index hk (fun R j => partials ds (remainderShell D φ a χ ψ R j))
    (fun R j => (smooth_partials (sm R j) ds).continuous) l hle
  let I := Set.Icc 0 l
  have ki : IsCompact (K ×ˢ I) := hk.prod isCompact_Icc
  have su : ContDiff ℝ ∞ (lowParam (n := n)) :=
    (contDiff_fst.fst.prodMk ((InnerProductSpace.toDual ℝ (E n)).toContinuousLinearEquiv.contDiff.comp
      contDiff_fst.snd)).prodMk contDiff_snd
  have good : ∀ p ∈ lowParam '' (K ×ˢ I), 1/4 < ‖p.1.2‖ ∧ |p.2| < 2*l := by
    rintro _ ⟨⟨p,z⟩,⟨hp,hz⟩,rfl⟩
    simp only [lowParam,LinearIsometryEquiv.norm_map,abs_of_nonneg hz.1]
    constructor <;> linarith [hK p hp,hz.2]
  let H := fun R => (2:ℝ)^(J R)
  have hH : ∀ R, 1 ≤ R → 1 ≤ H R ∧ H R ≤ R :=
    fun R hr => ⟨one_le_pow₀ (by norm_num),(hJ R hr).1⟩
  have jets := fun d => Jet.comp (u := lowParam) ki (fun _ _ => su.contDiffAt)
    (low _ (ki.image su.continuous) good H hH (min t 0 - (N:ℝ) - 1) d)
  obtain ⟨C,hC,bd⟩ := weighted_slice (phaseFactor (n+n) N) N t jets ds
  refine ⟨C,hC,?_⟩
  intro R hr j hj p hp
  obtain ⟨hi,q,hq,b⟩ := (hJ R hr).2 j hj p hp
  have hm : R⁻¹ * 2^(J R) ∈ I := ⟨by have : 0 < R := by linarith
                                     positivity,hi⟩
  have b' := bd R R hr le_rfl (J R) (hH R hr).2 _ hm q hq
  rw [low_eq D φ a χ ψ hr (J R)] at b
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply b.trans
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at b'
  exact b'

lemma scale_smooth (f : E n → E n → ℂ)
    (h : ContDiff ℝ ∞ (fun p : E n × E n => f p.1 p.2)) (c : ℂ) (R : ℝ) :
    ContDiff ℝ ∞ (fun p : E n × E n => c * f p.1 (R • p.2)) :=
  (contDiff_const (c := c)).mul (h.comp
    (contDiff_fst.prodMk ((contDiff_const (c := R)).smul contDiff_snd)))

set_option maxHeartbeats 750000 in
lemma all_tails {Γ : Set (Cot (E (n+n)))} {e : ℕ}
    (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    (ha : phaseSymbol Set.univ m a) (hl : angularLocalization Ω a)
    (hχ : FrequencyCutoff χ) (hz : ∀ q, a q * χ q.2 = 0) (ht : FrequencyCutoff τ)
    (summ : ∀ x η, Summable (term D φ a (annulus χ) τ 0 x η)) :
    ContDiff ℝ ∞ (shellSymbol D φ a χ τ) ∧
    ∃ ψ : E N → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
      ∀ (X : Set (E n)), IsCompact X → ∀ t : ℝ, ∀ d,
        Jet (X ×ˢ {η : E n | 1/2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2}) t
          (fun R p => shellSymbol D φ a χ τ (p.1,R • p.2) -
            comparableIntegral D φ a ψ R p) d := by
  obtain ⟨hp,hc,hn⟩ := annulus_good hχ
  constructor
  · obtain ⟨δ,hδ,high⟩ := high_shell D hd h ha hl hp hc hn ht.1
    exact smooth_symbol D φ a hδ high (smooth_term D h.1 ha hl hχ ht.1 0)
  obtain ⟨T,hT,hs,sup⟩ := shell_compact hl h.1.1 hc hn
  obtain ⟨δ,_,hδ,_,hg⟩ := noncomparable D hd h hT hs
  obtain ⟨l,hlp,hle,nz⟩ := low_range D h.1 hT hs
  let u := max 1 (δ / (|(2:ℝ)| + 1))⁻¹
  have hu : 1 ≤ u := le_max_left _ _
  have up : 0 < u := zero_lt_one.trans_le hu
  obtain ⟨ψ,ps,pc,pz,plate⟩ := plateau hc hn hlp u
  refine ⟨ψ,ps,pc,pz,?_⟩
  have ts : ContDiff ℝ ∞ (fun w => 1 - ψ w) := contDiff_const.sub ps
  have sm (R : ℝ) (j : ℕ) : ContDiff ℝ ∞ (remainderShell D φ a χ ψ R j) :=
    scale_smooth (fun x η => term D φ a (annulus χ) (fun w => 1 - ψ w) R⁻¹ x η j)
      (smooth_term D h.1 ha hl hχ ts R⁻¹ j) (phaseFactor (n+n) N) R
  have high : ∀ B : Set (ShellParam n), IsCompact B →
      (∀ p ∈ B, ‖p.1.2‖ < δ) → ∀ t : ℝ, ∀ d : ℕ,
        Jet B t (integralPhase (shellPhase D φ)
          (shellAmplitude D a (annulus χ) (fun w => 1 - ψ w))) d := by
    as_aux_lemma =>
      intro B hb sub t d
      exact localized_jet D h.1 ha hp ts hT hs sup
        (U := {p | ‖p.1.2‖ < δ}) (isOpen_lt continuous_fst.snd.norm continuous_const)
        hb (fun p hp => sub p hp) (fun q hq => shellPhase_smooth D h.1 (hs hq))
        (fun q hq ht => shell_nonzero D h.1 (hs ht)
          (hδ.trans_le ((hg _ _ ht q.1.1.2).1 (le_of_lt hq))))
        (H := fun r => r) (fun _ hr => ⟨hr,le_rfl⟩) t d
  obtain ⟨M,cut⟩ := cutoff_scales hc hn pc
  have hm := le_max_left (0:ℝ) M
  have bound := fun z w h => (cut z w h).trans (le_max_right 0 M)
  as_aux_lemma =>
    intro X hx t
    let K := X ×ˢ {η : E n | 1/2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2}
    have hk : IsCompact K := by
      apply hx.prod
      apply (isCompact_closedBall (0 : E n) 2).of_isClosed_subset
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      intro p h
      simpa [Metric.mem_closedBall] using h.2
    apply jet_iff_lists.mpr
    intro ds
    refine sum_bounds (A := remainderShell D φ a χ ψ)
      (fun r hr => normal_remainder D φ a hδ pz high hm bound r hr (sm r))
      (fun R hr => funext fun p => difference D h.1 ha hl hχ hz ht ps pc pz hr p.1 p.2
        (summ _ _) (normal_remainder D φ a hδ pz high hm bound R hr (sm R))) ds ?_
    apply combine_shells D φ a up plate
    · refine low_terms D φ a hlp hle hk (fun p hp => hp.2.1) sm ?_ t ds
      as_aux_lemma =>
        intro B hb sub H hH t d
        exact localized_jet D h.1 ha hp ts hT hs sup
          (U := {p | 1/4 < ‖p.1.2‖ ∧ |p.2| < 2*l})
          ((isOpen_lt continuous_const continuous_fst.snd.norm).inter
            (isOpen_lt continuous_snd.abs continuous_const)) hb (fun p hp => sub p hp)
          (fun q hq => low_smooth D h.1 (hs hq))
          (fun q hq => nz q hq.1 hq.2) hH t d
    obtain ⟨C,hC,b⟩ := high_remainder D φ a hδ pz high hm bound hk 2 (fun p hp => hp.2.2) t ds
    refine ⟨C,hC,?_⟩
    intro R hr j hj
    have b1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
    have b2 : u⁻¹ ≤ δ / (|(2:ℝ)| + 1) := by
      rw [← inv_inv (δ / (|(2:ℝ)| + 1))]
      exact inv_anti₀ (by positivity) (le_max_right _ _)
    have hjr := (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp (hj.trans b1)
    exact b R hr j (by simpa using hjr) (hj.trans b2)

end Tails

theorem shell_tails : Expected.shell_tails := by
  intro n N l m S φ a Γ D hn hD hd hf hz τ ht χ hχ hzero
  have summ := ((shell_limit hn hD hd hf hz τ ht).2 χ hχ hzero).1
  obtain ⟨s,ψ,ps,pc,pz,b⟩ := Tails.all_tails D hd hf.1.2.1 hf.1.2.2.1.1
    hf.1.2.2.2.1 hχ hzero ht (fun x η => (summ x η).of_norm)
  exact ⟨s,ψ,ps,pc,pz,fun X hx t => Tails.jet_iff_lists.mp (b X hx t)⟩

end JointExpansions.AN19.Bolker.DiagonalPsi
