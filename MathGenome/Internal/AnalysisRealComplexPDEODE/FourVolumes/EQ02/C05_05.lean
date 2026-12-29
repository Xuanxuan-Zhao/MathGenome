import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Trap
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C05_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C05_02
import MathGenome.Internal.ODEDynamics.D13Unified.Ch12.LinearizedStability
import Mathlib.Analysis.ODE.Gronwall
import Batteries.Tactic.OpenPrivate

open Set Metric Matrix Filter D13Unified.Ch12
open scoped Topology
namespace FourVolumes.EQ02.C05_05
open C05_02 LinearizedStability
open private maximal from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C05_02
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
private abbrev E (n : ℕ) := V ℝ n
private def lin (A : Mat ℝ n) := (toEuclideanLin A).toContinuousLinearMap

private lemma form (A : Mat ℝ n) (ha : RealHurwitz A) :
    ∃ (B : E n →L[ℝ] E n →L[ℝ] ℝ) (d : ℝ), 0 < d ∧
      (∀ x, x ≠ 0 → 0 < B x x) ∧
      ∀ x, B x (lin A x) + B (lin A x) x ≤ -d * ‖x‖ ^ 2 := by
  obtain ⟨P, ⟨hp, eq⟩, _⟩ := (C05_04.lyapunov_iff A).mp ha 1 PosDef.one
  let T : E n ≃L[ℝ] (Fin n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let b := fun M : Mat ℝ n => (toBilin' M).toContinuousBilinearMap.bilinearComp
    T.toContinuousLinearMap T.toContinuousLinearMap
  have ev (M : Mat ℝ n) (x y : E n) : b M x y = T x ⬝ᵥ M.mulVec (T y) :=
    toBilin'_apply' M (T x) (T y)
  have pos (M : Mat ℝ n) (h : M.PosDef) (x : E n) (hx : x ≠ 0) : 0 < b M x x := by
    rw [ev]
    exact h.dotProduct_mulVec_pos (fun e => hx (T.injective (by simpa using e)))
  obtain ⟨d, hd, low⟩ := positive_bilinear_lower_bound (b 1) (pos 1 PosDef.one)
  refine ⟨b P, d, hd, pos P hp, fun x => ?_⟩
  have sym : P.transpose = P := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hp.isHermitian
  have h := quadratic_lyapunovOperator A P sym (T x)
  rw [eq, neg_mulVec, dotProduct_neg] at h
  have l := low x
  rw [ev] at l
  rw [ev, ev, symmetric_dotProduct P sym (T (lin A x)) (T x),
    show T (lin A x) = A.mulVec (T x) from rfl]
  linarith

private lemma rel {Ω : Set (E n)} (h : IsOpen Ω) :
    RelativelyOpenDomain (Ici 0) (Ici 0 ×ˢ Ω) := by
  refine ⟨fun _ hz => ⟨hz.1,trivial⟩, fun z hz => ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (h.mem_nhds hz.2))] with w hw hw'
  exact ⟨hw.1, hw'⟩

private lemma sufficient (A : Mat ℝ n) (ha : RealHurwitz A)
    (Ω : Set (E n)) (ho : IsOpen Ω) (h0 : 0 ∈ Ω)
    (f : ℝ → E n → E n) (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Ω))
    (hz : ∀ t ≥ 0, f t 0 = 0)
    (rem : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ≥ 0, ∀ x, ‖x‖ < δ → ‖f t x - lin A x‖ ≤ ε * ‖x‖) :
    UniformlyLocallyExponentiallyStable (Ici 0 ×ˢ Ω) f := by
  obtain ⟨B,d,hd,hp,dec⟩ := form A ha
  obtain ⟨m,hm,low⟩ := positive_bilinear_lower_bound B hp
  let C := ‖B‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have bc : ‖B‖ ≤ C := by unfold C; linarith
  have bd (x y : E n) : B x y ≤ C * ‖x‖ * ‖y‖ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (B.le_opNorm₂ x y).trans (by gcongr)
  let a := d / (4*C)
  have ca : C*a = d/4 := by unfold a; field_simp
  obtain ⟨δ,hδ,err⟩ := rem a (by unfold a; positivity)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ho 0 h0
  have inc : Ici (0:ℝ) ×ˢ ball (0 : E n) (min δ r) ⊆ Ici 0 ×ˢ Ω :=
    fun _ h => ⟨h.1, sub (ball_subset_ball (min_le_right _ _) h.2)⟩
  apply Exists.elim (Trap.quadraticTrap (rel ho) hf (lt_min hδ hr) inc hz
    (fun _ x => B x x) hm hc (half_pos hd)
    (fun _ _ x _ => ⟨low x, by simpa [sq,mul_assoc] using bd x x⟩) ?_)
  · rintro ρ ⟨hρ,h⟩
    exact ⟨ρ, _, _, hρ, by positivity, by positivity, h⟩
  intro I x hx t ht small
  have dt := hx.2.2.2.2 t ht
  let z := x t
  let e := f t z - lin A z
  have he : ‖e‖ ≤ a * ‖z‖ := err t (hx.2.1 t ht).1 z (lt_min_iff.mp small).1
  have db := B.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z)
  refine ⟨B z (f t z) + B (f t z) z, db.comp_hasDerivWithinAt t dt, ?_⟩
  have b1 := (bd z e).trans (mul_le_mul_of_nonneg_left he (mul_nonneg hc.le (norm_nonneg z)))
  have b2 := (bd e z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hc.le) (norm_nonneg z))
  change _ ≤ -(d/2) * ‖z‖^2
  rw [show f t z = lin A z + e by unfold e; abel, map_add, map_add,
    _root_.add_apply]
  linarith [dec z, congrArg (fun w => w * ‖z‖^2) ca]

theorem perturbation : perturbationType := by
  intro n A g r hr hg hz rem ha
  apply sufficient A ha _ isOpen_ball (mem_ball_self hr)
  · exact ((lin A).continuous.comp continuous_snd).continuousOn.add hg
  · intro t ht
    simp [hz t ht]
  · intro ε hε
    obtain ⟨δ,hδ,h⟩ := rem ε hε
    refine ⟨δ,hδ, fun t ht x hx => ?_⟩
    change ‖lin A x + g t x - lin A x‖ ≤ _
    simpa using h t ht x hx

private lemma necessary (A : Mat ℝ n) (Ω : Set (E n)) (ho : IsOpen Ω) (h0 : 0 ∈ Ω)
    (f : E n → E n) (hf : ContinuousOn (Function.uncurry (fun _ : ℝ => f)) (Ici 0 ×ˢ Ω))
    (rem : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x, ‖x‖ < δ → ‖f x - lin A x‖ ≤ ε * ‖x‖)
    (s : ℝ) (stable : LocallyExponentiallyStableAt (Ici 0 ×ˢ Ω) (fun _ => f) s) :
    RealHurwitz A := by
  obtain ⟨hs,r,C,a,hr,hC,ha,est⟩ := stable
  have bridge : complexMatrix A = A.map Complex.ofReal := by
    ext i j
    simp [complexMatrix]
  unfold RealHurwitz IsHurwitz
  rw [← bridge]
  apply (spectralTests A s hs).1.2.2.1.mp
  refine ⟨hs,r,C,a,hr,hC,ha,?_⟩
  intro I y hy hi _
  have sub := (maximal A hs hy hi).1
  refine ⟨sub, fun t ht => ?_⟩
  let M := C * ‖y s‖
  let D := C * Real.exp (-a * (t-s)) * ‖y s‖
  have limit : Tendsto (fun ε : ℝ => gronwallBound 0 ‖lin A‖ (0 + ε*M) (t-s) + D)
      (𝓝[>] 0) (𝓝 D) := by
    have h : Continuous (fun ε : ℝ => gronwallBound 0 ‖lin A‖ (0 + ε*M) (t-s) + D) :=
      ((gronwallBound_continuous_ε 0 ‖lin A‖ (t-s)).comp
      (show Continuous (fun ε : ℝ => 0 + ε*M) by fun_prop)).add (continuous_const (y := D))
    simpa [ContinuousWithinAt, Function.comp_def, Pi.add_apply, gronwallBound_ε0_δ0] using h.continuousWithinAt
      (x := 0) (s := Ioi 0)
  apply ge_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨δ,hδ,err⟩ := rem ε hε
  have near : ∀ᶠ h : ℝ in 𝓝[>] 0, h • y s ∈ Ω ∧ ‖h • y s‖ < r ∧
      C * ‖h • y s‖ < δ := by
    have c : Continuous (fun h : ℝ => h • y s) := by fun_prop
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have h1 : ∀ᶠ h : ℝ in 𝓝 0, h • y s ∈ Ω :=
      c.continuousAt (ho.mem_nhds (by simpa using h0))
    have h2 : ∀ᶠ h : ℝ in 𝓝 0, ‖h • y s‖ < r :=
      c.norm.continuousAt (gt_mem_nhds (by simpa using hr))
    have h3 : ∀ᶠ h : ℝ in 𝓝 0, C * ‖h • y s‖ < δ :=
      (show Continuous (fun h : ℝ => C * ‖h • y s‖) by fun_prop).continuousAt
        (gt_mem_nhds (by simpa using hδ))
    exact h1.and (h2.and h3)
  obtain ⟨h,⟨hΩ,small,close⟩,hh⟩ := (near.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change 0 < h at hh
  have half : SolutionInterval (Ici (0:ℝ)) :=
    ⟨ordConnected_Ici,0,by simp,1,by norm_num,by norm_num⟩
  obtain ⟨J,_,z,hz,hj,ez⟩ := RelativeTime.localExistence (s := s) (ξ := h • y s)
    half (rel ho) hf ⟨hs,hΩ⟩
  obtain ⟨L,x,hx,⟨jl,ex⟩,_⟩ := RelativeTime.maximalExtension half (rel ho) hf hz
  have xs : x s = h • y s := (ex hj).trans ez
  obtain ⟨sl,bound⟩ := est L x hx (jl hj) (xs.symm ▸ small)
  have smallx (u : ℝ) (hu : s ≤ u) : ‖x u‖ ≤ C * ‖h • y s‖ := by
    apply (bound u hu).trans
    rw [xs]
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hu))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le he) (norm_nonneg _)
  have res (u : ℝ) (hu : u ∈ Ico s t) :
      dist (h⁻¹ • f (x u)) (lin A (h⁻¹ • x u)) ≤ ε*M := by
    rw [dist_eq_norm,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
    have sm := smallx u hu.1
    calc
      _ ≤ h⁻¹ * (ε * (C * ‖h • y s‖)) := by
        exact mul_le_mul_of_nonneg_left ((err _ (sm.trans_lt close)).trans
          (mul_le_mul_of_nonneg_left sm hε.le)) (inv_pos.mpr hh).le
      _ = ε*M := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        unfold M
        field_simp
  have comp := dist_le_of_approx_trajectories_ODE
    (v := fun _ => lin A) (f := y) (f' := fun u => lin A (y u))
    (g := h⁻¹ • x) (g' := fun u => h⁻¹ • f (x u))
    (a := s) (b := t) (δ := 0) (εf := 0) (εg := ε*M)
    (fun _ => (lin A).lipschitzWith)
    (hy.1.2.2.1.mono (Icc_subset_Ici_self.trans sub))
    (fun u hu => (hy.1.2.2.2.2 u (sub hu.1)).mono ((Ici_subset_Ici.mpr hu.1).trans sub))
    (fun _ _ => le_of_eq (dist_self _))
    (continuousOn_const.smul (hx.1.2.2.1.mono (Icc_subset_Ici_self.trans sl)))
    (fun u hu => ((hx.1.2.2.2.2 u (sl hu.1)).mono
      ((Ici_subset_Ici.mpr hu.1).trans sl)).const_smul _) res
    (by simp [xs, inv_smul_smul₀ hh.ne']) t ⟨ht,le_rfl⟩
  have finalx : ‖h⁻¹ • x t‖ ≤ D := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
    apply (mul_le_mul_of_nonneg_left (bound t ht) (inv_pos.mpr hh).le).trans
    rw [xs,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    unfold D
    exact le_of_eq (by field_simp)
  have tri := dist_triangle (y t) ((h⁻¹ • x) t) 0
  rw [dist_zero_right, dist_zero_right] at tri
  exact tri.trans (add_le_add comp finalx)

theorem autonomous : autonomousType := by
  intro n Ω f A ho h0 hf hz he
  have cont : ContinuousOn (Function.uncurry (fun _ : ℝ => f)) (Ici 0 ×ˢ Ω) :=
    hf.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)
  have rem (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x, ‖x‖ < δ → ‖f x - lin A x‖ ≤ ε * ‖x‖ := by
    have hd := ((hf.differentiableOn (by norm_num)).differentiableAt
      (ho.mem_nhds h0)).hasFDerivAt
    have eq : fderiv ℝ f 0 = lin A := ContinuousLinearMap.ext fun x =>
      DFunLike.congr_fun he x
    rw [eq] at hd
    have h := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound hε
    simp only [zero_add,hz,sub_zero] at h
    obtain ⟨δ,hδ,sub⟩ := Metric.eventually_nhds_iff_ball.mp h
    exact ⟨δ,hδ,fun x hx => sub x (by simpa using hx)⟩
  have suff (ha : RealHurwitz A) :
      UniformlyLocallyExponentiallyStable (Ici 0 ×ˢ Ω) (fun _ => f) := by
    apply sufficient A ha Ω ho h0 _ cont (fun _ _ => hz)
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := rem ε hε
    exact ⟨δ,hδ,fun _ _ => h⟩
  have atTime (s : ℝ) (hs : 0 ≤ s)
      (u : UniformlyLocallyExponentiallyStable (Ici 0 ×ˢ Ω) (fun _ => f)) :
      LocallyExponentiallyStableAt (Ici 0 ×ˢ Ω) (fun _ => f) s := by
    obtain ⟨r,C,a,hr,hC,ha,h⟩ := u
    exact ⟨hs,r,C,a,hr,hC,ha,h s hs⟩
  exact ⟨fun s hs => ⟨necessary A Ω ho h0 f cont rem s, fun ha => atTime s hs (suff ha)⟩,
    fun h => necessary A Ω ho h0 f cont rem 0 (atTime 0 le_rfl h), suff⟩

end
end FourVolumes.EQ02.C05_05
