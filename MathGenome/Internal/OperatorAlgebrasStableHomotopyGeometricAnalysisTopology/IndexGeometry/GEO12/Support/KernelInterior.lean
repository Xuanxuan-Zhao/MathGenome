import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SmallNorm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSchauder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelInterior

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace IndexGeometry.GEO12.KernelInterior
open WeakCylinders Sobolev Parabolic.Systems IndexGeometry.GEO12.Localization Flat

lemma zero_control (M : Manifold) (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α : ℝ) :
    controlled (M := M) D I k α 0 (fun _ => (0 : ℝ)) := by
  constructor
  · intro s _
    refine ⟨fun _ _ => contDiffOn_const, ?_, ?_⟩
    · intro t _
      simp only [iteratedFDerivWithin_fun_zero]
      exact contDiffOn_const
    · intro r _
      unfold mixed
      simp only [iteratedFDerivWithin_fun_zero]
      simp [continuousOn_const]
  · simp [localNorm, mixed, seminorm, supCost, iteratedFDerivWithin_fun_zero]

theorem higher_of_schauder (hs : cylinderEstimate) : higher := by
  intro M k l L H α r hl hL hH hα hα' hr hr'
  obtain ⟨C,n,hC,h⟩ := hs M ℝ 1 k α l L H 1 hα hα' hl hL hH one_pos
  have hd : 0 < 1-r := by linarith
  refine ⟨C * ((1-r)⁻¹)^n, by positivity, ?_⟩
  intro S hS v hv
  obtain ⟨⟨A,hA,he⟩,hv⟩ := hv
  have hne : -(r^2) ≠ -1 := by nlinarith
  have hu := h 0 r 1 (-1) 0 (-(r^2)) (1-r) hr ⟨hd,by linarith⟩ (by linarith)
    (by nlinarith) (by nlinarith) (by norm_num) (.inr (by nlinarith))
    A hA (fun _ => v) (fun _ _ => 0) he 0 S 0 le_rfl hS le_rfl
    (fun _ => zero_control M _ _ _ _) (fun _ => hv) (fun h => (hne h).elim) 0
  simpa using hu

variable {n : ℕ} {c : Point n} {u : Scalar n}

/-- Absorb the larger-cylinder supremum by weighting with the unused radius. -/
lemma interpolate {T K B : ℝ} (_hT : 0 < T) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hb : ∀ t : ℝ, 0 < t → t < T → ∀ z ∈ Q t c, u z ≤ B)
    (hu : ∀ t : ℝ, 0 < t → t < T → ∀ z ∈ Q t c, 0 ≤ u z)
    (step : ∀ t s : ℝ, 0 < t → t < s → s < T → ∀ M : ℝ, 0 ≤ M →
      (∀ z ∈ Q s c, u z ≤ M) → ∀ z ∈ Q t c, (u z)^2 * (s-t)^(n+2) ≤ K*M)
    {t : ℝ} (ht : 0 < t) (htT : t < T) {z : Point n} (hz : z ∈ Q t c) :
    u z * (T-t)^(n+2) ≤ K * 4^(n+2) := by
  let p := n+2
  let S : Set ℝ := {x | ∃ a : ℝ, 0 < a ∧ a < T ∧ ∃ y ∈ Q a c, x = u y * (T-a)^p}
  have hm : u z * (T-t)^p ∈ S := ⟨t,ht,htT,z,hz,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨B*T^p, ?_⟩
    rintro _ ⟨a,ha,haT,y,hy,rfl⟩
    have : 0 < T-a := by linarith
    exact mul_le_mul (hb a ha haT y hy) (pow_le_pow_left₀ this.le (by linarith) _) (by positivity) hB
  let A := sSup S
  have hA : 0 ≤ A := (mul_nonneg (hu t ht htT z hz)
    (pow_nonneg (sub_nonneg.mpr htT.le) p)).trans (le_csSup hbd hm)
  apply (le_csSup hbd hm).trans
  by_contra! h
  have hpos : 0 < A := lt_of_le_of_lt (by positivity) (show K * 4^p < A from h)
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup ⟨_,hm⟩
    (show Real.sqrt (K * 4^p * A) < sSup S from (Real.sqrt_lt' hpos).mpr
      (by rw [sq]; exact mul_lt_mul_of_pos_right h hpos))
  obtain ⟨a,ha,haT,y,hy,rfl⟩ := hx
  let s := (T+a)/2
  have has : a < s := by unfold s; linarith
  have hs : s < T := by unfold s; linarith
  have hd : 0 < T-s := sub_pos.mpr hs
  have hstep := step a s ha has hs (A / (T-s)^p) (by positivity)
    (fun w hw => (le_div_iff₀ (by positivity)).mpr
      (le_csSup hbd (show u w * (T-s)^p ∈ S from ⟨s,ha.trans has,hs,w,hw,rfl⟩))) y hy
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hstep
  have hh : (u y * (T-a)^p)^2 ≤ K * 4^p * A := by
    calc
      _ = u y ^ 2 * (s-a)^p * (T-s)^p * 4^p := by
        rw [mul_pow, pow_right_comm, mul_assoc (u y ^ 2), mul_assoc (u y ^ 2),
          ← mul_pow, ← mul_pow, show (T-a)^2 = (s-a)*(T-s)*4 by unfold s; ring]
      _ ≤ K * A * 4^p := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = _ := by ring
  exact (not_lt_of_ge (Real.le_sqrt_of_sq_le hh)) hx'

theorem higher_theorem : higher := higher_of_schauder local_schauder

lemma openQ (t : ℝ) (c : Point n) : IsOpen (Q t c) :=
  isOpen_Ioo.prod Metric.isOpen_ball

lemma inside {t r : ℝ} (ht : 0 < t) (hr : t ≤ r) :
    Q t c ⊆ cylinder r c := by
  intro z hz
  exact ⟨⟨lt_of_le_of_lt (sub_le_sub_left (pow_le_pow_left₀ ht.le hr 2) _) hz.1.1,
    hz.1.2.le⟩,Metric.ball_subset_ball hr hz.2⟩

lemma top_bound {t M : ℝ} (hc : ContinuousOn u (cylinder t c))
    (h : ∀ᵐ z ∂measureOn (Q t c), u z ≤ M) :
    ∀ z ∈ cylinder t c, u z ≤ M := by
  have hs : Q t c ⊆ cylinder t c := prod_mono Ioo_subset_Ioc_self Subset.rfl
  have hd : cylinder t c ⊆ closure (Q t c) := by
    unfold Q cylinder
    rw [closure_prod_eq]
    exact prod_mono ((Ioc_subset_closure_interior _ _).trans
      (by rw [interior_Ioc])) subset_closure
  have he := Measure.eqOn_open_of_ae_eq (μ := volume.prod volume)
    (f := fun z => min (u z) M) (g := u) (h.mono fun _ hz => min_eq_left hz)
    (openQ t c) ((hc.mono hs).inf continuousOn_const) (hc.mono hs)
  exact fun z hz => min_eq_left_iff.mp
    (he.of_subset_closure (hc.inf continuousOn_const) hc hs hd hz)

open SmallNorm hiding mixed

lemma squared {r t s C M F : ℝ}
    (ht : 0 < t) (hs : t < s) (hr : s ≤ r) (hC : 0 < C) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hc : ContinuousOn u (cylinder r c))
    (hu : ∀ z ∈ cylinder r c, 0 ≤ u z)
    (hb : ∀ z ∈ Q s c, u z ≤ M)
    (hw : (∫⁻ z, ENNReal.ofReal (u z) ∂measureOn (Q r c)) ≤ ENNReal.ofReal F)
    (h : ∀ᵐ z ∂measureOn (Q t c), ENNReal.ofReal (u z) ≤
      ENNReal.ofReal (C * (s-t)^(-((n:ℝ)+2)/2)) * eLpNorm u 2 (measureOn (Q s c))) :
    ∀ z ∈ Q t c, u z ^ 2 * (s-t)^(n+2) ≤ C^2*F*M := by
  have hsc := hc.mono (inside (c := c) (ht.trans hs) hr)
  have hmass : eLpNorm u 2 (measureOn (Q s c)) ^ 2 ≤ ENNReal.ofReal (M*F) := by
    rw [← mass_eq (hsc.aestronglyMeasurable (openQ s c).measurableSet),
      ENNReal.ofReal_mul hM]
    apply le_trans _ (mul_le_mul_right hw _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold mass
    apply le_trans _ (lintegral_mono' (Measure.restrict_mono
      (nested c (ht.trans hs).le hr) le_rfl) (le_refl _))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (openQ s c).measurableSet] with z hz
    rw [← ENNReal.ofReal_mul hM, sq]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hb z hz)
      (hu z (inside (ht.trans hs) hr hz)))
  have hd := sub_pos.mpr hs
  let E := C * (s-t)^(-((n:ℝ)+2)/2)
  have he : 0 < E := by unfold E; positivity
  have hsq : E^2 * (s-t)^(n+2) = C^2 := by
    unfold E
    rw [mul_pow, ← Real.rpow_mul_natCast hd.le, show -((n:ℝ)+2)/2 * ↑(2:ℕ) =
      -↑(n+2 : ℕ) by push_cast; ring, Real.rpow_neg hd.le, Real.rpow_natCast]
    field_simp
  have ha : ∀ᵐ z ∂measureOn (Q t c), u z ≤ Real.sqrt (E^2*(M*F)) := by
    filter_upwards [h,ae_restrict_mem (openQ t c).measurableSet] with z hz hzt
    apply Real.le_sqrt_of_sq_le
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ E^2*(M*F))).mp
    rw [ENNReal.ofReal_pow (hu z (inside ht (hs.le.trans hr) hzt)),
      ENNReal.ofReal_mul (sq_nonneg E), ENNReal.ofReal_pow he.le]
    apply (pow_le_pow_left₀ (by positivity) hz 2).trans
    rw [mul_pow]
    exact mul_le_mul_right hmass _
  have hsub : cylinder t c ⊆ cylinder r c :=
    prod_mono (Ioc_subset_Ioc (sub_le_sub_left (pow_le_pow_left₀ ht.le (hs.le.trans hr) 2) _)
      le_rfl) (Metric.ball_subset_ball (hs.le.trans hr))
  intro z hz
  have hz' := inside ht le_rfl hz
  have hh := pow_le_pow_left₀ (hu z (hsub hz')) (top_bound (hc.mono hsub) ha z hz') 2
  rw [Real.sq_sqrt (by positivity)] at hh
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg hd.le (n+2))).trans
  rw [← hsq]
  exact le_of_eq (by ring)

lemma unweighted (n : ℕ) (l L D : ℝ) (hl : 0 < l) (hL : l ≤ L) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : Point n} {u : Scalar n} {r d F : ℝ}
      {A : Diffusion n} {B : Field n}, 0 < r → r*d ≤ D → 0 ≤ F →
      ContinuousOn u (cylinder r c) → (∀ z ∈ cylinder r c, 0 ≤ u z) →
      Subsolution (Q r c) l L d A B u →
      (∫⁻ z, ENNReal.ofReal (u z) ∂measureOn (Q r c)) ≤ ENNReal.ofReal F →
      ∀ z ∈ cylinder (r/2) c, u z ≤ C/r^(n+2)*F := by
  obtain ⟨C,hC,hs⟩ := scaled n l L D hl hL hD
  refine ⟨C^2 * 4^(n+2) * 4^(n+2), by positivity, ?_⟩
  intro c u r d F A B hr hd hF hc hu hsub hw
  let T := 3*r/4
  have hT : 0 < T := by unfold T; positivity
  have hTr : T < r := by unfold T; linarith
  have ht : 0 < r/2 := by positivity
  have htT : r/2 < T := by unfold T; linarith
  let K := Icc (c.1-T^2) c.1 ×ˢ Metric.closedBall c.2 T
  have hk : K ⊆ cylinder r c := by
    intro z hz
    exact ⟨⟨lt_of_lt_of_le (by nlinarith) hz.1.1,hz.1.2⟩,
      Metric.closedBall_subset_ball hTr hz.2⟩
  obtain ⟨b,hb⟩ := (isCompact_Icc.prod (isCompact_closedBall c.2 T)).exists_bound_of_continuousOn
    (hc.mono hk)
  have hbound : ∀ t : ℝ, 0 < t → t < T → ∀ z ∈ Q t c, u z ≤ |b| := by
    intro t hp hq z hz
    have h := inside hp hq.le hz
    exact (le_abs_self _).trans ((hb z ⟨⟨h.1.1.le,h.1.2⟩,Metric.ball_subset_closedBall h.2⟩).trans
      (le_abs_self _))
  have hsmall : cylinder (r/2) c ⊆ cylinder r c :=
    prod_mono (Ioc_subset_Ioc (by nlinarith) le_rfl) (Metric.ball_subset_ball (by linarith))
  apply top_bound (hc.mono hsmall)
  filter_upwards [ae_restrict_mem (openQ (r/2) c).measurableSet] with z hz
  have hi := interpolate hT (show 0 ≤ C^2*F by positivity) (abs_nonneg b) hbound
    (fun t hp hq y hy => hu y (inside hp (hq.trans hTr).le hy)) (by
      intro t s hp hq hsT M hM hm
      have hsr := (hsT.trans hTr).le
      have hsp := hp.trans hq
      exact squared hp hq hsr hC hM hF hc hu hm hw
        (hs hp hq ((mul_le_mul_of_nonneg_right hsr hsub.1.2.2.1).trans hd)
          (restrict_subsolution hsub (nested c hsp.le hsr))
          (by filter_upwards [ae_restrict_mem (openQ s c).measurableSet] with y hy
              exact hu y (inside hsp hsr hy)))) ht htT hz
  rw [show T-r/2 = r/4 by unfold T; ring, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hi
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact hi.trans_eq (by ring)

open scoped InnerProductSpace ContDiff

lemma damp {r l L d a : ℝ} {A : Diffusion n} {B : Field n}
    (hc : Coefficients (Q r c) l L d A B)
    (hu : ∃ g, LocalEnergy (Q r c) u g ∧ ∀ φ, Test (Q r c) φ → (∀ z, 0 ≤ φ z) →
      residual (Q r c) A B (fun z => a * u z) u g φ ≤ 0) :
    Subsolution (Q r c) l L d A B
      (fun z => Real.exp (-(a * (z.1 - c.1 + r^2))) * u z) := by
  obtain ⟨g,hg,h⟩ := hu
  let χ : Scalar n := fun z => Real.exp (-(a * (z.1 - c.1 + r^2)))
  have hs : ContDiff ℝ ∞ χ := by unfold χ; fun_prop
  have hd (z w : Point n) : fderiv ℝ χ z w = χ z * (-(a * w.1)) := by
    have hf := (((((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const c.1).add_const
      (r^2)).const_mul a).neg).exp
    change HasFDerivAt χ _ z at hf
    rw [hf.fderiv]
    simp [χ]
  have hzero : TruncationEnergy.spatialGrad χ = 0 := by
    funext z
    have he : dx χ z = 0 := by
      ext v
      simp [WeakCylinders.dx,hd]
    simp [TruncationEnergy.spatialGrad,he]
  have hl := TruncationEnergy.cutoff_local hs hg
  rw [hzero,smul_zero,add_zero] at hl
  refine ⟨hc,χ • g,hl,?_⟩
  intro φ hp hn
  have ht : Test (Q r c) (χ * φ) :=
    ⟨hs.mul hp.1,hp.2.1.mul_left,tsupport_mul_subset_right.trans hp.2.2⟩
  apply le_trans _ (h _ ht (fun z => mul_nonneg (Real.exp_pos _).le (hn z)))
  apply le_of_eq
  change residual _ _ _ 0 (χ*u) _ _ = _
  unfold WeakCylinders.residual
  apply integral_congr_ae
  filter_upwards with z
  rw [fderiv_mul (hs.differentiable (by simp) z) (hp.1.differentiable (by simp) z)]
  simp only [Pi.mul_apply,show (χ • g) z = χ z • g z from rfl, Pi.zero_apply, add_apply, smul_apply,
    smul_eq_mul,hd,real_inner_smul_right,
    show ((0,A z (χ z • g z)) : Point n) = χ z • ((0,A z (g z)) : Point n) by
      simp [Prod.smul_mk]]
  simp only [map_smul,smul_eq_mul]
  ring

theorem meanValue_theorem : meanValue := by
  intro n l L D H m hl hL hD hH hm
  obtain ⟨C,hC,h⟩ := unweighted n l L D hl hL hD
  refine ⟨Real.exp H * C * m⁻¹, by positivity, ?_⟩
  intro r c ρ u hr hρ hs z hz
  obtain ⟨hc,hu,A,B,d,a,hd,ha,haH,hcoef,hraw⟩ := hs
  have hsub := damp hcoef hraw
  let w : Scalar n := fun y => Real.exp (-(a * (y.1 - c.1 + r^2))) * u y
  have hc' : ContinuousOn w (cylinder r c) :=
    ContinuousOn.mul (by fun_prop) hc
  have hu' : ∀ y ∈ cylinder r c, 0 ≤ w y :=
    fun y hy => mul_nonneg (Real.exp_pos _).le (hu y hy)
  by_cases hf : weightedMass r c ρ u = ⊤
  · rw [hf, ENNReal.mul_top (by positivity)]
    exact le_top
  let F := (weightedMass r c ρ u).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hw : (∫⁻ y, ENNReal.ofReal (w y) ∂measureOn (Q r c)) ≤ ENNReal.ofReal (m⁻¹*F) := by
    unfold F
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf]
    unfold weightedMass
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (openQ r c).measurableSet] with y hy
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hy' := hu y (inside hr le_rfl hy)
    unfold w
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hy'
    apply le_trans _ ((le_inv_mul_iff₀ hm).mpr (by simpa using hρ y hy) : (1:ℝ) ≤ _)
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg ha (by linarith [hy.1.1]))
  have hh := h hr hd (by positivity) hc' hu' hsub hw z hz
  have hz' : z ∈ cylinder r c :=
    ⟨⟨by nlinarith [hz.1.1],hz.1.2⟩,Metric.ball_subset_ball (by linarith : r/2 ≤ r) hz.2⟩
  rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    u z ≤ Real.exp H * w z := by
      unfold w
      rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (hu z hz') (Real.one_le_exp_iff.mpr (by
        nlinarith [hz'.1.2]))
    _ ≤ Real.exp H * _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := by unfold F; ring

abbrev rep (M : Manifold) (w : Scalar M.dim) : Fn M ℝ :=
  fun p => w (p.2, WithLp.toLp 2 p.1)

lemma window_estimates {M : Manifold} {w : ℕ → Scalar M.dim} (hw : windows M w)
    (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      controlled (M := M) (Metric.ball 0 (1/2)) (Icc (-1/4) 0) (k+2) (1/2) B
        (rep M (w i)) := by
  obtain ⟨l,L,D,H,m,R,P,hl,hL,hD,hH,hm,hP,he,hx,hR,hk⟩ := hw
  obtain ⟨C,hC,hh⟩ := meanValue_theorem M.dim l L D H m hl hL hD hH hm
  obtain ⟨J,hJ,hj⟩ := hk k
  obtain ⟨G,hG,hg⟩ := higher_theorem M k l L J (1/2) (1/2) hl hL hJ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr : 0 < R := by linarith
  let S := C / R^(M.dim+2) * (R^2*P)
  have hs : 0 ≤ S := by unfold S; positivity
  refine ⟨G*S,by positivity,?_⟩
  filter_upwards [he,hj] with i hi hji
  obtain ⟨hsub,ρ,hρ,hmeas,hint⟩ := hi
  have hmass : weightedMass R 0 ρ (w i) ≤ ENNReal.ofReal (R^2*P) := by
    unfold weightedMass measureOn Q
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub]
    unfold measureOn Q at hmeas
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub] at hmeas
    rw [← Measure.prod_restrict] at hmeas
    rw [← Measure.prod_restrict, lintegral_prod _ hmeas.ennreal_ofReal]
    apply le_trans (b := ∫⁻ _t in Ioo (-(R^2)) (0 : ℝ), ENNReal.ofReal P)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hint t ht
    rw [setLIntegral_const, Real.volume_Ioo,zero_sub,neg_neg,mul_comm,
      ENNReal.ofReal_mul (sq_nonneg R)]
  obtain ⟨_,ha,hv,hn,_⟩ := hji
  have hc : classical M k l L J (1/2) S (rep M (w i)) := by
    refine ⟨ha,hv,hn,?_⟩
    apply iSup_le
    intro p
    apply iSup_le
    intro hp
    have hz : (p.2, WithLp.toLp 2 p.1) ∈ cylinder (R/2) (0 : Point M.dim) := by
      simp only [cylinder,mem_prod,mem_Ioc,Prod.fst_zero,Prod.snd_zero,zero_sub,
        Metric.mem_ball,dist_zero_right]
      exact ⟨⟨by nlinarith [show -1 ≤ p.2 from hp.2.1],hp.2.2⟩,
        hx p.1 (by simpa using hp.1)⟩
    rw [rep,Real.norm_eq_abs,abs_of_nonneg (hsub.2.1 _
      (show (p.2, WithLp.toLp 2 p.1) ∈ cylinder R (0 : Point M.dim) from
        ⟨⟨by nlinarith [hz.1.1], hz.1.2⟩,Metric.ball_subset_ball (by linarith : R/2 ≤ R) hz.2⟩))]
    apply (hh R 0 ρ _ hr hρ hsub _ hz).trans
    unfold S
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hmass _
  norm_num at hg
  simpa only [neg_div] using hg S hs _ hc

open scoped Topology ContDiff
section Limits
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}

lemma limit_derivative (hs : Convex ℝ s) {f : ℕ → E → F} {v : E → F}
    {g : ℕ → E → E →L[ℝ] F} {w : E → E →L[ℝ] F}
    (hf : ∀ᶠ i in atTop, ∀ x ∈ s, HasFDerivWithinAt (f i) (g i x) s x)
    (hv : ∀ x ∈ s, Tendsto (fun i => f i x) atTop (𝓝 (v x)))
    (hw : TendstoUniformlyOn g w atTop s) (hc : ContinuousOn w s)
    {x : E} (hx : x ∈ s) : HasFDerivWithinAt v (w x) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)]
    with y hy hy'
  apply le_of_tendsto (((hv y hy).sub (hv x hx)).sub
    (tendsto_const_nhds (x := w x (y-x)))).norm
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.mp hw (ε/2) (by positivity)] with i hi hu
  apply (hs.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := g i) (fun z hz => (hi z hz.1).mono inter_subset_left) _
    ⟨hx,Metric.mem_ball_self hδ⟩ ⟨hy,hy'⟩
  intro z hz
  rw [← dist_eq_norm]
  exact (dist_triangle _ (w z) _).trans (by linarith [dist_comm (g i z) (w z), hu z hz.1, h hz.1 hz.2])

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma post_iso {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℕ → E → F} {v : E → F} (h : TendstoUniformlyOn f v atTop s)
    (e : F ≃ₗᵢ[ℝ] G) : TendstoUniformlyOn (fun i x => e (f i x)) (fun x => e (v x)) atTop s := by
  simpa only [Metric.tendstoUniformlyOn_iff,e.isometry.dist_eq] using h

lemma limit_iso {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hs : Convex ℝ s) {f : ℕ → E → F} {v : E → F}
    {g : ℕ → E → G} {w : E → G} (e : G ≃ₗᵢ[ℝ] (E →L[ℝ] F))
    (hv : TendstoUniformlyOn f v atTop s)
    (hw : TendstoUniformlyOn g w atTop s) (hc : ContinuousOn w s)
    (hf : ∀ᶠ i in atTop, ∀ x ∈ s, HasFDerivWithinAt (f i) (e (g i x)) s x)
    {x : E} (hx : x ∈ s) : HasFDerivWithinAt v (e (w x)) s x :=
  limit_derivative hs hf (fun _ hy => hv.tendsto_at hy) (post_iso hw e)
    (e.continuous.comp_continuousOn hc) hx

set_option maxHeartbeats 250000 in
lemma limit_jets (hs : Convex ℝ s) (hd : UniqueDiffOn ℝ s)
    {f : ℕ → E → F} {v : E → F}
    (hf : ∀ k : ℕ, ∀ᶠ i in atTop, ContDiffOn ℝ k (f i) s)
    (hv : ∀ x ∈ s, Tendsto (fun i => f i x) atTop (𝓝 (v x)))
    (g : ∀ k : ℕ, E → E [×k]→L[ℝ] F)
    (hg : ∀ k, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (f i) s) (g k) atTop s) :
    (∀ k : ℕ, ContDiffOn ℝ k v s) ∧
      ∀ k, EqOn (g k) (iteratedFDerivWithin ℝ k v s) s := by
  have hc (k : ℕ) : ContinuousOn (g k) s := by
    apply (hg k).continuousOn
    exact ((hf k).mono fun i hi => (contDiffOn_nat_iff_continuousOn_differentiableOn hd).mp hi
      |>.1 k le_rfl).frequently
  let e (k : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F
  have der (k : ℕ) (h : EqOn (g k) (iteratedFDerivWithin ℝ k v s) s)
      (x : E) (hx : x ∈ s) : HasFDerivWithinAt (iteratedFDerivWithin ℝ k v s)
        (e k (g (k+1) x)) s x := by
    refine limit_iso hs (e k) ((hg k).congr_right h) (hg (k+1)) (hc (k+1)) ?_ hx
    filter_upwards [hf (k+1)] with i hi
    intro y hy
    have hdi := ((contDiffOn_nat_iff_continuousOn_differentiableOn hd).mp hi).2 k
      (Nat.lt_succ_self _) y hy
    simpa only [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply, e,
      LinearIsometryEquiv.apply_symm_apply] using hdi.hasFDerivWithinAt
  have heq (k : ℕ) : EqOn (g k) (iteratedFDerivWithin ℝ k v s) s := by
    induction k with
    | zero =>
      intro x hx
      apply tendsto_nhds_unique ((hg 0).tendsto_at hx)
      simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp
        (hv x hx)
    | succ k ih =>
      intro x hx
      rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
        (der k ih x hx).fderivWithin (hd x hx)]
      exact ((e k).symm_apply_apply _).symm
  refine ⟨fun k => (contDiffOn_nat_iff_continuousOn_differentiableOn hd).mpr
    ⟨fun m _ => (hc m).congr (heq m).symm, fun m _ x hx => ?_⟩,heq⟩
  exact (der m (heq m) x hx).differentiableWithinAt
end Limits

section Extraction
variable {ι Y : Type} [Countable ι] [MetricSpace Y] {s : Set Y}
  {V : ι → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, ProperSpace (V j)]

def eventualModulus {Z : Type} [MetricSpace Z] (f : ℕ → Y → Z) (s : Set Y) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f i x) (f i y) < ε

lemma extract (hs : IsCompact (closure s)) (f : ∀ j, ℕ → Y → V j)
    (hb : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ x ∈ s, ‖f j i x‖ ≤ B)
    (he : ∀ j, eventualModulus (f j) s) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, ∃ g : Y → V j,
      TendstoUniformlyOn (fun i => f j (σ i)) g atTop s := by
  classical
  choose B hB hb' using hb
  have nets (k : ℕ) := exists_finite_cover_balls_of_isCompact_closure hs
    (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)
  choose t ht htfin htcover using nets
  let (k : ℕ) : Fintype (t k) := (htfin k).fintype
  let W (j : ι) := ↥(Metric.closedBall (0 : V j) (B j))
  let (j : ι) : CompactSpace (W j) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a : ℕ → ∀ j, ∀ k : ℕ, t k → W j := fun i j k x =>
    if h : ‖f j i x‖ ≤ B j then ⟨f j i x, by simpa using h⟩ else
      ⟨0,Metric.mem_closedBall_self (hB j)⟩
  obtain ⟨b,σ,hσ,h⟩ := CompactSpace.tendsto_subseq a
  refine ⟨σ,hσ,fun j => ?_⟩
  have hp (k : ℕ) (x : t k) :
      Tendsto (fun i => f j (σ i) x) atTop (𝓝 (b j k x).val) := by
    have h' := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h j) k) x
    apply (continuous_subtype_val.continuousAt.tendsto.comp h').congr'
    filter_upwards [hσ.tendsto_atTop.eventually (hb' j)] with i hi
    simp [a, hi x (ht k x.property)]
  have hu : UniformCauchySeqOn (fun i => f j (σ i)) atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := he j (ε/4) (by positivity)
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
    have hnear : ∀ᶠ i in atTop, ∀ x : t k,
        dist (f j (σ i) x) (b j k x).val < ε/4 :=
      eventually_all.mpr fun x => Metric.tendsto_nhds.mp (hp k x) _ (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((hσ.tendsto_atTop.eventually hd).and hnear)
    refine ⟨N,?_⟩
    intro m hm n hn y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (htcover k hy)
    have hxy' := lt_trans (Metric.mem_ball.mp hxy) hk
    let z : t k := ⟨x,hx⟩
    have close (i : ℕ) (hi : N ≤ i) : dist (f j (σ i) y) (b j k z).val < ε/2 :=
      (dist_triangle _ (f j (σ i) x) _).trans_lt (by
        have h₁ := (hN i hi).1 y hy x (ht k hx) hxy'
        have h₂ := (hN i hi).2 z
        change dist (f j (σ i) x) _ < _ at h₂
        linarith)
    exact (dist_triangle_right _ _ (b j k z).val).trans_lt (by linarith [close m hm,close n hn])
  exact ⟨fun x => limUnder atTop (fun i => f j (σ i) x),
    hu.tendstoUniformlyOn_of_tendsto (fun _ hx => (hu.cauchySeq hx).tendsto_limUnder)⟩
end Extraction

abbrev disk (M : Manifold) := Metric.ball (0 : X M) (1/2)
abbrev slab := Icc (-1/4 : ℝ) 0
abbrev region (M : Manifold) := disk M ×ˢ slab
abbrev jet (M : Manifold) (a b : ℕ) (v : Fn M ℝ) :=
  mixed (M := M) (disk M) slab a b v

section Modulus
variable {M : Manifold} {v : Fn M ℝ} {B : ℝ}
  {p q : X M × ℝ}

lemma low_increment {a : ℕ} (ha : a ≤ 1) (hB : 0 ≤ B)
    (hv : controlled (M := M) (disk M) slab 2 (1/2) B v)
    (hp : p ∈ region M) (hq : q ∈ region M) :
    dist (jet M a 0 v p) (jet M a 0 v q) ≤
      B * dist p q + B * dist p q + B * dist p q ^ ((1+(1/2:ℝ))/2) := by
  let f := fun x => iteratedFDerivWithin ℝ 0 (fun t => v (x,t)) slab p.2
  have hreg : ContDiffOn ℝ 2 f (disk M) := (hv.1 0 (by decide)).2.1 p.2 hp.2
  have hd := hreg.differentiableOn_iteratedFDerivWithin
    (m := a) (by norm_cast; omega) Metric.isOpen_ball.uniqueDiffOn
  have hbound (x) (hx : x ∈ disk M) :
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ a f (disk M)) (disk M) x‖ ≤ B := by
    have h := jet_sup (i := a+1) (j := 0) (by omega) hB hv.2 (p := (x,p.2)) ⟨hx,hp.2⟩
    unfold mixed at h
    rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.norm_map] at h
    exact h
  have hspace : dist (jet M a 0 v p) (jet M a 0 v (q.1,p.2)) ≤ B * dist p q := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (show dist p.1 q.1 ≤ dist p q by rw [Prod.dist_eq]; exact le_max_left _ _) hB)
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_ball (0 : X M) (1/2)).norm_image_sub_le_of_norm_fderivWithin_le
      hd hbound hq.1 hp.1
  have ht : |p.2 - q.2| ≤ dist p q := by simpa [Real.dist_eq] using (show dist p.2 q.2 ≤ dist p q by rw [Prod.dist_eq]; exact le_max_right _ _)
  apply (dist_triangle _ (jet M a 0 v (q.1,p.2)) _).trans
  rw [add_assoc]
  apply add_le_add hspace
  rw [dist_eq_norm]
  interval_cases a
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left ht hB)
    simpa only [jet,mixed,iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map] using
      time_increment (by norm_num) hB hv hp.2 hq.2 hq.1
  · apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht
      (by norm_num : (0:ℝ) ≤ (1+1/2)/2)) hB)
    by_cases he : p.2 = q.2
    · rw [he,Prod.mk.eta,sub_self,norm_zero]; positivity
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr he)) _)).mp
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    have htime : timeSemi M (disk M) slab (1/2) (jet M 1 0 v) ≤ ENNReal.ofReal B :=
      le_add_self.trans ((jet_summand (i := 1) (j := 0) (by decide : 1+2*0 ≤ 2)).trans hv.2)
    refine le_trans ?_ htime
    exact (le_iSup_of_le q.1 (le_iSup_of_le hq.1 (le_iSup_of_le p.2
      (le_iSup_of_le hp.2 (le_iSup_of_le q.2 (le_iSup_of_le hq.2
        (le_iSup_of_le he le_rfl)))))))

lemma jet_modulus {w : ℕ → Scalar M.dim} (hw : windows M w) (a b : ℕ) :
    eventualModulus (fun i => jet M a b (rep M (w i))) (region M) := by
  intro ε hε
  obtain ⟨B,hB,h⟩ := window_estimates hw (a+2*b-2)
  let φ := fun d : ℝ => B*d + B*d + B*d^((1+(1/2:ℝ))/2) + B*(d+Real.sqrt d)^(1/2:ℝ)
  have hφ : Continuous φ := by unfold φ; fun_prop (disch := norm_num)
  have hzero : φ 0 = 0 := by norm_num [φ,Real.zero_rpow]
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := 0)) ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with i hi
  intro x hx y hy hxy
  apply lt_of_le_of_lt (b := φ (dist x y))
  · unfold φ
    by_cases hk : 2 ≤ a + 2*b
    · rw [Nat.sub_add_cancel hk] at hi
      apply le_add_of_nonneg_of_le (by positivity)
      have hu := jet_summand (i := a) (j := b) le_rfl |>.trans hi.2
      simp only [ite_true] at hu
      have hb := (top_on hB (le_self_add.trans hu)).diff x hx y hy
      rw [dist_eq_norm]
      apply hb.trans
      have htime : |x.2 - y.2| ≤ dist x y := by
        simpa [Real.dist_eq] using (show dist x.2 y.2 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (distance_nonneg _ _)
        (add_le_add (show dist x.1 y.1 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_left _ _) (Real.sqrt_le_sqrt htime)) (by norm_num)) hB
    · have hb : b = 0 := by omega
      subst b
      rw [show a+2*0-2 = 0 by omega] at hi
      exact le_add_of_le_of_nonneg (low_increment (by omega) hB hi hx hy) (by positivity)
  · have hh := hd (x := dist x y) (by simpa [Real.dist_eq] using hxy)
    rw [hzero,Real.dist_eq,sub_zero] at hh
    exact lt_of_le_of_lt (le_abs_self _) hh
end Modulus

abbrev JetSpace (M : Manifold) (a b : ℕ) := X M [×a]→L[ℝ] ℝ [×b]→L[ℝ] ℝ

lemma jet_limit {M : Manifold} (f : ℕ → Fn M ℝ)
    (hf : ∀ k : ℕ, ∀ᶠ i in atTop, Regular (M := M) (disk M) slab (k+2) (f i))
    (g : ∀ a b, Fn M (JetSpace M a b))
    (hg : ∀ a b, TendstoUniformlyOn (fun i => jet M a b (f i)) (g a b) atTop (region M)) :
    ∃ v : Fn M ℝ, (∀ k, Regular (M := M) (disk M) slab k v) ∧
      ∀ a b, TendstoUniformlyOn (fun i => jet M a b (f i)) (jet M a b v) atTop (region M) := by
  let w (b : ℕ) (p : X M × ℝ) :=
    continuousMultilinearCurryFin0 ℝ (X M) (ℝ [×b]→L[ℝ] ℝ) (g 0 b p)
  let v (p : X M × ℝ) := continuousMultilinearCurryFin0 ℝ ℝ ℝ (w 0 p)
  have ht (x : X M) (hx : x ∈ disk M) (b : ℕ) :
      TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ b (fun t => f i (x,t)) slab)
        (fun t => w b (x,t)) atTop slab := by
    have h := ((hg 0 b).comp (fun t => (x,t))).mono (show slab ⊆ _ from
      fun _ hy => ⟨hx,hy⟩)
    apply (post_iso h (continuousMultilinearCurryFin0 ℝ (X M) (ℝ [×b]→L[ℝ] ℝ))).congr
    exact Eventually.of_forall fun i t _ => by
      simp only [Function.comp_apply,jet,mixed,iteratedFDerivWithin_zero_eq_comp,
        LinearIsometryEquiv.apply_symm_apply]
  have htlim (x : X M) (hx : x ∈ disk M) :=
    limit_jets (s := slab) (f := fun i t => f i (x,t)) (v := fun t => v (x,t))
      (convex_Icc _ _) (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)/4 < 0))
      (fun k => (hf (2*k)).mono fun i hi => (hi k (by omega)).1 x hx)
      (fun t hy => by
        have h := (post_iso (ht x hx 0) (continuousMultilinearCurryFin0 ℝ ℝ ℝ)).tendsto_at hy
        simpa only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply] using h)
      (fun b t => w b (x,t)) (ht x hx)
  have hslim (b : ℕ) (t : ℝ) (ht' : t ∈ slab) :=
    limit_jets (s := disk M)
      (f := fun i x => iteratedFDerivWithin ℝ b (fun u => f i (x,u)) slab t)
      (v := fun x => iteratedFDerivWithin ℝ b (fun u => v (x,u)) slab t)
      (convex_ball _ _) Metric.isOpen_ball.uniqueDiffOn
      (fun k => (hf (k+2*b)).mono fun i hi => by
        have h := (hi b (by omega)).2.1 t ht'
        exact h.of_le (by norm_cast; omega))
      (fun x hx => ((ht x hx b).congr_right ((htlim x hx).2 b)).tendsto_at ht')
      (fun a x => g a b (x,t))
      (fun a => ((hg a b).comp (fun x => (x,t))).mono (fun _ hx => ⟨hx,ht'⟩))
  have hconv (a b : ℕ) : TendstoUniformlyOn (fun i => jet M a b (f i)) (jet M a b v)
      atTop (region M) :=
    (hg a b).congr_right fun p hp => (hslim b p.2 hp.2).2 a hp.1
  refine ⟨v,?_,hconv⟩
  intro k b hb
  refine ⟨fun x hx => (htlim x hx).1 b, fun t h => (hslim b t h).1 _, ?_⟩
  intro a ha
  exact (hconv a b).continuousOn ((hf k).mono fun i hi =>
    (hi b (by omega)).2.2 a (by omega)).frequently

lemma finite_jet (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (k : ℕ) : FiniteDimensional ℝ (E [×k]→L[ℝ] F) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F).symm.toLinearEquiv.finiteDimensional

theorem compactness_theorem : compactness := by
  intro M u hu
  let F := fun (j : ℕ × ℕ × ℕ) (i : ℕ) =>
    jet M j.2.1 j.2.2 (rep M (u j.1 i))
  have hc : IsCompact (closure (region M)) := by
    unfold region disk slab
    rw [closure_prod_eq,isClosed_Icc.closure_eq]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall |>.prod isCompact_Icc
  have hb (j : ℕ × ℕ × ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ i in atTop, ∀ x ∈ region M, ‖F j i x‖ ≤ B := by
    obtain ⟨B,hB,h⟩ := window_estimates (hu j.1) (j.2.1+2*j.2.2)
    exact ⟨B,hB,h.mono fun i hi x hx => jet_sup (i := j.2.1) (j := j.2.2)
      (by omega) hB hi.2 hx⟩
  let (j : ℕ × ℕ × ℕ) : ProperSpace (JetSpace M j.2.1 j.2.2) := by
    let _ := finite_jet ℝ ℝ j.2.2
    let _ := finite_jet (X M) (ℝ [×j.2.2]→L[ℝ] ℝ) j.2.1
    exact FiniteDimensional.proper ℝ (JetSpace M j.2.1 j.2.2)
  obtain ⟨σ,hσ,hg⟩ := extract (V := fun j : ℕ × ℕ × ℕ => JetSpace M j.2.1 j.2.2)
    hc F hb (fun j => jet_modulus (hu j.1) _ _)
  choose g hg' using hg
  have h (j : ℕ) := jet_limit (M := M) (fun i => rep M (u j (σ i)))
    (fun k => by
      obtain ⟨_,_,hk⟩ := window_estimates (hu j) k
      exact hσ.tendsto_atTop.eventually (hk.mono fun i hi => hi.1))
    (fun a b => g (j,a,b)) (fun a b => hg' (j,a,b))
  choose v hv using h
  exact ⟨σ,v,hσ,hv⟩


section LocalEquation
open Geometry
variable {U : Set (Point n)} {w φ : Scalar n}
lemma test_products (ho : IsOpen U) (hw : ContDiffOn ℝ 1 w U)
    (hp : WeakCylinders.Test U φ) (v : Point n) :
    Integrable (fun z => fderiv ℝ w z v * φ z) (measureOn U) ∧
    Integrable (fun z => w z * fderiv ℝ φ z v) (measureOn U) ∧
    (∫ z, fderiv ℝ w z v * φ z ∂measureOn U) =
    -(∫ z, w z * fderiv ℝ φ z v ∂measureOn U) := by
  have hd : Function.support (fun z => fderiv ℝ φ z v) ⊆ tsupport φ := by
    intro z hz
    apply tsupport_fderiv_subset ℝ
    apply subset_tsupport
    show fderiv ℝ φ z ≠ 0
    intro he
    exact hz (by simp [he])
  have h₁ : Function.support (fun z => fderiv ℝ w z v * φ z) ⊆ tsupport φ :=
    fun _ h => subset_tsupport _ (right_ne_zero_of_mul h)
  have h₂ : Function.support (fun z => w z * fderiv ℝ φ z v) ⊆ tsupport φ :=
    fun _ h => hd (right_ne_zero_of_mul h)
  have h₃ : Function.support (fun z => w z * φ z) ⊆ tsupport φ :=
    fun _ h => subset_tsupport _ (right_ne_zero_of_mul h)
  have hc := hw.continuousOn.mono hp.2.2
  have hf := (hw.continuousOn_fderiv_of_isOpen ho le_rfl).mono hp.2.2
  have hφ := (hp.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hA : Integrable (fun z => fderiv ℝ w z v * φ z) (volume : Measure (Point n)) :=
    (integrableOn_iff_integrable_of_support_subset h₁).mp
      (((hf.clm_apply continuousOn_const).mul hp.1.continuous.continuousOn).integrableOn_compact hp.2.1)
  have hB : Integrable (fun z => w z * fderiv ℝ φ z v) (volume : Measure (Point n)) :=
    (integrableOn_iff_integrable_of_support_subset h₂).mp
      ((hc.mul hφ.continuousOn).integrableOn_compact hp.2.1)
  refine ⟨hA.restrict, hB.restrict, ?_⟩
  unfold measureOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => w z * fderiv ℝ φ z v)
      (fun z hz => not_ne_iff.mp fun hn => hz (hp.2.2 (h₂ hn))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => fderiv ℝ w z v * φ z)
      (fun z hz => not_ne_iff.mp fun hn => hz (hp.2.2 (h₁ hn)))]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable, neg_neg]
  · exact hA
  · exact hB
  · exact (integrableOn_iff_integrable_of_support_subset h₃).mp
      ((hc.mul hp.1.continuous.continuousOn).integrableOn_compact hp.2.1)
  · exact fun z hz => (hw.differentiableOn (by simp) z (hp.2.2 hz)).differentiableAt
      (ho.mem_nhds (hp.2.2 hz))
  · exact fun z _ => hp.1.differentiable (by simp) z

lemma compact_mem {E : Type} [NormedAddCommGroup E] {f : Point n → E}
    {K : Set (Point n)} (hk : IsCompact K) (hf : ContinuousOn f K) :
    MemLp f 2 (measureOn K) := by
  exact (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable hk.measurableSet)).mpr
    ((hf.norm.pow 2).integrableOn_compact hk)

lemma local_energy (ho : IsOpen U) (hw : ContDiffOn ℝ 1 w U)
    {g : WeakCylinders.Field n} (hg : ContinuousOn g U)
    (hgrad : ∀ z ∈ U, ∀ v, ⟪g z, v⟫_ℝ = fderiv ℝ w z (0,v)) :
    LocalEnergy U w g := by
  refine ⟨hw.continuousOn.aestronglyMeasurable ho.measurableSet,
    hg.aestronglyMeasurable ho.measurableSet, ?_, ?_⟩
  · intro K hs hk
    rw [energyNorm, ENNReal.rpow_lt_top_iff_of_pos (by norm_num), ENNReal.add_lt_top,
      ENNReal.pow_lt_top_iff, ENNReal.pow_lt_top_iff]
    exact ⟨.inl (compact_mem hk (hw.continuousOn.mono hs)),
      .inl (compact_mem hk (hg.mono hs))⟩
  · intro ψ hp v
    rw [← (test_products ho hw hp (0,v)).2.2]
    exact setIntegral_congr_fun ho.measurableSet fun z hz => by rw [hgrad z hz]


def productRate (w φ : Scalar n) (v : Point n) : Scalar n :=
  fun z => fderiv ℝ w z v * φ z + w z * fderiv ℝ φ z v

lemma productRate_zero (ho : IsOpen U) (hw : ContDiffOn ℝ 1 w U)
    (hp : WeakCylinders.Test U φ) (v : Point n) :
    Integrable (productRate w φ v) (measureOn U) ∧
    (∫ z, productRate w φ v z ∂measureOn U) = 0 := by
  obtain ⟨ha,hb,he⟩ := test_products ho hw hp v
  refine ⟨ha.add hb, ?_⟩
  unfold productRate
  rw [integral_add ha hb, he, neg_add_cancel]

lemma weak_residual (ho : IsOpen U) (hw : ContDiffOn ℝ 1 w U)
    {A : Diffusion n} {B g : WeakCylinders.Field n} {a : ℝ}
    (e : Fin n → Space n) (P : Fin n → Scalar n)
    (hP : ∀ i, ContDiffOn ℝ 1 (P i) U)
    (hsum : ∀ z ∈ U, ∀ L : Point n →L[ℝ] ℝ,
      L (0,A z (g z)) = ∑ i, P i z * L (0,e i))
    (he : ∀ z ∈ U, fderiv ℝ w z (1,0) ≤
      (∑ i, fderiv ℝ (P i) z (0,e i)) + (⟪B z, g z⟫_ℝ + a * w z))
    (hp : WeakCylinders.Test U φ) (hn : ∀ z, 0 ≤ φ z) :
    residual U A B (fun z => a * w z) w g φ ≤ 0 := by
  let F := fun i => productRate (P i) φ (0,e i)
  let T := productRate w φ (1,0)
  have hF (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) (measureOn U) :=
    (productRate_zero ho (hP i) hp _).1
  obtain ⟨ht,ht0⟩ := productRate_zero ho hw hp (1,0)
  have hz : (∫ z, (∑ i, F i z) - T z ∂measureOn U) = 0 := by
    rw [integral_sub (integrable_finsetSum _ hF) ht, integral_finsetSum _ hF, ht0,
      Finset.sum_eq_zero (fun i _ => (productRate_zero ho (hP i) hp _).2), sub_zero]
  unfold WeakCylinders.residual
  by_cases hi : Integrable (fun z => -w z * fderiv ℝ φ z (1,0) +
      fderiv ℝ φ z (0,A z (g z)) - (⟪B z, g z⟫_ℝ + a * w z) * φ z) (measureOn U)
  · refine le_trans (integral_mono_ae hi ((integrable_finsetSum _ hF).sub ht) ?_) hz.le
    filter_upwards [ae_restrict_mem ho.measurableSet] with z h
    simp only [Pi.sub_apply, F, productRate, hsum z h, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right (he z h) (hn z)]
  · rw [integral_undef hi]
section Pullback
open scoped _root_.Manifold
open Geometry
variable {N : Manifold} {G : ℝ → RiemannianMetric N} {I : Set ℝ}
  {f : ℝ → N → ℝ} {F : Space n → N} {b r : ℝ} {c : Point n}

def spaceGradient (w : Scalar n) : WeakCylinders.Field n := fun z =>
  (InnerProductSpace.toDual ℝ (Space n)).symm
    ((fderiv ℝ w z).comp (ContinuousLinearMap.inr ℝ ℝ (Space n)))

lemma gradient_pair (w : Scalar n) (z : Point n) (v : Space n) :
    ⟪spaceGradient w z, v⟫_ℝ = fderiv ℝ w z (0,v) := by
  unfold spaceGradient
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma energy_of_smooth {U : Set (Point n)} (ho : IsOpen U)
    (w : Scalar n) (hw : ContDiffOn ℝ 1 w U) : LocalEnergy U w (spaceGradient w) := by
  apply local_energy ho hw _ (fun z _ => gradient_pair w z)
  exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp_continuousOn
    ((hw.continuousOn_fderiv_of_isOpen ho le_rfl).clm_comp continuousOn_const)

lemma smooth_pull (hu : RicciFlow.ConjugateHeat G I f)
    (ht : MapsTo (fun s => b-s) (Ioc (c.1-r^2) c.1) I)
    (hF : ContMDiffOn 𝓘(ℝ, Space n) N.model ∞ F (Metric.ball c.2 r)) :
    ContDiffOn ℝ ∞ (fun z : Point n => f (b-z.1) (F z.2)) (cylinder r c) := by
  have h₁ : ContDiffOn ℝ ∞ (fun z : Point n => b-z.1) (cylinder r c) :=
    contDiffOn_const.sub contDiffOn_fst
  have h₂ : ContMDiffOn 𝓘(ℝ, Point n) N.model ∞ (fun z => F z.2) (cylinder r c) :=
    hF.comp contDiffOn_snd.contMDiffOn (fun _ hz => hz.2)
  exact (hu.1.comp (h₁.contMDiffOn.prodMk h₂)
    (fun _ hz => ⟨ht hz.1, mem_univ _⟩)).contDiffOn

lemma pull_rate (hu : RicciFlow.ConjugateHeat G I f)
    (ht : MapsTo (fun s => b-s) (Ioc (c.1-r^2) c.1) I)
    (hF : ContMDiffOn 𝓘(ℝ, Space n) N.model ∞ F (Metric.ball c.2 r))
    {z : Point n} (hz : z ∈ Q r c) :
    fderiv ℝ (fun y : Point n => f (b-y.1) (F y.2)) z (1,0) =
      laplacian (G (b-z.1)) (f (b-z.1)) (F z.2) -
        scalar (G (b-z.1)) (F z.2) * f (b-z.1) (F z.2) := by
  have hd := ((smooth_pull hu ht hF).differentiableOn (by simp) z
    ⟨⟨hz.1.1,hz.1.2.le⟩,hz.2⟩).differentiableAt
      (mem_of_superset ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hz)
        (Set.prod_mono Ioo_subset_Ioc_self (Subset.refl _)))
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  have h₂ := (hu.2 _ (ht ⟨hz.1.1,hz.1.2.le⟩) (F z.2)).comp z.1
    (((hasDerivAt_id' z.1).const_sub b).hasDerivWithinAt) ht
  have h₃ := h₂.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds hz.1) Ioo_subset_Ioc_self)
  exact (h₁.unique h₃).trans (by ring)
end Pullback
section
open Geometry
open scoped _root_.Manifold
variable {N : Manifold} {G : ℝ → RiemannianMetric N} {I : Set ℝ}
  {f : ℝ → N → ℝ} {F : Space n → N} {b r : ℝ} {c : Point n}

lemma subsolution_of_chart_laplacian (hu : RicciFlow.ConjugateHeat G I f)
    (ht : MapsTo (fun s => b-s) (Ioc (c.1-r^2) c.1) I)
    (hF : ContMDiffOn 𝓘(ℝ, Space n) N.model ∞ F (Metric.ball c.2 r))
    {l L D H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    {A : Diffusion n} {B : WeakCylinders.Field n}
    (hc : Coefficients (Q r c) l L (D/r) A B)
    (hn : ∀ z ∈ cylinder r c, 0 ≤ f (b-z.1) (F z.2))
    (hR : ∀ z ∈ Q r c, -scalar (G (b-z.1)) (F z.2) * r^2 ≤ H) :
    let w : Scalar n := fun z => f (b-z.1) (F z.2)
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let P := fun i z => ⟪A z (spaceGradient w z), e i⟫_ℝ
    (∀ i, ContDiffOn ℝ 1 (P i) (Q r c)) →
    (∀ z ∈ Q r c, laplacian (G (b-z.1)) (f (b-z.1)) (F z.2) =
      (∑ i, fderiv ℝ (P i) z (0,e i)) + ⟪B z, spaceGradient w z⟫_ℝ) →
    heatSubsolution r l L D H c w := by
  intro w e P hP hLap
  have ho : IsOpen (Q r c) := isOpen_Ioo.prod Metric.isOpen_ball
  have hs : Q r c ⊆ cylinder r c := Set.prod_mono Ioo_subset_Ioc_self (Subset.refl _)
  have hw : ContDiffOn ℝ 1 w (Q r c) := ((smooth_pull hu ht hF).mono hs).of_le (by simp)
  refine ⟨(smooth_pull hu ht hF).continuousOn, hn, A,B,D/r,H/r^2,
    by rw [mul_div_cancel₀ _ hr.ne'], by positivity,
    by rw [div_mul_cancel₀ _ (by positivity)],hc,spaceGradient w,energy_of_smooth ho w hw,?_⟩
  intro φ hp hφ
  refine weak_residual ho hw e P hP ?_ ?_ hp hφ
  · intro z _ T
    let S := T.comp (ContinuousLinearMap.inr ℝ ℝ (Space n))
    have h := congrArg S (e.sum_repr (A z (spaceGradient w z)))
    simp only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply] at h
    exact h.symm.trans (Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]; rfl)
  · intro z hz
    have h := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (sq_pos_of_pos hr)).mpr (hR z hz)) (hn z (hs hz))
    rw [show fderiv ℝ w z (1,0) = _ from pull_rate hu ht hF hz, hLap z hz]
    dsimp only [w] at *
    linarith
end

end LocalEquation

section MassTransport
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {N : Manifold} {g : RiemannianMetric N}

lemma chart_mass (V : RicciFlow.Volume g) (u : N → ℝ) (a : N)
    (hc : ContinuousOn (rho V.density a) (chart a).source) :
    (∫⁻ y in (chart a).target, ENNReal.ofReal (rho V.density a ((chart a).symm y)) *
      ENNReal.ofReal (u ((chart a).symm y))) ≤
      ∫⁻ x, ENNReal.ofReal (u x) ∂V.measure.μ := by
  have : BorelSpace N := ⟨rfl⟩
  have ht : MeasurableSet (chart a).target := by
    unfold chart
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage N.model.continuous_symm).measurableSet.inter
      N.model.isClosed_range.measurableSet
  let r := fun y => ENNReal.ofReal (rho V.density a ((chart a).symm y))
  let f := fun y => ENNReal.ofReal (u ((chart a).symm y))
  have hr : AEMeasurable r (volume.restrict (chart a).target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (hc.comp (continuousOn_extChartAt_symm a) (chart a).mapsTo_symm)).aemeasurable ht
  have hs := (isOpen_extChartAt_source (I := N.model) a).measurableSet
  have hm : AEMeasurable (chart a) (V.measure.μ.restrict (chart a).source) :=
    (continuousOn_extChartAt a).aemeasurable hs
  change (∫⁻ y in (chart a).target, (r * f) y) ≤ _
  rw [← lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← V.measure.formula a]
  refine (lintegral_map_le f hm).trans ?_
  refine le_trans (le_of_eq ?_) (lintegral_mono_set (subset_univ (chart a).source) (f := fun x =>
    ENNReal.ofReal (u x)) (μ := V.measure.μ) |>.trans (by simp))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  simp only [f, (chart a).left_inv hx]

lemma chart_mass_change (V : RicciFlow.Volume g) (u : N → ℝ) (a : N)
    (hc : ContinuousOn (rho V.density a) (chart a).source)
    {S : Set (X N)} (hs : MeasurableSet S) {F : X N → X N}
    {L : X N → X N →L[ℝ] X N} (hd : ∀ x ∈ S, HasFDerivWithinAt F (L x) S x)
    (hi : InjOn F S) (ht : MapsTo F S (chart a).target)
    (hu : (∫⁻ x, ENNReal.ofReal (u x) ∂V.measure.μ) ≤ 1) :
    (∫⁻ x in S, ENNReal.ofReal |(L x).det| *
      (ENNReal.ofReal (rho V.density a ((chart a).symm (F x))) *
        ENNReal.ofReal (u ((chart a).symm (F x))))) ≤ 1 := by
  let f := fun y => ENNReal.ofReal (rho V.density a ((chart a).symm y)) *
    ENNReal.ofReal (u ((chart a).symm y))
  rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hi f]
  exact (lintegral_mono_set ht.image_subset).trans ((chart_mass V u a hc).trans hu)
open Geometry
open scoped _root_.Manifold
def coordJac (g : RiemannianMetric N) (x : N) (L : X N →L[ℝ] X N) :=
  Real.sqrt (Matrix.of fun i j => g.g x (L (Pi.single i 1)) (L (Pi.single j 1))).det

lemma jac_factor (g : RiemannianMetric N) (x : N) (L : X N →L[ℝ] X N) :
    coordJac g x L = |L.det| * volumeDensity g x (Pi.basisFun ℝ (Fin N.dim)) := by
  let B : LinearMap.BilinForm ℝ (X N) := g.g x
  have h : gram g x (Pi.basisFun ℝ (Fin N.dim)) = LinearMap.BilinForm.toMatrix' B := by
    ext i j
    erw [gram, Matrix.of_apply,LinearMap.BilinForm.toMatrix'_apply,Pi.basisFun_apply,Pi.basisFun_apply]
    rfl
  have hL : (Matrix.of fun i j => g.g x (L (Pi.single i 1)) (L (Pi.single j 1))) = LinearMap.BilinForm.toMatrix' (B.comp L.toLinearMap L.toLinearMap) := by
    ext; rw [LinearMap.BilinForm.toMatrix'_apply]; rfl
  unfold coordJac volumeDensity
  rw [hL,h]
  rw [LinearMap.BilinForm.toMatrix'_comp, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix', show L.toLinearMap.det *
      (LinearMap.BilinForm.toMatrix' B).det * L.toLinearMap.det =
      L.toLinearMap.det ^ 2 * (LinearMap.BilinForm.toMatrix' B).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma chart_linear {x a : N} (hx : x ∈ (chart a).source) :
    (mfderiv N.model 𝓘(ℝ, X N) (chart a) x : X N →L[ℝ] X N) =
      tangentCoordChange N.model x a x := by
  have h : x ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace N.dim N.kind) a).source := by simpa [chart] using hx
  exact (TangentBundle.continuousLinearMapAt_trivializationAt (I := N.model) h).symm.trans
    (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core h)

lemma jac_rho (V : RicciFlow.Volume g) {x a : N} (hx : x ∈ (chart a).source)
    (L : X N →L[ℝ] X N) :
    coordJac g x L = |((tangentCoordChange N.model x a x).comp L).det| * rho V.density a x := by
  have hu : (tangentCoordChange N.model x a x).toLinearMap.det ≠ 0 := by
    rw [← chart_linear hx]
    obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt hx
    rw [← he]
    exact e.toLinearEquiv.isUnit_det'.ne_zero
  rw [jac_factor, rho, V.metric]
  change _ = |LinearMap.det ((tangentCoordChange N.model x a x).toLinearMap.comp L.toLinearMap)| * _
  rw [LinearMap.det_comp, abs_mul]
  change _ = |(tangentCoordChange N.model x a x).toLinearMap.det| * |L.det| * _
  field_simp

lemma rho_chart (V : RicciFlow.Volume g) {x a : N} (hx : x ∈ (chart a).source) :
    rho V.density a x =
      Real.sqrt (Matrix.of fun i j => g.g x (chartFrame a x i) (chartFrame a x j)).det := by
  let A := tangentCoordChange N.model x a x
  have hi : A.IsInvertible := by
    unfold A
    rw [← chart_linear hx]
    exact isInvertible_mfderiv_extChartAt hx
  have he : A.comp A.inverse = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext; intro v
    exact (hi.inverse_apply_eq.mp (rfl : A.inverse v = A.inverse v)).symm
  have hf (i) : chartFrame a x i = A.inverse (Pi.single i 1) := by
    unfold chartFrame Geometry.extend components
    rw [mfderiv_extChartAt_self]
    erw [chart_linear hx]
    simp [basis, A]
    rfl
  simp only [hf]
  change _ = coordJac g x A.inverse
  rw [jac_rho V hx]
  change _ = |(A.comp A.inverse).det| * _
  rw [he]
  change _ = |(LinearMap.id : X N →ₗ[ℝ] X N).det| * _
  simp

lemma rho_cont (V : RicciFlow.Volume g) (a : N) :
    ContinuousOn (rho V.density a) (chart a).source := by
  let H := fun x : N => Matrix.of fun i j => g.g x (chartFrame a x i) (chartFrame a x j)
  have h : ContinuousOn H (chart a).source := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (g.smooth _ (isOpen_extChartAt_source a) _ _
      (Transport.Native.extend_smooth a (basis a i))
      (Transport.Native.extend_smooth a (basis a j))).continuousOn
  exact (Real.continuous_sqrt.comp_continuousOn
    (continuous_id.matrix_det.comp_continuousOn h)).congr (fun x hx => rho_chart V hx)

def mapJac (g : RiemannianMetric N) (F : X N → N) (x : X N) :=
  coordJac g (F x) (mfderiv 𝓘(ℝ, X N) N.model F x)

lemma oneChart (V : RicciFlow.Volume g) (F : X N → N) (u : N → ℝ)
    (a : N) {S : Set (X N)} (hs : MeasurableSet S) (hi : InjOn F S)
    (hd : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ, X N) N.model F x)
    (ht : MapsTo F S (chart a).source) :
    (∫⁻ x in S, ENNReal.ofReal (mapJac g F x) * ENNReal.ofReal (u (F x))) ≤
      ∫⁻ x, ENNReal.ofReal (u x) ∂V.measure.μ := by
  let f := fun y => ENNReal.ofReal (rho V.density a ((chart a).symm y)) *
    ENNReal.ofReal (u ((chart a).symm y))
  let L := fun x => fderiv ℝ (chart a ∘ F) x
  have hchart (x) (hx : x ∈ S) : MDifferentiableAt N.model 𝓘(ℝ, X N) (chart a) (F x) :=
    mdifferentiableAt_extChartAt (by simpa [chart] using ht hx)
  have hL (x) (hx : x ∈ S) : HasFDerivWithinAt (chart a ∘ F) (L x) S x := by
    have h := (hchart x hx).comp x (hd x hx)
    exact (mdifferentiableAt_iff_differentiableAt.mp h).hasFDerivAt.hasFDerivWithinAt
  have hin := (chart a).injOn.comp hi ht
  have hm := (chart a).mapsTo.comp ht
  refine le_trans (b := ∫⁻ y in (chart a ∘ F) '' S, f y) ?_
    ((lintegral_mono_set hm.image_subset).trans (chart_mass V u a (rho_cont V a)))
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hL hin f]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  have he : L x = (tangentCoordChange N.model (F x) a (F x)).comp
      (mfderiv 𝓘(ℝ, X N) N.model F x : X N →L[ℝ] X N) := by
    rw [← chart_linear (ht hx)]
    have h := mfderiv_comp x (hchart x hx) (hd x hx)
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hp : 0 ≤ |(L x).det| := abs_nonneg _
  unfold mapJac
  erw [jac_rho V (ht hx), ← he, ENNReal.ofReal_mul hp, mul_assoc]
  simp only [
    f, Function.comp_apply, (chart a).left_inv (ht hx)]

lemma finite_mass (V : RicciFlow.Volume g) {F : X N → N}
    {D : Set (X N)} (ho : IsOpen D) (hi : InjOn F D)
    (hd : ∀ x ∈ D, MDifferentiableAt 𝓘(ℝ, X N) N.model F x)
    (t : Finset N) {S : Set (X N)} (hs : MeasurableSet S) (hsD : S ⊆ D)
    (hc : ∀ x ∈ S, ∃ a ∈ t, F x ∈ (chart a).source) (u : N → ℝ) :
    (∫⁻ x in S, ENNReal.ofReal (mapJac g F x) * ENNReal.ofReal (u (F x))) ≤
      ∫⁻ x, ENNReal.ofReal (u x) ∂V.measure.μ := by
  classical
  have : BorelSpace N := ⟨rfl⟩
  induction t using Finset.induction_on generalizing S u with
  | empty =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using hc x hx
    simp [he]
  | @insert a t _ ih =>
    let R := (chart a).source
    let B := D ∩ F ⁻¹' R
    have hr : IsOpen R := isOpen_extChartAt_source a
    have hF : ContinuousOn F D := fun x hx => (hd x hx).continuousAt.continuousWithinAt
    have hb : MeasurableSet B := (hF.isOpen_inter_preimage ho hr).measurableSet
    let v := fun x => ENNReal.ofReal (mapJac g F x) * ENNReal.ofReal (u (F x))
    have hcut (T : Set N) (ht : MeasurableSet T) :
        (∫⁻ x, ENNReal.ofReal (T.indicator u x) ∂V.measure.μ) =
        ∫⁻ x in T, ENNReal.ofReal (u x) ∂V.measure.μ := by
      rw [← lintegral_indicator ht]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ T <;> simp [hx]
    rw [← lintegral_add_compl v hb, Measure.restrict_restrict hb,
      Measure.restrict_restrict hb.compl, ← lintegral_add_compl _ hr.measurableSet]
    apply add_le_add
    · rw [← hcut R hr.measurableSet]
      refine le_trans (le_of_eq ?_) (oneChart V F (R.indicator u) a (hb.inter hs)
        (hi.mono (fun _ h => h.1.1)) (fun x h => hd x h.1.1) (fun x h => h.1.2))
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hb.inter hs)] with x hx
      rw [indicator_of_mem (show F x ∈ R from hx.1.2)]
    · rw [← hcut Rᶜ hr.measurableSet.compl]
      have hn (x) (hx : x ∈ Bᶜ ∩ S) : F x ∉ R := fun h => hx.1 ⟨hsD hx.2,h⟩
      have hcov (x) (hx : x ∈ Bᶜ ∩ S) : ∃ b ∈ t, F x ∈ (chart b).source := by
        obtain ⟨b,hb',hx'⟩ := hc x hx.2
        rcases Finset.mem_insert.mp hb' with rfl | h
        · exact (hn x hx hx').elim
        exact ⟨b,h,hx'⟩
      refine le_trans (le_of_eq ?_) (ih (hb.compl.inter hs) (fun x hx => hsD hx.2)
        hcov (Rᶜ.indicator u))
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hb.compl.inter hs)] with x hx
      rw [indicator_of_mem (show F x ∈ Rᶜ from hn x hx)]

lemma volume_mass (V : RicciFlow.Volume g) {F : X N → N} (u : N → ℝ)
    {D : Set (X N)} (ho : IsOpen D) (hi : InjOn F D)
    (hd : ∀ x ∈ D, MDifferentiableAt 𝓘(ℝ, X N) N.model F x)
    (hk : IsCompact (closure D)) (hF : ContinuousOn F (closure D)) :
    (∫⁻ x in D, ENNReal.ofReal (mapJac g F x) * ENNReal.ofReal (u (F x))) ≤
      ∫⁻ x, ENNReal.ofReal (u x) ∂V.measure.μ := by
  obtain ⟨t,ht⟩ := (hk.image_of_continuousOn hF).elim_finite_subcover
    (fun a : N => (chart a).source) (fun a => isOpen_extChartAt_source a)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩)
  refine finite_mass V ho hi hd t ho.measurableSet (Subset.refl _) ?_ u
  intro x hx
  simpa only [mem_iUnion, exists_prop] using ht (mem_image_of_mem F (subset_closure hx))

end MassTransport


section Reversal
open Geometry
variable {M : Manifold} {A : ℕ → Manifold} {p : M} {q : ∀ i, A i} {a b : ℝ}

lemma patch_time (W : Patch M a b) :
    MapsTo (fun s => W.t - W.scale^2*s) (Icc (-(W.radius^2)) 0) (Icc a b ∩ Iio b) := by
  intro s hs
  have h := mul_le_mul_of_nonneg_left hs.1 (sq_nonneg W.scale)
  have h' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg W.scale) hs.2
  have ht : W.t - W.scale^2*s < b := by linarith [W.away]
  exact ⟨⟨by linarith [W.start], ht.le⟩, ht⟩

lemma reversed_heat {G : ℝ → RiemannianMetric M} {I T : Set ℝ} {u : ℝ → M → ℝ}
    (hu : RicciFlow.ConjugateHeat G I u) (t r : ℝ)
    (ht : MapsTo (fun s => t - r^2*s) T I) {s : ℝ} (hs : s ∈ T) (x : M) :
    let y := t - r^2*s
    HasDerivWithinAt (fun z => u (t - r^2*z) x)
      (r^2 * (laplacian (G y) (u y) x - scalar (G y) x * u y x)) T s := by
  have hd : HasDerivWithinAt (fun z => t - r^2*z) (-(r^2)) T s := by
    simpa using (((hasDerivAt_id' s).const_mul (r^2)).const_sub t).hasDerivWithinAt (s := T)
  refine (hu.2 _ (ht hs) x |>.comp s hd ht).congr_deriv ?_
  ring

lemma weighted_reversal {G : ℝ → RiemannianMetric M} {I J T : Set ℝ} {u : ℝ → M → ℝ}
    (hg : RicciFlow.IsFlow G J) (hu : RicciFlow.ConjugateHeat G I u) (t r : ℝ)
    (ht : MapsTo (fun s => t - r^2*s) T (I ∩ J)) {s : ℝ} (hs : s ∈ T)
    (x : M) (e : Frame M x) :
    let y := t - r^2*s
    HasDerivWithinAt (fun z => u (t - r^2*z) x * volumeDensity (G (t - r^2*z)) x e)
      (r^2 * laplacian (G y) (u y) x * volumeDensity (G y) x e) T s := by
  have hd : HasDerivWithinAt (fun z => t - r^2*z) (-(r^2)) T s := by
    simpa using (((hasDerivAt_id' s).const_mul (r^2)).const_sub t).hasDerivWithinAt (s := T)
  have hv := (MetricVariation.volumeFlow x hg (ht hs).2 e).comp s hd
    (show MapsTo (fun s => t - r^2*s) T J from fun _ h => (ht h).2)
  have h := reversed_heat hu t r (fun _ h => (ht h).1) hs x
  refine (h.mul hv).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

lemma sample_heat (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    {u : ∀ i, ℝ → A i → ℝ} (hc : Pointed.flowAlong C J G (Icc a b) g)
    (hu : kernels G J b u) (W : Patch M a b) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-(W.radius^2)) 0, ∀ x : Space M.dim,
      let y := W.t - W.scale^2*s
      let z := C.map i ((chart W.origin).symm (W.center + W.scale • x.ofLp))
      0 ≤ samples C u W i (s,x) ∧
      HasDerivWithinAt (fun v => samples C u W i (v,x))
        (W.scale^2 * (laplacian (G i y) (u i y) z - scalar (G i y) z * u i y z))
        (Icc (-(W.radius^2)) 0) s := by
  filter_upwards [hc.1 _ isCompact_Icc (Subset.refl _)] with i hi
  have ht : MapsTo (fun s => W.t - W.scale^2*s) (Icc (-(W.radius^2)) 0) (J i ∩ Iio b) :=
    fun _ hs => ⟨hi (patch_time W hs).1, (patch_time W hs).2⟩
  intro s hs x
  exact ⟨(hu i).2.2 _ (ht hs) |>.1 _, reversed_heat (hu i).2.1 _ _ ht hs (C.map i ((chart W.origin).symm (W.center + W.scale • x.ofLp)))⟩

def patchSpace (W : Patch M a b) : Set (X M) :=
  (fun x : Space M.dim => W.center + W.scale • x.ofLp) ''
    Metric.closedBall (0 : Space M.dim) W.radius

lemma patchCompact (W : Patch M a b) : IsCompact (patchSpace W) := by
  apply (isCompact_closedBall _ _).image
  apply continuous_const.add
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin M.dim => ℝ)).const_smul W.scale

lemma patchSubset (W : Patch M a b) : patchSpace W ⊆ (chart W.origin).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact interior_subset (W.inside x (by simpa [Metric.mem_closedBall] using hx))

lemma patchDomains (C : Pointed.Comparison p q) (W : Patch M a b) :
    ∀ᶠ i in atTop, ∀ x ∈ patchSpace W, (chart W.origin).symm x ∈ C.domain i := by
  have hk := (patchCompact W).image_of_continuousOn
    ((continuousOn_extChartAt_symm W.origin).mono (patchSubset W))
  filter_upwards [C.exhausts _ hk] with i hi x hx
  exact hi (mem_image_of_mem _ hx)

lemma patchMetricJets (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    (hc : Pointed.flowAlong C J G (Icc a b) g) (W : Patch M a b)
    (j k : Fin M.dim) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ z ∈ patchSpace W ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ d
        (fun y : X M × ℝ => Pointed.pulledCoefficient (C.map i) (G i y.2) W.origin j k y.1)
        ((chart W.origin).target ×ˢ Icc a b) z‖ ≤ B := by
  have hab : a < b := by
    linarith [W.start,W.away,mul_nonneg (sq_nonneg W.scale) (sq_nonneg W.radius)]
  have h := hc.2.2 ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩ W.origin j k
  have hd := (uniqueDiffOn_extChartAt_target (I := M.model) W.origin).prod
    (uniqueDiffOn_Icc hab)
  have hk := (patchCompact W).prod (isCompact_Icc (a := a) (b := b))
  have hs := Set.prod_mono (patchSubset W) (Subset.refl (Icc a b))
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    ((h.1.continuousOn_iteratedFDerivWithin (m := d) (by simp) hd).mono hs)
  refine ⟨|B|+1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ((h.2 _ hk hs).2 d) 1 one_pos] with i hi z hz
  have ht := hi z hz
  rw [dist_comm,dist_eq_norm] at ht

  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add ht.le ((hB z hz).trans (le_abs_self B))).trans_eq (add_comm _ _))


open scoped Topology _root_.Manifold
lemma chartPositive (g : RiemannianMetric M) {o : M} {x : X M} (hx : x ∈ (chart o).target) :
    (Matrix.of fun i j => Pointed.coefficient g o i j x).PosDef := by
  let y := (chart o).symm x
  have hi := isInvertible_mfderiv_extChartAt ((chart o).map_target hx)
  obtain ⟨E,hE⟩ := hi
  let e : Frame M y := (Pi.basisFun ℝ (Fin M.dim)).map E.symm.toLinearEquiv
  have he (i) : chartFrame o y i = e i := by
    unfold chartFrame Geometry.extend
    rw [TensorCalculus.coord_basis]
    apply (isInvertible_mfderiv_extChartAt ((chart o).map_target hx)).inverse_apply_eq.mpr
    rw [← hE]
    exact (E.apply_symm_apply _).symm
  have h := Transport.Native.gramPositive g y e
  unfold Pointed.coefficient
  change (Matrix.of fun i j => g.g y (chartFrame o y i) (chartFrame o y j)).PosDef
  simp only [he]
  exact h

lemma smoothLimit_values {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D K : Set E} {f : ℕ → E → ℝ} {g : E → ℝ}
    (h : Pointed.smoothLimitOn D f g) (hk : IsCompact K) (hs : K ⊆ D) :
    TendstoUniformlyOn f g atTop K := by
  have hu := (h.2 K hk hs).2 0
  simp only [Metric.tendstoUniformlyOn_iff, dist_eq_norm, iteratedFDerivWithin_zero_eq_comp,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at hu ⊢
  exact hu

lemma density_lower {E : Type} [MetricSpace E] {K : Set E}
    (hk : IsCompact K) (f : ℕ → E → Matrix (Fin n) (Fin n) ℝ)
    (g : E → Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ z ∈ K, (g z).PosDef)
    (hc : ∀ j k, ContinuousOn (fun z => g z j k) K)
    (hu : ∀ j k, TendstoUniformlyOn (fun i z => f i z j k) (fun z => g z j k) atTop K) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ i in atTop, ∀ z ∈ K, m ≤ Real.sqrt (f i z).det := by
  by_contra! h
  have bad (l : ℕ) : ∃ i ≥ l, ∃ z ∈ K, Real.sqrt (f i z).det < 1 / ((l : ℝ)+1) := by
    have hh := h (1 / ((l : ℝ)+1)) (by positivity)
    exact (frequently_atTop.mp hh) l
  choose i hi z hz he using bad
  obtain ⟨x,hx,σ,hσ,ht⟩ := hk.tendsto_subseq hz
  have hidx : Tendsto (i ∘ σ) atTop atTop :=
    tendsto_atTop_mono (fun l => hi (σ l)) hσ.tendsto_atTop
  have hm : Tendsto (fun l => f (i (σ l)) (z (σ l))) atTop (𝓝 (g x)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_pi_nhds.mpr
    intro k
    have hq : TendstoUniformlyOn (fun l y => f (i (σ l)) y j k) (fun y => g y j k) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      exact fun ε hε => hidx.eventually (Metric.tendstoUniformlyOn_iff.mp (hu j k) ε hε)
    exact hq.tendsto_comp (hc j k x hx) (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun l => hz (σ l)⟩)
  have hdet := (continuous_id.matrix_det.tendsto (g x)).comp hm
  have hle := le_of_tendsto_of_tendsto hdet.sqrt
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
    (Eventually.of_forall fun l => (he (σ l)).le)
  exact (Real.sqrt_pos.2 (hp x hx).det_pos).not_ge hle

lemma patchDensity (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    (hc : Pointed.flowAlong C J G (Icc a b) g) (W : Patch M a b) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ i in atTop, ∀ z ∈ patchSpace W ×ˢ Icc a b,
      m ≤ Real.sqrt (Matrix.of fun j k =>
        Pointed.pulledCoefficient (C.map i) (G i z.2) W.origin j k z.1).det := by
  have hab : a < b := by
    linarith [W.start,W.away,mul_nonneg (sq_nonneg W.scale) (sq_nonneg W.radius)]
  have h := hc.2.2 ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩ W.origin
  have hk := (patchCompact W).prod (isCompact_Icc (a := a) (b := b))
  have hs := Set.prod_mono (patchSubset W) (Subset.refl (Icc a b))
  exact density_lower hk
    (fun i z => Matrix.of fun j k => Pointed.pulledCoefficient (C.map i) (G i z.2) W.origin j k z.1)
    (fun z => Matrix.of fun j k => Pointed.coefficient (g z.2) W.origin j k z.1)
    (fun z hz => chartPositive _ (patchSubset W hz.1))
    (fun j k => (h j k).1.continuousOn.mono hs)
    (fun j k => smoothLimit_values (h j k) hk hs)

lemma sample_smooth (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    {u : ∀ i, ℝ → A i → ℝ} (hc : Pointed.flowAlong C J G (Icc a b) g)
    (hu : kernels G J b u) (W : Patch M a b) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (samples C u W i)
      (Icc (-(W.radius^2)) 0 ×ˢ Metric.closedBall 0 W.radius) := by
  filter_upwards [hc.1 _ isCompact_Icc (Subset.refl _), patchDomains C W,
    C.pointedEmbedding] with i hi hD hE
  let K : Set (Point M.dim) := Icc (-(W.radius^2)) 0 ×ˢ Metric.closedBall 0 W.radius
  let t := fun z : Point M.dim => W.t - W.scale^2*z.1
  let x := fun z : Point M.dim => W.center + W.scale • z.2.ofLp
  have h₁ : ContDiffOn ℝ ∞ t K := contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_fst)
  have h₂ : ContDiff ℝ ∞ x := by
    have h : ContDiff ℝ ∞ (fun z : Point M.dim => z.2.ofLp) :=
      (show ContDiff ℝ ∞ (fun v : Space M.dim => v.ofLp) from PiLp.contDiff_ofLp).comp contDiff_snd
    exact contDiff_const.add ((contDiff_const (c := W.scale)).smul h)
  have hx : MapsTo x K (patchSpace W) := fun z hz => ⟨z.2,hz.2,rfl⟩
  have hy := (contMDiffOn_extChartAt_symm (I := M.model) W.origin).comp
    h₂.contDiffOn.contMDiffOn (fun z hz => patchSubset W (hx hz))
  have hF := hE.2.2.2.1.comp hy (fun z hz => hD _ (hx hz))
  have ht : MapsTo t K (J i ∩ Iio b) :=
    fun z hz => ⟨hi (patch_time W hz.1).1, (patch_time W hz.1).2⟩
  exact ((hu i).2.1.1.comp (h₁.contMDiffOn.prodMk hF)
    (fun z hz => ⟨ht hz, mem_univ _⟩)).contDiffOn

lemma sample_energy (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    {u : ∀ i, ℝ → A i → ℝ} (hc : Pointed.flowAlong C J G (Icc a b) g)
    (hu : kernels G J b u) (W : Patch M a b) :
    ∀ᶠ i in atTop, LocalEnergy (Q W.radius 0) (samples C u W i)
      (spaceGradient (samples C u W i)) := by
  filter_upwards [sample_smooth C hc hu W] with i hi
  apply energy_of_smooth (openQ _ _)
  refine (hi.mono ?_).of_le (by simp)
  simpa [Q] using (Set.prod_mono (Ioo_subset_Icc_self (a := -(W.radius^2)) (b := (0 : ℝ)))
    (Metric.ball_subset_closedBall (x := (0 : Space M.dim)) (ε := W.radius)))


section SliceMass
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {N : Manifold} {g : RiemannianMetric N}
abbrev Box (n : ℕ) := Fin n → ℝ

def jacN (g : RiemannianMetric N) (F : Box n → N) (x : Box n) :=
  let L := mfderiv 𝓘(ℝ, Box n) N.model F x
  Real.sqrt (Matrix.of fun i j : Fin n =>
    g.g (F x) (L (Pi.single i 1)) (L (Pi.single j 1))).det

lemma volume_n (he : n = N.dim) (V : RicciFlow.Volume g) {F : Box n → N} (u : N → ℝ)
    {D : Set (Box n)} (ho : IsOpen D) (hi : InjOn F D)
    (hd : ∀ x ∈ D, MDifferentiableAt 𝓘(ℝ, Box n) N.model F x)
    (hk : IsCompact (closure D)) (hF : ContinuousOn F (closure D)) :
    (∫⁻ x in D, ENNReal.ofReal (jacN g F x) * ENNReal.ofReal (u (F x))) ≤
      ∫⁻ x, ENNReal.ofReal (u x) ∂V.measure.μ := by
  subst n
  exact volume_mass V u ho hi hd hk hF

lemma inverse_frame {a : M} {y : X M} (hy : y ∈ interior (chart a).target) (i : Fin M.dim) :
    mfderiv 𝓘(ℝ, X M) M.model (chart a).symm y (Pi.single i 1) =
    chartFrame a ((chart a).symm y) i := by
  have hm : range M.model ∈ 𝓝 y := mem_of_superset (mem_interior_iff_mem_nhds.mp hy)
    (by rw [chart,extChartAt_target]; exact inter_subset_right)
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (interior_subset hy)
  rw [mfderivWithin_of_mem_nhds hm] at h
  symm
  unfold chartFrame Geometry.extend
  apply (isInvertible_mfderiv_extChartAt ((chart a).map_target (interior_subset hy))).inverse_apply_eq.mpr
  unfold components
  rw [mfderiv_extChartAt_self]
  have e := DFunLike.congr_fun h (Pi.single i 1)
  refine Eq.trans ?_ e.symm
  simp [basis]
  rfl



def inPatch (W : Patch M a b) (x : X M) := W.center + W.scale • x

def compPatch (W : Patch M a b) (F : M → N) (x : X M) :=
  F ((chart W.origin).symm (inPatch W x))

def pullMatrix (W : Patch M a b) (F : M → N) (g : RiemannianMetric N) (x : X M) :=
  Matrix.of fun i j => Pointed.pulledCoefficient F g W.origin i j (inPatch W x)

lemma chart_deriv {o : M} {y : X M} (hy : y ∈ interior (chart o).target) :
    MDifferentiableAt 𝓘(ℝ, X M) M.model (chart o).symm y :=
  (mdifferentiableWithinAt_extChartAt_symm (interior_subset hy)).mdifferentiableAt
    (mem_of_superset (mem_interior_iff_mem_nhds.mp hy)
      (by rw [chart,extChartAt_target]; exact inter_subset_right))

lemma compPatch_deriv {W : Patch M a b} {F : M → N} {x : X M}
    (hx : inPatch W x ∈ interior (chart W.origin).target)
    (hf : MDifferentiableAt M.model N.model F ((chart W.origin).symm (inPatch W x))) :
    MDifferentiableAt 𝓘(ℝ, X M) N.model (compPatch W F) x ∧
    ∀ i : Fin M.dim, mfderiv 𝓘(ℝ, X M) N.model (compPatch W F) x (Pi.single i 1) =
      W.scale • mfderiv M.model N.model F ((chart W.origin).symm (inPatch W x))
        (chartFrame W.origin ((chart W.origin).symm (inPatch W x)) i) := by
  have hl : HasFDerivAt (inPatch W) (W.scale • ContinuousLinearMap.id ℝ (X M)) x :=
    ((hasFDerivAt_id x).const_smul W.scale).const_add W.center
  have hm := hl.differentiableAt.mdifferentiableAt
  have h := chart_deriv hx
  refine ⟨hf.comp x (h.comp x hm), fun i => ?_⟩
  change mfderiv _ _ (F ∘ (chart W.origin).symm ∘ inPatch W) x _ = _
  rw [mfderiv_comp x hf (h.comp x hm), mfderiv_comp x h hm]
  have he : mfderiv 𝓘(ℝ, X M) 𝓘(ℝ, X M) (inPatch W) x (Pi.single i 1) =
      W.scale • (Pi.single i 1 : X M) := by
    rw [mfderiv_eq_fderiv,hl.fderiv]
    rfl
  change mfderiv M.model N.model F _ (mfderiv 𝓘(ℝ, X M) M.model (chart W.origin).symm (inPatch W x) (mfderiv 𝓘(ℝ, X M) 𝓘(ℝ, X M) (inPatch W) x (Pi.single i 1))) = _
  erw [he, map_smul, map_smul, inverse_frame hx]

lemma compPatch_jac (W : Patch M a b) (F : M → N) (g : RiemannianMetric N) {x : X M}
    (hx : inPatch W x ∈ interior (chart W.origin).target)
    (hf : MDifferentiableAt M.model N.model F ((chart W.origin).symm (inPatch W x))) :
    jacN g (compPatch W F) x =
      W.scale ^ M.dim * Real.sqrt (pullMatrix W F g x).det := by
  let L := mfderiv 𝓘(ℝ, X M) N.model (compPatch W F) x
  have he : (Matrix.of fun i j : Fin M.dim =>
      g.g (compPatch W F x) (L (Pi.single i 1)) (L (Pi.single j 1))) =
      W.scale^2 • pullMatrix W F g x := by
    ext i j
    simp only [Matrix.of_apply, L, (compPatch_deriv hx hf).2,
      Matrix.smul_apply, smul_eq_mul, sq, mul_assoc]
    erw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    rfl
  unfold jacN
  dsimp only
  rw [he,Matrix.det_smul,Fintype.card_fin, ← pow_mul, mul_comm 2, pow_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos (pow_pos W.pos _)]

def boxSet (W : Patch M a b) : Set (X M) :=
  WithLp.toLp 2 ⁻¹' Metric.ball (0 : Space M.dim) W.radius

lemma boxOpen (W : Patch M a b) : IsOpen (boxSet W) :=
  Metric.isOpen_ball.preimage (PiLp.continuous_toLp _ _)

lemma boxClosed (W : Patch M a b) :
    closure (boxSet W) ⊆ WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : Space M.dim) W.radius :=
  closure_minimal (preimage_mono Metric.ball_subset_closedBall)
    (Metric.isClosed_closedBall.preimage (PiLp.continuous_toLp _ _))

lemma boxCompact (W : Patch M a b) : IsCompact (closure (boxSet W)) := by
  have h := (isCompact_closedBall (0 : Space M.dim) W.radius).image
    (PiLp.continuous_ofLp 2 (fun _ : Fin M.dim => ℝ))
  exact h.of_isClosed_subset isClosed_closure (fun x hx => ⟨WithLp.toLp 2 x,boxClosed W hx,rfl⟩)

lemma boxIntegral (W : Patch M a b) (f : X M → ℝ≥0∞) :
    (∫⁻ x in Metric.ball (0 : Space M.dim) W.radius, f x.ofLp) =
      ∫⁻ x in boxSet W, f x := by
  exact ((PiLp.volume_preserving_ofLp _).restrict_preimage (boxOpen W).measurableSet).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (X M)).symm.measurableEmbedding f

lemma inPatch_mem (W : Patch M a b) {x : X M} (hx : x ∈ closure (boxSet W)) :
    inPatch W x ∈ interior (chart W.origin).target := by
  have h : WithLp.toLp 2 x ∈ Metric.closedBall (0 : Space M.dim) W.radius := boxClosed W hx
  exact W.inside (WithLp.toLp 2 x) (by simpa using h)

lemma patch_mass (W : Patch M a b) (F : M → N) (he : M.dim = N.dim)
    (V : RicciFlow.Volume g) (u : N → ℝ)
    (hi : InjOn (compPatch W F) (boxSet W))
    (hd : ∀ x ∈ closure (boxSet W),
      MDifferentiableAt M.model N.model F ((chart W.origin).symm (inPatch W x)))
    {m : ℝ} (hm : 0 < m)
    (hdet : ∀ x ∈ boxSet W, m ≤ Real.sqrt (pullMatrix W F g x).det) :
    (∫⁻ x in Metric.ball (0 : Space M.dim) W.radius,
      ENNReal.ofReal ((W.scale ^ M.dim * m) * u (compPatch W F x.ofLp))) ≤
      ∫⁻ x, ENNReal.ofReal (u x) ∂V.measure.μ := by
  have h (x) (hx : x ∈ closure (boxSet W)) :=
    (compPatch_deriv (inPatch_mem W hx) (hd x hx)).1
  rw [boxIntegral W (fun x => ENNReal.ofReal ((W.scale ^ M.dim * m) * u (compPatch W F x)))]
  refine le_trans ?_ (volume_n he V u (boxOpen W) hi
    (fun x hx => h x (subset_closure hx)) (boxCompact W)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (boxOpen W).measurableSet] with x hx
  have hp := pow_pos W.pos M.dim
  rw [ENNReal.ofReal_mul (mul_pos hp hm).le,compPatch_jac W F g
    (inPatch_mem W (subset_closure hx)) (hd x (subset_closure hx))]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdet x hx) hp.le)) zero_le

lemma sample_mass (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    {u : ∀ i, ℝ → A i → ℝ} (hc : Pointed.flowAlong C J G (Icc a b) g)
    (hu : kernels G J b u) (W : Patch M a b) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ i in atTop,
      AEMeasurable (fun z => m * samples C u W i z) (measureOn (Q W.radius 0)) ∧
      ∀ s ∈ Icc (-(W.radius^2)) 0,
        (∫⁻ x in Metric.ball 0 W.radius, ENNReal.ofReal (m * samples C u W i (s,x))) ≤ 1 := by
  obtain ⟨m,hm,hρ⟩ := patchDensity C hc W
  refine ⟨W.scale ^ M.dim * m, mul_pos (pow_pos W.pos _) hm, ?_⟩
  filter_upwards [hρ, hc.1 _ isCompact_Icc (Subset.refl _), patchDomains C W,
    C.pointedEmbedding, sample_smooth C hc hu W] with i hd hi hD hE hS
  constructor
  · have hs : Q W.radius (0 : Point M.dim) ⊆
        Icc (-(W.radius^2)) 0 ×ˢ Metric.closedBall 0 W.radius := by
      simpa [Q] using (Set.prod_mono (Ioo_subset_Icc_self (a := -(W.radius^2)) (b := (0 : ℝ)))
        (Metric.ball_subset_closedBall (x := (0 : Space M.dim)) (ε := W.radius)))
    exact (continuousOn_const.mul (hS.continuousOn.mono hs)).aemeasurable
      (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  intro s hs
  have hy := patch_time W hs
  obtain ⟨V,hV⟩ := ((hu i).2.2 _ ⟨hi hy.1,hy.2⟩).2
  have hP (x) (hx : x ∈ closure (boxSet W)) : inPatch W x ∈ patchSpace W :=
    ⟨WithLp.toLp 2 x,boxClosed W hx,rfl⟩
  have hmem (x) (hx : x ∈ closure (boxSet W)) := hD _ (hP x hx)
  refine (patch_mass W (C.map i) hE.1 V (u i _) ?_ ?_ hm ?_).trans hV
  · intro x hx y hy' he
    have h₁ := hmem x (subset_closure hx)
    have h₂ := hmem y (subset_closure hy')
    have e : (⟨_,h₁⟩ : C.domain i) = ⟨_,h₂⟩ := hE.2.2.2.2.2.injective he
    have ex := (chart W.origin).symm.injOn (patchSubset W (hP _ (subset_closure hx)))
      (patchSubset W (hP _ (subset_closure hy'))) (congrArg Subtype.val e)
    exact smul_right_injective _ W.pos.ne' (add_left_cancel ex)
  · intro x hx
    exact (hE.2.2.2.1.contMDiffAt ((C.opened i).mem_nhds (hmem x hx))).mdifferentiableAt (by simp)
  · intro x hx
    exact hd (inPatch W x, W.t - W.scale^2*s) ⟨hP x (subset_closure hx),hy.1⟩

end SliceMass

lemma uniform_positive {E : Type} [MetricSpace E] {K : Set E} (hk : IsCompact K)
    (f : ℕ → E → ℝ) (h : ∀ (i : ℕ → ℕ), Tendsto i atTop atTop →
      ∀ (z : ℕ → E), (∀ j, z j ∈ K) → ∀ x ∈ K, Tendsto z atTop (𝓝 x) →
      ∃ a : ℝ, 0 < a ∧ Tendsto (fun j => f (i j) (z j)) atTop (𝓝 a)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ᶠ i in atTop, ∀ z ∈ K, m ≤ f i z ∧ f i z ≤ m⁻¹ := by
  by_contra! hh
  have bad (l : ℕ) : ∃ i ≥ l, ∃ z ∈ K, f i z < 1 / ((l : ℝ)+1) ∨
      (1 / ((l : ℝ)+1))⁻¹ < f i z := by
    have h' := hh (1 / ((l : ℝ)+1)) (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; simp)
    obtain ⟨i,hi,z,hz,he⟩ := frequently_atTop.mp h' l
    exact ⟨i,hi,z,hz,by by_cases e : f i z < 1 / ((l : ℝ)+1); exact .inl e; exact .inr (he (le_of_not_gt e))⟩
  choose i hi z hz he using bad
  obtain ⟨x,hx,σ,hσ,ht⟩ := hk.tendsto_subseq hz
  obtain ⟨c,hc,hl⟩ := h (i ∘ σ) (tendsto_atTop_mono (fun l => hi (σ l)) hσ.tendsto_atTop)
    (z ∘ σ) (fun j => hz _) x hx ht
  have h0 : Tendsto (fun j => 1 / ((σ j : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  obtain ⟨j,hj,hj'⟩ := ((h0.eventually_lt hl hc).and
    (h0.eventually_lt (hl.inv₀ hc.ne') (inv_pos.mpr hc))).exists
  rcases he (σ j) with e|e
  · exact (not_lt.mpr hj.le) e
  · have hp : 0 < 1 / ((σ j : ℝ)+1) := by positivity
    have he := (inv_lt_inv₀ (hp.trans hj) (inv_pos.mpr hp)).mpr e
    rw [inv_inv] at he
    exact (not_lt.mpr hj'.le) he

abbrev Sq (M : Manifold) := Matrix (Fin M.dim) (Fin M.dim) ℝ
def ray (M : Manifold) (A : Sq M) (v : X M) :=
  quad (M := M) A v / ∑ i, v i ^ 2

lemma sumsq_pos {v : X M} (hv : v ≠ 0) : 0 < ∑ i, v i ^ 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma ray_pos {A : Sq M} (hA : A.PosDef) {v : X M} (hv : v ≠ 0) : 0 < ray M A v := by
  apply div_pos _ (sumsq_pos hv)
  simpa only [quad, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm] using hA.dotProduct_mulVec_pos hv

lemma ray_smul (A : Sq M) (v : X M) {t : ℝ} (ht : t ≠ 0) :
    ray M A (t • v) = ray M A v := by
  have hq : quad (M := M) A (t • v) = t^2 * quad (M := M) A v := by
    simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold ray
  rw [hq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ht)

lemma ray_elliptic {A : Sq M} (hA : A.IsHermitian) {m : ℝ} (hm : 0 < m)
    (h : ∀ v : X M, ‖v‖ = 1 → m ≤ ray M A v ∧ ray M A v ≤ m⁻¹) :
    elliptic (M := M) m m⁻¹ A := by
  have h' (v : X M) (hv : v ≠ 0) := by
    have hn := h (‖v‖⁻¹ • v) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])
    rw [ray_smul _ _ (inv_ne_zero (norm_ne_zero_iff.mpr hv)),ray,
      le_div_iff₀ (sumsq_pos hv),div_le_iff₀ (sumsq_pos hv)] at hn
    exact hn
  refine ⟨⟨fun i j => by simpa using hA.apply j i,fun v hv =>
    lt_of_lt_of_le (mul_pos hm (sumsq_pos hv)) (h' v hv).1⟩,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,quad]
  exact h' v hv

set_option maxHeartbeats 230000 in
lemma uniform_inverse_elliptic {E : Type} [MetricSpace E] {K : Set E}
    (hk : IsCompact K) (f : ℕ → E → Sq M) (g : E → Sq M)
    (hp : ∀ z ∈ K, (g z).PosDef)
    (hs : ∀ i, ∀ z ∈ K, (f i z).IsHermitian)
    (hc : ∀ j k, ContinuousOn (fun z => g z j k) K)
    (hu : ∀ j k, TendstoUniformlyOn (fun i z => f i z j k) (fun z => g z j k) atTop K) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ᶠ i in atTop, ∀ z ∈ K,
      elliptic (M := M) m m⁻¹ ((f i z)⁻¹ : Sq M) := by
  let S := Metric.sphere (0 : X M) 1
  let R := fun i (z : E × X M) => ray M (f i z.1)⁻¹ z.2
  have hpos : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ᶠ i in atTop, ∀ z ∈ K ×ˢ S,
      m ≤ R i z ∧ R i z ≤ m⁻¹ := by
    apply uniform_positive (hk.prod (isCompact_sphere _ _))
    intro i hi z hz x hx ht
    have hv : x.2 ≠ 0 := by
      have h : ‖x.2‖ = 1 := by simpa [S,Metric.mem_sphere] using hx.2
      exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
    refine ⟨ray M (g x.1)⁻¹ x.2, ray_pos (hp x.1 hx.1).inv hv, ?_⟩
    have hm : Tendsto (fun l => f (i l) (z l).1) atTop (𝓝 (g x.1)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_pi_nhds.mpr
      intro k
      have hq : TendstoUniformlyOn (fun l y => f (i l) y j k) (fun y => g y j k) atTop K :=
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
          hi.eventually (Metric.tendstoUniformlyOn_iff.mp (hu j k) ε hε)
      exact hq.tendsto_comp (hc j k _ hx.1) (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_fst.tendsto x).comp ht, Eventually.of_forall fun l => (hz l).1⟩)
    have hinv : ContinuousAt Inv.inv (g x.1) := by
      apply continuousAt_matrix_inv
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (hp x.1 hx.1).det_pos.ne'
    have hq : ContinuousAt (fun z : Sq M × X M => ray M z.1 z.2) ((g x.1)⁻¹,x.2) := by
      unfold ray quad
      refine ContinuousAt.div ?_ ?_ ?_
      · fun_prop
      · fun_prop
      exact (sumsq_pos hv).ne'
    have hpair := (hinv.tendsto.comp hm).prodMk_nhds ((continuous_snd.tendsto x).comp ht)
    have htend := hq.tendsto.comp hpair
    simpa only [Function.comp_def, R] using htend
  obtain ⟨m,hm,hm',h⟩ := hpos
  refine ⟨m,hm,hm',?_⟩
  filter_upwards [h] with i hi z hz
  exact ray_elliptic (hs i z hz).inv hm (fun v hv => hi (z,v)
    ⟨hz,by simpa [S,Metric.mem_sphere] using hv⟩)

lemma patchElliptic (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    (hc : Pointed.flowAlong C J G (Icc a b) g) (W : Patch M a b) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ᶠ i in atTop, ∀ z ∈ patchSpace W ×ˢ Icc a b,
      elliptic (M := M) m m⁻¹ ((Matrix.of fun j k =>
        Pointed.pulledCoefficient (C.map i) (G i z.2) W.origin j k z.1)⁻¹ : Sq M) := by
  have hab : a < b := by
    linarith [W.start,W.away,mul_nonneg (sq_nonneg W.scale) (sq_nonneg W.radius)]
  have h := hc.2.2 ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩ W.origin
  have hk := (patchCompact W).prod (isCompact_Icc (a := a) (b := b))
  have hs := Set.prod_mono (patchSubset W) (Subset.refl (Icc a b))
  exact uniform_inverse_elliptic hk
    (fun i z => Matrix.of fun j k => Pointed.pulledCoefficient (C.map i) (G i z.2) W.origin j k z.1)
    (fun z => Matrix.of fun j k => Pointed.coefficient (g z.2) W.origin j k z.1)
    (fun z hz => chartPositive _ (patchSubset W hz.1))
    (fun i z _ => by
      apply Matrix.isHermitian_iff_isSymm.mpr
      ext j k
      exact (G i z.2).symm _ _ _)
    (fun j k => (h j k).1.continuousOn.mono hs)
    (fun j k => smoothLimit_values (h j k) hk hs)

open scoped InnerProductSpace

def asDiffusion (M : Manifold) : Sq M →ₗ[ℝ] (Space M.dim →L[ℝ] Space M.dim) where
  toFun B := B.toEuclideanLin.toContinuousLinearMap
  map_add' B C := by
    ext v i
    simp
  map_smul' c B := by
    ext v i
    simp

lemma diffusion_bounds {B : Sq M} {l L : ℝ} (h : elliptic (M := M) l L B) :
    (∀ v w, ⟪asDiffusion M B v, w⟫_ℝ = ⟪v, asDiffusion M B w⟫_ℝ) ∧
    ∀ v, l * ‖v‖ ^ 2 ≤ ⟪asDiffusion M B v, v⟫_ℝ ∧
      ⟪asDiffusion M B v, v⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
  constructor
  · have hs : B.IsHermitian := by
      apply Matrix.isHermitian_iff_isSymm.mpr
      ext i j
      exact h.1.1 j i
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hs
  intro v
  have he : ⟪asDiffusion M B v, v⟫_ℝ = quad (M := M) B v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change v.ofLp ⬝ᵥ B.mulVec v.ofLp = _
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [he,EuclideanSpace.real_norm_sq_eq]
  exact h.2 v.ofLp

def sampleLoc (W : Patch M a b) (z : Point M.dim) : X M × ℝ :=
  (inPatch W z.2.ofLp, W.t - W.scale^2*z.1)

lemma sampleLoc_mem (W : Patch M a b) :
    MapsTo (sampleLoc W) (Q W.radius 0) (patchSpace W ×ˢ Icc a b) := by
  intro z hz
  have ht : z.1 ∈ Ioo (-(W.radius^2)) 0 := by simpa using hz.1
  exact ⟨⟨z.2,Metric.ball_subset_closedBall hz.2,rfl⟩,
    (patch_time W (Ioo_subset_Icc_self ht)).1⟩

def patchInverse {N : Manifold} (W : Patch M a b) (F : M → N) (G : ℝ → RiemannianMetric N)
    (z : Point M.dim) : Sq M := (pullMatrix W F (G (sampleLoc W z).2) z.2.ofLp)⁻¹

lemma patch_inverse_cont (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    (hc : Pointed.flowAlong C J G (Icc a b) g) (W : Patch M a b) :
    ∀ᶠ i in atTop, ContinuousOn (patchInverse W (C.map i) (G i)) (Q W.radius 0) := by
  have hab : a < b := by
    linarith [W.start,W.away,mul_nonneg (sq_nonneg W.scale) (sq_nonneg W.radius)]
  have h := hc.2.2 ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩ W.origin
  have hk := (patchCompact W).prod (isCompact_Icc (a := a) (b := b))
  have hs := Set.prod_mono (patchSubset W) (Subset.refl (Icc a b))
  obtain ⟨m,hm,hd⟩ := patchDensity C hc W
  have hloc : Continuous (sampleLoc W) := by
    have hy : Continuous (fun z : Point M.dim => z.2.ofLp) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin M.dim => ℝ)).comp continuous_snd
    exact (continuous_const.add (hy.const_smul W.scale)).prodMk
      (continuous_const.sub (continuous_const.mul continuous_fst))
  filter_upwards [hd, eventually_all.mpr (fun j => eventually_all.mpr (fun k =>
    ((h j k).2 _ hk hs).1))] with i hi he
  let P := fun z : X M × ℝ => Matrix.of fun j k =>
    Pointed.pulledCoefficient (C.map i) (G i z.2) W.origin j k z.1
  have hp : ContinuousOn P (patchSpace W ×ˢ Icc a b) := by
    apply continuousOn_pi.mpr
    intro j
    apply continuousOn_pi.mpr
    exact fun k z hz => (he j k z hz).continuousWithinAt.mono hs
  intro z hz
  have hn : (P (sampleLoc W z)).det ≠ 0 :=
    (Real.sqrt_pos.mp (hm.trans_le (hi _ (sampleLoc_mem W hz)))).ne'
  have hinv : ContinuousAt Inv.inv (P (sampleLoc W z)) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hn
  have hf := hp.comp hloc.continuousOn (sampleLoc_mem W) z hz
  exact hinv.tendsto.comp hf

lemma patch_coefficients (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    (hc : Pointed.flowAlong C J G (Icc a b) g) (W : Patch M a b) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ᶠ i in atTop, ∀ d : ℝ, 0 ≤ d →
      ∀ B : WeakCylinders.Field M.dim, ContinuousOn B (Q W.radius 0) →
        (∀ z ∈ Q W.radius 0, ‖B z‖ ≤ d) →
        Coefficients (Q W.radius 0) m m⁻¹ d
          (fun z => asDiffusion M (patchInverse W (C.map i) (G i) z)) B := by
  obtain ⟨m,hm,hm',he⟩ := patchElliptic C hc W
  refine ⟨m,hm,hm',?_⟩
  filter_upwards [he,patch_inverse_cont C hc W] with i hi hP
  intro d hd B hb hB
  have hQ := (openQ W.radius (0 : Point M.dim)).measurableSet
  have ht := (asDiffusion M).continuous_of_finiteDimensional.comp_continuousOn hP
  refine ⟨hm, hm'.trans (one_le_inv₀ hm |>.mpr hm'), hd, ht.aestronglyMeasurable hQ,
    hb.aestronglyMeasurable hQ, ?_⟩
  filter_upwards [ae_restrict_mem hQ] with z hz
  exact ⟨hB z hz,diffusion_bounds (hi _ (sampleLoc_mem W hz))⟩


theorem extraction_of_geometricWindows (h : geometricWindows) : geometricCompactness := by
  intro M A p q C J G a b g u hc hu W
  exact compactness_theorem M (fun j => samples C u (W j))
    (fun j => h C J G a b g u hc hu (W j))

end Reversal

end IndexGeometry.GEO12.KernelInterior

open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open Set Filter
noncomputable section
namespace IndexGeometry.GEO12.KernelInterior.Coordinates
open Geometry VectorField
variable {M : Manifold}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {F : E → M} {x : E}

abbrev framePB (F : E → M) (Y : TangentField M) : E → E :=
  mpullback 𝓘(ℝ, E) M.model F Y

omit [FiniteDimensional ℝ E] in
lemma pb_apply {Y : TangentField M} (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible) :
    mfderiv 𝓘(ℝ, E) M.model F x (framePB (E := E) F Y x) = Y (F x) :=
  (hi.inverse_apply_eq.mp rfl).symm

lemma pb_diff {Y : TangentField M} (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible)
    (hY : MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
      (fun y => (⟨y,Y y⟩ : TangentBundle M.model M)) (F x)) :
    DifferentiableAt ℝ (framePB F Y) x := by
  have h := hY.mpullback_vectorField hf hi (by simp)
  apply MDifferentiableAt.differentiableAt
  exact (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).contMDiffAt.mdifferentiableAt one_ne_zero
    |>.comp x h

lemma pb_bracket {Y Z : TangentField M} (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible)
    (hY : MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
      (fun y => (⟨y,Y y⟩ : TangentBundle M.model M)) (F x))
    (hZ : MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
      (fun y => (⟨y,Z y⟩ : TangentBundle M.model M)) (F x)) :
    bracket Y Z (F x) = mfderiv 𝓘(ℝ, E) M.model F x
      (fderiv ℝ (framePB F Z) x (framePB F Y x) -
        fderiv ℝ (framePB F Y) x (framePB F Z x)) := by
  let : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  have h := mpullback_mlieBracket hY hZ hf (by simp)
  rw [← mlieBracketWithin_univ (I := 𝓘(ℝ, E)), mlieBracketWithin_eq_lieBracketWithin] at h
  change framePB F (bracket Y Z) x = fderivWithin ℝ (framePB F Z) univ x (framePB F Y x) - fderivWithin ℝ (framePB F Y) univ x (framePB F Z x) at h
  rw [fderivWithin_univ, fderivWithin_univ] at h
  exact hi.inverse_apply_eq.mp h

variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [FiniteDimensional ℝ E] in
lemma change_trace (b c : Module.Basis ι ℝ E) (L : E →L[ℝ] E) (P : ι → E) :
    (∑ i, c.repr (L (c i) - P i) i) =
    (∑ i, b.repr (L (b i)) i) - ((b.toMatrix c)⁻¹ * b.toMatrix P).trace := by
  rw [Matrix.inv_eq_left_inv (c.toMatrix_mul_toMatrix_flip b),
    c.toMatrix_mul_toMatrix b P]
  have h := (LinearMap.trace_eq_matrix_trace ℝ c L.toLinearMap).symm.trans
    (LinearMap.trace_eq_matrix_trace ℝ b L.toLinearMap)
  simp only [map_sub, Finsupp.sub_apply, Finset.sum_sub_distrib]
  simp only [Matrix.trace, Matrix.diag_apply,LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe] at h
  exact congrArg (· - (c.toMatrix P).trace) h

omit [DecidableEq ι] in
lemma bilinear_matrix {V : Type} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V) (e : ι → V) :
    (Matrix.of fun i j => B (e i) (e j)) =
    (b.toMatrix e).transpose * (Matrix.of fun i j => B (b i) (b j)) * b.toMatrix e := by
  ext i j
  conv_lhs =>
    rw [Matrix.of_apply, ← b.sum_repr (e i), ← b.sum_repr (e j)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Module.Basis.toMatrix_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

abbrev ChartBasis (M : Manifold) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Module.Basis (Fin M.dim) ℝ E

def localGram (g : RiemannianMetric M) (F : E → M) (b : ChartBasis M E) (z : E) :=
  let L := mfderiv 𝓘(ℝ, E) M.model F z
  Matrix.of fun i j => g.g (F z) (L (b i)) (L (b j))

def frozenGram (g : RiemannianMetric M) (o y : M) :=
  Matrix.of fun i j => g.g y (coordField o i y) (coordField o j y)

def pbMatrix (o : M) (F : E → M) (b : ChartBasis M E) (z : E) :=
  b.toMatrix (fun i => framePB F (coordField o i) z)

omit [FiniteDimensional ℝ E] in
lemma gram_change (g : RiemannianMetric M) (o : M) (b : ChartBasis M E)
    (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible) :
    (frozenGram g o (F x)).det =
      (pbMatrix o F b x).det ^ 2 * (localGram g F b x).det := by
  let L : E →ₗ[ℝ] Tangent M (F x) := (mfderiv 𝓘(ℝ, E) M.model F x).toLinearMap
  let B : LinearMap.BilinForm ℝ E := LinearMap.BilinForm.comp (g.g (F x)) L L
  have h := bilinear_matrix b B (fun i => framePB F (coordField o i) x)
  have he : frozenGram g o (F x) =
      (pbMatrix o F b x).transpose * localGram g F b x * pbMatrix o F b x := by
    refine Eq.trans ?_ h
    ext i j
    change _ = g.g (F x) (L (framePB F (coordField o i) x)) (L (framePB F (coordField o j) x))
    have hf (i) : L (framePB F (coordField o i) x) = coordField o i (F x) := pb_apply hi
    rw [hf,hf]; rfl
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

omit [FiniteDimensional ℝ E] in
lemma pb_centre (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible) :
    ∃ c : ChartBasis M E, (∀ i, framePB F (coordField (F x) i) x = c i) ∧
      ∀ v : E, c.repr v = (basis (F x)).repr (mfderiv 𝓘(ℝ, E) M.model F x v) := by
  obtain ⟨e,he⟩ := hi
  refine ⟨(basis (F x)).map e.symm.toLinearEquiv, fun i => ?_, fun v => ?_⟩
  · have hj := pb_apply (Y := coordField (F x) i) (show (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible from ⟨e,he⟩)
    apply e.injective
    rw [← he] at hj
    refine hj.trans ?_
    exact (Transport.Native.extend_self _ _).trans (e.apply_symm_apply _).symm
  · rw [← he]
    rfl

open Transport.Native
def dirLine (x v : E) (t : ℝ) := x + t • v
omit [FiniteDimensional ℝ E] in
@[simp] lemma dirLine_zero (x v : E) : dirLine x v 0 = x := by simp [dirLine]
omit [FiniteDimensional ℝ E] in
lemma dirLine_rate (x v : E) : HasDerivAt (dirLine x v) v 0 := by
  simpa only [dirLine, one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

abbrev frameRate (b : ChartBasis M E) (F : E → M) (x v : E) :=
  b.toMatrix (fun i => fderiv ℝ (framePB F (coordField (F x) i)) x v)

lemma frameColumn_rate (b : ChartBasis M E) (v : E)
    (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible) (i j : Fin M.dim) :
    HasDerivAt (fun t => pbMatrix (F x) F b (dirLine x v t) i j)
      (frameRate b F x v i j) 0 := by
  have h := pb_diff (Y := coordField (F x) j) hf hi
    (diff_of_smooth (isOpen_extChartAt_source _) (mem_extChartAt_source _)
      (extend_smooth _ _))
  let c := (b.coord i).toContinuousLinearMap
  exact c.hasFDerivAt.comp_hasDerivAt 0
    (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (dirLine_rate x v) (by simp))

lemma bracket_trace (b : ChartBasis M E) (Y : TangentField M)
    (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible)
    (hY : DiffField (F x) Y) :
    (∑ i, (basis (F x)).repr (bracket (coordField (F x) i) Y (F x)) i) =
      (∑ i, b.repr (fderiv ℝ (framePB F Y) x (b i)) i) -
      ((pbMatrix (F x) F b x)⁻¹ * frameRate b F x (framePB F Y x)).trace := by
  obtain ⟨c,hc,he⟩ := pb_centre hi
  have hm : pbMatrix (F x) F b x = b.toMatrix c := by unfold pbMatrix; simp only [hc]
  rw [hm, frameRate, ← change_trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pb_bracket (Y := coordField (F x) i) hf hi (diff_of_smooth (isOpen_extChartAt_source _) (mem_extChartAt_source _)
    (extend_smooth _ _)) hY, he, hc]

def metricRate (g : RiemannianMetric M) (x : M) (v : Tangent M x) :=
  Matrix.of fun i j => d (fun y => frozenGram g x y i j) x v

lemma gram_centre (g : RiemannianMetric M) (x : M) :
    frozenGram g x x = gram g x (basis x) := by
  ext i j
  simp only [frozenGram,gram, Matrix.of_apply,coordField,extend_self]

omit [FiniteDimensional ℝ E] in
lemma gramColumn_rate (g : RiemannianMetric M) (Y : TangentField M)
    (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible) (i j : Fin M.dim) :
    HasDerivAt (fun t => frozenGram g (F x) (F (dirLine x (framePB F Y x) t)) i j)
      (metricRate g (F x) (Y (F x)) i j) 0 := by
  let u := fun y => frozenGram g (F x) y i j
  have hu : ScalarOn M (extChartAt M.model (F x)).source u :=
    g.smooth _ (isOpen_extChartAt_source _) _ _ (extend_smooth _ _) (extend_smooth _ _)
  have hd := (hu.contMDiffAt ((isOpen_extChartAt_source _).mem_nhds
    (mem_extChartAt_source _))).mdifferentiableAt (by simp)
  have h := hf.mdifferentiableAt (by simp)
  have e := mfderiv_comp x hd h
  rw [mfderiv_eq_fderiv] at e
  have ht := (hd.comp x h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (dirLine_rate x (framePB F Y x)) (by simp)
  refine ht.congr_deriv ?_
  exact (DFunLike.congr_fun e (framePB F Y x)).trans
    (congrArg (mfderiv M.model 𝓘(ℝ, ℝ) u (F x)) (pb_apply hi))

lemma logGram_rate {C B : ℝ → Matrix ι ι ℝ} {H D : Matrix ι ι ℝ}
    (hC : HasDerivAt (fun t => (C t).det) ((C 0).det * ((C 0)⁻¹ * H).trace) 0)
    (hB : HasDerivAt (fun t => (B t).det) ((B 0).det * ((B 0)⁻¹ * D).trace) 0)
    (hp : 0 < (C 0).det)
    {q : ℝ → ℝ} (he : ∀ᶠ t in 𝓝 (0 : ℝ), (C t).det = (B t).det ^ 2 * q t) :
    HasDerivAt (fun t => Real.log (Real.sqrt (q t)))
      (((C 0)⁻¹ * H).trace / 2 - ((B 0)⁻¹ * D).trace) 0 := by
  have hn : (B 0).det ≠ 0 := by
    intro h
    simp [he.self_of_nhds,h] at hp
  have h₁ := (hC.log hp.ne').div_const 2
  have h₂ := hB.log hn
  refine ((h₁.sub h₂).congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
  · filter_upwards [he, hC.continuousAt.eventually (lt_mem_nhds hp)] with t ht hpos
    change 0 < (C t).det at hpos
    rw [ht] at hpos
    have hb : (B t).det ≠ 0 := by intro h; simp [h] at hpos
    have hq := pos_of_mul_pos_right hpos (sq_nonneg _)
    simp only [Pi.sub_apply, ht, Real.log_sqrt hq.le,
      Real.log_mul (pow_ne_zero 2 hb) hq.ne', Real.log_pow]
    push_cast
    ring

omit [DecidableEq ι] in
lemma trace_symmetrize (A P : Matrix ι ι ℝ) (ha : A.IsSymm) :
    (A * (P + P.transpose)).trace / 2 = ∑ i, ∑ j, A i j * P i j := by
  have h : (A * P).trace = (A * P.transpose).trace := by
    rw [← Matrix.trace_transpose (A * P),Matrix.transpose_mul, ha.eq,Matrix.trace_mul_comm]
  rw [Matrix.mul_add,Matrix.trace_add,h,add_self_div_two]
  rfl

lemma div_split_aux (g : RiemannianMetric M) (y : M) (Y : TangentField M)
    (hc : ∀ i j, metricRate g y (Y y) i j =
      g.g y (leviCivita g (coordField y i) y (Y y)) (basis y j) +
        g.g y (basis y i) (leviCivita g (coordField y j) y (Y y)))
    (ht : ∀ i, leviCivita g Y y (basis y i) - leviCivita g (coordField y i) y (Y y) =
      bracket (coordField y i) Y y)
    (he : ∀ v i, (basis y).coord i v =
      ∑ j, (gram g y (basis y))⁻¹ i j * g.g y v (basis y j)) :
    divergence g Y y = (∑ i, (basis y).repr (bracket (coordField y i) Y y) i) +
      ((gram g y (basis y))⁻¹ * metricRate g y (Y y)).trace / 2 := by
  let P := Matrix.of fun i j => g.g y (leviCivita g (coordField y i) y (Y y)) (basis y j)
  have h : metricRate g y (Y y) = P + P.transpose := by
    ext i j
    rw [hc,Matrix.add_apply,Matrix.transpose_apply]
    exact congrArg (_ + ·) (g.symm y _ _)
  have ha := Matrix.isHermitian_iff_isSymm.mp (gramPositive g y (basis y)).inv.isHermitian
  rw [h,trace_symmetrize _ _ ha,← Finset.sum_add_distrib]
  unfold divergence traceMetric
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Module.Basis.coord_apply, he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [P, Matrix.of_apply, ← ht, map_sub, LinearMap.sub_apply]
  ring

omit [FiniteDimensional ℝ E] in
lemma det_diff_at {G : E → Matrix ι ι ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun z => G z i j) x) :
    DifferentiableAt ℝ (fun z => (G z).det) x := by
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ _).mul ih

lemma det_local_diff (g : RiemannianMetric M) (b : ChartBasis M E)
    (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : ∀ᶠ z in 𝓝 x, (mfderiv 𝓘(ℝ, E) M.model F z).IsInvertible) :
    DifferentiableAt ℝ (fun z => (localGram g F b z).det) x ∧
      0 < (localGram g F b x).det := by
  have he := gram_change g (F x) b hi.self_of_nhds
  rw [gram_centre] at he
  have hp := (gramPositive g (F x) (basis (F x))).det_pos
  rw [he] at hp
  have hne : (pbMatrix (F x) F b x).det ≠ 0 := by intro h; simp [h] at hp
  refine ⟨?_,pos_of_mul_pos_right hp (sq_nonneg _)⟩
  have hc : DifferentiableAt ℝ (fun z => (frozenGram g (F x) (F z)).det) x := by
    refine det_diff_at (G := fun z => frozenGram g (F x) (F z)) ?_
    intro i j
    let u := fun y => frozenGram g (F x) y i j
    have hu : ScalarOn M (extChartAt M.model (F x)).source u :=
      g.smooth _ (isOpen_extChartAt_source _) _ _ (extend_smooth _ _) (extend_smooth _ _)
    exact (((hu.contMDiffAt ((isOpen_extChartAt_source _).mem_nhds
      (mem_extChartAt_source _))).mdifferentiableAt (by simp)).comp x
        (hf.mdifferentiableAt (by simp))).differentiableAt
  have hb : DifferentiableAt ℝ (fun z => (pbMatrix (F x) F b z).det) x := by
    refine det_diff_at (G := pbMatrix (F x) F b) ?_
    intro i j
    exact (b.coord i).toContinuousLinearMap.differentiableAt.comp x
      (pb_diff (Y := coordField (F x) j) hf hi.self_of_nhds
        (diff_of_smooth (isOpen_extChartAt_source _) (mem_extChartAt_source _)
          (extend_smooth _ _)))
  have hdiv := hc.mul ((hb.pow 2).inv (by exact pow_ne_zero 2 hne))
  apply hdiv.congr_of_eventuallyEq
  filter_upwards [hi, hb.continuousAt.eventually_ne hne] with z hz hn
  simp only [Pi.mul_apply, Pi.inv_apply, ← div_eq_mul_inv, Pi.pow_apply, gram_change g (F x) b hz]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)).symm

lemma log_volume_derivative (g : RiemannianMetric M) (b : ChartBasis M E)
    (Y : TangentField M) (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : ∀ᶠ z in 𝓝 x, (mfderiv 𝓘(ℝ, E) M.model F z).IsInvertible) :
    fderiv ℝ (fun z => Real.log (Real.sqrt (localGram g F b z).det)) x (framePB F Y x) =
      ((gram g (F x) (basis (F x)))⁻¹ * metricRate g (F x) (Y (F x))).trace / 2 -
      ((pbMatrix (F x) F b x)⁻¹ * frameRate b F x (framePB F Y x)).trace := by
  have rate : ∀ {A : ℝ → Matrix (Fin M.dim) (Fin M.dim) ℝ} {H},
      (∀ i j, HasDerivAt (fun t => A t i j) (H i j) 0) → (A 0).det ≠ 0 →
      HasDerivAt (fun t => (A t).det) ((A 0).det * ((A 0)⁻¹ * (Matrix.of H)).trace) 0 := by
    intro A H h hu
    rw [← hasDerivWithinAt_univ]
    exact MetricVariation.detRate (MetricVariation.matrixRate (A := A) (H := Matrix.of H)
      (fun i j => (h i j).hasDerivWithinAt)) (isUnit_iff_ne_zero.mpr hu)
  let l := dirLine x (framePB F Y x)
  let C := fun t => frozenGram g (F x) (F (l t))
  let B := fun t => pbMatrix (F x) F b (l t)
  have h0 : l 0 = x := dirLine_zero _ _
  have hc : C 0 = gram g (F x) (basis (F x)) := by simp [C,h0,gram_centre]
  have hb : B 0 = pbMatrix (F x) F b x := by simp [B,h0]
  have hp : 0 < (C 0).det := hc.symm ▸ (gramPositive g (F x) (basis (F x))).det_pos
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), (C t).det = (B t).det ^ 2 * (localGram g F b (l t)).det := by
    have h : Tendsto l (𝓝 0) (𝓝 x) := h0 ▸ (dirLine_rate x (framePB F Y x)).continuousAt
    exact (h.eventually hi).mono fun t ht => gram_change g (F x) b ht
  have hn : (B 0).det ≠ 0 := by intro h; simp [he.self_of_nhds,h] at hp
  have hC := rate (A := C) (H := metricRate g (F x) (Y (F x)))
    (gramColumn_rate g Y hf hi.self_of_nhds) hp.ne'
  have hB := rate (A := B) (H := frameRate b F x (framePB F Y x))
    (frameColumn_rate b _ hf hi.self_of_nhds) hn
  obtain ⟨hd,hp'⟩ := det_local_diff g b hf hi
  have hq := (hd.sqrt hp'.ne').log (Real.sqrt_pos.mpr hp').ne'
  have hq' := hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 (dirLine_rate x (framePB F Y x)) (by simp)
  have h := logGram_rate hC hB hp he
  rw [hc,hb] at h
  exact hq'.unique h

omit [FiniteDimensional ℝ E] in
lemma gram_mv (g : RiemannianMetric M) (b : ChartBasis M E) (F : E → M) (x v : E)
    (i : Fin M.dim) :
    (localGram g F b x).mulVec (b.repr v) i =
      g.g (F x) (mfderiv 𝓘(ℝ, E) M.model F x (b i)) (mfderiv 𝓘(ℝ, E) M.model F x v) := by
  let L : E →ₗ[ℝ] Tangent M (F x) := (mfderiv 𝓘(ℝ, E) M.model F x).toLinearMap
  let l : E →ₗ[ℝ] ℝ := (g.g (F x) (L (b i))).comp L
  have h := congrArg l (b.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans h

lemma gram_invertible (g : RiemannianMetric M) (b : ChartBasis M E) (F : E → M) (x : E)
    (hd : (localGram g F b x).det ≠ 0) :
    (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible := by
  let L : E →ₗ[ℝ] Tangent M (F x) := (mfderiv 𝓘(ℝ, E) M.model F x).toLinearMap
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have h : (localGram g F b x).mulVec (b.repr v) = 0 := by
      funext i
      rw [gram_mv]
      change g.g (F x) _ (L v) = 0
      rw [hv,map_zero]
    have h' := congrArg ((localGram g F b x)⁻¹.mulVec) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec,Matrix.mulVec_zero] at h'
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext (fun i => congrFun h' i)
  have he := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Module.finrank_eq_card_basis b).trans (Module.finrank_eq_card_basis (basis (F x))).symm)
    (f := L)).mp hL
  exact ⟨(LinearEquiv.ofBijective L ⟨hL,he⟩).toContinuousLinearEquiv,rfl⟩

lemma gradient_smooth (g : RiemannianMetric M) {f : M → ℝ} (hf : ScalarOn M univ f) :
    VectorFieldOn M univ (gradient g f) := by
  apply TensorCalculus.smooth_of_metric g isOpen_univ
  intro B ho hs Z hZ
  exact (directional_smooth ho (hf.mono hs) hZ).congr fun y _ =>
    TensorCalculus.metricDual M g y (mfderiv M.model 𝓘(ℝ, ℝ) f y).toLinearMap (Z y)

lemma pb_gradient (g : RiemannianMetric M) (b : ChartBasis M E) {f : M → ℝ}
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f (F x))
    (hF : MDifferentiableAt 𝓘(ℝ, E) M.model F x)
    (hd : (localGram g F b x).det ≠ 0) (i : Fin M.dim) :
    b.repr (framePB F (gradient g f) x) i =
      ∑ j, (localGram g F b x)⁻¹ i j * fderiv ℝ (f ∘ F) x (b j) := by
  have h : (localGram g F b x).mulVec (b.repr (framePB F (gradient g f) x)) =
      fun j => fderiv ℝ (f ∘ F) x (b j) := by
    funext j
    rw [gram_mv, pb_apply (gram_invertible g b F x hd)]
    refine (TensorCalculus.metricDual M g (F x) (mfderiv M.model 𝓘(ℝ, ℝ) f (F x)).toLinearMap _).trans ?_
    have he := mfderiv_comp x hf hF
    rw [mfderiv_eq_fderiv] at he
    exact (DFunLike.congr_fun he (b j)).symm
  have h' := congrArg ((localGram g F b x)⁻¹.mulVec) h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec] at h'
  exact congrFun h' i

lemma divergence_split (g : RiemannianMetric M) (y : M) (Y : TangentField M)
    (hY : VectorFieldOn M univ Y) :
    divergence g Y y = (∑ i, (basis y).repr (bracket (coordField y i) Y y) i) +
      ((gram g y (basis y))⁻¹ * metricRate g y (Y y)).trace / 2 := by
  apply div_split_aux g y Y (TensorCalculus.compatible_coord g y (Y y)) _
    (TensorCalculus.coord_inverse g)
  intro i
  have h := TensorCalculus.torsionFree M g _ (isOpen_extChartAt_source y)
    (coordField y i) Y (extend_smooth _ _) (hY.mono (subset_univ _)) y (mem_extChartAt_source y)
  unfold nabla at h
  have he : coordField y i y = basis y i := extend_self _ _
  rw [he] at h
  exact h

lemma divergence_pull (g : RiemannianMetric M) (b : ChartBasis M E) (Y : TangentField M)
    (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : ∀ᶠ z in 𝓝 x, (mfderiv 𝓘(ℝ, E) M.model F z).IsInvertible)
    (hY : VectorFieldOn M univ Y) :
    divergence g Y (F x) = (∑ i, b.repr (fderiv ℝ (framePB F Y) x (b i)) i) +
      fderiv ℝ (fun z => Real.log (Real.sqrt (localGram g F b z).det)) x (framePB F Y x) := by
  rw [divergence_split g _ Y hY, bracket_trace b Y hf hi.self_of_nhds
    (diff_of_smooth isOpen_univ (mem_univ _) hY), log_volume_derivative g b Y hf hi]
  ring

lemma laplacian_pull (g : RiemannianMetric M) (b : ChartBasis M E) {f : M → ℝ}
    (hf : ScalarOn M univ f) (V : E → E)
    (h : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) M.model ∞ F z ∧ (localGram g F b z).det ≠ 0 ∧
      ∀ i, b.repr (V z) i = ∑ j, (localGram g F b z)⁻¹ i j * fderiv ℝ (f ∘ F) z (b j)) :
    laplacian g f (F x) = (∑ i, b.repr (fderiv ℝ V x (b i)) i) +
      fderiv ℝ (fun z => Real.log (Real.sqrt (localGram g F b z).det)) x (V x) := by
  have he : framePB F (gradient g f) =ᶠ[𝓝 x] V := by
    filter_upwards [h] with z hz
    apply b.repr.injective
    exact Finsupp.ext fun i => (pb_gradient g b
      ((hf.contMDiffAt univ_mem).mdifferentiableAt (by simp))
      (hz.1.mdifferentiableAt (by simp)) hz.2.1 i).trans (hz.2.2 i).symm
  unfold laplacian
  rw [divergence_pull g b _ h.self_of_nhds.1
    (h.mono fun z hz => gram_invertible g b F z hz.2.1) (gradient_smooth g hf),
    he.fderiv_eq, he.eq_of_nhds]


lemma frame_smooth (Y : TangentField M) (hf : ContMDiffAt 𝓘(ℝ, E) M.model ∞ F x)
    (hi : (mfderiv 𝓘(ℝ, E) M.model F x).IsInvertible)
    (hY : VectorFieldOn M univ Y) :
    ContDiffAt ℝ ∞ (framePB F Y) x := by
  have h := (hY.contMDiffAt (x := F x) univ_mem).mpullback_vectorField_preimage hf hi (by simp)
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).contMDiffAt.comp x h

open WeakCylinders
open scoped InnerProductSpace
variable {n : ℕ}

lemma diffusion_sum (A : Space n →L[ℝ] Space n) (v : Space n) (i : Fin n) :
    (A v) i = ∑ j, (A (PiLp.single 2 j 1)) i * v j := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h := congrArg A (e.sum_repr v)
  rw [← show (∑ j, e.repr v j • A (e j)) = A v by simpa only [map_sum, map_smul] using h]
  simp [e, mul_comm]

lemma coord_deriv (V : E → E) (b : ChartBasis M E) (hV : ContDiffAt ℝ ∞ V x)
    (i : Fin M.dim) :
    b.repr (fderiv ℝ V x (b i)) i = fderiv ℝ (fun y => b.repr (V y) i) x (b i) := by
  have h := ((b.coord i).toContinuousLinearMap.hasFDerivAt.comp x
    (hV.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact (DFunLike.congr_fun h (b i)).symm

lemma slice_gradient (w : Scalar n) (z : Point n) (h : DifferentiableAt ℝ w z) (j : Fin n) :
    spaceGradient w z j =
      fderiv ℝ (fun x => w (z.1,x)) z.2 (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  have hj : HasFDerivAt (fun x : Space n => (z.1,x)) (ContinuousLinearMap.inr ℝ ℝ (Space n)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  rw [← EuclideanSpace.inner_basisFun_real,gradient_pair]
  exact (DFunLike.congr_fun (h.hasFDerivAt.comp z.2 hj).fderiv
    (EuclideanSpace.basisFun (Fin n) ℝ j)).symm
end IndexGeometry.GEO12.KernelInterior.Coordinates
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology
noncomputable section
namespace IndexGeometry.GEO12.KernelInterior
open WeakCylinders
variable {n : ℕ}
lemma space_products {U : Set (Space n)} {w φ : Space n → ℝ} (ho : IsOpen U) (hw : ContDiffOn ℝ 1 w U)
    (hp : ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U) (v : Space n) :
    Integrable (fun z => fderiv ℝ w z v * φ z) (volume.restrict U) ∧
    Integrable (fun z => w z * fderiv ℝ φ z v) (volume.restrict U) ∧
    (∫ z, fderiv ℝ w z v * φ z ∂volume.restrict U) =
    -(∫ z, w z * fderiv ℝ φ z v ∂volume.restrict U) := by
  have hd : Function.support (fun z => fderiv ℝ φ z v) ⊆ tsupport φ := by
    intro z hz
    apply tsupport_fderiv_subset ℝ
    apply subset_tsupport
    show fderiv ℝ φ z ≠ 0
    intro he
    exact hz (by simp [he])
  have h₁ : Function.support (fun z => fderiv ℝ w z v * φ z) ⊆ tsupport φ :=
    fun _ h => subset_tsupport _ (right_ne_zero_of_mul h)
  have h₂ : Function.support (fun z => w z * fderiv ℝ φ z v) ⊆ tsupport φ :=
    fun _ h => hd (right_ne_zero_of_mul h)
  have h₃ : Function.support (fun z => w z * φ z) ⊆ tsupport φ :=
    fun _ h => subset_tsupport _ (right_ne_zero_of_mul h)
  have hc := hw.continuousOn.mono hp.2.2
  have hf := (hw.continuousOn_fderiv_of_isOpen ho le_rfl).mono hp.2.2
  have hφ := (hp.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hA : Integrable (fun z => fderiv ℝ w z v * φ z) (volume : Measure (Space n)) :=
    (integrableOn_iff_integrable_of_support_subset h₁).mp
      (((hf.clm_apply continuousOn_const).mul hp.1.continuous.continuousOn).integrableOn_compact hp.2.1)
  have hB : Integrable (fun z => w z * fderiv ℝ φ z v) (volume : Measure (Space n)) :=
    (integrableOn_iff_integrable_of_support_subset h₂).mp
      ((hc.mul hφ.continuousOn).integrableOn_compact hp.2.1)
  refine ⟨hA.restrict, hB.restrict, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => w z * fderiv ℝ φ z v)
      (fun z hz => not_ne_iff.mp fun hn => hz (hp.2.2 (h₂ hn))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => fderiv ℝ w z v * φ z)
      (fun z hz => not_ne_iff.mp fun hn => hz (hp.2.2 (h₁ hn)))]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable, neg_neg]
  · exact hA
  · exact hB
  · exact (integrableOn_iff_integrable_of_support_subset h₃).mp
      ((hc.mul hp.1.continuous.continuousOn).integrableOn_compact hp.2.1)
  · exact fun z hz => (hw.differentiableOn (by simp) z (hp.2.2 hz)).differentiableAt
      (ho.mem_nhds (hp.2.2 hz))
  · exact fun z _ => hp.1.differentiable (by simp) z

lemma slice_products {J : Set ℝ} {U : Set (Space n)} {φ : Scalar n}
    (ho : IsOpen U) (hp : Test (J ×ˢ U) φ) (t : ℝ)
    (P : Space n → ℝ) (hP : ContDiffOn ℝ 1 P U) (v : Space n) :
    let S := fun x => fderiv ℝ P x v * φ (t,x) + P x * fderiv ℝ φ (t,x) (0,v)
    Integrable S (volume.restrict U) ∧ (∫ x in U, S x) = 0 := by
  let j : Space n → Point n := fun x => (t,x)
  have hs : tsupport (φ ∘ j) ⊆ j ⁻¹' tsupport φ :=
    closure_minimal (fun x hx => subset_tsupport φ (show j x ∈ Function.support φ from hx))
      ((isClosed_tsupport φ).preimage (by unfold j; fun_prop))
  have hk : HasCompactSupport (φ ∘ j) :=
    (hp.2.1.isCompact.image continuous_snd).of_isClosed_subset
      (isClosed_tsupport _) (fun x hx => ⟨j x,hs hx,rfl⟩)
  have he (x : Space n) : fderiv ℝ φ (t,x) (0,v) = fderiv ℝ (φ ∘ j) x v := by
    have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ (Space n)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id _)
    rw [((hp.1.differentiable (by simp) (j x)).hasFDerivAt.comp x hj).fderiv]
    rfl
  obtain ⟨ha,hb,heq⟩ := space_products ho hP (φ := φ ∘ j)
    ⟨hp.1.comp (by unfold j; fun_prop),hk, fun x hx => (hp.2.2 (hs hx)).2⟩ v
  simp only [he]
  refine ⟨ha.add hb, ?_⟩
  erw [integral_add ha hb, heq, neg_add_cancel]
variable {U : Set (Point n)} {w φ : Scalar n}
lemma slice_residual {J : Set ℝ} {D : Set (Space n)} (hj : IsOpen J) (hd : IsOpen D)
    (hw : ContDiffOn ℝ 1 w (J ×ˢ D))
    {A : Diffusion n} {B g : WeakCylinders.Field n} {a : ℝ}
    (e : Fin n → Space n) (P : Fin n → ℝ → Space n → ℝ)
    (hP : ∀ t ∈ J, ∀ i, ContDiffOn ℝ 1 (P i t) D)
    (hsum : ∀ z ∈ J ×ˢ D, ∀ L : Point n →L[ℝ] ℝ,
      L (0,A z (g z)) = ∑ i, P i z.1 z.2 * L (0,e i))
    (he : ∀ z ∈ J ×ˢ D, fderiv ℝ w z (1,0) ≤
      (∑ i, fderiv ℝ (P i z.1) z.2 (e i)) + (⟪B z, g z⟫_ℝ + a * w z))
    (hp : WeakCylinders.Test (J ×ˢ D) φ) (hn : ∀ z, 0 ≤ φ z) :
    residual (J ×ˢ D) A B (fun z => a * w z) w g φ ≤ 0 := by
  let R := fun z => -w z * fderiv ℝ φ z (1,0) + fderiv ℝ φ z (0,A z (g z)) -
    (⟪B z, g z⟫_ℝ + a * w z) * φ z
  let T := productRate w φ (1,0)
  change (∫ z, R z ∂measureOn (J ×ˢ D)) ≤ 0
  by_cases hi : Integrable R (measureOn (J ×ˢ D))
  · obtain ⟨ht,ht0⟩ := productRate_zero (hj.prod hd) hw hp (1,0)
    have hrt : Integrable (R + T) (measureOn (J ×ˢ D)) := hi.add ht
    rw [← add_zero (∫ z, R z ∂_), ← ht0, ← integral_add hi ht, ht0]
    change (∫ z, (R + T) z ∂measureOn (J ×ˢ D)) ≤ 0
    unfold measureOn at hrt ⊢
    rw [← Measure.prod_restrict] at hrt ⊢
    rw [integral_prod _ hrt]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hj.measurableSet, hrt.prod_right_ae] with t ht' hi'
    let S := fun i x => fderiv ℝ (P i t) x (e i) * φ (t,x) + P i t x * fderiv ℝ φ (t,x) (0,e i)
    have hs (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (S i) (volume.restrict D) :=
      (slice_products hd hp t _ (hP t ht' i) (e i)).1
    refine (integral_mono_ae hi' (integrable_finsetSum _ hs) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hd.measurableSet] with x hx
      have hz : (t,x) ∈ J ×ˢ D := ⟨ht',hx⟩
      simp only [Pi.add_apply,R,T,productRate,S,hsum _ hz,Finset.sum_add_distrib,← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right (he _ hz) (hn (t,x))]
    · rw [integral_finsetSum _ hs, Finset.sum_eq_zero
        (fun i _ => (slice_products hd hp t _ (hP t ht' i) (e i)).2)]
      exact le_rfl
  · rw [integral_undef hi]
end IndexGeometry.GEO12.KernelInterior
open scoped Manifold

namespace IndexGeometry.GEO12.KernelInterior
open Coordinates WeakCylinders Geometry
open scoped InnerProductSpace

theorem geometricMeanValue_theorem : geometricMeanValue := by
  intro n l L D H m hl hL hD hH hm
  obtain ⟨C,hC,hbound⟩ := meanValue_theorem n l L D H m hl hL hD hH hm
  refine ⟨C,hC,?_⟩
  intro N hdim G I u b r c F hr ht hu hF _ w g ρ hn hR A B hAB hc
  subst n
  apply hbound r c ρ w hr (fun z hz => (hR z hz).1)
  let J := Ioo (c.1-r^2) c.1
  let U := Metric.ball c.2 r
  let e := EuclideanSpace.basisFun (Fin N.dim) ℝ
  let V := fun t => framePB F (gradient (G (b-t)) (u (b-t)))
  let P := fun i t x => e.toBasis.repr (V t x) i
  have ho : IsOpen (Q r c) := isOpen_Ioo.prod Metric.isOpen_ball
  have hs : Q r c ⊆ cylinder r c := Set.prod_mono Ioo_subset_Ioc_self (Subset.refl _)
  have hw : ContDiffOn ℝ 1 w (Q r c) := ((smooth_pull hu ht hF).mono hs).of_le (by simp)
  have hscalar (t) (h : t ∈ J) : ScalarOn N univ (u (b-t)) :=
    hu.1.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht (Ioo_subset_Ioc_self h),mem_univ _⟩)
  have hf (x) (h : x ∈ U) := hF.contMDiffAt (Metric.isOpen_ball.mem_nhds h)
  have hg (t x) : localGram (G (b-t)) F e.toBasis x = g (t,x) := by
    ext i j
    simp [localGram,g,pullGram,e,EuclideanSpace.single]
  have hd (t) (h : t ∈ J) (x) (hx : x ∈ U) :
      (localGram (G (b-t)) F e.toBasis x).det ≠ 0 := by
    rw [hg]
    exact (Real.sqrt_pos.mp (hm.trans_le (hR (t,x) ⟨h,hx⟩).1)).ne'
  have hi (t) (h : t ∈ J) (x) (hx : x ∈ U) := gram_invertible _ _ _ _ (hd t h x hx)
  have hV (t) (h : t ∈ J) (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ (V t) x :=
    frame_smooth _ (hf x hx) (hi t h x hx) (gradient_smooth _ (hscalar t h))
  have hEq (z : Point N.dim) (hz : z ∈ Q r c) : V z.1 z.2 = A z (spaceGradient w z) := by
    ext i
    have he := pb_gradient (G (b-z.1)) e.toBasis
      (((hscalar z.1 hz.1).contMDiffAt (x := F z.2) univ_mem).mdifferentiableAt (by simp))
      ((hf z.2 hz.2).mdifferentiableAt (by simp)) (hd _ hz.1 _ hz.2) i
    rw [OrthonormalBasis.coe_toBasis_repr_apply, hg] at he
    refine he.trans ?_
    rw [diffusion_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hAB z hz).1, slice_gradient w z
      ((hw.differentiableOn (by simp) z hz).differentiableAt (ho.mem_nhds hz))]
    rfl
  refine ⟨(smooth_pull hu ht hF).continuousOn, hn, A,B,D/r,H/r^2,
    by rw [mul_div_cancel₀ _ hr.ne'], by positivity,
    by rw [div_mul_cancel₀ _ (by positivity)],hc,spaceGradient w,energy_of_smooth ho w hw,?_⟩
  intro φ hp hφ
  refine slice_residual isOpen_Ioo Metric.isOpen_ball hw e P ?_ ?_ ?_ hp hφ
  · intro t h i x hx
    exact (((e.toBasis.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp x
      (hV t h x hx)).of_le (by simp)).contDiffWithinAt
  · intro z hz T
    let S := T.comp (ContinuousLinearMap.inr ℝ ℝ (Space N.dim))
    have h := congrArg S (e.toBasis.sum_repr (V z.1 z.2))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    rw [← hEq z hz]
    exact h.symm
  · intro z hz
    have lap := divergence_pull (G (b-z.1)) e.toBasis _ (hf z.2 hz.2)
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hz.2) fun x hx => hi z.1 hz.1 x hx)
      (gradient_smooth (G (b-z.1)) (hscalar z.1 hz.1))
    change laplacian (G (b-z.1)) (u (b-z.1)) (F z.2) = (∑ i, e.toBasis.repr (fderiv ℝ (V z.1) z.2 (e.toBasis i)) i) +
      fderiv ℝ (fun x => Real.log (Real.sqrt (localGram (G (b-z.1)) F e.toBasis x).det))
        z.2 (V z.1 z.2) at lap
    simp only [hg, coord_deriv _ _ (hV z.1 hz.1 z.2 hz.2), hEq z hz] at lap
    have h := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (sq_pos_of_pos hr)).mpr (hR z hz).2) (hn z (hs hz))
    rw [show fderiv ℝ w z (1,0) = _ from pull_rate hu ht hF hz, lap, (hAB z hz).2]
    simp only [OrthonormalBasis.coe_toBasis, P, w]
    linarith only [h]

end IndexGeometry.GEO12.KernelInterior

end
end
end

open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace IndexGeometry.GEO12.KernelInterior
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Each order has its own uniform bound and its own eventual index. -/
structure JetBounds (S : Set E) (f : ℕ → E → F) : Prop where
  unique : UniqueDiffOn ℝ S
  smooth : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f i) S
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x ∈ S,
    ‖iteratedFDerivWithin ℝ k (f i) S x‖ ≤ C

namespace JetBounds
variable {S : Set E} {f : ℕ → E → F}
lemma values (h : JetBounds S f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x ∈ S, ‖f i x‖ ≤ C := by
  simpa only [norm_iteratedFDerivWithin_zero] using h.bound 0

lemma deriv (h : JetBounds S f) :
    JetBounds S (fun i => fderivWithin ℝ (f i) S) := by
  refine ⟨h.unique,h.smooth.mono (fun i hi => hi.fderivWithin h.unique (by simp)),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := h.bound (k+1)
  refine ⟨C,hC,hb.mono fun i hi x hx => ?_⟩
  rw [norm_iteratedFDerivWithin_fderivWithin h.unique hx]
  exact hi x hx

lemma post (h : JetBounds S f) (L : F →L[ℝ] G) :
    JetBounds S (fun i x => L (f i x)) := by
  refine ⟨h.unique,h.smooth.mono (fun i hi => L.contDiff.comp_contDiffOn hi),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := h.bound k
  refine ⟨‖L‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
  filter_upwards [h.smooth,hb] with i hi hbi x hx
  exact (L.norm_iteratedFDerivWithin_comp_left (hi x hx) h.unique hx (by simp : (k : ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_left (hbi x hx) (norm_nonneg _))

lemma congr {g : ℕ → E → F} (h : JetBounds S f)
    (he : ∀ᶠ i in atTop, EqOn (g i) (f i) S) : JetBounds S g := by
  refine ⟨h.unique, (h.smooth.and he).mono (fun i hi => hi.1.congr hi.2),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := h.bound k
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hb] with i hi hbi x hx
  rw [iteratedFDerivWithin_congr hi hx]
  exact hbi x hx

lemma pair {g : ℕ → E → G} (hf : JetBounds S f) (hg : JetBounds S g) :
    JetBounds S (fun i x => (f i x,g i x)) := by
  refine ⟨hf.unique,(hf.smooth.and hg.smooth).mono (fun i h => h.1.prodMk h.2),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := hf.bound k
  obtain ⟨D,hD,hc⟩ := hg.bound k
  refine ⟨max C D,le_max_of_le_left hC,?_⟩
  filter_upwards [hf.smooth,hg.smooth,hb,hc] with i hi hj hbi hci x hx
  rw [iteratedFDerivWithin_prodMk (hi x hx) (hj x hx) hf.unique hx (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hbi x hx) (hci x hx)

/-- Derivatives along affine slices of a family with uniform jet bounds. -/
lemma slices (h : JetBounds S f) {T : Set G} (ht : UniqueDiffOn ℝ T)
    (p : E → G) (j : E → G → E) (L : G →L[ℝ] E)
    (hp : MapsTo p S T) (hj : ∀ x ∈ S, MapsTo (j x) T S)
    (hid : ∀ x ∈ S, j x (p x) = x)
    (hjp : ∀ x ∈ S, ∀ y ∈ T, p (j x y) = y)
    (hjj : ∀ x ∈ S, ∀ y ∈ T, j (j x y) = j x)
    (hd : ∀ x ∈ S, HasFDerivAt (j x) L (p x)) (k : ℕ) :
    JetBounds S (fun i x => iteratedFDerivWithin ℝ k (f i ∘ j x) T (p x)) := by
  induction k with
  | zero =>
    exact (h.post (continuousMultilinearCurryFin0 ℝ G F).symm.toContinuousLinearEquiv.toContinuousLinearMap).congr
      (Eventually.of_forall fun i x hx => by
        simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,hid x hx]; rfl)
  | succ k ih =>
    let H := G [×k]→L[ℝ] F
    let A := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => G) F).symm
    let B : (E →L[ℝ] H) →L[ℝ] (G →L[ℝ] H) := L.precomp H
    have hB := post (G := G →L[ℝ] H) (deriv ih) B
    apply (post (G := G [×k+1]→L[ℝ] F) hB A.toContinuousLinearEquiv.toContinuousLinearMap).congr
    filter_upwards [ih.smooth] with i hi x hx
    let u := fun x => iteratedFDerivWithin ℝ k (f i ∘ j x) T (p x)
    have hu : DifferentiableWithinAt ℝ u S (j x (p x)) :=
      hi.differentiableOn (by simp) _ (hj x hx (hp hx))
    have he : EqOn (iteratedFDerivWithin ℝ k (f i ∘ j x) T) (u ∘ j x) T := by
      intro y hy
      simp only [Function.comp_apply,u,hjp x hx y hy,hjj x hx y hy]
    have hh := (hu.hasFDerivWithinAt.comp (p x) (hd x hx).hasFDerivWithinAt
      (hj x hx)).fderivWithin (ht _ (hp hx))
    rw [hid x hx] at hh
    dsimp only
    rw [iteratedFDerivWithin_succ_eq_comp_left,Function.comp_apply,
      fderivWithin_congr he (he (hp hx)),hh]
    rfl

lemma times {D : Set E} {I : Set ℝ} {v : ℕ → E × ℝ → F}
    (h : JetBounds (D ×ˢ I) v) (ht : UniqueDiffOn ℝ I) (k : ℕ) :
    JetBounds (D ×ˢ I) (fun i x => iteratedFDerivWithin ℝ k (fun t => v i (x.1,t)) I x.2) :=
  h.slices ht Prod.snd (fun x t => (x.1,t)) (ContinuousLinearMap.inr ℝ E ℝ)
    (fun _ hx => hx.2) (fun _ hx _ ht => ⟨hx.1,ht⟩) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun x _ => (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id _)) k

lemma spaces {D : Set E} {I : Set ℝ} {v : ℕ → E × ℝ → F}
    (h : JetBounds (D ×ˢ I) v) (hd : UniqueDiffOn ℝ D) (k : ℕ) :
    JetBounds (D ×ˢ I) (fun i x => iteratedFDerivWithin ℝ k (fun y => v i (y,x.2)) D x.1) :=
  h.slices hd Prod.fst (fun x y => (y,x.2)) (ContinuousLinearMap.inl ℝ E ℝ)
    (fun _ hx => hx.1) (fun _ hx _ hy => ⟨hy,hx.2⟩) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun x _ => (hasFDerivAt_id _).prodMk (hasFDerivAt_const x.2 x.1)) k

lemma finite_bounds {ι : Type} [Fintype ι] {P : ι → ℝ → ℕ → Prop}
    (h : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, P j C i)
    (hm : ∀ j i B C, B ≤ C → P j B i → P j C i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ j, P j C i := by
  classical
  choose c hc hb using h
  refine ⟨∑ j, c j,Finset.sum_nonneg (fun j _ => hc j),?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi j
  exact hm j i _ _ (Finset.single_le_sum (fun a _ => hc a) (Finset.mem_univ j)) (hi j)

lemma through (h : JetBounds S f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x ∈ S, ∀ k ≤ n,
      ‖iteratedFDerivWithin ℝ k (f i) S x‖ ≤ C := by
  obtain ⟨C,hc,hb⟩ := finite_bounds
    (P := fun j : Fin (n+1) => fun c i => ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j.val (f i) S x‖ ≤ c)
    (fun j => h.bound _) (fun _ _ _ _ h h' x hx => (h' x hx).trans h)
  exact ⟨C,hc,hb.mono fun i hi x hx k hk => hi ⟨k,Nat.lt_succ_of_le hk⟩ x hx⟩

lemma comp {T : Set F} {g : ℕ → F → G} (h : JetBounds S f) (hg : JetBounds T g)
    (hm : ∀ᶠ i in atTop, MapsTo (f i) S T) :
    JetBounds S (fun i => g i ∘ f i) := by
  constructor
  · exact h.unique
  · filter_upwards [h.smooth,hg.smooth,hm] with i hi hj hm'
    exact hj.comp hi hm'
  intro n
  obtain ⟨C,hc,hb⟩ := hg.through n
  obtain ⟨D,hd,ha⟩ := h.through n
  refine ⟨(n.factorial : ℝ)*C*(max 1 D)^n,by positivity,?_⟩
  filter_upwards [h.smooth,hg.smooth,hm,ha,hb] with i hi hj hm' ha' hb' x hx
  refine norm_iteratedFDerivWithin_comp_le hj hi (by simp) hg.unique h.unique hm' hx
    (hb' _ (hm' hx)) ?_
  intro k hk hk'
  exact (ha' _ hx k hk').trans ((le_max_right _ _).trans
    (le_self_pow₀ (le_max_left _ _) (by omega)))

lemma restrict_jets {T : Set E} (hs : UniqueDiffOn ℝ S) (ht : UniqueDiffOn ℝ T)
    (hst : S ⊆ T) {u : E → F} {x : E} (hx : x ∈ S) (hu : ContDiffWithinAt ℝ ∞ u T x)
    (k : ℕ) : iteratedFDerivWithin ℝ k u S x = iteratedFDerivWithin ℝ k u T x := by
  obtain ⟨U,ho,hxU,hU⟩ := hu.contDiffOn' (m := k) (by simp) (by simp)
  rw [insert_eq_of_mem (hst hx)] at hU
  rw [← iteratedFDerivWithin_inter_open (s := S) ho hxU,
    ← iteratedFDerivWithin_inter_open (s := T) ho hxU]
  exact iteratedFDerivWithin_subset (inter_subset_inter hst (Subset.refl _))
    (hs.inter ho) (ht.inter ho) hU ⟨hx,hxU⟩

lemma fixed {u : E → F} (hs : UniqueDiffOn ℝ S) (hk : IsCompact S)
    (hu : ContDiffOn ℝ ∞ u S) : JetBounds S (fun _ => u) := by
  refine ⟨hs,Eventually.of_forall (fun _ => hu),?_⟩
  intro k
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (hu.continuousOn_iteratedFDerivWithin (m := k) (by simp) hs)
  exact ⟨|C|,abs_nonneg _,Eventually.of_forall fun _ x hx => (hC x hx).trans (le_abs_self _)⟩

lemma mono {T : Set E} (h : JetBounds S f) (ht : UniqueDiffOn ℝ T)
    (hts : T ⊆ S) : JetBounds T f := by
  refine ⟨ht,h.smooth.mono (fun _ hi => hi.mono hts),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := h.bound k
  refine ⟨C,hC,?_⟩
  filter_upwards [h.smooth,hb] with i hi hbi x hx
  rw [iteratedFDerivWithin_subset hts ht h.unique (hi.of_le (by simp)) hx]
  exact hbi _ (hts hx)

lemma lipschitz (h : JetBounds S f) (hc : Convex ℝ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x ∈ S, ∀ y ∈ S,
      ‖f i x - f i y‖ ≤ C * dist x y := by
  obtain ⟨C,hC,hb⟩ := h.deriv.values
  refine ⟨C,hC,?_⟩
  filter_upwards [h.smooth,hb] with i hi hbi x hx y hy
  rw [dist_eq_norm]
  exact hc.norm_image_sub_le_of_norm_fderivWithin_le (hi.differentiableOn (by simp)) hbi hy hx

open scoped ENNReal
open Sobolev Parabolic.Systems
variable {M : Manifold} {D : Set (X M)} {I : Set ℝ}
  {v : ℕ → X M × ℝ → ℝ}

lemma mixed_bounds (h : JetBounds (D ×ˢ I) v) (hd : UniqueDiffOn ℝ D)
    (ht : UniqueDiffOn ℝ I) (r s : ℕ) :
    JetBounds (D ×ˢ I) (fun i => mixed (M := M) D I r s (v i)) :=
  (h.times ht s).spaces hd r

lemma regular (h : JetBounds (D ×ˢ I) v) (hd : UniqueDiffOn ℝ D)
    (ht : UniqueDiffOn ℝ I) (k : ℕ) :
    ∀ᶠ i in atTop, Regular (M := M) D I k (v i) := by
  have hm : ∀ᶠ i in atTop, ∀ s : Fin (k+1), ContDiffOn ℝ ∞
      (fun x : X M × ℝ => iteratedFDerivWithin ℝ s.val (fun t => v i (x.1,t)) I x.2) (D ×ˢ I) :=
    eventually_all.mpr fun s => (h.times ht s.val).smooth
  have hb : ∀ᶠ i in atTop, ∀ s r : Fin (k+1), ContDiffOn ℝ ∞
      (mixed (M := M) D I r.val s.val (v i)) (D ×ˢ I) :=
    eventually_all.mpr fun s => eventually_all.mpr fun r => (h.mixed_bounds hd ht _ _).smooth
  filter_upwards [h.smooth,hm,hb] with i hi hmi hbi s hs
  refine ⟨fun x hx => ?_,fun t ht' => ?_,fun r hr =>
    (hbi ⟨s,by omega⟩ ⟨r,by omega⟩).continuousOn⟩
  · exact (hi.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hx,hy⟩)).of_le (by simp)
  · exact ((hmi ⟨s,by omega⟩).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun y hy => ⟨hy,ht'⟩)).of_le (by simp)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma holder_ratio {u : E → F} {C L : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hu : ∀ x ∈ S, ‖u x‖ ≤ C) (hv : ∀ x ∈ S, ∀ y ∈ S, ‖u x - u y‖ ≤ L * dist x y)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {d α : ℝ} (hd : 0 < d) (ha : 0 ≤ α) (ha' : α ≤ 1) (he : d ≤ 1 → dist x y ≤ d) :
    ‖u x - u y‖ / d ^ α ≤ L + 2*C := by
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mpr
  rcases le_total d 1 with h|h
  · have hp := Real.rpow_le_rpow_of_exponent_ge hd h ha'
    rw [Real.rpow_one] at hp
    exact (hv _ hx _ hy).trans (mul_le_mul (by linarith) ((he h).trans hp)
      dist_nonneg (by positivity))
  · have hu' := (norm_sub_le (u x) (u y)).trans (add_le_add (hu x hx) (hu y hy))
    exact hu'.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h ha)
      |>.trans' (by linarith))

lemma cost {u : ℕ → X M × ℝ → F} (h : JetBounds (D ×ˢ I) u)
    (hc : Convex ℝ (D ×ˢ I)) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (P Q : Prop) [Decidable P] [Decidable Q] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in atTop,
      supCost (M := M) (D ×ˢ I) (u i) +
        (if P then seminorm (M := M) (D ×ˢ I) α (u i) else 0) +
        (if Q then ⨆ x ∈ D, ⨆ t ∈ I, ⨆ s ∈ I, ⨆ _ : t ≠ s,
          ENNReal.ofReal (‖u i (x,t) - u i (x,s)‖ / |t-s| ^ ((1+α)/2)) else 0)
        ≤ ENNReal.ofReal H := by
  obtain ⟨C,hC,hb⟩ := h.values
  obtain ⟨L,hL,hl⟩ := h.lipschitz hc
  refine ⟨C+(L+2*C)+(L+2*C),by positivity,?_⟩
  filter_upwards [hb,hl] with i hu hv
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hC (by positivity)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal (hu x hx)
  · split
    · refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
        iSup_le fun hne => ENNReal.ofReal_le_ofReal ?_
      have hp : 0 < distance (M := M) x y := by
        by_cases he : x.1 = y.1
        · have ht : x.2 ≠ y.2 := fun ht => hne (Prod.ext he ht)
          exact add_pos_of_nonneg_of_pos dist_nonneg (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr ht)))
        · exact add_pos_of_pos_of_nonneg (dist_pos.mpr he) (Real.sqrt_nonneg _)
      apply holder_ratio hC hL hu hv hx hy hp ha.le ha'.le
      intro hd
      unfold distance at hd ⊢
      rw [Prod.dist_eq,Real.dist_eq]
      have h₀ : 0 ≤ dist x.1 y.1 := dist_nonneg
      have h₁ := Real.sqrt_nonneg |x.2-y.2|
      exact max_le (by linarith) (by nlinarith [Real.sq_sqrt (abs_nonneg (x.2-y.2))])
    · exact zero_le
  · split
    · refine iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun ht =>
        iSup_le fun s => iSup_le fun hs => iSup_le fun hne => ENNReal.ofReal_le_ofReal ?_
      apply holder_ratio hC hL hu hv (x := (x,t)) (y := (x,s)) ⟨hx,ht⟩ ⟨hx,hs⟩
        (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity) (by linarith)
      simp [Prod.dist_eq,Real.dist_eq]
    · exact zero_le

lemma bounded_sum {ι : Type} (s : Finset ι) {u : ι → ℕ → ℝ≥0∞}
    (h : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, u j i ≤ ENNReal.ofReal C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∑ j ∈ s, u j i ≤ ENNReal.ofReal C := by
  choose C hC hb using h
  refine ⟨∑ j ∈ s, C j,Finset.sum_nonneg (fun j _ => hC j),?_⟩
  filter_upwards [s.eventually_all.mpr (fun j _ => hb j)] with i hi
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hC j)]
  exact Finset.sum_le_sum hi

lemma norm_bound (h : JetBounds (D ×ˢ I) v) (hd : UniqueDiffOn ℝ D)
    (ht : UniqueDiffOn ℝ I) (hc : Convex ℝ (D ×ˢ I))
    (k : ℕ) (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, localNorm (M := M) D I k α (v i) ≤ ENNReal.ofReal C := by
  unfold localNorm
  dsimp only
  apply bounded_sum
  intro s
  apply bounded_sum
  intro r
  exact (h.mixed_bounds hd ht r s).cost hc α ha ha' (r+2*s = k) (r+2*s+1 = k)

lemma transform [FiniteDimensional ℝ F] (h : JetBounds S f) {g : F → G}
    (hg : ContDiff ℝ ∞ g) : JetBounds S (fun i x => g (f i x)) := by
  obtain ⟨C,hC,hb⟩ := h.values
  have hr : 0 < C+1 := by positivity
  have hs : UniqueDiffOn ℝ (Metric.closedBall (0 : F) (C+1)) :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  refine h.comp (fixed hs
    (isCompact_closedBall _ _) hg.contDiffOn) ?_
  filter_upwards [hb] with i hi x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hi x hx).trans (le_add_of_nonneg_right zero_le_one)

lemma add {g : ℕ → E → F} (h : JetBounds S f) (hg : JetBounds S g) :
    JetBounds S (fun i x => f i x + g i x) :=
  (h.pair hg).post (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

lemma const (hs : UniqueDiffOn ℝ S) (a : F) : JetBounds S (fun _ _ => a) := by
  refine ⟨hs,Eventually.of_forall fun _ => contDiffOn_const,?_⟩
  rintro (_|n)
  · exact ⟨‖a‖,norm_nonneg _,Eventually.of_forall fun i x hx => by simp⟩
  · exact ⟨0,le_rfl,Eventually.of_forall fun i x hx => by simp [iteratedFDerivWithin_succ_const]⟩

lemma sum {ι : Type} (hs : UniqueDiffOn ℝ S) (s : Finset ι) {u : ι → ℕ → E → F}
    (hu : ∀ j, JetBounds S (u j)) : JetBounds S (fun i x => ∑ j ∈ s, u j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hs (0 : F)
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact (hu j).add ih

variable {a b : ℕ → E → ℝ}
lemma mul (h : JetBounds S a) (hg : JetBounds S b) :
    JetBounds S (fun i x => a i x * b i x) :=
  (h.pair hg).transform (g := fun p => p.1*p.2) (contDiff_fst.mul contDiff_snd)

lemma prod {ι : Type} (hs : UniqueDiffOn ℝ S) (s : Finset ι) {u : ι → ℕ → E → ℝ}
    (hu : ∀ j, JetBounds S (u j)) : JetBounds S (fun i x => ∏ j ∈ s, u j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hs (1 : ℝ)
  | insert j s hj ih => simp only [Finset.prod_insert hj]; exact (hu j).mul ih

lemma positive_comp (h : JetBounds S a) {m : ℝ} (hm : 0 < m)
    (hb : ∀ᶠ i in atTop, ∀ x ∈ S, m ≤ a i x) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0)) : JetBounds S (fun i x => g (a i x)) := by
  obtain ⟨C,hC,hc⟩ := h.values
  have ht : m < m + C + 1 := by linarith
  refine h.comp (fixed (uniqueDiffOn_Icc ht) isCompact_Icc
    (hg.mono fun x hx => hm.trans_le hx.1)) ?_
  filter_upwards [hb,hc] with i hi hj x hx
  exact ⟨hi x hx,(le_abs_self _).trans ((hj x hx).trans (by linarith))⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℕ → E → Matrix ι ι ℝ}

lemma determinant (hs : UniqueDiffOn ℝ S) (h : ∀ j k, JetBounds S (fun i x => A i x j k)) :
    JetBounds S (fun i x => (A i x).det) := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply sum hs
  intro σ
  exact (const hs _).mul (prod hs _ (fun j => h _ _))

lemma inverse_entry (hs : UniqueDiffOn ℝ S) (h : ∀ j k, JetBounds S (fun i x => A i x j k))
    {m : ℝ} (hm : 0 < m) (hb : ∀ᶠ i in atTop, ∀ x ∈ S, m ≤ (A i x).det)
    (j k : ι) : JetBounds S (fun i x => (A i x)⁻¹ j k) := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  refine ((determinant hs h).positive_comp hm hb
    (contDiffOn_id.inv (fun x hx => ne_of_gt hx))).mul ?_
  apply determinant hs
  intro p q
  simp only [Matrix.updateRow_apply]
  split <;> first | exact h _ _ | exact const hs _

end JetBounds
end IndexGeometry.GEO12.KernelInterior

end

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace IndexGeometry.GEO12.KernelInterior
open WeakCylinders Sobolev Parabolic.Systems IndexGeometry.GEO12.Localization Flat Geometry
variable {M : Manifold} {A : ℕ → Manifold} {p : M} {q : ∀ i, A i} {a b : ℝ}

def boxTimes (W : Patch M a b) := Icc (-(W.radius^2)) (0 : ℝ)
def patchSlab (W : Patch M a b) := boxSet W ×ˢ boxTimes W
def patchLoc (W : Patch M a b) (x : X M × ℝ) := (inPatch W x.1,W.t - W.scale^2*x.2)
def sampleMetric (W : Patch M a b) {N : Manifold} (F : M → N)
    (G : ℝ → RiemannianMetric N) (x : X M × ℝ) := pullMatrix W F (G (patchLoc W x).2) x.1

lemma boxTimes_unique (W : Patch M a b) : UniqueDiffOn ℝ (boxTimes W) :=
  uniqueDiffOn_Icc (neg_neg_of_pos (sq_pos_of_pos (by linarith [W.big])))

lemma slab_unique (W : Patch M a b) : UniqueDiffOn ℝ (patchSlab W) :=
  (boxOpen W).uniqueDiffOn.prod (boxTimes_unique W)

lemma inPatch_interior (W : Patch M a b) {x : X M} (hx : x ∈ boxSet W) :
    inPatch W x ∈ interior (patchSpace W) := by
  let g : X M → X M := fun y => W.scale⁻¹ • (y - W.center)
  have hg : Continuous g := by unfold g; fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  have he : g (inPatch W x) = x := by simp [g,inPatch,inv_smul_smul₀ W.pos.ne']
  have hn : g ⁻¹' boxSet W ∈ 𝓝 (inPatch W x) :=
    (boxOpen W).preimage hg |>.mem_nhds (show g (inPatch W x) ∈ boxSet W by rwa [he])
  apply mem_of_superset hn
  intro y hy
  refine ⟨WithLp.toLp 2 (g y), Metric.ball_subset_closedBall hy,?_⟩
  change W.center + W.scale • g y = y
  simp [g,smul_inv_smul₀ W.pos.ne']

lemma patchLoc_maps (W : Patch M a b) :
    MapsTo (patchLoc W) (patchSlab W) (interior (patchSpace W) ×ˢ Icc a b) :=
  fun _ hz => ⟨inPatch_interior W hz.1,(patch_time W hz.2).1⟩

lemma patchLoc_bounds (W : Patch M a b) : JetBounds (patchSlab W) (fun _ => patchLoc W) := by
  have hu := slab_unique W
  have h : ContDiff ℝ ∞ (patchLoc W) := by unfold patchLoc inPatch; fun_prop
  refine ⟨hu,Eventually.of_forall fun _ => h.contDiffOn,?_⟩
  intro k
  have hk : IsCompact (closure (boxSet W) ×ˢ boxTimes W) := (boxCompact W).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (h.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨|C|,abs_nonneg _,Eventually.of_forall fun i z hz => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (h.contDiffAt.of_le (by simp)) hz]
  exact (hC _ ⟨subset_closure hz.1,hz.2⟩).trans (le_abs_self _)

lemma metric_bounds (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    (hc : Pointed.flowAlong C J G (Icc a b) g) (W : Patch M a b) (j k : Fin M.dim) :
    JetBounds (patchSlab W) (fun i x => sampleMetric W (C.map i) (G i) x j k) := by
  have hab : a < b := by
    linarith [W.start,W.away,mul_nonneg (sq_nonneg W.scale) (sq_nonneg W.radius)]
  let T := (chart W.origin).target ×ˢ Icc a b
  let S := interior (patchSpace W) ×ˢ Icc a b
  let f := fun i (y : X M × ℝ) =>
    Pointed.pulledCoefficient (C.map i) (G i y.2) W.origin j k y.1
  have h := hc.2.2 ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩ W.origin j k
  have ht : UniqueDiffOn ℝ T := (uniqueDiffOn_extChartAt_target (I := M.model) W.origin).prod
    (uniqueDiffOn_Icc hab)
  have hs : UniqueDiffOn ℝ S := isOpen_interior.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have hk := (patchCompact W).prod (isCompact_Icc (a := a) (b := b))
  have hst := Set.prod_mono (patchSubset W) (Subset.refl (Icc a b))
  have hsk : S ⊆ patchSpace W ×ˢ Icc a b := Set.prod_mono interior_subset (Subset.refl _)
  have hf : JetBounds S f := by
    have h0 := (h.2 _ hk hst).1
    refine ⟨hs,h0.mono (fun i hi x hx => (hi _ (hsk hx)).mono (hsk.trans hst)),?_⟩
    intro n
    obtain ⟨B,hB,hb⟩ := patchMetricJets C hc W j k n
    refine ⟨B,hB.le,?_⟩
    filter_upwards [h0,hb] with i hi hbi x hx
    rw [JetBounds.restrict_jets hs ht (hsk.trans hst) hx (hi _ (hsk hx))]
    exact hbi _ (hsk hx)
  exact (patchLoc_bounds W).comp hf (Eventually.of_forall fun _ => patchLoc_maps W)

def spatialRate (M : Manifold) (f : Fn M ℝ) (j : Fin M.dim) (z : X M × ℝ) :=
  fderiv ℝ (fun x => f (x,z.2)) z.1 (Pi.single j 1)

def timeRate (M : Manifold) (I : Set ℝ) (f : Fn M ℝ) (z : X M × ℝ) :=
  derivWithin (fun t => f (z.1,t)) I z.2

lemma spatialRate_bounds {D : Set (X M)} {I : Set ℝ} {v : ℕ → Fn M ℝ}
    (hd : IsOpen D) (h : JetBounds (D ×ˢ I) v) (j : Fin M.dim) :
    JetBounds (D ×ˢ I) (fun i => spatialRate M (v i) j) := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((Pi.single j 1,0) : X M × ℝ)
  apply (h.deriv.post L).congr
  filter_upwards [h.smooth] with i hi z hz
  let u := fun x : X M => (x,z.2)
  have hu : HasFDerivAt u (ContinuousLinearMap.inl ℝ (X M) ℝ) z.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have he := ((hi.differentiableOn (by simp) (u z.1) hz).hasFDerivWithinAt.comp
    z.1 hu.hasFDerivWithinAt (show MapsTo u D (D ×ˢ I) from fun _ hx => ⟨hx,hz.2⟩))
  exact DFunLike.congr_fun (he.hasFDerivAt (hd.mem_nhds hz.1)).fderiv (Pi.single j 1)

lemma timeRate_bounds {D : Set (X M)} {I : Set ℝ} {v : ℕ → Fn M ℝ}
    (ht : UniqueDiffOn ℝ I) (h : JetBounds (D ×ˢ I) v) :
    JetBounds (D ×ˢ I) (fun i => timeRate M I (v i)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((0,1) : X M × ℝ)
  apply (h.deriv.post L).congr
  filter_upwards [h.smooth] with i hi z hz
  let u := fun t : ℝ => (z.1,t)
  have hu : HasFDerivAt u (ContinuousLinearMap.inr ℝ (X M) ℝ) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := ((hi.differentiableOn (by simp) (u z.2) hz).hasFDerivWithinAt.comp
    z.2 hu.hasFDerivWithinAt (show MapsTo u I (D ×ˢ I) from fun _ ht => ⟨hz.1,ht⟩))
  exact DFunLike.congr_fun (he.fderivWithin (ht _ hz.2)) 1

def logDensity (M : Manifold) (P : Fn M (Sq M)) (z : X M × ℝ) :=
  Real.log (Real.sqrt (P z).det)

def volumeDrift (M : Manifold) (P : Fn M (Sq M)) (j : Fin M.dim) (z : X M × ℝ) :=
  ∑ k, spatialRate M (logDensity M P) k z * (P z)⁻¹ k j

/-- Reversed operator in box coordinates. The density and inverse metric are
computed before the constant spatial scaling cancels the time scaling. -/
def heatOperator (M : Manifold) (I : Set ℝ) (P : Fn M (Sq M)) : Coeff M ℝ 1 where
  A z := ((P z)⁻¹ : Sq M)
  B z j _ _ := (∑ k, spatialRate M (fun x => (P x)⁻¹ k j) k z) + volumeDrift M P j z
  C z _ _ := -timeRate M I (logDensity M P) z

structure MetricBounds (M : Manifold) (S : Set (X M × ℝ)) (P : ℕ → Fn M (Sq M)) : Prop where
  unique : UniqueDiffOn ℝ S
  entries : ∀ j k, JetBounds S (fun i z => P i z j k)
  lower : ∃ m : ℝ, 0 < m ∧ ∀ᶠ i in atTop, ∀ z ∈ S, m ≤ (P i z).det

namespace MetricBounds
variable {S : Set (X M × ℝ)} {P : ℕ → Fn M (Sq M)}
lemma inv (h : MetricBounds M S P) (j k : Fin M.dim) :
    JetBounds S (fun i z => (P i z)⁻¹ j k) := by
  obtain ⟨m,hm,hb⟩ := h.lower
  exact JetBounds.inverse_entry h.unique h.entries hm hb j k

lemma density (h : MetricBounds M S P) :
    JetBounds S (fun i => logDensity M (P i)) := by
  obtain ⟨m,hm,hb⟩ := h.lower
  exact (JetBounds.determinant h.unique h.entries).positive_comp hm hb
    (g := fun t => Real.log (Real.sqrt t)) ((contDiffOn_id.sqrt (fun x hx =>
      ne_of_gt hx)).log (fun x hx => (Real.sqrt_pos.mpr hx).ne'))

variable {D : Set (X M)} {I : Set ℝ}

lemma drift (h : MetricBounds M (D ×ˢ I) P) (hd : IsOpen D) (j : Fin M.dim) :
    JetBounds (D ×ˢ I) (fun i => volumeDrift M (P i) j) := by
  unfold volumeDrift
  exact JetBounds.sum h.unique _ (fun k => (spatialRate_bounds hd h.density k).mul (h.inv k j))

lemma first (h : MetricBounds M (D ×ˢ I) P) (hd : IsOpen D) (j : Fin M.dim) :
    JetBounds (D ×ˢ I) (fun i z => (heatOperator M I (P i)).B z j 0 0) :=
  (JetBounds.sum h.unique Finset.univ (fun k => spatialRate_bounds hd (h.inv k j) k)).add
    (h.drift hd j)

lemma potential (h : MetricBounds M (D ×ˢ I) P) (ht : UniqueDiffOn ℝ I) :
    JetBounds (D ×ˢ I) (fun i z => (heatOperator M I (P i)).C z 0 0) :=
  (timeRate_bounds ht h.density).post (-ContinuousLinearMap.id ℝ ℝ)

end MetricBounds

abbrev unitSpace (M : Manifold) := Metric.ball (0 : X M) 1
abbrev unitTime := Icc (-1 : ℝ) 0

lemma unit_subset (W : Patch M a b) : unitSpace M ×ˢ unitTime ⊆ patchSlab W := by
  intro z hz
  refine ⟨?_,le_trans ?_ hz.2.1,hz.2.2⟩
  · change WithLp.toLp 2 z.1 ∈ Metric.ball (0 : Space M.dim) W.radius
    rw [Metric.mem_ball,dist_zero_right]
    exact (W.fits z.1 (by simpa [unitSpace] using hz.1)).trans (by linarith [W.big])
  · nlinarith [W.big]

lemma unitUnique (M : Manifold) : UniqueDiffOn ℝ (unitSpace M ×ˢ unitTime) :=
  Metric.isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc (by norm_num))

lemma unit_control {v : ℕ → Fn M ℝ} (W : Patch M a b)
    (h : JetBounds (patchSlab W) v) (k : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in atTop, controlled (M := M)
      (unitSpace M) unitTime k (1/2) H (v i) := by
  have hv := h.mono (unitUnique M) (unit_subset W)
  have ht : UniqueDiffOn ℝ unitTime := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨C,hC,hb⟩ := hv.norm_bound Metric.isOpen_ball.uniqueDiffOn ht
    ((convex_ball _ _).prod (convex_Icc _ _)) k (1/2) (by norm_num) (by norm_num)
  exact ⟨C,hC,(hv.regular Metric.isOpen_ball.uniqueDiffOn ht k).and hb⟩

lemma operator_bounds (W : Patch M a b) {P : ℕ → Fn M (Sq M)}
    (h : MetricBounds M (patchSlab W) P) {l L : ℝ}
    (he : ∀ᶠ i in atTop, ∀ z ∈ patchSlab W, elliptic (M := M) l L ((P i z)⁻¹ : Sq M)) (k : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in atTop, bounds (unitSpace M) unitTime k (1/2) l L H
      (heatOperator M (boxTimes W) (P i)) := by
  let T := (Fin M.dim × Fin M.dim) ⊕ Fin M.dim ⊕ Unit
  let v : T → ℕ → Fn M ℝ
    | .inl (j,r) => fun i z => (P i z)⁻¹ j r
    | .inr (.inl j) => fun i z => (heatOperator M (boxTimes W) (P i)).B z j 0 0
    | .inr (.inr _) => fun i z => (heatOperator M (boxTimes W) (P i)).C z 0 0
  have hv : ∀ j, JetBounds (patchSlab W) (v j) := by
    rintro (⟨j,r⟩|j|u)
    · exact h.inv j r
    · exact h.first (boxOpen W) j
    · exact h.potential (boxTimes_unique W)
  obtain ⟨H,hH,hb⟩ := JetBounds.finite_bounds (P := fun j B i =>
      controlled (M := M) (unitSpace M) unitTime k (1/2) B (v j i))
    (fun j => unit_control W (hv j) k)
    (fun _ _ _ _ hbc h' => ⟨h'.1,h'.2.trans (ENNReal.ofReal_le_ofReal hbc)⟩)
  refine ⟨H,hH,?_⟩
  filter_upwards [he,hb] with i hi hbi
  exact ⟨fun z hz => hi _ (unit_subset W hz),fun j r => hbi (.inl (j,r)),
    fun j _ _ => hbi (.inr (.inl j)),fun _ _ => hbi (.inr (.inr ()))⟩

lemma finite_sample (W : Patch M a b) (u : Scalar M.dim)
    (hu : ContDiffOn ℝ ∞ u (boxTimes W ×ˢ Metric.closedBall 0 W.radius)) :
    let v : Fn M ℝ := fun z => u (z.2,WithLp.toLp 2 z.1)
    Regular (M := M) (unitSpace M) unitTime 2 v ∧
    localNorm (M := M) (unitSpace M) unitTime 2 (1/2) v < ⊤ ∧
    ∃ S : ℝ, supCost (M := M) (unitSpace M ×ˢ unitTime) v ≤ ENNReal.ofReal S := by
  intro v
  let K := Metric.closedBall (0 : X M) 1 ×ˢ unitTime
  let j : X M × ℝ → Point M.dim := fun z => (z.2,WithLp.toLp 2 z.1)
  have hj : ContDiff ℝ ∞ j := contDiff_snd.prodMk (PiLp.contDiff_toLp.comp contDiff_fst)
  have hm : MapsTo j K (boxTimes W ×ˢ Metric.closedBall 0 W.radius) := by
    have h : MapsTo j (unitSpace M ×ˢ unitTime) (boxTimes W ×ˢ Metric.closedBall 0 W.radius) :=
      fun z hz => ⟨(unit_subset W hz).2, Metric.ball_subset_closedBall (unit_subset W hz).1⟩
    have hc : closure (unitSpace M ×ˢ unitTime) = K := by
      rw [closure_prod_eq, closure_ball _ one_ne_zero, isClosed_Icc.closure_eq]
    rw [← hc]
    exact closure_minimal h ((isClosed_Icc.prod Metric.isClosed_closedBall).preimage hj.continuous)
  have ht : UniqueDiffOn ℝ unitTime := uniqueDiffOn_Icc (by norm_num)
  have hd : UniqueDiffOn ℝ (Metric.closedBall (0 : X M) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩
  have hb : JetBounds K (fun _ => v) := JetBounds.fixed (hd.prod ht)
    ((isCompact_closedBall _ _).prod isCompact_Icc) (hu.comp hj.contDiffOn hm)
  have h := hb.mono (unitUnique M) (Set.prod_mono Metric.ball_subset_closedBall (Subset.refl _))
  obtain ⟨C,_,hC⟩ := h.norm_bound Metric.isOpen_ball.uniqueDiffOn ht
    ((convex_ball _ _).prod (convex_Icc _ _)) 2 (1/2) (by norm_num) (by norm_num)
  obtain ⟨B,_,hB⟩ := h.values
  obtain ⟨i,hi,hc,hb'⟩ := ((h.regular Metric.isOpen_ball.uniqueDiffOn ht 2).and (hC.and hB)).exists
  exact ⟨hi,hc.trans_lt ENNReal.ofReal_lt_top,B,iSup_le fun x => iSup_le fun hx =>
    ENNReal.ofReal_le_ofReal (hb' x hx)⟩

lemma sample_bounds (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    (hc : Pointed.flowAlong C J G (Icc a b) g) (W : Patch M a b) :
    MetricBounds M (patchSlab W) (fun i => sampleMetric W (C.map i) (G i)) := by
  refine ⟨slab_unique W,metric_bounds C hc W,?_⟩
  obtain ⟨m,hm,hb⟩ := patchDensity C hc W
  refine ⟨m^2,by positivity,?_⟩
  filter_upwards [hb] with i hi z hz
  have he : m ≤ Real.sqrt (sampleMetric W (C.map i) (G i) z).det :=
    hi (patchLoc W z) ⟨interior_subset (patchLoc_maps W hz).1,(patchLoc_maps W hz).2⟩
  exact (Real.le_sqrt hm.le (Real.sqrt_pos.mp (hm.trans_le he)).le).mp he

lemma sample_elliptic (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    (hc : Pointed.flowAlong C J G (Icc a b) g) (W : Patch M a b) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ᶠ i in atTop, ∀ z ∈ patchSlab W,
      elliptic (M := M) m m⁻¹ ((sampleMetric W (C.map i) (G i) z)⁻¹ : Sq M) := by
  obtain ⟨m,hm,hm',he⟩ := patchElliptic C hc W
  exact ⟨m,hm,hm',he.mono fun i hi z hz =>
    hi (patchLoc W z) ⟨interior_subset (patchLoc_maps W hz).1,(patchLoc_maps W hz).2⟩⟩

open Coordinates
open scoped _root_.Manifold

lemma density_rate {N : Manifold} (x : N) {n : ℕ} (hd : n = N.dim)
    (e : Fin n → Tangent N x) {G : ℝ → RiemannianMetric N} {J : Set ℝ}
    (hg : RicciFlow.IsFlow G J) {t : ℝ} (ht : t ∈ J) :
    let d := fun s => Real.sqrt (Matrix.of fun i j => (G s).g x (e i) (e j)).det
    HasDerivWithinAt d (-scalar (G t) x * d t) J t := by
  subst n
  intro d
  have he : d = fun s => |((basis x).toMatrix e).det| * volumeDensity (G s) x (basis x) := by
    funext s
    unfold d volumeDensity gram
    rw [bilinear_matrix (basis x) ((G s).g x) e,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      show ∀ a b : ℝ, a*b*a = a^2*b from fun a b => by ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
  rw [he]
  exact ((MetricVariation.volumeFlow x hg ht (basis x)).const_mul _).congr_deriv (by ring)

lemma sample_potential {N : Manifold} (hd : M.dim = N.dim) (W : Patch M a b)
    (F : M → N) {G : ℝ → RiemannianMetric N} {J : Set ℝ}
    (hg : RicciFlow.IsFlow G J)
    (ht : MapsTo (fun s => W.t - W.scale^2*s) (boxTimes W) J)
    {z : X M × ℝ} (hz : z ∈ patchSlab W) (hp : 0 < (sampleMetric W F G z).det) :
    (heatOperator M (boxTimes W) (sampleMetric W F G)).C z 0 0 =
      -(W.scale^2 * scalar (G (patchLoc W z).2) (compPatch W F z.1)) := by
  let y := (chart W.origin).symm (inPatch W z.1)
  let e := fun i => mfderiv M.model N.model F y (chartFrame W.origin y i)
  let d := fun t => Real.sqrt (sampleMetric W F G (z.1,t)).det
  let R := scalar (G (patchLoc W z).2) (compPatch W F z.1)
  have he : HasDerivWithinAt (fun s => W.t - W.scale^2*s) (-(W.scale^2)) (boxTimes W) z.2 := by
    simpa using (((hasDerivAt_id' z.2).const_mul (W.scale^2)).const_sub W.t).hasDerivWithinAt
      (s := boxTimes W)
  have h : HasDerivWithinAt d ((-R * d z.2) * -(W.scale^2)) (boxTimes W) z.2 :=
    by
      have hh := (density_rate (F y) hd e hg (ht hz.2)).comp z.2 he ht
      exact hh
  have hn : d z.2 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  apply congrArg Neg.neg
  exact ((h.log hn).congr_deriv (show -R * d z.2 * -(W.scale^2) / d z.2 = W.scale^2*R by
    field_simp)).derivWithin (boxTimes_unique W _ hz.2)

end IndexGeometry.GEO12.KernelInterior

end

noncomputable section
open Set Filter
open scoped ENNReal ContDiff Topology Manifold
namespace IndexGeometry.GEO12.KernelInterior
open WeakCylinders Sobolev Parabolic.Systems IndexGeometry.GEO12.Localization Flat Geometry Coordinates
variable {M N : Manifold} {A : ℕ → Manifold} {p : M} {q : ∀ i, A i} {a b : ℝ}

/-- Cancel the parabolic time factor against the inverse of the scaled Gram matrix. -/
lemma scaled_lap {n : ℕ} (hd : n = N.dim) {F : Box n → N} (g : RiemannianMetric N)
    {f : N → ℝ} (hf : ScalarOn N univ f) (c : ℝ) (hc : 0 < c)
    (P : Box n → Matrix (Fin n) (Fin n) ℝ) (V : Box n → Box n)
    {x : Box n} (hv : DifferentiableAt ℝ V x)
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, Box n) N.model ∞ F y ∧
      0 < (P y).det ∧
      (Matrix.of fun i j : Fin n => g.g (F y)
        (mfderiv 𝓘(ℝ, Box n) N.model F y (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Box n) N.model F y (Pi.single j 1))) = c • P y ∧
      ∀ i, V y i = ∑ j, (P y)⁻¹ i j * fderiv ℝ (f ∘ F) y (Pi.single j 1)) :
    c * laplacian g f (F x) = (∑ i, fderiv ℝ (fun y => V y i) x (Pi.single i 1)) +
      fderiv ℝ (fun y => Real.log (Real.sqrt (P y).det)) x (V x) := by
  subst n
  let e := Pi.basisFun ℝ (Fin N.dim)
  have he : ∀ᶠ y in 𝓝 x, localGram g F e y = c • P y := by
    filter_upwards [h] with y hy
    simpa only [localGram,e,Pi.basisFun_apply] using hy.2.2.1
  let := invertibleOfNonzero hc.ne'
  have hlap := laplacian_pull (F := F) (x := x) g e hf (c⁻¹ • V) (by
    filter_upwards [he,h] with y hey hy
    rw [hey]
    refine ⟨hy.1,?_,?_⟩
    · rw [Matrix.det_smul]
      exact (mul_pos (pow_pos hc _) hy.2.1).ne'
    · intro i
      rw [Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hy.2.1.ne'),invOf_eq_inv]
      simp only [e,Pi.basisFun_repr,Pi.basisFun_apply,Pi.smul_apply,smul_eq_mul,hy.2.2.2,
        Matrix.smul_apply,Finset.mul_sum,mul_assoc])
  have hl : (fun y => Real.log (Real.sqrt (localGram g F e y).det)) =ᶠ[𝓝 x]
      fun y => Real.log (Real.sqrt (c ^ N.dim)) + Real.log (Real.sqrt (P y).det) := by
    filter_upwards [he,h] with y hey hy
    rw [hey,Matrix.det_smul,Fintype.card_fin,Real.sqrt_mul (pow_pos hc _).le,
      Real.log_mul (Real.sqrt_pos.mpr (pow_pos hc _)).ne' (Real.sqrt_pos.mpr hy.2.1).ne']
  rw [hlap,hl.fderiv_eq,fderiv_const_smul hv, fderiv_const_add]
  simp only [e,Pi.basisFun_repr,Pi.basisFun_apply,smul_apply,Pi.smul_apply,
    Finsupp.smul_apply,map_smul,smul_eq_mul,← Finset.mul_sum,← mul_add,mul_inv_cancel_left₀ hc.ne',fderiv_apply hv]
  rfl

def flux (M : Manifold) (P : Fn M (Sq M)) (v : Fn M ℝ) (t : ℝ) (x : X M) (i : Fin M.dim) :=
  ∑ j, (P (x,t))⁻¹ i j * spatialRate M v j (x,t)

def traceFlux (M : Manifold) (P : Fn M (Sq M)) (v : Fn M ℝ) (z : X M × ℝ) :=
  ∑ i, fderiv ℝ (fun x => flux M P v z.2 x i) z.1 (Pi.single i 1)

lemma logFlux (P : Fn M (Sq M)) (v : Fn M ℝ) (z : X M × ℝ) :
    fderiv ℝ (fun y => logDensity M P (y,z.2)) z.1 (flux M P v z.2 z.1) =
      ∑ j, volumeDrift M P j z * spatialRate M v j z := by
  let L := fderiv ℝ (fun y => logDensity M P (y,z.2)) z.1
  have he := congrArg L ((Pi.basisFun ℝ (Fin M.dim)).sum_repr (flux M P v z.2 z.1))
  simp only [Pi.basisFun_repr,Pi.basisFun_apply,map_sum,map_smul,smul_eq_mul] at he
  refine he.symm.trans ?_
  simp only [volumeDrift,flux,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold spatialRate L
  ring

variable {P : Fn M (Sq M)} {v : Fn M ℝ} {z : X M × ℝ}

lemma rate_diff (hd : ContDiffAt ℝ ∞ (fun y => v (y,z.2)) z.1) (j : Fin M.dim) :
    DifferentiableAt ℝ (fun x => spatialRate M v j (x,z.2)) z.1 :=
  ((hd.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := (Pi.single j 1 : X M)))).differentiableAt (by simp)

lemma flux_diff (hd : ContDiffAt ℝ ∞ (fun y => v (y,z.2)) z.1)
    (ha : ∀ i j, DifferentiableAt ℝ (fun x => (P (x,z.2))⁻¹ i j) z.1) :
    DifferentiableAt ℝ (flux M P v z.2) z.1 := by
  apply differentiableAt_pi.mpr
  intro i
  exact DifferentiableAt.fun_sum fun j _ => (ha i j).mul (rate_diff (v := v) (z := z) hd j)

lemma trace_expand (hd : ContDiffAt ℝ ∞ (fun y => v (y,z.2)) z.1)
    (ha : ∀ i j, DifferentiableAt ℝ (fun x => (P (x,z.2))⁻¹ i j) z.1) :
    traceFlux M P v z =
      (∑ i, ∑ j, (P z)⁻¹ i j * d2 (M := M) (fun y => v (y,z.2)) z.1 i j) +
      ∑ j, (∑ i, spatialRate M (fun x => (P x)⁻¹ i j) i z) * spatialRate M v j z := by
  simp only [Finset.sum_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold flux
  have hh (j : Fin M.dim) (_ : j ∈ Finset.univ) := (ha i j).fun_mul (rate_diff (v := v) (z := z) hd j)
  rw [fderiv_fun_sum hh,sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (ha i j) (rate_diff (v := v) (z := z) hd j),
    add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul]
  exact congrArg (_ + ·) (mul_comm _ _)

def boxed (M : Manifold) (u : Scalar M.dim) : Fn M ℝ :=
  fun z => u (z.2,WithLp.toLp 2 z.1)

def flowRhs (W : Patch M a b) (P : Fn M (Sq M)) (v : Fn M ℝ) (z : X M × ℝ) :=
  traceFlux M P v z + (∑ j, volumeDrift M P j z * spatialRate M v j z) +
    (heatOperator M (boxTimes W) P).C z 0 0 * v z

structure SlabEquation (W : Patch M a b) (P : Fn M (Sq M)) (v : Fn M ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ v (patchSlab W)
  inverse : ∀ j k, ContDiffOn ℝ ∞ (fun z => (P z)⁻¹ j k) (patchSlab W)
  rate : ∀ z ∈ patchSlab W, HasDerivWithinAt (fun t => v (z.1,t))
    (flowRhs W P v z) (boxTimes W) z.2

lemma smooth_slice {W : Patch M a b} (h : ContDiffOn ℝ ∞ v (patchSlab W)) (hz : z ∈ patchSlab W) :
    ContDiffAt ℝ ∞ (fun y => v (y,z.2)) z.1 :=
  (h.comp (contDiffOn_id.prodMk contDiffOn_const)
    (show MapsTo (fun y => (y,z.2)) (boxSet W) (patchSlab W) from fun _ hy => ⟨hy,hz.2⟩)
    ).contDiffAt ((boxOpen W).mem_nhds hz.1)

lemma SlabEquation.solves_unit {W : Patch M a b} (h : SlabEquation W P v) :
    solves (unitSpace M) unitTime (heatOperator M (boxTimes W) P) (fun _ => v) (fun _ _ => 0) := by
  intro x hx t ht u
  have hz := unit_subset W (show (x,t) ∈ unitSpace M ×ˢ unitTime from ⟨hx,ht⟩)
  have hm : unitTime ⊆ boxTimes W := fun s hs => (unit_subset W
    (show (x,s) ∈ unitSpace M ×ˢ unitTime from ⟨hx,hs⟩)).2
  rw [((h.rate _ hz).mono hm).derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0) t ht)]
  unfold flowRhs
  rw [trace_expand (smooth_slice h.smooth hz) (fun i j =>
    (smooth_slice (h.inverse i j) hz).differentiableAt (by simp))]
  simp only [heatOperator, Fin.sum_univ_one, smul_eq_mul, add_zero,add_mul,Finset.sum_add_distrib]
  unfold spatialRate
  ring

lemma patch_lap (W : Patch M a b) {F : M → N} (he : M.dim = N.dim)
    (hF : ∀ x ∈ boxSet W, ContMDiffAt M.model N.model ∞ F ((chart W.origin).symm (inPatch W x)))
    {g : RiemannianMetric N} {f : N → ℝ} (hf : ScalarOn N univ f)
    (hz : z ∈ patchSlab W) (hp : ∀ y ∈ boxSet W, P (y,z.2) = pullMatrix W F g y)
    (hu : (fun y => v (y,z.2)) = f ∘ compPatch W F)
    (hpos : ∀ y ∈ boxSet W, 0 < (P (y,z.2)).det)
    (hd : DifferentiableAt ℝ (flux M P v z.2) z.1) :
    W.scale^2 * laplacian g f (compPatch W F z.1) =
      traceFlux M P v z + ∑ j, volumeDrift M P j z * spatialRate M v j z := by
  rw [← logFlux]
  apply scaled_lap he g hf _ (sq_pos_of_pos W.pos) (fun y => P (y,z.2)) _ hd
  filter_upwards [(boxOpen W).mem_nhds hz.1] with x hx
  have hx' := inPatch_mem W (subset_closure hx)
  have hs := hF x hx
  refine ⟨?_, hpos x hx,?_,?_⟩
  · have h₁ : ContDiff ℝ ∞ (inPatch W) := by unfold inPatch; fun_prop
    have h₂ : ContMDiffAt 𝓘(ℝ, X M) M.model ∞ (chart W.origin).symm (inPatch W x) := (contMDiffOn_extChartAt_symm (I := M.model) W.origin).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hx')
    exact hs.comp x (h₂.comp x h₁.contDiffAt.contMDiffAt)
  · rw [hp _ hx]
    ext i j
    simp only [Matrix.of_apply, (compPatch_deriv hx' (hs.mdifferentiableAt (by simp))).2,
      Matrix.smul_apply, smul_eq_mul, sq, mul_assoc]
    erw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    rfl
  · intro i
    rw [← hu]
    rfl

lemma sample_equation (C : Pointed.Comparison p q) {J : ℕ → Set ℝ}
    {G : ∀ i, ℝ → RiemannianMetric (A i)} {g : ℝ → RiemannianMetric M}
    {u : ∀ i, ℝ → A i → ℝ} (hc : Pointed.flowAlong C J G (Icc a b) g)
    (hu : kernels G J b u) (W : Patch M a b) :
    ∀ᶠ i in atTop, SlabEquation W (sampleMetric W (C.map i) (G i))
      (boxed M (samples C u W i)) := by
  have h := sample_bounds C hc W
  obtain ⟨m,hm,hb⟩ := h.lower
  have hinv : ∀ᶠ i in atTop, ∀ j k, ContDiffOn ℝ ∞
      (fun z => (sampleMetric W (C.map i) (G i) z)⁻¹ j k) (patchSlab W) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (h.inv j k).smooth
  filter_upwards [hinv,hb,C.pointedEmbedding,patchDomains C W,sample_heat C hc hu W,
    sample_smooth C hc hu W,hc.1 _ isCompact_Icc (Subset.refl _)] with i hi hpos he hD ht hs hJ
  let v := boxed M (samples C u W i)
  let P := sampleMetric W (C.map i) (G i)
  have hv : ContDiffOn ℝ ∞ v (patchSlab W) :=
    hs.comp (contDiffOn_snd.prodMk (PiLp.contDiff_toLp.contDiffOn.comp contDiffOn_fst
      (mapsTo_univ _ _))) (fun z hz => ⟨hz.2,Metric.ball_subset_closedBall hz.1⟩)
  refine ⟨hv,hi,?_⟩
  intro z hz
  have hmJ : MapsTo (fun s => W.t - W.scale^2*s) (boxTimes W) (J i) :=
    fun _ hs => hJ (patch_time W hs).1
  have hf : ScalarOn (A i) univ (u i (patchLoc W z).2) :=
    (hu i).2.1.1.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨⟨hmJ hz.2,(patch_time W hz.2).2⟩,mem_univ _⟩)
  have hd := flux_diff (v := v) (P := P) (z := z) (smooth_slice hv hz)
    (fun j k => (smooth_slice (hi j k) hz).differentiableAt (by simp))
  have hl := patch_lap (P := P) (v := v) (g := G i (patchLoc W z).2) W (F := C.map i) he.1 (fun x hx =>
    he.2.2.2.1.contMDiffAt ((C.opened i).mem_nhds (hD _ (interior_subset (inPatch_interior W hx)))))
    hf hz (fun _ _ => rfl) rfl (fun y hy => hm.trans_le (hpos _ ⟨hy,hz.2⟩)) hd
  have hr := sample_potential he.1 W (C.map i) (hu i).1 hmJ hz (hm.trans_le (hpos z hz))
  have hh : HasDerivWithinAt (fun t => v (z.1,t))
      (W.scale^2 * (laplacian (G i (patchLoc W z).2) (u i (patchLoc W z).2) (compPatch W (C.map i) z.1) -
        scalar (G i (patchLoc W z).2) (compPatch W (C.map i) z.1) * v z)) (boxTimes W) z.2 :=
    (ht z.2 hz.2 (WithLp.toLp 2 z.1)).2
  apply hh.congr_deriv
  rw [mul_sub, hl, flowRhs,hr]
  change _ = _ + _ * v z
  ring

end IndexGeometry.GEO12.KernelInterior

end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
namespace IndexGeometry.GEO12.KernelInterior
open WeakCylinders Sobolev Parabolic.Systems IndexGeometry.GEO12.Localization Flat Geometry Coordinates
variable {M : Manifold} {A : ℕ → Manifold} {p : M} {q : ∀ i, A i} {a b : ℝ}
variable {P : Fn M (Sq M)} {W : Patch M a b} {u : Scalar M.dim}

def boxPoint (M : Manifold) (z : Point M.dim) : X M × ℝ := (z.2.ofLp,z.1)

lemma boxPoint_mem (W : Patch M a b) : MapsTo (boxPoint M) (Q W.radius 0) (patchSlab W) := by
  intro z hz
  have he : z.1 ∈ Ioo (-(W.radius^2)) 0 := by simpa using hz.1
  exact ⟨hz.2,Ioo_subset_Icc_self he⟩

def boxDiffusion (M : Manifold) (P : Fn M (Sq M)) : Diffusion M.dim :=
  fun z => asDiffusion M ((P (boxPoint M z))⁻¹ : Sq M)

def boxDrift (M : Manifold) (P : Fn M (Sq M)) : WeakCylinders.Field M.dim :=
  fun z => WithLp.toLp 2 (fun j => volumeDrift M P j (boxPoint M z))

def boxFlux (M : Manifold) (P : Fn M (Sq M)) (u : Scalar M.dim)
    (i : Fin M.dim) (s : ℝ) (x : Space M.dim) :=
  flux M P (boxed M u) s x.ofLp i

lemma boxGradient {z : Point M.dim} (h : DifferentiableAt ℝ u z) (j : Fin M.dim) :
    spatialRate M (boxed M u) j (boxPoint M z) = spaceGradient u z j := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).symm.toContinuousLinearMap
  have hd : HasFDerivAt (fun y => (z.1,L y)) ((0 : X M →L[ℝ] ℝ).prod L) z.2.ofLp :=
    (hasFDerivAt_const _ _).prodMk L.hasFDerivAt
  have hh := h.hasFDerivAt.comp z.2.ofLp hd
  rw [← EuclideanSpace.inner_basisFun_real, gradient_pair,EuclideanSpace.basisFun_apply]
  exact DFunLike.congr_fun hh.fderiv (Pi.single j 1)

lemma flux_coord {z : Point M.dim} (h : DifferentiableAt ℝ u z) (j : Fin M.dim) :
    (boxDiffusion M P z (spaceGradient u z)) j = boxFlux M P u j z.1 z.2 := by
  change (P (boxPoint M z))⁻¹.mulVec (spaceGradient u z).ofLp j =
    flux M P (boxed M u) (boxPoint M z).2 (boxPoint M z).1 j
  unfold flux
  simp only [boxGradient h]
  rfl

lemma SlabEquation.flux_smooth (h : SlabEquation W P (boxed M u))
    {s : ℝ} (hs : s ∈ boxTimes W) (j : Fin M.dim) :
    ContDiffOn ℝ ∞ (fun x => flux M P (boxed M u) s x j) (boxSet W) := by
  have he : MapsTo (fun x => (x,s)) (boxSet W) (patchSlab W) := fun _ hx => ⟨hx,hs⟩
  have hv := h.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) he
  unfold flux
  apply ContDiffOn.sum
  intro k _
  exact ((h.inverse j k).comp (contDiffOn_id.prodMk contDiffOn_const) he).mul
    ((hv.fderiv_of_isOpen (boxOpen W) (m := ∞) (by simp)).clm_apply contDiffOn_const)

lemma SlabEquation.trace (h : SlabEquation W P (boxed M u))
    {z : Point M.dim} (hz : z ∈ Q W.radius 0) :
    traceFlux M P (boxed M u) (boxPoint M z) =
      ∑ j, fderiv ℝ (boxFlux M P u j z.1) z.2 (EuclideanSpace.basisFun (Fin M.dim) ℝ j) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).toContinuousLinearMap
  have hx := boxPoint_mem W hz
  have hd := ((h.flux_smooth hx.2 j).contDiffAt ((boxOpen W).mem_nhds hx.1)).differentiableAt
    (by simp)
  have hh := hd.hasFDerivAt.comp z.2 L.hasFDerivAt
  rw [EuclideanSpace.basisFun_apply]
  exact (DFunLike.congr_fun hh.fderiv (PiLp.single 2 j 1)).symm

lemma SlabEquation.point_rate (h : SlabEquation W P (boxed M u))
    {z : Point M.dim} (hz : z ∈ Q W.radius 0) (hd : DifferentiableAt ℝ u z) :
    fderiv ℝ u z (1,0) =
      (∑ j, fderiv ℝ (boxFlux M P u j z.1) z.2 (EuclideanSpace.basisFun (Fin M.dim) ℝ j)) +
      ⟪boxDrift M P z, spaceGradient u z⟫_ℝ +
      (heatOperator M (boxTimes W) P).C (boxPoint M z) 0 0 * u z := by
  have ht : z.1 ∈ Ioo (-(W.radius^2)) 0 := by simpa using hz.1
  have hd' := hd.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  have hr := (h.rate _ (boxPoint_mem W hz)).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have he : fderiv ℝ u z (1,0) = flowRhs W P (boxed M u) (boxPoint M z) := hd'.unique hr
  rw [he,flowRhs,h.trace hz,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  simp only [boxGradient hd]
  rfl

lemma SlabEquation.weak (h : SlabEquation W P (boxed M u))
    {l L d H : ℝ} (_hd : 0 ≤ d) (hH : 0 ≤ H)
    (hu : ContDiffOn ℝ ∞ u (boxTimes W ×ˢ Metric.closedBall 0 W.radius))
    (hn : ∀ t ∈ boxTimes W, ∀ x, 0 ≤ u (t,x))
    (hc : Coefficients (Q W.radius 0) l L d (boxDiffusion M P) (boxDrift M P))
    (hb : ∀ z ∈ patchSlab W, (heatOperator M (boxTimes W) P).C z 0 0 ≤ H) :
    heatSubsolution W.radius l L (W.radius*d) (H*W.radius^2) 0 u := by
  have hs : cylinder W.radius (0 : Point M.dim) ⊆ boxTimes W ×ˢ Metric.closedBall 0 W.radius := by
    simpa [cylinder,boxTimes] using Set.prod_mono
      (Ioc_subset_Icc_self (a := -(W.radius^2)) (b := (0 : ℝ)))
      (Metric.ball_subset_closedBall (x := (0 : Space M.dim)) (ε := W.radius))
  have hq : Q W.radius (0 : Point M.dim) ⊆ cylinder W.radius 0 :=
    Set.prod_mono Ioo_subset_Ioc_self (Subset.refl _)
  have ho := openQ W.radius (0 : Point M.dim)
  have hw : ContDiffOn ℝ 1 u (Q W.radius 0) := (hu.mono (hq.trans hs)).of_le (by simp)
  have hdu (z) (hz : z ∈ Q W.radius (0 : Point M.dim)) :=
    (hw.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  refine ⟨hu.continuousOn.mono hs,fun z hz => hn _ (hs hz).1 _,_,_,d,H,le_rfl,hH,le_rfl,hc,
    spaceGradient u,energy_of_smooth ho _ hw,?_⟩
  intro φ hp hφ
  let e := EuclideanSpace.basisFun (Fin M.dim) ℝ
  refine slice_residual isOpen_Ioo Metric.isOpen_ball hw e (boxFlux M P u) ?_ ?_ ?_ hp hφ
  · intro t ht j
    have ht' : t ∈ boxTimes W := Ioo_subset_Icc_self (by simpa using ht)
    exact ((h.flux_smooth ht' j).comp PiLp.contDiff_ofLp.contDiffOn
      (fun x hx => hx)).of_le (by simp)
  · intro z hz T
    let S := T.comp (ContinuousLinearMap.inr ℝ ℝ (Space M.dim))
    have he := congrArg S (e.sum_repr (boxDiffusion M P z (spaceGradient u z)))
    simp only [map_sum,map_smul,smul_eq_mul] at he
    refine he.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (· * S (e j)) (flux_coord (P := P) (hdu z hz) j)
  · intro z hz
    rw [h.point_rate hz (hdu z hz),add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hb _ (boxPoint_mem W hz)) (hn _ (hs (hq hz)).1 _)))

lemma MetricBounds.weak_bounds {P : ℕ → Fn M (Sq M)} (h : MetricBounds M (patchSlab W) P)
    {l L : ℝ} (hl : 0 < l) (hlL : l ≤ L)
    (he : ∀ᶠ i in atTop, ∀ z ∈ patchSlab W, elliptic (M := M) l L ((P i z)⁻¹ : Sq M)) :
    ∃ d H : ℝ, 0 ≤ d ∧ 0 ≤ H ∧ ∀ᶠ i in atTop,
      Coefficients (Q W.radius 0) l L d (boxDiffusion M (P i)) (boxDrift M (P i)) ∧
      ∀ z ∈ patchSlab W, (heatOperator M (boxTimes W) (P i)).C z 0 0 ≤ H := by
  obtain ⟨H,hH,hb⟩ := (h.potential (boxTimes_unique W)).values
  obtain ⟨D,hD,hd⟩ := JetBounds.finite_bounds
    (P := fun j C i => ∀ z ∈ patchSlab W, ‖volumeDrift M (P i) j z‖ ≤ C)
    (fun j => (h.drift (boxOpen W) j).values)
    (fun _ _ _ _ hbc hu z hz => (hu z hz).trans hbc)
  have hinv : ∀ᶠ i in atTop, ∀ j k, ContinuousOn
      (fun z => (P i z)⁻¹ j k) (patchSlab W) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (h.inv j k).smooth.mono fun i hi => hi.continuousOn
  have hB : ∀ᶠ i in atTop, ∀ j, ContinuousOn (volumeDrift M (P i) j) (patchSlab W) :=
    eventually_all.mpr fun j => (h.drift (boxOpen W) j).smooth.mono fun i hi => hi.continuousOn
  let d := Real.sqrt (∑ _ : Fin M.dim, D^2)
  refine ⟨d,H,Real.sqrt_nonneg _,hH,?_⟩
  filter_upwards [he,hb,hd,hinv,hB] with i hi hbi hdi hai hci
  have hq := (openQ W.radius (0 : Point M.dim)).measurableSet
  have hp : Continuous (boxPoint M) :=
    ((PiLp.continuous_ofLp _ _).comp continuous_snd).prodMk continuous_fst
  have h₁ : ContinuousOn (fun z => ((P i z)⁻¹ : Sq M)) (patchSlab W) :=
    by apply continuousOn_pi.mpr; intro j; apply continuousOn_pi.mpr; exact hai j
  have h₂ : ContinuousOn (boxDiffusion M (P i)) (Q W.radius 0) :=
    (asDiffusion M).continuous_of_finiteDimensional.comp_continuousOn
      (h₁.comp hp.continuousOn (boxPoint_mem W))
  have h₃ : ContinuousOn (boxDrift M (P i)) (Q W.radius 0) :=
    (PiLp.continuous_toLp _ _).comp_continuousOn
      ((continuousOn_pi.mpr hci).comp hp.continuousOn (boxPoint_mem W))
  refine ⟨⟨hl,hlL,Real.sqrt_nonneg _,h₂.aestronglyMeasurable hq,h₃.aestronglyMeasurable hq,?_⟩,
    fun z hz => (le_abs_self _).trans (hbi z hz)⟩
  filter_upwards [ae_restrict_mem hq] with z hz
  refine ⟨?_,diffusion_bounds (hi _ (boxPoint_mem W hz))⟩
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hdi j _ (boxPoint_mem W hz)) 2)

theorem geometricWindows_theorem : geometricWindows := by
  intro M A p q C J G a b g u hc hu W
  let P := fun i => sampleMetric W (C.map i) (G i)
  have hP : MetricBounds M (patchSlab W) P := sample_bounds C hc W
  obtain ⟨l,hl,hl',he⟩ := sample_elliptic C hc W
  have hL := hl'.trans ((one_le_inv₀ hl).mpr hl')
  obtain ⟨d,H,hd,hH,hw⟩ := hP.weak_bounds hl hL he
  obtain ⟨m,hm,hM⟩ := sample_mass C hc hu W
  have hr : 0 < W.radius := by linarith [W.big]
  have hEq := sample_equation C hc hu W
  have hS := sample_smooth C hc hu W
  refine ⟨l,l⁻¹,W.radius*d,H*W.radius^2,m,W.radius,1,hl,hL,by positivity,by positivity,
    hm,one_pos,?_,W.fits,W.big,?_⟩
  · filter_upwards [hw,hM,hEq,hS,sample_heat C hc hu W] with i hi hmi hEq' hs ht
    refine ⟨hEq'.weak hd hH hs (fun t ht' x => (ht t ht' x).1) hi.1 hi.2,
      fun _ => m,fun _ _ => le_rfl,hmi.1,?_⟩
    intro s hs'
    rw [ENNReal.ofReal_one]
    exact hmi.2 s (Ioo_subset_Icc_self hs')
  · intro k
    obtain ⟨B,hB,hb⟩ := operator_bounds W hP he k
    refine ⟨B,hB,?_⟩
    filter_upwards [hb,hEq,hS] with i hi heq hs
    obtain ⟨hr',hn,S,hc'⟩ := finite_sample W _ hs
    exact ⟨S,⟨_,hi,heq.solves_unit⟩,hr',hn,hc'⟩

theorem geometricCompactness_theorem : geometricCompactness :=
  extraction_of_geometricWindows geometricWindows_theorem

end IndexGeometry.GEO12.KernelInterior

end
