import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletDataEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletDataComparison

open MeasureTheory Filter Set Topology
noncomputable section
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.DirichletKernels.SmoothData
open RicciFlow Geometry Galerkin KernelDuality

set_option maxHeartbeats 200000

section Abstract
variable {X H : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {J : H →L[ℝ] Lp ℝ 2 μ} {a b : ℝ}
  {F : ℝ → H →L[ℝ] ℝ} {z : ℝ → H} {U : ℝ → Lp ℝ 2 μ}

/-- A coercive residual estimate on approximate tests supplies both estimates
needed in the convex chain rule. The approximation may depend on the time. -/
lemma coercive_lift {ι : Type} {l : Filter ι} [l.NeBot]
    {y : ι → H} {v : Lp ℝ 2 μ} {f : ι → H →L[ℝ] ℝ} {L : H →L[ℝ] ℝ}
    {r : ι → ℝ} {D C : ℝ} (hD : 0 < D)
    (hv : Tendsto (fun i => J (y i)) l (𝓝 v))
    (hf : Tendsto f l (𝓝 L)) (hr : Tendsto r l (𝓝 (C * ‖v‖^2)))
    (he : ∀ᶠ i in l, ‖y i‖^2 ≤ D * (f i (y i) + r i)) :
    ∃ u, J u = v ∧ ‖u‖^2 ≤ D^2 * ‖L‖^2 + 2*D*(C * ‖v‖^2) + 1 ∧
      -L u ≤ C * ‖v‖^2 := by
  let K := D^2 * ‖L‖^2 + 2*D*(C * ‖v‖^2) + 1
  have ht := ((hf.norm.pow 2).const_mul (D^2)).add (hr.const_mul (2*D))
  have hb : ∀ᶠ i in l, ‖y i‖^2 ≤ K := by
    filter_upwards [he,ht.eventually (gt_mem_nhds (show _ < K by unfold K; linarith))] with i hi h
    have h1 := (le_abs_self (f i (y i))).trans ((f i).le_opNorm (y i))
    nlinarith [mul_le_mul_of_nonneg_left h1 hD.le,sq_nonneg (‖y i‖ - D * ‖f i‖)]
  obtain ⟨u,hu,hn,hl⟩ := limit_lift (y := y) (B := Real.sqrt K)
    (hb.mono fun i hi => Real.le_sqrt_of_sq_le hi) hv hf hr (he.mono fun i hi => by
      linarith [nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hi) hD])
  obtain ⟨i,hi⟩ := hb.exists
  exact ⟨u,hu,(Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hi)).mp hn,hl⟩

lemma compare_approx {P : ℝ → Lp ℝ 2 μ} {R : ℝ → H →L[ℝ] ℝ}
    {D C σ : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (traj : Trajectory J a b z F U) (cp : ContinuousOn P (Icc a b))
    (mr : MemLp R 2 (volume.restrict (Icc a b)))
    (pr : ∀ y, ∀ t ∈ Icc a b, inner ℝ (J y) (P t) =
      inner ℝ (J y) (P a) + ∫ r in a..t, R r y)
    (init : ∀ᵐ x ∂μ, σ * U a x ≤ P a x)
    (approx : ∀ t ∈ Ioo a b, ∃ (y : ℕ → H) (f : ℕ → H →L[ℝ] ℝ) (r : ℕ → ℝ),
      Tendsto (fun i => J (y i)) atTop (𝓝 (Lp.posPart (σ • J (z t) - P t))) ∧
      Tendsto f atTop (𝓝 (σ • F t + R t)) ∧
      Tendsto r atTop (𝓝 (C * ‖Lp.posPart (σ • J (z t) - P t)‖^2)) ∧
      ∀ i, ‖y i‖^2 ≤ D * (f i (y i) + r i)) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, σ * U t x ≤ P t x := by
  let V := fun t => σ • U t - P t
  let L := fun t => σ • F t + R t
  let K := fun t => D^2 * ‖L t‖^2 + 2*D*(C * ‖Lp.posPart (V t)‖^2) + 1
  have cv : ContinuousOn V (Icc a b) := ((continuousOn_const (c := σ)).smul traj.cont).sub cp
  have ml : MemLp L 2 (volume.restrict (Icc a b)) := (traj.dual.const_smul σ).add mr
  have ik : IntegrableOn K (Icc a b) := by
    have i : IntegrableOn (fun t => ‖L t‖^2) (Icc a b) := by
      simp only [sq]
      exact ml.norm.integrable_mul ml.norm
    have j : ContinuousOn (fun t => ‖Lp.posPart (V t)‖^2) (Icc a b) :=
      (Lp.continuous_posPart.comp_continuousOn cv).norm.pow 2
    exact ((i.const_mul (D^2)).add ((j.integrableOn_Icc.const_mul C).const_mul (2*D))).add
      ((continuousOn_const (c := (1:ℝ))).integrableOn_Icc)
  have eq (t : ℝ) : (∀ᵐ x ∂μ, V t x ≤ 0) ↔ ∀ᵐ x ∂μ, σ * U t x ≤ P t x := by
    apply eventually_congr
    filter_upwards [Lp.coeFn_sub (σ • U t) (P t),Lp.coeFn_smul σ (U t)] with x hx hy
    simp only [V,hx,Pi.sub_apply,hy,Pi.smul_apply,smul_eq_mul,sub_nonpos]
  intro t ht
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  apply (eq t).mp
  refine positive_comparison (J := J) (U := V) (F := L) (K := K) ht.1 hC (cv.mono sub) ((eq a).mpr init)
    (ik.mono_set sub) (ml.mono_measure (Measure.restrict_mono sub le_rfl)) ?_ ?_
  · intro y s hs
    have h := sub hs
    have i : IntervalIntegrable (fun r => R r y) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).mpr
        ((mr.integrable (by norm_num)).apply_continuousLinearMap y)
    have j : uIcc a s ⊆ uIcc a b := by
      rw [uIcc_of_le h.1,uIcc_of_le (ht.1.trans ht.2)]
      exact Icc_subset_Icc_right h.2
    simp only [V,L,inner_sub_right,real_inner_smul_right,traj.test y s h,pr y s h,
      add_apply,smul_apply,smul_eq_mul]
    have iF : IntervalIntegrable (fun r => F r y) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).mpr
        ((traj.dual.integrable (by norm_num)).apply_continuousLinearMap y)
    rw [intervalIntegral.integral_add ((iF.mono_set j).const_mul σ)
      (i.mono_set j),intervalIntegral.integral_const_mul]
    ring
  · apply ae_restrict_of_ae_restrict_of_subset sub
    have hi : ∀ᵐ r ∂volume.restrict (Icc a b), r ∈ Ioo a b := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hi,traj.repr] with r hr he
    obtain ⟨y,f,k,hy,hf,hk,h⟩ := approx r hr
    have hv : V r = σ • J (z r) - P r := by simp only [V,he]
    simp only [K,hv]
    exact coercive_lift (J := J) (y := y) (C := C) hD hy hf hk (Eventually.of_forall h)

end Abstract

namespace Truncation
open Real

def cut (ε x : ℝ) := x * smoothTransition (x / ε - 1)

lemma smooth (ε : ℝ) : ContDiff ℝ ∞ (cut ε) :=
  contDiff_id.mul (smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const))

lemma vanish {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ ε) : cut ε x = 0 := by
  rw [cut,smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hε).mpr hx)),mul_zero]

lemma full {ε x : ℝ} (hε : 0 < ε) (hx : 2*ε ≤ x) : cut ε x = x := by
  rw [cut,smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hε).mpr hx]),mul_one]

lemma approx {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ cut ε x ∧ cut ε x ≤ max x 0 ∧ max x 0 - cut ε x ≤ 2*ε := by
  by_cases hn : x ≤ 0
  · rw [vanish hε (hn.trans hε.le),max_eq_right hn]
    exact ⟨le_rfl,le_rfl,by linarith⟩
  rw [max_eq_left (le_of_not_ge hn)]
  by_cases hx : 2*ε ≤ x
  · rw [full hε hx]
    exact ⟨by linarith,le_rfl,by linarith⟩
  have hp := mul_nonneg (not_le.mp hn).le (smoothTransition.nonneg (x / ε - 1))
  exact ⟨hp,mul_le_of_le_one_right (not_le.mp hn).le (smoothTransition.le_one _),by unfold cut; linarith⟩

lemma slope_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ x : ℝ,
    smoothTransition (x / ε - 1) ≤ deriv (cut ε) x ∧ deriv (cut ε) x ≤ K := by
  have hd : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous_deriv (by simp)).continuousOn
  refine ⟨1 + 2*|C|,by linarith [abs_nonneg C],?_⟩
  intro ε he x
  by_cases hl : x < ε
  · have eq : cut ε =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds hl).mono fun _ h => vanish he h.le
    rw [eq.deriv_eq,deriv_const,smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_one he).mpr hl.le))]
    exact ⟨le_rfl,by linarith [abs_nonneg C]⟩
  by_cases hr : 2*ε < x
  · have eq : cut ε =ᶠ[𝓝 x] id :=
      (lt_mem_nhds hr).mono fun _ h => full he h.le
    rw [eq.deriv_eq,deriv_id]
    exact ⟨smoothTransition.le_one _,by linarith [abs_nonneg C]⟩
  have h1 := (one_le_div he).mpr (not_lt.mp hl)
  have h2 := (div_le_iff₀ he).mpr (not_lt.mp hr)
  have hx : x / ε - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h3 := (le_abs_self _).trans ((hC _ hx).trans (le_abs_self C))
  have h4 := smoothTransition.monotone.deriv_nonneg (x := x/ε-1)
  have h := (hasDerivAt_id' x).mul (((hd.differentiable (by simp) _).hasDerivAt).comp x
    (((hasDerivAt_id' x).div_const ε).sub_const 1))
  change HasDerivAt (cut ε) (1 * smoothTransition (x/ε-1) +
    x * (deriv smoothTransition (x/ε-1) * (1/ε))) x at h
  rw [h.deriv,show x * (deriv smoothTransition (x/ε-1) * (1/ε)) =
    (x/ε)*deriv smoothTransition (x/ε-1) by ring]
  constructor
  · nlinarith
  · nlinarith [smoothTransition.le_one (x/ε-1)]

end Truncation

local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

namespace Truncation
variable {M : Manifold} {D : Set M} {q : M} {p : M → ℝ} {ε : ℝ}

/-- The positive threshold gives a zero collar even when the barrier
vanishes on part of the boundary. -/
lemma test_exists (d : Domain D q) (hp : ScalarOn M univ p)
    (hb : ∀ x ∈ frontier D, 0 ≤ p x) (u : core D) (he : 0 < ε) :
    ∃ v : core D, EqOn v.val (cut ε ∘ (u.val - p)) D := by
  classical
  let w := u.val - p
  let v := D.indicator (cut ε ∘ w)
  have hw : ScalarOn M univ w := by
    unfold w
    simp only [sub_eq_add_neg]
    exact ContMDiffOn.add u.property.1 ((contDiff_id.neg : ContDiff ℝ ∞ (fun y : ℝ => -y)).contMDiff.comp_contMDiffOn hp)
  have hc : Continuous w := continuousOn_univ.mp (ContMDiffOn.continuousOn hw)
  have sub : tsupport v ⊆ closure D ∩ {x | ε ≤ w x} := by
    apply closure_minimal _ (isClosed_closure.inter (isClosed_le continuous_const hc))
    intro x hx
    by_cases h : x ∈ D
    · refine ⟨subset_closure h,show ε ≤ w x from le_of_not_gt fun hl => hx ?_⟩
      simp only [v,indicator_of_mem h,Function.comp_apply,vanish he hl.le]
    · exact (hx (indicator_of_notMem h _)).elim
  have inside : tsupport v ⊆ D := by
    intro x hx
    by_contra h
    have h0 : u.val x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hu => h (u.property.2.2 hu)
    have h1 := hb x ⟨(sub hx).1,fun hi => h (interior_subset hi)⟩
    have h2 : ε ≤ u.val x - p x := (sub hx).2
    linarith
  have hv : ScalarOn M univ v := by
    apply contMDiffOn_of_locally_contMDiffOn
    intro x _
    by_cases h : x ∈ D
    · refine ⟨D,d.opened,h,?_⟩
      exact (((smooth ε).contMDiff.comp_contMDiffOn hw).mono inter_subset_left).congr
        (fun _ hy => indicator_of_mem hy.2 _)
    · refine ⟨(tsupport v)ᶜ,(isClosed_tsupport v).isOpen_compl,fun hx => h (inside hx),?_⟩
      exact (contMDiffOn_const (c := (0 : ℝ))).congr
        (fun _ hy => image_eq_zero_of_notMem_tsupport hy.2)
  exact ⟨⟨v,hv,d.compact.of_isClosed_subset (isClosed_tsupport v)
    (sub.trans inter_subset_left),inside⟩,fun _ hx => indicator_of_mem hx _⟩

lemma test_diff (d : Domain D q) (hp : ScalarOn M univ p)
    {u v : core D} (hv : EqOn v.val (cut ε ∘ (u.val - p)) D)
    {x : M} (hx : x ∈ D) (Y : Tangent M x) :
    Geometry.d v.val x Y = deriv (cut ε) ((u.val - p) x) *
      Geometry.d (u.val - p) x Y := by
  have hw : ScalarOn M univ (u.val - p) := by
    simp only [sub_eq_add_neg]
    exact ContMDiffOn.add u.property.1 ((contDiff_id.neg : ContDiff ℝ ∞ (fun y : ℝ => -y)).contMDiff.comp_contMDiffOn hp)
  have h : v.val =ᶠ[𝓝 x] cut ε ∘ (u.val - p) :=
    Filter.mem_of_superset (d.opened.mem_nhds hx) fun _ h => hv h
  unfold Geometry.d
  rw [h.mfderiv_eq]
  change mfderiv M.model 𝓘(ℝ, ℝ) (cut ε ∘ (u.val - p)) x Y = _
  rw [mfderiv_comp_apply x ((smooth ε).contMDiff.mdifferentiable
    (by simp) _) ((hw.contMDiffAt univ_mem).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  exact fderiv_eq_deriv_mul (𝕜 := ℝ) (f := cut ε) (x := (u.val - p) x) (y := Geometry.d (u.val - p) x Y)

variable {G : RiemannianMetric M} {W : Volume G} (A : EnergySpace W D)
local notation "Pivot" => Lp ℝ 2 (W.measure.μ.restrict D)

lemma test_limit [IsFiniteMeasure (W.measure.μ.restrict D)] (d : Domain D q)
    {P : Pivot} (hP : ⇑P =ᵐ[W.measure.μ.restrict D] p)
    {u v : ℕ → core D} {z : A.E} (hu : Tendsto (fun n => A.lift (u n)) atTop (𝓝 z))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (he : ∀ n, 0 < δ n)
    (hv : ∀ n, EqOn (v n).val (cut (δ n) ∘ ((u n).val - p)) D) :
    Tendsto (fun n => A.J (A.lift (v n))) atTop (𝓝 (Lp.posPart (A.J z - P))) := by
  let b := fun n => A.J (A.lift (u n)) - P
  let a := fun n => A.J (A.lift (v n))
  have hb := (Lp.continuous_posPart.tendsto _).comp
    (((A.J.continuous.tendsto _).comp hu).sub_const P)
  suffices h : Tendsto (fun n => a n - Lp.posPart (b n)) atTop (𝓝 0) by
    simpa only [a,b,Function.comp_apply,sub_add_cancel,zero_add] using h.add hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  let c : ℝ := measureUnivNNReal (W.measure.μ.restrict D) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hl : Tendsto (fun n => c * (2 * δ n)) atTop (𝓝 0) := by
    simpa using (hd.const_mul 2).const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => norm_nonneg _) ?_
  intro n
  apply Lp.norm_le_of_ae_bound (C := 2 * δ n) (by have := he n; positivity)
  filter_upwards [ae_restrict_mem d.opened.measurableSet,hP,A.incl_ae (u n),A.incl_ae (v n),
    Lp.coeFn_sub (a n) (Lp.posPart (b n)),Lp.coeFn_posPart (b n),
    Lp.coeFn_sub (A.J (A.lift (u n))) P] with x hx hp' hu' hv' hs ht hr
  rw [hs,Pi.sub_apply,ht]
  simp only [a,b,hr,Pi.sub_apply,hu',hv',hp',hv n hx,Function.comp_apply,Real.norm_eq_abs]
  obtain ⟨_,h1,h2⟩ := approx (he n) ((u n).val x - p x)
  rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)]

lemma approximate (d : Domain D q) [IsFiniteMeasure (W.measure.μ.restrict D)]
    {P : Pivot} (hP : ⇑P =ᵐ[W.measure.μ.restrict D] p)
    (hp : ScalarOn M univ p) (hb : ∀ x ∈ frontier D, 0 ≤ p x)
    (B : A.E →L[ℝ] A.E →L[ℝ] ℝ) (R : A.E →L[ℝ] ℝ)
    {L C : ℝ}
    (estimate : ∀ (u v : core D) ε, 0 < ε → EqOn v.val (cut ε ∘ (u.val - p)) D →
      ‖A.lift v‖^2 ≤ L * ((B (A.lift u) + R) (A.lift v) +
        C * ‖Lp.posPart (A.J (A.lift u) - P)‖^2))
    (z : A.E) :
    ∃ (y : ℕ → A.E) (f : ℕ → A.E →L[ℝ] ℝ) (r : ℕ → ℝ),
      Tendsto (fun i => A.J (y i)) atTop (𝓝 (Lp.posPart (A.J z - P))) ∧
      Tendsto f atTop (𝓝 (B z + R)) ∧
      Tendsto r atTop (𝓝 (C * ‖Lp.posPart (A.J z - P)‖^2)) ∧
      ∀ i, ‖y i‖^2 ≤ L * (f i (y i) + r i) := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (A.dense z)
  choose u hu using hw
  have h : Tendsto (fun n => A.lift (u n)) atTop (𝓝 z) := by simp only [hu]; exact ht
  obtain ⟨δ,_,hd,hδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v hv using fun n => test_exists d hp hb (u n) (hd n)
  have hh := (Lp.continuous_posPart.tendsto _).comp
    (((A.J.continuous.tendsto _).comp h).sub_const P)
  exact ⟨fun n => A.lift (v n),fun n => B (A.lift (u n)) + R,
    fun n => C * ‖Lp.posPart (A.J (A.lift (u n)) - P)‖^2,
    test_limit A d hP h hδ hd hv,((B.continuous.tendsto _).comp h).add_const R,
    (hh.norm.pow 2).const_mul C,fun n => estimate _ _ _ (hd n) (hv n)⟩

end Truncation

namespace Truncation
open Real
set_option maxHeartbeats 500000

lemma scalar_bound {c K m x P Q R : ℝ} (hc : 0 < c) (hk : 1 ≤ K)
    (hm : smoothTransition x ≤ m) (hu : m ≤ K)
    (hq : 0 ≤ Q) (h : ∀ v : ℝ, c * Q ≤ P + v * R + c⁻¹ * v^2)
    {z : ℝ} (hz : 0 ≤ z) (B : ℝ)
    (hb : B = z * smoothTransition x ∨ B = m * z) :
    c / K * (m^2 * Q + (z * smoothTransition x)^2) ≤
      m * P + B * R + (K*c⁻¹ + c) * z^2 := by
  have hK : 0 < K := by linarith
  have h0 := smoothTransition.nonneg x
  have h1 := smoothTransition.le_one x
  have h2 := h0.trans hm
  have hB : 0 ≤ B ∧ B ≤ m*z := by
    rcases hb with rfl|rfl <;> constructor <;> nlinarith
  have hv : ∃ v : ℝ, 0 ≤ v ∧ v ≤ z ∧ m * v = B := by
    rcases h2.eq_or_lt with he|he
    · exact ⟨0,le_rfl,hz,by nlinarith⟩
    exact ⟨B/m,div_nonneg hB.1 he.le,(div_le_iff₀ he).mpr (by nlinarith),
      mul_div_cancel₀ _ he.ne'⟩
  obtain ⟨v,v0,vz,vb⟩ := hv
  have hs : c/K * m^2 ≤ m*c := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu h2) hc.le]
  have ht := mul_le_mul_of_nonneg_right hs hq
  have hi : c/K * (z * smoothTransition x)^2 ≤ c*z^2 :=
    mul_le_mul (div_le_self hc.le hk) (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hz h1) 2) (sq_nonneg _) hc.le
  have hj := mul_le_mul_of_nonneg_right
    (mul_le_mul hu (pow_le_pow_left₀ v0 vz 2) (sq_nonneg _) hK.le) (inv_nonneg.mpr hc.le)
  rw [← vb]
  linarith only [ht,hi,hj,mul_le_mul_of_nonneg_left (h v) h2]

variable {M : Manifold} {D : Set M} {q : M} {g : ℝ → RiemannianMetric M}
  {a b : ℝ}

def principal (G : RiemannianMetric M) (w : M → ℝ) (x : M) :=
  Geometry.d w x (gradient G w x)

def drift (G H : RiemannianMetric M) (w : M → ℝ) (x : M) :=
  Geometry.d (ratio H G) x (gradient G w x) / ratio H G x

open Coeff in
lemma shifted_lower (V : ∀ t, Volume (g t)) (d : Domain D q)
    (hg : SmoothMetrics g (Icc a b)) (hab : a ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, ∀ x ∈ D, ∀ (w : M → ℝ) (v : ℝ),
      c * principal (g b) w x ≤
        principal (g t) w x + v * drift (g t) (g b) w x + c⁻¹ * v^2 := by
  have h : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x ∈ D, ∀ t ∈ Icc a b, ∀ (w : M → ℝ) (v : ℝ),
      c * principal (g b) w x ≤
        principal (g t) w x + v * drift (g t) (g b) w x + c⁻¹ * v^2 := by
    apply Coeff.cover d
    intro P
    filter_upwards [patch_lower V hg hab P,self_mem_nhdsWithin] with c hc cp x hx t ht w v
    let u : Jet M := ((jet P.o x w).1,v)
    have he : energy (g b) P.o x u = principal (g b) w x + v^2 := by
      rw [principal,jet_eval P.o]
      simp only [energy,u,dotProduct,mul_comm]
    have hf : coeff (g t) (g b) P.o x u u =
        principal (g t) w x + v * drift (g t) (g b) w x := by
      rw [principal,drift,jet_eval P.o,jet_eval P.o]
      simp only [coeff,u,jet,Coeff.weight,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h' := hc t ht x hx u
    rw [he,hf] at h'
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg v))
      (show 0 < c from cp).le).trans h'
  obtain ⟨c,hc,he⟩ := ((show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and h).exists
  exact ⟨c,hc,fun t ht x hx => he x hx t ht⟩

def density (G H : RiemannianMetric M) (w v : M → ℝ) (x : M) :=
  Geometry.d v x (gradient G w x) + v x * drift G H w x

lemma symmetry (G : RiemannianMetric M) (w v : M → ℝ) (x : M) :
    Geometry.d v x (gradient G w x) = Geometry.d w x (gradient G v x) := by
  rw [← gradPair G v,Dirichlet.gradient_pair]

lemma pointwise {G H : RiemannianMetric M} {x : M} {w : M → ℝ} {v : core D}
    {c K ε : ℝ} (hc : 0 < c) (hk : 1 ≤ K) (he : 0 < ε)
    (hs : ∀ y, smoothTransition (y/ε-1) ≤ deriv (cut ε) y ∧ deriv (cut ε) y ≤ K)
    (hl : ∀ z : ℝ, c * principal H w x ≤
      principal G w x + z * drift G H w x + c⁻¹ * z^2)
    (hv : v.val x = cut ε (w x))
    (hd : ∀ Y, Geometry.d v.val x Y = deriv (cut ε) (w x) * Geometry.d w x Y) :
    c/K * pointEnergy H v x ≤ density G H w v.val x +
      (K*c⁻¹ + c) * (max (w x) 0)^2 ∧
    c/K * pointEnergy H v x ≤ density G H v.val w x +
      (K*c⁻¹ + c) * (max (w x) 0)^2 := by
  let m := deriv (cut ε) (w x)
  have eq : pointEnergy H v x = m^2 * principal H w x + (v.val x)^2 := by
    rw [pointEnergy,Dirichlet.gradient_pair,hd,symmetry H v.val w,hd]
    unfold m principal
    ring
  have hf : density G H w v.val x = m * principal G w x + v.val x * drift G H w x := by
    rw [density,hd]; rfl
  have hb : density G H v.val w x = m * principal G w x + m * w x * drift G H w x := by
    rw [density,symmetry G v.val w,hd,drift,symmetry G v.val (ratio H G),hd,
      symmetry G (ratio H G) w]
    unfold drift principal m
    ring
  rw [eq,hf,hb,hv]
  by_cases hn : w x ≤ 0
  · have hm : m = 0 := by
      have h : cut ε =ᶠ[𝓝 (w x)] fun _ => 0 :=
        (gt_mem_nhds (hn.trans_lt he)).mono fun _ hy => vanish he hy.le
      exact h.deriv_eq.trans (deriv_const _ _)
    simp [hm,vanish he (hn.trans he.le),max_eq_right hn]
  rw [max_eq_left (not_le.mp hn).le,cut]
  have hq : 0 ≤ principal H w x := by
    rw [principal,← Dirichlet.gradient_pair H w]
    exact Dirichlet.metric_nonneg _ _ _
  have h := scalar_bound hc hk (hs (w x)).1 (hs (w x)).2 hq hl (not_le.mp hn).le
  exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩

lemma density_sub {G H : RiemannianMetric M} {p : M → ℝ}
    (hp : ScalarOn M univ p) (u v : core D) (x : M) :
    density G H (u.val - p) v.val x = heatDensity G H u v x - density G H p v.val x ∧
    density G H v.val (u.val - p) x = heatDensity G H v u x - density G H v.val p x := by
  have hd (Y : Tangent M x) : Geometry.d (u.val - p) x Y =
      Geometry.d u.val x Y - Geometry.d p x Y :=
    congrArg (fun a : Tangent M x →L[ℝ] ℝ => a Y) (mvfderiv_sub (core_diff u x)
      ((hp.contMDiffAt univ_mem).mdifferentiableAt (by simp)))
  constructor
  · simp only [density,drift,heatDensity,symmetry G (u.val - p) v.val,
      symmetry G (u.val - p) (ratio H G),hd,symmetry G v.val u.val,
      symmetry G v.val p,symmetry G (ratio H G) u.val,symmetry G (ratio H G) p]
    ring
  · simp only [density,drift,heatDensity,hd,Pi.sub_apply]
    ring

variable {G H : RiemannianMetric M} (V : Volume G) (W : Volume H)
open TensorCalculus KernelInterior.Coordinates Transport.Native

include V W in
lemma density_cont {f k : M → ℝ} (hf : ScalarOn M univ f) (hk : ScalarOn M univ k) :
    Continuous (density G H f k) := by
  have hu := gradient_smooth G hf
  have hs := ratio_smooth W V
  exact (cont (directional_smooth isOpen_univ hk hu)).add
    ((cont hk).mul ((cont (directional_smooth isOpen_univ hs hu)).div
      (cont hs) (fun x => (ratio_positive W V x).ne')))

include V W in
lemma inverse_ratio (x : M) : ratio G H x * ratio H G x = 1 := by
  have hg := (metric_density_pos V x).ne'
  have hh := (metric_density_pos W x).ne'
  unfold ratio
  field_simp

include V W in
lemma density_eq (f : M → ℝ) {k : M → ℝ} (hk : ScalarOn M univ k) (x : M) :
    density G H f k x = ratio G H x *
      Geometry.d (fun y => ratio H G y * k y) x (gradient G f x) := by
  rw [density,drift,d_mul
    (((ratio_smooth W V).contMDiffAt univ_mem).mdifferentiableAt (by simp))
    ((hk.contMDiffAt univ_mem).mdifferentiableAt (by simp))]
  have hs := (ratio_positive W V x).ne'
  have h := inverse_ratio V W x
  field_simp
  linear_combination -(ratio H G x * Geometry.d k x (gradient G f x) +
    k x * Geometry.d (ratio H G) x (gradient G f x)) * h

lemma green_core (d : Domain D q) {p : M → ℝ} (hp : ScalarOn M univ p) (v : core D) :
    (∫ x in D, greenTerm G v.val p x ∂V.measure.μ) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (Function.support_subset_iff'.mp ((green_support G v.val p).trans v.property.2.2))]
  exact green_zero d.ambient V v.property.1 hp v.property.2.1

include V in
lemma barrier_forward (d : Domain D q) {p : M → ℝ} (hp : ScalarOn M univ p) (v : core D) :
    (∫ x in D, density G H p v.val x ∂W.measure.μ) =
      -(∫ x in D, laplacian G p x * v.val x ∂W.measure.μ) := by
  have h := green_core V d hp (adjust V W v)
  rw [volume_integral V W d] at h
  apply eq_neg_of_add_eq_zero_left
  erw [← integral_add (integrable_domain W d (density_cont V W hp v.property.1))
    (integrable_domain W d ((cont (lapSmooth G hp)).mul (core_cont v)))]
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with x
  rw [density_eq V W p v.property.1,greenTerm]
  change _ = ratio G H x * (ratio H G x * v.val x * laplacian G p x +
    Geometry.d (fun y => ratio H G y * v.val y) x (gradient G p x))
  simp only [Pi.mul_apply]
  linear_combination -(v.val x * laplacian G p x) * inverse_ratio V W x

include V in
lemma barrier_backward (d : Domain D q) {p : M → ℝ} (hp : ScalarOn M univ p) (v : core D) :
    (∫ x in D, density G H v.val (fun y => ratio G H y * p y) x ∂W.measure.μ) =
      -(∫ x in D, (ratio G H x * laplacian G p x) * v.val x ∂W.measure.μ) := by
  have h := green_core V d hp v
  rw [volume_integral V W d] at h
  have hr := ratio_smooth V W
  apply eq_neg_of_add_eq_zero_left
  erw [← integral_add (integrable_domain W d (density_cont V W v.property.1 (hr.mul hp)))
    (integrable_domain W d (((cont hr).mul (cont (lapSmooth G hp))).mul (core_cont v)))]
  refine Eq.trans (integral_congr_ae ?_) h
  have eq : (fun y => ratio H G y * (ratio G H y * p y)) = p := by
    funext y
    rw [← mul_assoc,inverse_ratio W V,one_mul]
  filter_upwards with x
  rw [density_eq V W v.val (hr.mul hp)]
  simp only [Pi.mul_apply,eq,symmetry G v.val p,greenTerm]
  ring

include V in
lemma integrated (d : Domain D q) (A : EnergySpace W D) {p : M → ℝ}
    (hp : ScalarOn M univ p) {P : Lp ℝ 2 (W.measure.μ.restrict D)}
    (hP : ⇑P =ᵐ[W.measure.μ.restrict D] p)
    {c K ε : ℝ} (hc : 0 < c) (hk : 1 ≤ K) (he : 0 < ε)
    (hs : ∀ y, smoothTransition (y/ε-1) ≤ deriv (cut ε) y ∧ deriv (cut ε) y ≤ K)
    (hl : ∀ x ∈ D, ∀ (w : M → ℝ) (z : ℝ), c * principal H w x ≤
      principal G w x + z * drift G H w x + c⁻¹ * z^2)
    {u v : core D} (hv : EqOn v.val (cut ε ∘ (u.val - p)) D)
    {b r : ℝ}
    (h : (b = forward G W u v ∧ -(∫ x in D, density G H p v.val x ∂W.measure.μ) ≤ r) ∨
      (b = forward G W v u ∧ -(∫ x in D, density G H v.val p x ∂W.measure.μ) ≤ r)) :
    ‖A.lift v‖^2 ≤ (c/K)⁻¹ * ((b + r) +
      (K*c⁻¹ + c) * ‖Lp.posPart (A.J (A.lift u) - P)‖^2) := by
  let Z := fun x => (max ((u.val - p) x) 0)^2
  let C := K*c⁻¹ + c
  have iz := integrable_domain W d (p := Z)
    ((((core_cont u).sub (cont hp)).max continuous_const).pow 2)
  have eq : ‖Lp.posPart (A.J (A.lift u) - P)‖^2 = ∫ x in D, Z x ∂W.measure.μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_posPart (A.J (A.lift u) - P),Lp.coeFn_sub (A.J (A.lift u)) P,
      A.incl_ae u,hP] with x h1 h2 h3 h4
    simp only [Z,h1,h2,Pi.sub_apply,h3,h4,Real.inner_apply,sq]
  rw [A.lift_norm,← point_eq,eq,← div_eq_inv_mul,le_div_iff₀' (div_pos hc (by linarith : 0 < K))]
  have aux (l k : core D) {f : M → ℝ} (hf : Continuous f)
      (hlk : b = forward G W l k) (hr : -(∫ x in D, f x ∂W.measure.μ) ≤ r)
      (hm : ∀ x ∈ D, c/K * pointEnergy H v x ≤ heatDensity G H l k x - f x + C * Z x) :
      c/K * (∫ x in D, pointEnergy H v x ∂W.measure.μ) ≤
        (b + r) + C * (∫ x in D, Z x ∂W.measure.μ) := by
    have i := integrable_domain W d (heat_cont V W l k)
    have j := integrable_domain W d hf
    rw [hlk,forward_green V W d]
    refine le_trans ?_ (add_le_add_left (add_le_add_right hr _) _)
    erw [← sub_eq_add_neg,← integral_sub i j,← integral_const_mul,← integral_const_mul,
      ← integral_add (i.sub j) (iz.const_mul C)]
    exact integral_mono_ae ((point_int W d v).const_mul _) ((i.sub j).add (iz.const_mul C))
      ((ae_restrict_mem d.opened.measurableSet).mono fun x hx => hm x hx)
  have ht (x) (hx : x ∈ D) := pointwise (v := v) hc hk he hs (hl x hx (u.val - p))
    (hv hx) (test_diff d hp hv hx)
  rcases h with ⟨hb,hr⟩|⟨hb,hr⟩
  · apply aux u v (density_cont V W hp v.property.1) hb hr
    intro x hx
    rw [← (density_sub (G := G) (H := H) hp u v x).1]
    exact (ht x hx).1
  · apply aux v u (density_cont V W v.property.1 hp) hb hr
    intro x hx
    rw [← (density_sub (G := G) (H := H) hp u v x).2]
    exact (ht x hx).2

end Truncation

namespace Paths
set_option maxHeartbeats 500000

variable {M : Manifold} {D : Set M} {q : M} {H : RiemannianMetric M} (W : Volume H)
  {a b : ℝ} {p h : ℝ → M → ℝ}

local notation "Pivot" => Lp ℝ 2 (W.measure.μ.restrict D)

lemma limit (d : Domain D q) {l : Filter ℝ} [l.IsCountablyGenerated]
    {P : ℝ → Pivot} {Y : Pivot} {f : ℝ → M → ℝ} {y : M → ℝ} {C : ℝ}
    (eq : ∀ᶠ s in l, ⇑(P s) =ᵐ[W.measure.μ.restrict D] f s)
    (eq' : ⇑Y =ᵐ[W.measure.μ.restrict D] y)
    (bd : ∀ᶠ s in l, ∀ x ∈ D, ‖f s x‖ ≤ C)
    (bd' : ∀ x ∈ D, ‖y x‖ ≤ C)
    (ht : ∀ x, Tendsto (fun s => f s x) l (𝓝 (y x))) :
    Tendsto P l (𝓝 Y) := by
  let := finite_domain W d
  let Z := fun s x => (f s x - y x)^2
  have hz : ∀ᶠ s in l, (fun x => inner ℝ ((P s - Y) x) ((P s - Y) x))
      =ᵐ[W.measure.μ.restrict D] Z s := by
    filter_upwards [eq] with s hs
    filter_upwards [hs,eq',Lp.coeFn_sub (P s) Y] with x hx hy he
    simp only [Z,Real.inner_apply,he,Pi.sub_apply,hx,hy,sq]
  have hZ : Tendsto (fun s => ∫ x in D, Z s x ∂W.measure.μ) l
      (𝓝 (∫ _ in D, (0 : ℝ) ∂W.measure.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)^2) ?_ ?_
      (integrable_const _) (Eventually.of_forall fun x => ?_)
    · filter_upwards [hz] with s hs
      exact (L2.integrable_inner (P s - Y) (P s - Y)).aestronglyMeasurable.congr hs
    · filter_upwards [bd] with s hs
      filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx
      simp only [Z,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hs x hx) (bd' x hx))) 2
    · simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
        ((ht x).sub_const (y x)).pow 2
  rw [integral_zero] at hZ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply (show Tendsto (fun s => Real.sqrt (∫ x in D, Z s x ∂W.measure.μ)) l (𝓝 0)
    from by simpa using hZ.sqrt).congr'
  filter_upwards [hz] with s hs
  rw [← integral_congr_ae hs,← L2.inner_def,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

lemma realize (d : Domain D q)
    (hc : ContinuousOn (Function.uncurry p) (Icc a b ×ˢ univ)) :
    ∃ P : ℝ → Pivot, ContinuousOn P (Icc a b) ∧
      ∀ t ∈ Icc a b, ⇑(P t) =ᵐ[W.measure.μ.restrict D] p t := by
  classical
  have hm (t) (ht : t ∈ Icc a b) : MemLp (p t) 2 (W.measure.μ.restrict D) :=
    mem_pivot W d (hc.comp_continuous (f := fun x => (t,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩))
  let P := fun t => if h : t ∈ Icc a b then (hm t h).toLp (p t) else 0
  have he (t) (ht : t ∈ Icc a b) : ⇑(P t) =ᵐ[W.measure.μ.restrict D] p t := by
    simp only [P,dite_eq_left ht]
    exact (hm t ht).coeFn_toLp
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod d.compact).exists_bound_of_continuousOn
    (hc.mono (prod_mono (Subset.refl _) (subset_univ _)))
  have hb (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ D) : ‖p t x‖ ≤ C :=
    hC (t,x) ⟨ht,subset_closure hx⟩
  refine ⟨P,?_,he⟩
  intro t ht
  refine limit W d (f := p) (P := P) (eventually_mem_nhdsWithin.mono he) (he t ht)
    (eventually_mem_nhdsWithin.mono hb) (hb t ht) ?_
  intro x
  exact (hc.comp (f := fun r => (r,x)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ hr => ⟨hr,mem_univ _⟩) t ht).tendsto

lemma path (d : Domain D q) (hab : a < b) (hp : Joint (Icc a b) p)
    (hd : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => p s x) (h t x) (Icc a b) t) :
    ∃ P Q : ℝ → Pivot, ContinuousOn P (Icc a b) ∧ ContinuousOn Q (Icc a b) ∧
      (∀ t ∈ Icc a b, ⇑(P t) =ᵐ[W.measure.μ.restrict D] p t) ∧
      (∀ t ∈ Icc a b, ⇑(Q t) =ᵐ[W.measure.μ.restrict D] h t) ∧
      ∀ t ∈ Ioo a b, HasDerivAt P (Q t) t := by
  have ch := timeContinuous (convex_Icc a b) (show (Icc a b).Nontrivial from ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩) hp hd
  obtain ⟨P,cp,ep⟩ := realize W d (p := p) hp.continuousOn
  obtain ⟨Q,cq,eq⟩ := realize W d (p := h) ch
  refine ⟨P,Q,cp,cq,ep,eq,?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod d.compact).exists_bound_of_continuousOn
    (ch.mono (prod_mono (Subset.refl _) (subset_univ _)))
  intro t ht
  have htc := Ioo_subset_Icc_self ht
  have hb (r) (hr : r ∈ Icc a b) (x) (hx : x ∈ D) : ‖h r x‖ ≤ C :=
    hC (r,x) ⟨hr,subset_closure hx⟩
  have hi : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hs : ∀ᶠ s in 𝓝[≠] t, s ∈ Icc a b := mem_nhdsWithin_of_mem_nhds hi
  rw [hasDerivAt_iff_tendsto_slope]
  refine limit W d (P := slope P t) (f := fun s x => slope (fun r => p r x) t s)
    ?_ (eq t htc) ?_ (hb t htc) (fun x => ((hd t htc x).hasDerivAt hi).tendsto_slope)
  · filter_upwards [hs] with s hsc
    simp only [slope, vsub_eq_sub]
    filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (P s - P t),Lp.coeFn_sub (P s) (P t),
      ep s hsc,ep t htc] with x e1 e2 e3 e4
    simp only [e1,e2,Pi.smul_apply,Pi.sub_apply,e3,e4]
  · filter_upwards [hs,self_mem_nhdsWithin] with s hsc hst x hx
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hst))]
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun r => h r x) (fun r hr => hd r hr x) (fun r hr => hb r hr x hx) htc hsc

lemma time_derivative (hp : Joint (Icc a b) p) (t) (ht : t ∈ Icc a b) (x : M) :
    HasDerivWithinAt (fun r => p r x)
      (derivWithin (fun r => p r x) (Icc a b) t) (Icc a b) t := by
  have hi : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun r : ℝ => (r,x)) (Icc a b) := contMDiffOn_id.prodMk contMDiffOn_const
  have hh := hp.comp hi (fun _ hr => ⟨hr,mem_univ _⟩)
  exact (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    ((hh t ht).mdifferentiableWithinAt (by simp))).hasDerivWithinAt

end Paths

section Assembly
open Truncation Paths
set_option maxHeartbeats 900000
variable {M : Manifold} {D : Set M} {q : M} {g : ℝ → RiemannianMetric M}
  {a b l r : ℝ} {H : RiemannianMetric M}

lemma pair_lower (W : Volume H) (d : Domain D q) (A : EnergySpace W D)
    {Q : Lp ℝ 2 (W.measure.μ.restrict D)} {f : M → ℝ} (hf : Continuous f)
    (hq : ∀ᵐ x ∂W.measure.μ.restrict D, f x ≤ Q x)
    (v : core D) (hv : ∀ x ∈ D, 0 ≤ v.val x) :
    (∫ x in D, f x * v.val x ∂W.measure.μ) ≤ inner ℝ Q (A.J (A.lift v)) := by
  rw [L2.inner_def]
  apply integral_mono_ae (integrable_domain W d (p := fun x => f x * v.val x)
    (hf.mul (core_cont v))) (L2.integrable_inner _ _)
  filter_upwards [ae_restrict_mem d.opened.measurableSet,hq,A.incl_ae v] with x hx hy hz
  rw [Real.inner_apply,hz]
  exact mul_le_mul_of_nonneg_right hy (hv x hx)

lemma compare (V : ∀ t, Volume (g t)) (d : Domain D q)
    (hg : IsFlow g (Icc a b)) (hab : a ≤ b) (A : EnergySpace (V b) D)
    (τ : ℝ → ℝ) (map : MapsTo τ (Ioo l r) (Icc a b))
    (B : ℝ → A.E →L[ℝ] A.E →L[ℝ] ℝ)
    {z : ℝ → A.E} {U P Q : ℝ → Lp ℝ 2 ((V b).measure.μ.restrict D)}
    {p : ℝ → M → ℝ} {σ : ℝ}
    (tr : Trajectory A.J l r z (fun t => B t (z t)) U)
    (cp : ContinuousOn P (Icc l r)) (cq : ContinuousOn Q (Icc l r))
    (ep : ∀ t ∈ Icc l r, ⇑(P t) =ᵐ[(V b).measure.μ.restrict D] p t)
    (dp : ∀ t ∈ Ioo l r, HasDerivAt P (Q t) t)
    (hp : ∀ t ∈ Ioo l r, ScalarOn M univ (p t))
    (hb : ∀ t ∈ Ioo l r, ∀ x ∈ frontier D, 0 ≤ p t x)
    (hi : ∀ᵐ x ∂(V b).measure.μ.restrict D, σ * U l x ≤ p l x)
    (super : ∀ t ∈ Ioo l r, ∀ u v : core D, (∀ x ∈ D, 0 ≤ v.val x) →
      (B t (A.lift u) (A.lift v) = forward (g (τ t)) (V b) u v ∧
        -(∫ x in D, density (g (τ t)) (g b) (p t) v.val x ∂(V b).measure.μ) ≤
          inner ℝ (Q t) (A.J (A.lift v))) ∨
      (B t (A.lift u) (A.lift v) = forward (g (τ t)) (V b) v u ∧
        -(∫ x in D, density (g (τ t)) (g b) v.val (p t) x ∂(V b).measure.μ) ≤
          inner ℝ (Q t) (A.J (A.lift v)))) :
    ∀ t ∈ Icc l r, ∀ᵐ x ∂(V b).measure.μ.restrict D, σ * U t x ≤ p t x := by
  let R := fun t => (innerSL ℝ (Q t)).comp A.J
  have cr : ContinuousOn R (Icc l r) := by unfold R; fun_prop
  have mr : MemLp R 2 (volume.restrict (Icc l r)) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cr
    exact MemLp.of_bound (cr.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)
  have pr (y : A.E) (t) (ht : t ∈ Icc l r) : inner ℝ (A.J y) (P t) =
      inner ℝ (A.J y) (P l) + ∫ s in l..t, R s y := by
    have sub : Icc l t ⊆ Icc l r := Icc_subset_Icc_right ht.2
    have ci : ContinuousOn (fun s => inner ℝ (A.J y) (Q s)) (Icc l t) :=
      continuousOn_const.inner (cq.mono sub)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (show ContinuousOn (fun s => inner ℝ (A.J y) (P s)) (Icc l t) from
        continuousOn_const.inner (cp.mono sub))
      (f' := fun s => inner ℝ (A.J y) (Q s))
      (fun s hs => by
        simpa using (hasDerivAt_const s (A.J y)).inner ℝ
          (dp s ⟨hs.1,hs.2.trans_le ht.2⟩))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ci.integrableOn_Icc)
    simp only [R,ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_comm (A.J y)] at e ⊢
    linarith
  obtain ⟨c,hc,hl⟩ := shifted_lower V d hg.1 hab
  obtain ⟨K,hk,hs⟩ := slope_bound
  have hk' : 0 < K := by linarith
  intro t ht
  have hi' : ∀ᵐ x ∂(V b).measure.μ.restrict D, σ * U l x ≤ P l x := by
    filter_upwards [hi,ep l (left_mem_Icc.mpr (ht.1.trans ht.2))] with x h1 h2
    rwa [h2]
  suffices h : ∀ᵐ x ∂(V b).measure.μ.restrict D, σ * U t x ≤ P t x by
    filter_upwards [h,ep t ht] with x hx he
    rwa [← he]
  refine compare_approx (D := (c/K)⁻¹) (C := K*c⁻¹ + c) (by positivity) (by positivity)
    tr cp mr pr hi' ?_ t ht
  intro s h
  let := finite_domain (V b) d
  have est (u v : core D) (ε : ℝ) (he : 0 < ε)
      (hv : EqOn v.val (cut ε ∘ (u.val - p s)) D) :
      ‖A.lift v‖^2 ≤ (c/K)⁻¹ * ((B s (A.lift u) + R s) (A.lift v) +
        (K*c⁻¹ + c) * ‖Lp.posPart (A.J (A.lift u) - P s)‖^2) := by
    apply integrated (V (τ s)) (V b) d A (hp s h) (ep s (Ioo_subset_Icc_self h))
      hc hk he (hs ε he) (hl _ (map h)) hv (b := B s (A.lift u) (A.lift v))
      (r := inner ℝ (Q s) (A.J (A.lift v)))
    apply super s h u v
    intro x hx
    rw [hv hx]
    exact (approx he _).1
  simpa only [map_smul] using approximate A d (ep s (Ioo_subset_Icc_self h))
    (hp s h) (hb s h) (B s) (R s) est (σ • z s)

theorem forward_barrier : forwardBarrierType := by
  intro M g a b hab hg V D q d A _ B hB s hs w W hW σ _ p hp hb hi he
  let h := fun t x => derivWithin (fun r => p r x) (Icc s b) t
  obtain ⟨P,Q,cp,cq,ep,eq,dp⟩ := path (V b) d hs.2 (p := p) (h := h) hp
    (time_derivative hp)
  have ht : MapsTo id (Ioo s b) (Icc a b) :=
    fun _ h => ⟨hs.1.trans h.1.le,h.2.le⟩
  refine compare V d hg hab.le A id ht B hW cp cq ep dp
    (fun _ h => slice hp (Ioo_subset_Icc_self h))
    (fun _ h => hb _ (Ioo_subset_Icc_self h)) hi ?_
  intro t h u v hv
  have hp' := slice (h := p) hp (Ioo_subset_Icc_self h)
  refine Or.inl ⟨hB.2 t (ht h) u v,?_⟩
  change -(∫ x in D, density (g t) (g b) (p t) v.val x ∂(V b).measure.μ) ≤ _
  rw [barrier_forward (V t) (V b) d hp',neg_neg]
  refine pair_lower (V b) d A (cont (lapSmooth (g t) hp')) ?_ v hv
  filter_upwards [eq t (Ioo_subset_Icc_self h),ae_restrict_mem d.opened.measurableSet] with x hx hd
  rw [hx]
  exact he t h x hd

lemma weighted_rate (V : ∀ t, Volume (g t)) (hg : IsFlow g (Icc a b))
    {p : ℝ → M → ℝ} (hp : Joint (Icc a b) p)
    (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
    HasDerivWithinAt (fun r => ratio (g r) (g b) x * p r x)
      (ratio (g t) (g b) x * (derivWithin (fun r => p r x) (Icc a b) t -
        scalar (g t) x * p t x)) (Icc a b) t := by
  have dr := (MetricVariation.volumeFlow (x := x) hg ht (Pi.basisFun ℝ (Fin M.dim))).div_const
    (volumeDensity (g b) x (Pi.basisFun ℝ (Fin M.dim)))
  convert dr.mul (time_derivative hp t ht x) using 1
  · rfl
  unfold ratio
  ring

theorem backward_barrier : backwardBarrierType := by
  intro M g a b hab hg V D q d A _ B hB z U tr σ _ p hp hb hi he
  let w := fun t x => ratio (g t) (g b) x * p t x
  let h := fun t x => ratio (g t) (g b) x *
    (derivWithin (fun r => p r x) (Icc a b) t - scalar (g t) x * p t x)
  have hw : Joint (Icc a b) w := (ratioJoint V hg.1 b).mul hp
  obtain ⟨P,Q,cp,cq,ep,eq,dp⟩ := path (V b) d hab (p := w) (h := h) hw
    (weighted_rate V hg hp)
  have mc : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have mo : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) := by
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have tr' : Trajectory A.J (-b) (-a) (fun t => z (-t))
      (fun t => (B (-t)).flip (z (-t))) (fun t => U (-t)) := by
    have k := reflect_trace (J := A.J) (z := z) (U := U)
      (F := fun t => -(B t).flip (z t)) (neg_le_neg hab.le)
      (by simpa only [neg_neg] using tr)
    simpa only [neg_neg] using k
  have order (t : ℝ) (x : M) :
      σ * (U t x / weight (g t) (g b) x) ≤ p t x ↔ σ * U t x ≤ w t x := by
    rw [weight_eq_ratio,← mul_div_assoc,div_le_iff₀ (ratio_positive (V t) (V b) x)]
    unfold w
    rw [mul_comm (p t x)]
  have ini : ∀ᵐ x ∂(V b).measure.μ.restrict D, σ * U (- -b) x ≤ w (- -b) x := by
    simp only [neg_neg]
    exact hi.mono fun x hx => (order b x).mp hx
  have der (t) (ht : t ∈ Ioo (-b) (-a)) :
      HasDerivAt (fun s => P (-s)) (-Q (-t)) t := by
    simpa only [neg_smul,one_smul,Function.comp_def] using
      (dp (-t) (mo ht)).scomp t (hasDerivAt_id' t).neg
  have bound : ∀ t ∈ Icc (-b) (-a), ∀ᵐ x ∂(V b).measure.μ.restrict D,
      σ * U (-t) x ≤ w (-t) x := by
    refine compare V d hg hab.le A Neg.neg (fun _ ht => Ioo_subset_Icc_self (mo ht))
      (fun t => (B (-t)).flip) (p := fun t => w (-t)) (P := fun t => P (-t))
      (Q := fun t => -Q (-t)) tr' (cp.comp continuous_neg.continuousOn mc)
      (cq.comp continuous_neg.continuousOn mc).neg (fun t ht => ep (-t) (mc ht))
      der (fun _ ht => slice hw (Ioo_subset_Icc_self (mo ht))) ?_ ini ?_
    · intro t ht x hx
      exact mul_nonneg (ratio_positive (V (-t)) (V b) x).le
        (hb (-t) (Ioo_subset_Icc_self (mo ht)) x hx)
    intro t ht u v hv
    have htc := Ioo_subset_Icc_self (mo ht)
    have hp' := slice (h := p) hp htc
    refine Or.inr ⟨hB.2 (-t) htc v u,?_⟩
    unfold w
    rw [barrier_backward (V (-t)) (V b) d hp',neg_neg]
    refine pair_lower (V b) d A (f := fun x =>
      ratio (g (-t)) (g b) x * laplacian (g (-t)) (p (-t)) x)
      ((cont (ratio_smooth (V (-t)) (V b))).mul (cont (lapSmooth (g (-t)) hp'))) ?_ v hv
    filter_upwards [eq (-t) htc,Lp.coeFn_neg (Q (-t)),ae_restrict_mem d.opened.measurableSet]
      with x hx hy hd
    rw [hy,Pi.neg_apply,hx]
    unfold h
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [he (-t) (mo ht) x hd])
      (ratio_positive (V (-t)) (V b) x).le
  intro t ht
  have k := bound (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩
  simp only [neg_neg] at k
  exact k.mono fun x hx => (order t x).mpr hx

end Assembly
end IndexGeometry.GEO12.DirichletKernels.SmoothData
