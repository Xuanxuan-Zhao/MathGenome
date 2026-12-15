import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApVariation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPicard
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.MetricSpace.Thickening

open Set Metric Filter Function intervalIntegral
open scoped ContDiff Topology Uniformity

namespace OrdinaryV89.ApVariation

noncomputable section

variable {J A E : Type} [TopologicalSpace J] [CompactSpace J]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def superpose (f : A → E) (p : C(J, A)) : C(J, E) := by
  classical
  exact if h : Continuous (f ∘ p) then ⟨f ∘ p, h⟩ else 0

omit [CompactSpace J] [NormedSpace ℝ A] [NormedSpace ℝ E] in
private theorem superpose_apply {f : A → E} {s : Set A} (hf : ContinuousOn f s)
    {p : C(J, A)} (hp : range p ⊆ s) (t : J) :
    superpose f p t = f (p t) := by
  have hc := hf.comp_continuous p.continuous (fun t ↦ hp (mem_range_self t))
  rw [superpose, dite_eq_left hc]
  rfl

private def pointwiseLinear : C(J, A →L[ℝ] E) →L[ℝ] C(J, A) →L[ℝ] C(J, E) := by
  let L : C(J, A →L[ℝ] E) →ₗ[ℝ] C(J, A) →ₗ[ℝ] C(J, E) :=
    LinearMap.mk₂ ℝ
      (fun f g ↦ ⟨fun t ↦ f t (g t), f.continuous.clm_apply g.continuous⟩)
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp)
  have hbound (f : C(J, A →L[ℝ] E)) (g : C(J, A)) : ‖L f g‖ ≤ ‖f‖ * ‖g‖ := by
    apply (ContinuousMap.norm_le (L f g) (mul_nonneg (norm_nonneg f) (norm_nonneg g))).2
    intro t
    change ‖f t (g t)‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm (f t) (g t)).trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm f t)
        (ContinuousMap.norm_coe_le_norm g t) (norm_nonneg _) (norm_nonneg _))
  let L' : C(J, A →L[ℝ] E) →ₗ[ℝ] (C(J, A) →L[ℝ] C(J, E)) :=
    { toFun := fun f ↦ (L f).mkContinuous ‖f‖ (hbound f)
      map_add' := fun f g ↦ by ext q t; simp [L]
      map_smul' := fun d f ↦ by ext q t; simp [L] }
  refine ⟨L', AddMonoidHomClass.continuous_of_bound L' 1 (fun f ↦ ?_)⟩
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (hbound f)

omit [NormedSpace ℝ A] [NormedSpace ℝ E] in
private theorem uniform_at_compact {s : Set A} (hs : IsCompact s)
    {f : A → E} (hf : ∀ x ∈ s, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y, dist x y < δ → dist (f x) (f y) < ε := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_uniformity_dist.1
    (hs.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity hε))
  exact ⟨δ, hδ, fun x hx y hy ↦ hb hy hx⟩

/-- Compactness makes the first-order estimate uniform along the entire path. -/
private theorem hasFDerivAt_superpose {f : A → E} {s : Set A} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) {p : C(J, A)} (hp : range p ⊆ s) :
    HasFDerivAt (superpose f) (pointwiseLinear (superpose (fderiv ℝ f) p)) p := by
  have hk : IsCompact (range p) := isCompact_range p.continuous
  have hd := hf.continuousOn_fderiv_of_isOpen hs le_rfl
  have hdiff (q : A) (hq : q ∈ s) : HasFDerivAt f (fderiv ℝ f q) q :=
    ((hf q hq).contDiffAt (hs.mem_nhds hq)).differentiableAt (by simp) |>.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := uniform_at_compact hk
    (fun x hx ↦ hd.continuousAt (hs.mem_nhds (hp hx))) hε
  have hopen := ContinuousMap.isOpen_setOfPred_range_subset (X := J) hs
  obtain ⟨r, hr, hrU⟩ := hk.exists_thickening_subset_open hs hp
  filter_upwards [ball_mem_nhds p (lt_min hδ hr), hopen.mem_nhds hp] with q hq hqs
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro t
  have hd' : ‖q t - p t‖ < min δ r := calc
    _ ≤ ‖q - p‖ := ContinuousMap.norm_coe_le_norm (q - p) t
    _ < min δ r := by simpa [mem_ball, dist_eq_norm] using hq
  have hseg := (convex_ball (p t) (min δ r)).segment_subset
    (mem_ball_self (lt_min hδ hr)) (mem_ball.mpr (by rwa [dist_eq_norm] :
      dist (q t) (p t) < min δ r))
  have hclose (z : A) (hz : z ∈ segment ℝ (p t) (q t)) :
      dist z (p t) < min δ r := hseg hz
  have hestimate := (convex_segment (p t) (q t)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ f z - fderiv ℝ f (p t) z)
    (f' := fun z ↦ fderiv ℝ f z - fderiv ℝ f (p t))
    (C := ε)
    (fun z hz ↦ ((hdiff z (hrU (mem_thickening_iff.2
      ⟨p t, mem_range_self t, (hclose z hz).trans_le (min_le_right _ _)⟩))).sub
        (ContinuousLinearMap.hasFDerivAt _)).hasFDerivWithinAt)
    (fun z hz ↦ by
      have hh := hU (p t) (mem_range_self t) z (by
        rw [dist_comm]
        exact (hclose z hz).trans_le (min_le_left _ _))
      rw [dist_eq_norm, norm_sub_rev] at hh
      exact hh.le)
    (left_mem_segment ℝ (p t) (q t)) (right_mem_segment ℝ (p t) (q t))
  change ‖superpose f q t - superpose f p t -
    superpose (fderiv ℝ f) p t (q t - p t)‖ ≤ _
  rw [superpose_apply hf.continuousOn hqs, superpose_apply hf.continuousOn hp,
    superpose_apply hd hp, map_sub]
  calc
    _ = ‖f (q t) - fderiv ℝ f (p t) (q t) - (f (p t) - fderiv ℝ f (p t) (p t))‖ := by
      congr 1
      abel
    _ ≤ ε * ‖q t - p t‖ := hestimate
    _ ≤ _ := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (q - p) t) hε.le


private theorem contDiffOn_superpose {f : A → E} {s : Set A}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (superpose (J := J) f) {p | range p ⊆ s} := by
  have ho := ContinuousMap.isOpen_setOfPred_range_subset (X := J) hs
  have hder {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {g : A → B}
      (hg : ContDiffOn ℝ ∞ g s) (p : C(J, A)) (hp : range p ⊆ s) :=
    hasFDerivAt_superpose hs (hg.of_le (by simp)) hp
  rw [contDiffOn_infty]
  intro n
  induction n generalizing E with
  | zero =>
      exact contDiffOn_zero.2 fun p hp ↦ (hder hf p hp).continuousAt.continuousWithinAt
  | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
      refine ⟨fun p hp ↦ (hder hf p hp).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · have h := ih (hf.fderiv_of_isOpen hs (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞))
        apply (pointwiseLinear.contDiff.comp_contDiffOn h).congr
        intro p hp
        exact (hder hf p hp).fderiv

private abbrev UnitInterval := Icc (0 : ℝ) 1

private def clampUnit : C(ℝ, UnitInterval) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩

private theorem clampUnit_val (t : UnitInterval) : clampUnit t = t :=
  projIcc_val zero_le_one t

variable [CompleteSpace E]

private def primitive : C(UnitInterval, E) →L[ℝ] C(UnitInterval, E) := by
  let g (p : C(UnitInterval, E)) := p.comp clampUnit
  have hi (p : C(UnitInterval, E)) (t : ℝ) := (g p).continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t
  let F (p : C(UnitInterval, E)) : C(UnitInterval, E) :=
    ⟨fun t ↦ ∫ v in (0 : ℝ)..(t : ℝ), g p v, by
      have h := continuousOn_primitive_interval' (μ := MeasureTheory.volume)
        (hi p 1) (by simp : (0 : ℝ) ∈ uIcc 0 1)
      rw [uIcc_of_le zero_le_one] at h
      exact h.domRestrict⟩
  let L : C(UnitInterval, E) →ₗ[ℝ] C(UnitInterval, E) :=
    { toFun := F
      map_add' := fun p q ↦ by
        ext t
        change (∫ v in (0 : ℝ)..(t : ℝ), g p v + g q v) = _
        exact integral_add (hi p t) (hi q t)
      map_smul' := fun d p ↦ by
        ext t
        change (∫ v in (0 : ℝ)..(t : ℝ), d • g p v) = _
        exact integral_smul d _ }
  refine L.mkContinuous 1 fun p ↦ ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  change ‖∫ v in (0 : ℝ)..(t : ℝ), g p v‖ ≤ _
  calc
    _ ≤ ‖p‖ * |(t : ℝ) - 0| := norm_integral_le_of_norm_le_const
      (fun v _ ↦ ContinuousMap.norm_coe_le_norm p (clampUnit v))
    _ ≤ ‖p‖ := by simpa [abs_of_nonneg t.property.1] using
      mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg p)

omit [CompleteSpace E] in
private theorem primitive_apply (p : C(UnitInterval, E)) (t : UnitInterval) :
    primitive p t = ∫ v in (0 : ℝ)..(t : ℝ), p (clampUnit v) := rfl


private theorem smooth_implicit_branch [CompleteSpace A]
    {F : A × E → E} {S : Set (A × E)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) {z : A × E} (hz : z ∈ S)
    (hi : (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ A E).IsInvertible) :
    ∃ g : A → E, ∃ O : Set A, IsOpen O ∧ z.1 ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      (∀ᶠ q in 𝓝 z, F q = F z ↔ g q.1 = q.2) := by
  have hAt := (hF z hz).contDiffAt (hS.mem_nhds hz)
  let g := hAt.implicitFunction (by simp) hi
  have hg₁ : ContDiffAt ℝ 1 g z.1 :=
    (hAt.contDiffAt_implicitFunction (by simp) hi).of_le (by simp)
  have hEq : ∀ᶠ p in 𝓝 z.1, F (p, g p) = F z :=
    hAt.eventually_apply_implicitFunction (by simp) hi
  have hgz : g z.1 = z.2 := hAt.implicitFunction_apply_self (by simp) hi
  let G (p : A) := (p, g p)
  have hG : ContinuousAt G z.1 := continuousAt_id.prodMk hg₁.continuousAt
  have hGz : G z.1 = z := Prod.ext rfl hgz
  have hGS : ∀ᶠ p in 𝓝 z.1, G p ∈ S := hG (by rw [hGz]; exact hS.mem_nhds hz)
  have hc : ContinuousAt (fun q ↦ fderiv ℝ F q ∘L ContinuousLinearMap.inr ℝ A E) z :=
    ((hF.continuousOn_fderiv_of_isOpen hS (by simp : 1 ≤ (∞ : ℕ∞ω))).continuousAt
      (hS.mem_nhds hz)).clm_comp continuousAt_const
  have hInv : ∀ᶠ p in 𝓝 z.1,
      (fderiv ℝ F (G p) ∘L ContinuousLinearMap.inr ℝ A E).IsInvertible :=
    (hc.comp_of_eq hG hGz).tendsto.eventually (by simpa only [Function.comp_apply, hGz] using hi.eventually_nhds)
  obtain ⟨O₁, hO₁, hgO₁⟩ := hg₁.contDiffOn le_rfl (by simp)
  obtain ⟨O, hOsub, hO, hzO⟩ := _root_.mem_nhds_iff.1 ((show ∀ᶠ p in 𝓝 z.1, p ∈ O₁ from hO₁).and (hEq.and (hGS.and hInv)))
  refine ⟨g, O, hO, hzO, ?_, hAt.eventually_apply_eq_iff_implicitFunction (by simp) hi⟩
  -- Recenter at each point of the branch to obtain all orders on one open set.
  intro p hp
  obtain ⟨hp₁, hpEq, hpS, hpInv⟩ := hOsub hp
  have hAt' := (hF _ hpS).contDiffAt (hS.mem_nhds hpS)
  let g' := hAt'.implicitFunction (by simp) hpInv
  have hgp : ContinuousAt g p :=
    (hgO₁.continuousOn.mono (fun q hq ↦ (hOsub hq).1)).continuousAt (hO.mem_nhds hp)
  have hGp : ContinuousAt G p := continuousAt_id.prodMk hgp
  have he : ∀ᶠ q in 𝓝 p, g q = g' q := by
    filter_upwards [hGp (hAt'.eventually_apply_eq_iff_implicitFunction (by simp) hpInv),
      hO.mem_nhds hp] with q hq hqO
    exact (hq.mp ((hOsub hqO).2.1.trans hpEq.symm)).symm
  exact (((hAt'.contDiffAt_implicitFunction (by simp) hpInv).congr_of_eventuallyEq he).contDiffWithinAt)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

private def withParameter : (C(UnitInterval, E) × P) →L[ℝ] C(UnitInterval, E × P) :=
  (LinearMap.mkContinuous
    { toFun := fun p ↦ p.1.prodMk (.const _ p.2)
      map_add' := fun x y ↦ by ext t <;> rfl
      map_smul' := fun d x ↦ by ext t <;> rfl } 1 (by
    intro p
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    change max ‖p.1 t‖ ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖
    exact max_le_max (ContinuousMap.norm_coe_le_norm p.1 t) le_rfl))

/-- Rescale the time variable to the unit interval. The path derivative of the
residual at elapsed time zero is the identity. -/
private theorem normalized_implicit (f : E × P → E) (x₀ : P → E) (u₀ : P)
    {V : Set (E × P)} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (hz : (x₀ u₀, u₀) ∈ V)
    {W : Set P} (hW : IsOpen W) (hx : ContDiffOn ℝ ∞ x₀ W) (hu₀ : u₀ ∈ W) :
    let c : C(UnitInterval, E) := .const _ (x₀ u₀)
    let F : (P × ℝ) × C(UnitInterval, E) → C(UnitInterval, E) :=
      fun ⟨(u, t), p⟩ ↦ p - ((ContinuousLinearMap.const (R := ℝ) UnitInterval) (x₀ u) +
        t • primitive (superpose f (withParameter (p, u))))
    ∃ g : P × ℝ → C(UnitInterval, E), ∃ O : Set (P × ℝ),
      IsOpen O ∧ (u₀, 0) ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      (∀ᶠ q in 𝓝 ((u₀, (0 : ℝ)), c), F q = 0 ↔ g q.1 = q.2) := by
  intro c F
  let par : ((P × ℝ) × C(UnitInterval, E)) →L[ℝ] C(UnitInterval, E × P) :=
    withParameter.comp ((ContinuousLinearMap.snd ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ _ _)))
  let S := {q : (P × ℝ) × C(UnitInterval, E) | q.1.1 ∈ W ∧ range (par q) ⊆ V}
  have hS : IsOpen S := (hW.preimage (continuous_fst.comp continuous_fst)).inter
    ((ContinuousMap.isOpen_setOfPred_range_subset hV).preimage par.continuous)
  let z := ((u₀, (0 : ℝ)), c)
  have hzS : z ∈ S := ⟨hu₀, by
    rintro _ ⟨t, rfl⟩
    exact hz⟩
  have hF : ContDiffOn ℝ ∞ F S := by
    have h₁ : ContDiffOn ℝ ∞ (fun q : (P × ℝ) × C(UnitInterval, E) ↦ x₀ q.1.1) S :=
      hx.comp (contDiff_fst.comp contDiff_fst).contDiffOn (fun _ h ↦ h.1)
    have h₂ := (contDiffOn_superpose (J := UnitInterval) hV hf).comp
      par.contDiff.contDiffOn (s := S) (fun _ h ↦ h.2)
    exact contDiff_snd.contDiffOn.sub
      (((ContinuousLinearMap.const (R := ℝ) UnitInterval).contDiff.comp_contDiffOn h₁).add
        ((contDiff_snd.comp contDiff_fst).contDiffOn.smul (primitive.contDiff.comp_contDiffOn h₂)))
  have hFd : HasFDerivAt F (fderiv ℝ F z) z :=
    ((hF z hzS).contDiffAt (hS.mem_nhds hzS)).differentiableAt (by simp) |>.hasFDerivAt
  have hl : HasFDerivAt (fun p : C(UnitInterval, E) ↦ F ((u₀, 0), p))
      (ContinuousLinearMap.id ℝ C(UnitInterval, E)) c := by
    change HasFDerivAt (fun p : C(UnitInterval, E) ↦ p - (_ + (0 : ℝ) • _)) _ _
    simpa using (hasFDerivAt_id c).sub_const c
  have he := (hFd.comp c (hasFDerivAt_prodMk_right (𝕜 := ℝ) (u₀, (0 : ℝ)) c)).unique hl
  have hi : (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  obtain ⟨g, O, hO, hzO, hg, heq⟩ := smooth_implicit_branch hS hF hzS hi
  have hzero : F z = 0 := by
    change c - (c + (0 : ℝ) • _) = 0
    simp
  exact ⟨g, O, hO, hzO, hg, hzero ▸ heq⟩


private theorem smooth_picard_solution
    (f : E × P → E) (x₀ : P → E) (u₀ : P) (x : P → ℝ → E)
    {V : Set (E × P)} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (hz : (x₀ u₀, u₀) ∈ V)
    {W : Set P} (hW : IsOpen W) (hx : ContDiffOn ℝ ∞ x₀ W) (hu₀ : u₀ ∈ W)
    {U : Set P} (hU : U ∈ 𝓝 u₀) {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hpath : ∀ u ∈ U, ContinuousOn (x u) (Icc (-T) T))
    (heq : ∀ u ∈ U, ∀ t ∈ Icc (-T) T, x u t = x₀ u + ∫ v in (0 : ℝ)..t, f (x u v, u))
    (hmem : ∀ u ∈ U, ∀ t ∈ Icc (-T) T, (x u t, u) ∈ V)
    (hbound : ∀ u ∈ U, ∀ t ∈ Icc (-T) T, ‖f (x u t, u)‖ ≤ M) :
    ∃ O : Set (P × ℝ), IsOpen O ∧ (u₀, 0) ∈ O ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ x q.1 q.2) O := by
  let I := Icc (-T) T
  let c : C(UnitInterval, E) := .const _ (x₀ u₀)
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hT.le⟩
  have hscaled {t : ℝ} (ht : t ∈ I) (s : UnitInterval) : t * (s : ℝ) ∈ I := by
    apply abs_le.mp
    calc
      |t * (s : ℝ)| = |t| * (s : ℝ) := by rw [abs_mul, abs_of_nonneg s.property.1]
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left s.property.2 (abs_nonneg _)
      _ ≤ T := by simpa using abs_le.mpr ht
  classical
  let path (q : P × ℝ) : C(UnitInterval, E) :=
    if h : q ∈ U ×ˢ I then
      ⟨fun s ↦ x q.1 (q.2 * (s : ℝ)),
        (hpath q.1 h.1).comp_continuous (by fun_prop) (hscaled h.2)⟩
    else c
  have hpath_eval {q : P × ℝ} (hq : q ∈ U ×ˢ I) (s : UnitInterval) :
      path q s = x q.1 (q.2 * (s : ℝ)) := by
    dsimp only [path]
    rw [dite_eq_left hq]
    rfl
  have hclose {q : P × ℝ} (hq : q ∈ U ×ˢ I) :
      dist (path q) c ≤ dist (x₀ q.1) (x₀ u₀) + |q.2| * M := by
    let : Nonempty UnitInterval := ⟨⟨0, by simp⟩⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro s
    rw [hpath_eval hq, heq q.1 hq.1 _ (hscaled hq.2 s)]
    change dist (x₀ q.1 + _) (x₀ u₀) ≤ _
    calc
      _ ≤ dist (x₀ q.1) (x₀ u₀) + ‖∫ v in (0 : ℝ)..q.2 * (s : ℝ), f (x q.1 v, q.1)‖ := by
        simpa using dist_add_add_le (x₀ q.1)
          (∫ v in (0 : ℝ)..q.2 * (s : ℝ), f (x q.1 v, q.1)) (x₀ u₀) 0
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ M * |q.2 * (s : ℝ) - 0| :=
            norm_integral_le_of_norm_le_const (fun v hv ↦ hbound _ hq.1 v
              (uIcc_subset_Icc h0 (hscaled hq.2 s) (uIoc_subset_uIcc hv)))
          _ ≤ |q.2| * M := by
            rw [sub_zero, abs_mul, abs_of_nonneg s.property.1, mul_comm |q.2| M, ← mul_one (M * |q.2|)]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left s.property.2 (mul_nonneg hM (abs_nonneg _))
  have hUI : U ×ˢ I ∈ 𝓝 (u₀, (0 : ℝ)) :=
    prod_mem_nhds hU (Icc_mem_nhds (by linarith) hT)
  have hpath_tend : Tendsto path (𝓝 (u₀, 0)) (𝓝 c) := by
    have hcont : ContinuousAt (fun q : P × ℝ ↦
        dist (x₀ q.1) (x₀ u₀) + |q.2| * M) (u₀, 0) := by
      have hi : ContinuousAt (fun q : P × ℝ ↦ x₀ q.1) (u₀, 0) :=
        (hx.continuousOn.continuousAt (hW.mem_nhds hu₀)).comp (continuousAt_fst (p := (u₀, (0 : ℝ))))
      have htime : ContinuousAt (fun q : P × ℝ ↦ |q.2| * M) (u₀, 0) := by fun_prop
      exact (hi.dist continuousAt_const).add htime
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hsmall := Metric.tendsto_nhds.1 hcont.tendsto ε hε
    filter_upwards [hUI, hsmall] with q hq hqs
    have hb : dist (x₀ q.1) (x₀ u₀) + |q.2| * M < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ dist (x₀ q.1) (x₀ u₀) + |q.2| * M
        from add_nonneg dist_nonneg (mul_nonneg (abs_nonneg _) hM))] using hqs
    exact (hclose hq).trans_lt hb
  obtain ⟨g, O, hO, hbase, hg, huniq⟩ := normalized_implicit f x₀ u₀ hV hf hz hW hx hu₀
  have hmatch : ∀ᶠ q in 𝓝 (u₀, (0 : ℝ)), g q = path q := by
    have hgraph := tendsto_id.prodMk_nhds hpath_tend
    filter_upwards [hUI, hgraph huniq] with q hq hu
    apply hu.mp
    apply sub_eq_zero.mpr
    ext s
    have hrange : range (withParameter (path q, q.1) : C(UnitInterval, E × P)) ⊆ V := by
      rintro _ ⟨v, rfl⟩
      change (path q v, q.1) ∈ V
      rw [hpath_eval hq]
      exact hmem q.1 hq.1 _ (hscaled hq.2 v)
    change path q s = x₀ q.1 + q.2 • primitive (superpose f (withParameter (path q, q.1))) s
    rw [hpath_eval hq, heq q.1 hq.1 _ (hscaled hq.2 s), primitive_apply]
    congr 1
    rw [← show q.2 • (∫ v in (0 : ℝ)..(s : ℝ), f (x q.1 (q.2 * v), q.1)) =
      ∫ v in (0 : ℝ)..q.2 * (s : ℝ), f (x q.1 v, q.1) by
        simpa only [mul_zero] using smul_integral_comp_mul_left
          (a := (0 : ℝ)) (b := (s : ℝ)) (fun v ↦ f (x q.1 v, q.1)) q.2]
    congr 1
    apply integral_congr
    intro v hv
    have hv' : v ∈ (Icc (0 : ℝ) 1) := uIcc_subset_Icc (by simp) s.property hv
    change f (x q.1 (q.2 * v), q.1) = superpose f (withParameter (path q, q.1)) (clampUnit v)
    rw [superpose_apply hf.continuousOn hrange, show clampUnit v = ⟨v, hv'⟩ from
      clampUnit_val ⟨v, hv'⟩]
    change f (x q.1 (q.2 * v), q.1) = f (path q ⟨v, hv'⟩, q.1)
    rw [hpath_eval hq]
  let one : UnitInterval := ⟨1, by simp⟩
  have hval : ∀ᶠ q in 𝓝 (u₀, (0 : ℝ)), x q.1 q.2 = g q one := by
    filter_upwards [hUI, hmatch] with q hq hm
    rw [hm, hpath_eval hq]
    simp [one]
  obtain ⟨O', hO'sub, hO', hbase'⟩ := _root_.mem_nhds_iff.1 ((show ∀ᶠ q in 𝓝 (u₀, (0 : ℝ)), q ∈ O from hO.mem_nhds hbase).and hval)
  refine ⟨O', hO', hbase', ?_⟩
  have hEval := (ContinuousMap.evalCLM ℝ one : C(UnitInterval, E) →L[ℝ] E).contDiff (n := ∞)
  exact (hEval.comp_contDiffOn (hg.mono (fun _ h ↦ (hO'sub h).1))).congr
    (fun _ h ↦ (hO'sub h).2)


omit [CompleteSpace E] in
private theorem linear_solution_unique {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hsmall : T * L ≤ 1 / 2) {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {w y : ℝ → E}
    (hA : ContinuousOn A (Icc (-T) T)) (hb : ContinuousOn b (Icc (-T) T))
    (hAb : ∀ v ∈ Icc (-T) T, ‖A v‖ ≤ L)
    (hw : ContinuousOn w (Icc (-T) T)) (hy : ContinuousOn y (Icc (-T) T))
    (w₀ : E)
    (hweq : ∀ t ∈ Icc (-T) T, w t = w₀ + ∫ v in (0 : ℝ)..t, A v (w v) + b v)
    (hyeq : ∀ t ∈ Icc (-T) T, y t = w₀ + ∫ v in (0 : ℝ)..t, A v (y v) + b v) :
    EqOn y w (Icc (-T) T) := by
  let I := Icc (-T) T
  let z : C(I, E) := ⟨fun v ↦ y v - w v, (hy.sub hw).domRestrict⟩
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hT.le⟩
  -- The difference of two solutions is bounded by half its sup norm.
  have hnorm : ‖z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    have hsub := uIcc_subset_Icc h0 t.property
    change ‖y t - w t‖ ≤ _
    have hi₁ : IntervalIntegrable (fun v ↦ A v (y v) + b v) MeasureTheory.volume 0 t :=
      (((hA.clm_apply hy).add hb).mono hsub).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun v ↦ A v (w v) + b v) MeasureTheory.volume 0 t :=
      (((hA.clm_apply hw).add hb).mono hsub).intervalIntegrable
    rw [hyeq t t.property, hweq t t.property, add_sub_add_left_eq_sub, ← integral_sub hi₁ hi₂]
    calc
      _ ≤ (L * ‖z‖) * |(t : ℝ) - 0| := by
        apply norm_integral_le_of_norm_le_const
        intro v hv
        rw [add_sub_add_right_eq_sub, ← map_sub]
        have hv' := hsub (uIoc_subset_uIcc hv)
        exact ((A v).le_opNorm _).trans (mul_le_mul (hAb v hv')
          (ContinuousMap.norm_coe_le_norm z ⟨v, hv'⟩) (norm_nonneg _) hL)
      _ ≤ (L * ‖z‖) * T := by
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (mul_nonneg hL (norm_nonneg _))
      _ ≤ _ := by
        rw [mul_comm _ T, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hz : ‖z‖ = 0 := by linarith [norm_nonneg z]
  intro t ht
  have h := ContinuousMap.norm_coe_le_norm z ⟨t, ht⟩
  change ‖y t - w t‖ ≤ ‖z‖ at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hz ▸ h) (norm_nonneg _)))

omit [CompleteSpace E] [CompleteSpace P] in
private theorem integral_parameter_derivative {H : P × ℝ → E} {Q : Set (P × ℝ)}
    (hQ : IsOpen Q) (hH : ContDiffOn ℝ 1 H Q) {U : Set P} (hU : IsOpen U)
    {u : P} (hu : u ∈ U) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (-T) T)
    (hsub : U ×ˢ Icc (-T) T ⊆ Q) :
    let D (a : P) (v : ℝ) := fderiv ℝ H (a, v) ∘L ContinuousLinearMap.inl ℝ P ℝ
    HasFDerivAt (fun a ↦ ∫ v in (0 : ℝ)..t, H (a, v)) (∫ v in (0 : ℝ)..t, D u v) u := by
  intro D
  let I := Icc (-T) T
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hT.le⟩
  have hI := uIcc_subset_Icc h0 ht
  have hD : ContinuousOn (fun p : P × ℝ ↦ D p.1 p.2) Q :=
    (hH.continuousOn_fderiv_of_isOpen hQ le_rfl).clm_comp continuousOn_const
  have hdCont {a : P} (ha : a ∈ U) : ContinuousOn (D a) I :=
    hD.comp (f := fun v : ℝ ↦ (a, v)) (by fun_prop) (fun v hv ↦ hsub ⟨ha, hv⟩)
  have hhCont {a : P} (ha : a ∈ U) : ContinuousOn (fun v ↦ H (a, v)) I :=
    hH.continuousOn.comp (f := fun v : ℝ ↦ (a, v)) (by fun_prop) (fun v hv ↦ hsub ⟨ha, hv⟩)
  let S := ({u} : Set P) ×ˢ I
  have hS : IsCompact S := isCompact_singleton.prod isCompact_Icc
  have hSQ : S ⊆ Q := prod_mono (singleton_subset_iff.2 hu) Subset.rfl |>.trans hsub
  obtain ⟨C, hC⟩ := hS.bddAbove_image (hD.norm.mono hSQ)
  let Q' := Q ∩ {p : P × ℝ | ‖D p.1 p.2‖ < C + 1}
  have hQ' : IsOpen Q' := hD.norm.isOpen_inter_preimage hQ isOpen_Iio
  have hSQ' : S ⊆ Q' := fun p hp ↦ ⟨hSQ hp, (hC (mem_image_of_mem _ hp)).trans_lt (by linarith)⟩
  obtain ⟨r, hr, hrsub⟩ := hS.exists_thickening_subset_open hQ' hSQ'
  have hpQ {a : P} (ha : a ∈ ball u r) {v : ℝ} (hv : v ∈ I) : (a, v) ∈ Q' :=
    hrsub (mem_thickening_iff.2 ⟨(u, v), ⟨rfl, hv⟩, by
      simpa [Prod.dist_eq, max_eq_left dist_nonneg] using ha⟩)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball u r) (bound := fun _ ↦ C + 1) (ball_mem_nhds _ hr)
  · filter_upwards [hU.mem_nhds hu] with a ha
    exact ((hhCont ha).mono (uIoc_subset_uIcc.trans hI)).aestronglyMeasurable measurableSet_uIoc
  · exact ((hhCont hu).mono hI).intervalIntegrable
  · exact ((hdCont hu).mono (uIoc_subset_uIcc.trans hI)).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun v hv a ha ↦ (hpQ ha (hI (uIoc_subset_uIcc hv))).2.le
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun v hv a ha ↦ ?_
    have h := ((hH _ (hpQ ha (hI (uIoc_subset_uIcc hv))).1).contDiffAt
      (hQ.mem_nhds (hpQ ha (hI (uIoc_subset_uIcc hv))).1)).differentiableAt_one
    exact h.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a v)


/-- Local smooth dependence and the linear variational equation along the Picard solution. -/
theorem smoothLocalSolution : statement := by
  intro E P _ _ _ _ _ _ f x₀ u₀ K ⟨V, hV, hz, hf⟩ ⟨W, hW, hu₀, hx⟩ hK
  let c := x₀ u₀
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds hz)
  let K' := K ∩ ball c R
  have hK' : c ∈ interior K' := mem_interior_iff_mem_nhds.mpr
    (inter_mem (mem_interior_iff_mem_nhds.mp hK) (ball_mem_nhds c hR))
  obtain ⟨r, ρ₀, T₀, δ, L, M, C, hr, hρ₀, hT₀, hδ, hL, hM, hC, hBK,
      hTL, hTM, hinit, hbound, x, a, hxEq, _⟩ :=
    OrdinaryV89.ApPicard.localSolution f x₀ u₀ K'
      ((hf _ hz).contDiffAt (hV.mem_nhds hz)) ((hx _ hu₀).contDiffAt (hW.mem_nhds hu₀)) hK'
  let B := closedBall c r
  let I₀ := Icc (-T₀) T₀
  let U₀ := ball u₀ (min ρ₀ R)
  have hU₀ : U₀ ∈ 𝓝 u₀ := ball_mem_nhds _ (lt_min hρ₀ hR)
  have hUρ : U₀ ⊆ ball u₀ ρ₀ := ball_subset_ball (min_le_left _ _)
  have hBV : B ×ˢ U₀ ⊆ V := by
    apply Subset.trans _ hRV
    change B ×ˢ U₀ ⊆ ball (c, u₀) R
    rw [← ball_prod_same]
    exact prod_mono (hBK.trans inter_subset_right) (ball_subset_ball (min_le_right _ _))
  have hpts {u : P} (hu : u ∈ U₀) {t : ℝ} (ht : t ∈ I₀) : (x u t, u) ∈ V :=
    hBV ⟨(hxEq u (hUρ hu)).2.1 ht, hu⟩
  obtain ⟨O, hO, ho, hX⟩ := smooth_picard_solution f x₀ u₀ x hV hf hz hW hx hu₀ hU₀ hT₀ hM
    (fun u hu ↦ (hxEq u (hUρ hu)).1) (fun u hu ↦ (hxEq u (hUρ hu)).2.2)
    (fun u hu t ht ↦ hpts hu ht) (fun u hu t ht ↦ (hbound u (hUρ hu) _ ((hxEq u (hUρ hu)).2.1 ht)).1)
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds ho)
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hu₀)
  let ρ := min (min ρ₀ R) (min η (ε / 2))
  let T := min T₀ (ε / 2)
  let U := ball u₀ ρ
  let I := Icc (-T) T
  have hT : 0 < T := lt_min hT₀ (by positivity)
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ hR) (lt_min hη (by positivity))
  have hUU : U ⊆ U₀ := ball_subset_ball (min_le_left _ _)
  have hUW : U ⊆ W := (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hηW
  have hII : I ⊆ I₀ := Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hUIO : U ×ˢ I ⊆ O := by
    apply Subset.trans _ hεO
    rw [← ball_prod_same]
    refine prod_mono (ball_subset_ball ((min_le_right _ _).trans
      ((min_le_right _ _).trans (by linarith)))) ?_
    intro t ht
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  let X (p : P × ℝ) := x p.1 p.2
  let G (p : P × ℝ) := (X p, p.1)
  let Q := O ∩ G ⁻¹' V
  have hG : ContDiffOn ℝ ∞ G O := hX.prodMk contDiff_fst.contDiffOn
  have hQ : IsOpen Q := hG.continuousOn.isOpen_inter_preimage hO hV
  have hUIQ : U ×ˢ I ⊆ Q := fun q hq ↦ ⟨hUIO hq, hpts (hUU hq.1) (hII hq.2)⟩
  let H := f ∘ G
  have hH : ContDiffOn ℝ ∞ H Q := hf.comp (hG.mono inter_subset_left) (fun _ h ↦ h.2)
  refine ⟨r, ρ, T, hr, hρ, hT, hBK.trans inter_subset_left, x, hX.mono hUIO, ?_, ?_⟩
  · intro u hu
    exact ⟨fun t ht ↦ (hxEq u (hUρ (hUU hu))).2.1 (hII ht),
      fun t ht ↦ (hxEq u (hUρ (hUU hu))).2.2 t (hII ht)⟩
  intro u hu d
  let w (v : ℝ) := fderiv ℝ (fun a ↦ x a v) u d
  let rhs (v : ℝ) (y : E) := fderiv ℝ f (x u v, u) (y, d)
  let Dₓ (v : ℝ) := fderiv ℝ X (u, v) ∘L ContinuousLinearMap.inl ℝ P ℝ
  let D (a : P) (v : ℝ) := fderiv ℝ H (a, v) ∘L ContinuousLinearMap.inl ℝ P ℝ
  have hDx (v : ℝ) (hv : v ∈ I) : HasFDerivAt (fun a ↦ x a v) (Dₓ v) u :=
    (((hX _ (hUIO ⟨hu, hv⟩)).contDiffAt (hO.mem_nhds (hUIO ⟨hu, hv⟩))).differentiableAt
      (by simp)).hasFDerivAt.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u v)
  have hDc : ContinuousOn Dₓ I :=
    ((hX.continuousOn_fderiv_of_isOpen hO (by simp : 1 ≤ (∞ : ℕ∞ω))).comp
      (by fun_prop) (fun v hv ↦ hUIO ⟨hu, hv⟩)).clm_comp continuousOn_const
  have hw : ContinuousOn w I :=
    (hDc.clm_apply (continuousOn_const (c := d))).congr (fun v hv ↦ by
      change fderiv ℝ (fun a ↦ x a v) u d = Dₓ v d
      rw [(hDx v hv).fderiv])
  have hD_rhs (v : ℝ) (hv : v ∈ I) : D u v d = rhs v (w v) := by
    have hfield := ((hf _ (hpts (hUU hu) (hII hv))).contDiffAt
      (hV.mem_nhds (hpts (hUU hu) (hII hv)))).differentiableAt (by simp) |>.hasFDerivAt
    have hpair : HasFDerivAt (fun a : P ↦ (x a v, a))
        ((Dₓ v).prod (ContinuousLinearMap.id ℝ P)) u :=
      (hDx v hv).prodMk (hasFDerivAt_id u)
    have h₁ := hfield.comp (f := fun a : P ↦ (x a v, a)) u hpair
    have hq : (u, v) ∈ Q := hUIQ ⟨hu, hv⟩
    have hHAt := (hH (u, v) hq).contDiffAt (hQ.mem_nhds hq)
    have h₂ : HasFDerivAt (fun a ↦ H (a, v)) (D u v) u :=
      (hHAt.differentiableAt (by simp)).hasFDerivAt.comp u
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) u v)
    have he : D u v = _ := h₂.unique h₁
    change D u v d = _
    rw [he]
    change fderiv ℝ f (x u v, u) (Dₓ v d, d) = _
    dsimp only [rhs, w]
    rw [(hDx v hv).fderiv]
  have hDc' : ContinuousOn (D u) I :=
    ((hH.continuousOn_fderiv_of_isOpen hQ (by simp : 1 ≤ (∞ : ℕ∞ω))).comp
      (by fun_prop) (fun v hv ↦ hUIQ ⟨hu, hv⟩)).clm_comp continuousOn_const
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hT.le⟩
  have hwEq (t : ℝ) (ht : t ∈ I) :
      w t = fderiv ℝ x₀ u d + ∫ v in (0 : ℝ)..t, rhs v (w v) := by
    have hDI := integral_parameter_derivative hQ (hH.of_le (by simp)) isOpen_ball hu hT ht hUIQ
    have hx₀d := ((hx u (hUW hu)).contDiffAt (hW.mem_nhds (hUW hu))).differentiableAt
      (by simp) |>.hasFDerivAt
    have he : (fun a ↦ x a t) =ᶠ[𝓝 u] (fun a ↦ x₀ a + ∫ v in (0 : ℝ)..t, H (a, v)) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with a ha
      exact (hxEq a (hUρ (hUU ha))).2.2 t (hII ht)
    have htD := (hx₀d.add hDI).congr_of_eventuallyEq he
    change w t = _
    dsimp only [w]
    rw [htD.fderiv]
    change fderiv ℝ x₀ u d + (∫ v in (0 : ℝ)..t, D u v) d = _
    rw [ContinuousLinearMap.intervalIntegral_apply
      ((hDc'.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable) d]
    congr 1
    exact integral_congr fun v hv ↦ hD_rhs v (uIcc_subset_Icc h0 ht hv)
  refine ⟨hw, fun t ht ↦ (hDx t ht).differentiableAt.hasFDerivAt, hwEq, ?_⟩
  intro y hy hyEq
  let A (v : ℝ) := fderiv ℝ f (x u v, u) ∘L ContinuousLinearMap.inl ℝ E P
  let b (v : ℝ) := fderiv ℝ f (x u v, u) (0, d)
  have hpath : ContinuousOn (fun v ↦ (x u v, u)) I :=
    (((hxEq u (hUρ (hUU hu))).1).mono hII).prodMk continuousOn_const
  have hFd : ContinuousOn (fun v ↦ fderiv ℝ f (x u v, u)) I :=
    (hf.continuousOn_fderiv_of_isOpen hV (by simp : 1 ≤ (∞ : ℕ∞ω))).comp
      hpath (fun v hv ↦ hpts (hUU hu) (hII hv))
  have hAb (v : ℝ) (hv : v ∈ I) : ‖A v‖ ≤ L := by
    have h := (((hf _ (hpts (hUU hu) (hII hv))).contDiffAt
      (hV.mem_nhds (hpts (hUU hu) (hII hv)))).differentiableAt (by simp)).hasFDerivAt.comp
        (x u v) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (x u v) u)
    change ‖_‖ ≤ L
    rw [show A v = fderiv ℝ (fun z ↦ f (z, u)) (x u v) from h.fderiv.symm]
    exact (hbound u (hUρ (hUU hu)) _ ((hxEq u (hUρ (hUU hu))).2.1 (hII hv))).2
  have hdecomp (v : ℝ) (z : E) : rhs v z = A v z + b v := by
    change fderiv ℝ f (x u v, u) (z, d) =
      fderiv ℝ f (x u v, u) (z, 0) + fderiv ℝ f (x u v, u) (0, d)
    rw [← map_add]
    simp
  apply linear_solution_unique hT hL ((mul_le_mul_of_nonneg_right (min_le_left _ _) hL).trans hTL)
    (hFd.clm_comp continuousOn_const) (hFd.clm_apply continuousOn_const) hAb hw hy
    (fderiv ℝ x₀ u d)
  · simpa only [hdecomp] using hwEq
  · intro t ht
    rw [hyEq t ht]
    congr 1
    exact integral_congr (fun v _ ↦ hdecomp v (y v))

end

end OrdinaryV89.ApVariation
