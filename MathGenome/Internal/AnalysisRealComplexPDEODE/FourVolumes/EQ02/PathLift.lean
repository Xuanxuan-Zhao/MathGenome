import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.PathLift
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace FourVolumes.EQ02
variable {J A E : Type} [TopologicalSpace J] [CompactSpace J]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private def act (D : C(J, A →L[ℝ] E)) : A →L[ℝ] C(J, E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun t => D t v, D.continuous.clm_apply continuous_const⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    ‖D‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).2 fun t =>
      (D t).le_of_opNorm_le (D.norm_coe_le_norm t) v)

private def assemble : C(J, A →L[ℝ] E) →L[ℝ] A →L[ℝ] C(J, E) :=
  LinearMap.mkContinuous
    { toFun := act (A := A) (J := J) (E := E)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (fun D => by
      rw [one_mul]
      exact (act D).opNorm_le_bound (norm_nonneg D) fun v =>
        (ContinuousMap.norm_le _ (by positivity)).2 fun t =>
          (D t).le_of_opNorm_le (D.norm_coe_le_norm t) v)

variable {V : Set A} {G : J → A → E}

omit [CompactSpace J] [NormedSpace ℝ A] [NormedSpace ℝ E] in
private lemma liftContinuous
    (h : ContinuousOn (fun p : J × A => G p.1 p.2) (univ ×ˢ V)) :
    ∃ F : A → C(J, E), (∀ a ∈ V, ∀ t, F a t = G t a) ∧ ContinuousOn F V := by
  classical
  have hc (a : A) (ha : a ∈ V) : Continuous (fun t => G t a) :=
    h.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, ha⟩)
  let F : A → C(J,E) := fun a => if ha : a ∈ V then ⟨_, hc a ha⟩ else 0
  have he (a) (ha : a ∈ V) (t) : F a t = G t a := by simp [F, ha]
  refine ⟨F, he, ContinuousMap.continuousOn_of_continuousOn_uncurry F ?_⟩
  exact (h.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)).congr
    (fun p hp => he _ hp.1 _)

private lemma liftDeriv (ho : IsOpen V) (F : A → C(J,E)) (D : A → C(J,A →L[ℝ] E))
    (he : ∀ a ∈ V, ∀ t, F a t = G t a)
    (hd : ∀ a ∈ V, ∀ t, D a t = fderiv ℝ (G t) a)
    (hc : ContinuousOn D V) (hg : ∀ t, DifferentiableOn ℝ (G t) V)
    (a : A) (ha : a ∈ V) : HasFDerivAt F (assemble (D a)) a := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds ha) ((hc.continuousAt (ho.mem_nhds ha))
      (Metric.ball_mem_nhds (D a) hε)))
  filter_upwards [Metric.ball_mem_nhds a hr] with b hb
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖F b t - F a t - D a t (b - a)‖ ≤ ε * ‖b - a‖
  rw [he b (hs hb).1, he a ha, hd a ha]
  apply (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (hg t x (hs hx).1).differentiableAt (ho.mem_nhds (hs hx).1))
    _ (Metric.mem_ball_self hr) hb
  intro x hx
  rw [← hd x (hs hx).1, ← hd a ha]
  exact ((D x - D a).norm_coe_le_norm t).trans
    (le_of_lt (by rw [← dist_eq_norm_sub]; exact (hs hx).2))

private lemma liftFinite (ho : IsOpen V) (m : ℕ) (F : A → C(J,E))
    (he : ∀ a ∈ V, ∀ t, F a t = G t a) (hc : ContinuousOn F V)
    (hg : ∀ t, ContDiffOn ℝ m (G t) V)
    (hj : ∀ n : ℕ, n ≤ m → ContinuousOn
      (fun p : J × A => iteratedFDeriv ℝ n (G p.1) p.2) (univ ×ˢ V)) :
    ContDiffOn ℝ m F V := by
  induction m generalizing E with
  | zero => simpa using contDiffOn_zero (𝕜 := ℝ) |>.2 hc
  | succ m ih =>
    let H := fun t => fderiv ℝ (G t)
    have hj' (n : ℕ) (hn : n ≤ m) : ContinuousOn
        (fun p : J × A => iteratedFDeriv ℝ n (H p.1) p.2) (univ ×ˢ V) := by
      have h := (continuousMultilinearCurryRightEquiv' ℝ n A E).continuous.comp_continuousOn
        (hj (n+1) (Nat.succ_le_succ hn))
      simpa only [Function.comp_def, iteratedFDeriv_succ_eq_comp_right,
        LinearIsometryEquiv.apply_symm_apply, H] using h
    have hH : ContinuousOn (fun p : J × A => H p.1 p.2) (univ ×ˢ V) := by
      have h := (continuousMultilinearCurryFin0 ℝ A (A →L[ℝ] E)).continuous.comp_continuousOn
        (hj' 0 (Nat.zero_le _))
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
        LinearIsometryEquiv.apply_symm_apply] using h
    obtain ⟨D, hd, hD⟩ := liftContinuous (G := H) hH
    have hG (t : J) := (contDiffOn_succ_iff_fderiv_of_isOpen (n := m) ho).mp
      (by simpa only [Nat.cast_succ] using hg t : ContDiffOn ℝ (m + 1 : ℕ∞ω) (G t) V)
    have d := liftDeriv ho F D he hd hD (fun t => (hG t).1)
    have hreg := ih (G := H) D hd hD (fun t => (hG t).2.2) hj'
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun a ha => (d a ha).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · let L : C(J,A →L[ℝ] E) →L[ℝ] A →L[ℝ] C(J,E) := assemble
      have hcomp : ContDiffOn ℝ m (L ∘ D) V := by
        exact @ContDiffOn.continuousLinearMap_comp ℝ A (C(J,A →L[ℝ] E))
          (A →L[ℝ] C(J,E)) _ _ _ _ _ _ _ V D m (by exact L) hreg
      exact hcomp.congr fun a ha => (d a ha).fderiv

theorem pathLift : Specs.pathLift := by
  intro J A E _ _ _ _ _ _ V ho k G h0 hg hj
  obtain ⟨F, he, hc⟩ := liftContinuous (G := G) h0
  have hF : ContDiffOn ℝ k F V := by
    apply contDiffOn_iff_forall_nat_le.mpr
    intro m hm
    exact liftFinite ho m F he hc (fun t => contDiffOn_iff_forall_nat_le.mp (hg t) m hm)
      (fun n hn => hj n ((ENat.natCast_le_natCast.mpr hn).trans hm))
  refine ⟨F, he, hF, ?_⟩
  intro n hn a ha v t
  let L : C(J,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  have h : L ∘ F =ᶠ[𝓝 a] G t := by
    filter_upwards [ho.mem_nhds ha] with b hb using he b hb t
  have eq := (h.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  rw [L.iteratedFDeriv_comp_left (hF.contDiffAt (ho.mem_nhds ha)) (by exact_mod_cast hn)] at eq
  exact DFunLike.congr_fun eq v

end FourVolumes.EQ02
