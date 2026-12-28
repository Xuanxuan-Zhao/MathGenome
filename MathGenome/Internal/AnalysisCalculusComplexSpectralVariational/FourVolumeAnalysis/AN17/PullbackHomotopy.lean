import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ExactIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Normed.Module.Alternating.Curry

noncomputable section
namespace FourVolumeAnalysis.AN17.Forms
open D04 MeasureTheory Set Filter
open Specs.FourVolumeAnalysis.AN02.Forms (Alt)
open scoped ContDiff Topology
variable {k n : ℕ}

private theorem compact_support_preimage {X : Type} [TopologicalSpace X] {S : Set X}
    (hc : IsCompact S) {G : X → E n} (hg : ContinuousOn G S) (a : field n k) :
    IsCompact (S ∩ G ⁻¹' tsupport a) := by
  let := isCompact_iff_compactSpace.mp hc
  have h := ((isClosed_tsupport a).preimage (continuousOn_iff_continuous_domRestrict.mp hg)).isCompact
  have e : S ∩ G ⁻¹' tsupport a = Subtype.val '' (S.domRestrict G ⁻¹' tsupport a) := by
    ext x
    exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩, by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩
  rw [e]
  exact h.image continuous_subtype_val

private theorem eval_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → E n} {x : X} (hg : ContDiffAt ℝ ∞ G x)
    {a : field n k} (ha : ContDiff ℝ ∞ a) (v : Fin k → X) :
    ContDiffAt ℝ ∞ (fun y => a (G y) (fun i => fderiv ℝ G y (v i))) x := by
  have hv : ContDiffAt ℝ ∞ (fun y i => fderiv ℝ G y (v i)) x :=
    contDiffAt_pi.mpr fun i => (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact ContinuousAlternatingMap.analyticAt_apply.contDiffAt.comp x
    ((ha.contDiffAt.comp x hg).prodMk hv)

private theorem field_smooth {a : field (k+1) k} {x : E (k+1)}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => a y v) x) : ContDiffAt ℝ ∞ a x := by
  obtain ⟨T,hT⟩ := signedCoordinates k
  have ht : ContDiffAt ℝ ∞ (fun y => T (a y)) x := by
    apply contDiffAt_pi.mpr
    intro j
    simp only [hT, signedCoeff]
    exact contDiffAt_const.mul (h _)
  simpa [Function.comp_def] using T.symm.contDiff.contDiffAt.comp x ht

theorem integral_pullback_exterior_zero (U : Set (E (k+1))) (G : E (k+1) → E (k+1))
    (a : field (k+1) k) (hu : IsOpen U) (hb : Bornology.IsBounded U)
    (hg : ∀ x ∈ closure U, ContDiffAt ℝ ∞ G x) (ha : smooth a)
    (hz : ∀ x ∈ frontier U, G x ∉ tsupport a) :
    integral U (pullback G (exterior a)) = 0 := by
  have hc := compact_support_preimage hb.isCompact_closure
    (G := G) (fun x hx => (hg x hx).continuousAt.continuousWithinAt) a
  have hi : closure U ∩ G ⁻¹' tsupport a ⊆ U := by
    intro x hx
    by_contra hn
    exact hz x ⟨hx.1, fun h => hn (interior_subset h)⟩ hx.2
  have hs : ContDiffOn ℝ ∞ (pullback G a) U := fun x hx =>
    (field_smooth (a := pullback G a)
      (fun v => eval_smooth (hg x (subset_closure hx)) ha v)).contDiffWithinAt
  have h0 := integral_exterior_zero U (pullback G a) hu hs _ hc hi (by
    intro x hx hn
    have he : a (G x) = 0 := by
      by_contra h
      exact hn ⟨subset_closure hx, subset_tsupport a h⟩
    ext v
    change a (G x) _ = _
    rw [he]
    rfl)
  refine Eq.trans ?_ h0
  apply setIntegral_congr_fun hu.measurableSet
  intro x hx
  exact congrArg (fun b : Alt (k+1) (k+1) => b (standardBasis _))
    (extDeriv_pullback ((show ContDiff ℝ ∞ a from ha).differentiable (by simp) _)
      (hg x (subset_closure hx)) (by simp)).symm

private abbrev Cyl (n : ℕ) := ℝ × E n
private abbrev Joint (n : ℕ) := Cyl n → Cyl n [⋀^Fin n]→L[ℝ] ℝ
private def spatial (n : ℕ) : E n →L[ℝ] Cyl n := ContinuousLinearMap.inr ℝ _ _
private def frameV (n : ℕ) : Fin n → Cyl n := fun i => spatial n (standardBasis n i)
private def component (B : Joint (k+1)) (t : ℝ) : field (k+1) k :=
  fun x => ((B (t,x)).curryLeft (1,0)).compContinuousLinearMap (spatial _)

private theorem slice_deriv (t : ℝ) (x : E n) :
    HasFDerivAt (fun y => (t,y)) (spatial n) x :=
  (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)

private theorem split_closed (B : Joint (k+1)) (t : ℝ) (x : E (k+1))
    (hd : DifferentiableAt ℝ B (t,x)) (hc : extDeriv B (t,x) = 0)
    (ha : DifferentiableAt ℝ (component B t) x) :
    fderiv ℝ (fun z => B z (frameV _)) (t,x) (1,0) =
      top (exterior (component B t)) x := by
  let v := frameV (k+1)
  let u : Cyl (k+1) := (1,0)
  have h := extDeriv_apply hd (Fin.cons u v)
  rw [hc, Fin.sum_univ_succ] at h
  have e0 : (0 : Fin (k+2)).removeNth ((Fin.cons u v : Fin (k+2) → Cyl (k+1))) = v := by
    funext i
    simp [Fin.removeNth]
  rw [e0, Fin.cons_zero, Fin.val_zero, pow_zero, one_smul] at h
  change _ = extDeriv (component B t) x (standardBasis _)
  rw [extDeriv_apply ha]
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine Eq.trans ?_ h.symm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have es : i.succ.removeNth ((Fin.cons u v : Fin (k+2) → Cyl (k+1))) = Fin.cons u (i.removeNth v) :=
    Fin.cons_comp_succ_succAbove u v i
  rw [es, Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  let w : Fin (k+1) → Cyl (k+1) := Fin.cons u (i.removeNth v)
  have d := (hd.continuousAlternatingMap_apply_const w).hasFDerivAt.comp x (slice_deriv t x)
  change -((-1 : ℤ) ^ i.val • fderiv ℝ ((fun z => B z w) ∘ (fun y => (t,y))) x
    (standardBasis _ i)) = _
  rw [d.fderiv]
  rfl

private theorem integral_time (U : Set (E n)) (hu : IsOpen U) (hb : Bornology.IsBounded U)
    (t : ℝ) (f : Cyl n → ℝ) (hf : ∀ x ∈ closure U, ContDiffAt ℝ ∞ f (t,x)) :
    HasDerivAt (fun s => ∫ x in U, f (s,x))
      (∫ x in U, fderiv ℝ f (t,x) (1,0)) t := by
  let K := closure U
  have hk : IsCompact K := hb.isCompact_closure
  let A := {z | ContDiffAt ℝ 1 f z}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun z hz =>
    ContDiffAt.eventually hz (by simp)
  have hs : ({t} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨s,x⟩ ⟨(rfl : s = t),hx⟩
    exact (hf _ hx).of_le (m := 1) (by simp)
  obtain ⟨u,v,ou,_,ut,kv,ha⟩ := generalized_tube_lemma isCompact_singleton hk ho hs
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (ut (mem_singleton t)))
  let S := Metric.closedBall t (r/2)
  have hm : S ∈ 𝓝 t := Metric.closedBall_mem_nhds _ (half_pos hr)
  have hc : IsCompact S := isCompact_closedBall _ _
  have hd (z : Cyl n) (hz : z ∈ S ×ˢ K) : ContDiffAt ℝ 1 f z :=
    ha ⟨hr' (Metric.closedBall_subset_ball (half_lt_self hr) hz.1), kv hz.2⟩
  let g := fun z => fderiv ℝ f z (1,0)
  have hg : ContinuousOn g (S ×ˢ K) := fun z hz =>
    (((hd z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨C,hC⟩ := (hc.prod hk).exists_bound_of_continuousOn hg
  have hi (s) (hs : s ∈ S) : IntegrableOn (fun x => f (s,x)) U volume :=
    (ContinuousOn.integrableOn_compact hk (μ := volume) (f := fun x => f (s,x))
      (fun x hx => ((hd _ ⟨hs,hx⟩).continuousAt.comp
        (slice_deriv s x).continuousAt).continuousWithinAt)).mono_set subset_closure
  have ht := mem_of_mem_nhds hm
  have hj : IntegrableOn (fun x => g (t,x)) U volume :=
    (ContinuousOn.integrableOn_compact hk (μ := volume) (f := fun x => g (t,x))
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨ht,hx⟩))).mono_set subset_closure
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => f (s,x)) (F' := fun s x => g (s,x)) (bound := fun _ => C) hm
    (eventually_of_mem hm fun s h => (hi s h).aestronglyMeasurable)
    (hi t ht) hj.aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [ae_restrict_mem hu.measurableSet] with x hx s hs
    exact hC _ ⟨hs,subset_closure hx⟩
  · exact (continuousOn_const.integrableOn_compact hk).mono_set subset_closure
  · filter_upwards [ae_restrict_mem hu.measurableSet] with x hx s hs
    exact ((hd (s,x) ⟨hs,subset_closure hx⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

private def jointPull (G : Cyl n → E n) (w : field n n) : Joint n :=
  fun z => (w (G z)).compContinuousLinearMap (fderiv ℝ G z)

private theorem joint_closed {G : Cyl n → E n} {w : field n n} {z : Cyl n}
    (hg : ContDiffAt ℝ ∞ G z) (hw : ContDiff ℝ ∞ w) :
    extDeriv (jointPull G w) z = 0 := by
  unfold jointPull
  rw [extDeriv_pullback (hw.differentiable (by simp) _) hg (by simp)]
  ext v
  apply AlternatingMap.map_linearDependent (extDeriv w (G z)).toAlternatingMap
    (fun i => fderiv ℝ G z (v i))
  intro hl
  have h := hl.fintype_card_le_finrank
  simp [E] at h

private theorem slice_top {G : Cyl n → E n} (w : field n n) {s : ℝ} {x : E n}
    (hg : DifferentiableAt ℝ G (s,x)) :
    top (pullback (fun y => G (s,y)) w) x = jointPull G w (s,x) (frameV _) := by
  change w (G (s,x)) (fun i => fderiv ℝ (G ∘ fun y => (s,y)) x (standardBasis n i)) = _
  rw [(hg.hasFDerivAt.comp x (slice_deriv s x)).fderiv]
  rfl

theorem homotopy_deriv_zero (U : Set (E (k+1))) (G : Cyl (k+1) → E (k+1))
    (w : field (k+1) (k+1)) (hu : IsOpen U) (hb : Bornology.IsBounded U)
    (hg : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closure U, ContDiffAt ℝ ∞ G z)
    (hw : smooth w) (hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, G (t,x) ∉ tsupport w)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => integral U (pullback (fun x => G (s,x)) w)) 0 (Icc 0 1) t := by
  change ContDiff ℝ ∞ w at hw
  let B := jointPull G w
  let f := fun z => B z (frameV _)
  have hf (x) (hx : x ∈ closure U) : ContDiffAt ℝ ∞ f (t,x) :=
    eval_smooth (hg _ ⟨ht,hx⟩) hw (frameV _)
  have hi := integral_time U hu hb t f hf
  let S := (Icc (0 : ℝ) 1 ×ˢ closure U) ∩ G ⁻¹' tsupport w
  have hc : IsCompact S := compact_support_preimage (isCompact_Icc.prod hb.isCompact_closure)
    (G := G) (fun z h => (hg z h).continuousAt.continuousWithinAt) w
  have hk : Prod.snd '' S ⊆ U := by
    rintro _ ⟨⟨s,x⟩,⟨⟨hs,hx⟩,hh⟩,rfl⟩
    by_contra hn
    exact hz s hs x ⟨hx,fun h => hn (interior_subset h)⟩ hh
  have ha (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ (component B t) x := by
    apply field_smooth
    intro v
    let V : Fin (k+1) → Cyl (k+1) := Fin.cons (1,0) (fun i => spatial _ (v i))
    exact (eval_smooth (hg (t,x) ⟨ht,subset_closure hx⟩) hw V).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have h0 := integral_exterior_zero U (component B t) hu
    (fun x hx => (ha x hx).contDiffWithinAt) _ (hc.image continuous_snd) hk (by
      intro x hx hn
      have he : w (G (t,x)) = 0 := by
        by_contra h
        exact hn ⟨(t,x),⟨⟨ht,subset_closure hx⟩,subset_tsupport w h⟩,rfl⟩
      have he' : B (t,x) = 0 := by
        unfold B jointPull
        rw [he]
        ext
        rfl
      unfold component
      rw [he']
      ext
      rfl)
  have hd : (∫ x in U, fderiv ℝ f (t,x) (1,0)) = 0 := by
    refine Eq.trans ?_ h0
    apply setIntegral_congr_fun hu.measurableSet
    intro x hx
    have h := hg (t,x) ⟨ht,subset_closure hx⟩
    apply split_closed B t x _ (joint_closed h hw) ((ha x hx).differentiableAt (by simp))
    exact ((hw.differentiable (by simp) _).comp (t,x) (h.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
      ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  rw [hd] at hi
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      integral U (pullback (fun x => G (s,x)) w) = ∫ x in U, f (s,x) :=
    setIntegral_congr_fun hu.measurableSet fun x hx =>
      slice_top w ((hg (s,x) ⟨hs,subset_closure hx⟩).differentiableAt (by simp))
  exact hi.hasDerivWithinAt.congr he (he t ht)

end FourVolumeAnalysis.AN17.Forms
