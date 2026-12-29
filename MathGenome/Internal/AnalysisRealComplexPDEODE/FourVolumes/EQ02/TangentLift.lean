import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeanoBox
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {U : Set E} {H : E → F} {f : E → E} {c : F}

private theorem liftGraph (hf : ContinuousOn f U) (s : ℝ) (a : G)
    (θ : G → E) (P : E →L[ℝ] G)
    (good : ∀ᶠ z in 𝓝 a, θ z ∈ U ∧ H (θ z) = c ∧
      DifferentiableAt ℝ θ z ∧ fderiv ℝ θ z (P (f (θ z))) = f (θ z)) :
    ∃ h : ℝ, 0 < h ∧ ∃ x, ClassicalIVP (univ ×ˢ U) (fun _ => f)
      (Icc (s-h) (s+h)) x s (θ a) ∧ ∀ t ∈ Icc (s-h) (s+h), H (x t) = c := by
  obtain ⟨V, sub, op, ha⟩ := mem_nhds_iff.mp good
  have ht : ContinuousOn θ V := fun z hz => (sub hz).2.2.1.continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun z => P (f (θ z))) V :=
    P.continuous.comp_continuousOn (hf.comp ht (fun z hz => (sub hz).1))
  obtain ⟨h, hh, y, ⟨hi, gy, cy, _, dy⟩, hs, ey⟩ :=
    peano_local (f := fun _ z => P (f (θ z))) (U := univ ×ˢ V)
      (s := s) (ξ := a) (by rw [(isOpen_univ.prod op).interior_eq]; exact ⟨trivial, ha⟩)
      (hc.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have cx := ht.comp cy (fun t ht => (gy t ht).2)
  have gx : MapsTo (θ ∘ y) (Icc (s-h) (s+h)) U := fun t ht => (sub (gy t ht).2).1
  refine ⟨h, hh, θ ∘ y, ⟨⟨hi, fun t ht => ⟨trivial, gx ht⟩, cx, hf.comp cx gx, ?_⟩,
    hs, congrArg θ ey⟩, fun t ht => (sub (gy t ht).2).2.1⟩
  intro t ht'
  obtain ⟨d, e⟩ := (sub (gy t ht').2).2.2
  change HasDerivWithinAt (θ ∘ y) (f (θ (y t))) _ t
  rw [← e]
  exact d.hasFDerivAt.comp_hasDerivWithinAt t (dy t ht')

private theorem liftChart (ho : IsOpen U) (hH : ContDiffOn ℝ 1 H U) (hf : ContinuousOn f U)
    (tan : ∀ x ∈ U, H x = c → fderiv ℝ H x (f x) = 0)
    (s : ℝ) (ξ : E) (hx : ξ ∈ U) (he : H ξ = c)
    (P : E →L[ℝ] G) (e : OpenPartialHomeomorph E (F × G))
    (chart : ⇑e = fun x => (H x, P x)) (hs : ξ ∈ e.source)
    (hinv : ContDiffAt ℝ 1 (⇑e.symm) (e ξ)) :
    ∃ h : ℝ, 0 < h ∧ ∃ x, ClassicalIVP (univ ×ˢ U) (fun _ => f)
      (Icc (s-h) (s+h)) x s ξ ∧ ∀ t ∈ Icc (s-h) (s+h), H (x t) = c := by
  let i : G → F × G := fun z => (c, z)
  let θ := e.symm ∘ i
  have ei : i (P ξ) = e ξ := by simp only [i, chart, he]
  have base : θ (P ξ) = ξ := by simp only [θ, Function.comp_apply, ei, e.left_inv hs]
  suffices good : ∀ᶠ z in 𝓝 (P ξ), θ z ∈ U ∧ H (θ z) = c ∧
      DifferentiableAt ℝ θ z ∧ fderiv ℝ θ z (P (f (θ z))) = f (θ z) by
    simpa only [base] using liftGraph hf s (P ξ) θ P good
  have ti : Tendsto i (𝓝 (P ξ)) (𝓝 (e ξ)) := by
    rw [← ei]
    exact (continuous_const.prodMk continuous_id).continuousAt
  have tt : Tendsto θ (𝓝 (P ξ)) (𝓝 ξ) := by
    simpa only [e.left_inv hs] using hinv.continuousAt.tendsto.comp ti
  filter_upwards [tt (ho.mem_nhds hx), ti (e.open_target.mem_nhds (e.map_source hs)),
    ti.eventually (hinv.eventually (by simp))] with z hz ht hd
  have right : e (θ z) = i z := e.right_inv ht
  have level : H (θ z) = c := by rw [chart] at right; exact congrArg Prod.fst right
  have dinv := (hd.differentiableAt one_ne_zero).hasFDerivAt
  have di := (hasFDerivAt_const (𝕜 := ℝ) c z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have dt := dinv.comp z di
  refine ⟨hz, level, dt.differentiableAt, ?_⟩
  have de : HasFDerivAt (⇑e) ((fderiv ℝ H (θ z)).prod P) (θ z) := by
    rw [chart]
    exact ((hH.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.prodMk
      P.hasFDerivAt
  rw [← right] at dinv
  have did := (dinv.comp (θ z) de).congr_of_eventuallyEq (f₁ := id)
    (show id =ᶠ[𝓝 (θ z)] (⇑e.symm) ∘ (⇑e) from
      (e.open_source.eventually_mem (e.map_target ht)).mono fun y hy => (e.left_inv hy).symm)
  rw [show fderiv ℝ θ z = _ from dt.fderiv]
  have eq := congrArg (fun L : E →L[ℝ] E => L (f (θ z))) did.fderiv
  change fderiv ℝ id (θ z) (f (θ z)) =
    fderiv ℝ (⇑e.symm) (e (θ z)) (fderiv ℝ H (θ z) (f (θ z)), P (f (θ z))) at eq
  rw [fderiv_id, right, tan _ hz level] at eq
  exact eq.symm

theorem tangentLift (ho : IsOpen U) (hH : ContDiffOn ℝ 1 H U) (hf : ContinuousOn f U)
    (rank : ∀ x ∈ U, H x = c → Function.Surjective (fderiv ℝ H x))
    (tan : ∀ x ∈ U, H x = c → fderiv ℝ H x (f x) = 0)
    (s : ℝ) (ξ : E) (hx : ξ ∈ U) (he : H ξ = c) :
    ∃ h : ℝ, 0 < h ∧ ∃ x, ClassicalIVP (univ ×ˢ U) (fun _ => f)
      (Icc (s-h) (s+h)) x s ξ ∧ ∀ t ∈ Icc (s-h) (s+h), H (x t) = c := by
  let D := fderiv ℝ H ξ
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ F
  obtain ⟨P, hp⟩ := D.ker_closedComplemented_of_finiteDimensional_range
  have surj : D.range = ⊤ := LinearMap.range_eq_top.mpr (rank ξ hx he)
  let L := D.equivProdOfSurjectiveOfIsCompl P surj
    (LinearMap.range_eq_of_proj hp) (LinearMap.isCompl_of_proj hp)
  have ch := hH.contDiffAt (ho.mem_nhds hx)
  have d : HasFDerivAt (fun x => (H x, P x)) (L : E →L[ℝ] F × D.ker) ξ :=
    (ch.differentiableAt one_ne_zero).hasFDerivAt.prodMk P.hasFDerivAt
  have cd := ch.prodMk P.contDiff.contDiffAt
  let e := cd.toOpenPartialHomeomorph _ d one_ne_zero
  exact liftChart ho hH hf tan s ξ hx he P e rfl
    (cd.mem_toOpenPartialHomeomorph_source d one_ne_zero) (cd.to_localInverse d one_ne_zero)

end FourVolumes.EQ02
