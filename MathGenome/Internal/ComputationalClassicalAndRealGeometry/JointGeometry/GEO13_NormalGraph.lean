import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_NormalGraph
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening

namespace JointGeometry.NormalGraph

open Specs.JointGeometry.GEO13_NormalGraph
open Specs.JointGeometry.GEO13_Tube (UniformTube normalDisk)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EuclideanTubularData
open Set Filter Metric
open scoped Topology ContDiff NNReal

noncomputable section

private theorem restrict_injective {q : ℕ} {A B : Euclidean q →L[ℝ] Euclidean q}
    (hA : ∀ y, A (A y) = A y) (h : ‖A - B‖ < 1) :
    Function.Injective (restrictProjector A B) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hxA : A x.val = x.val := by
    obtain ⟨z, hz⟩ := x.property
    change A z = x.val at hz
    rw [← hz, hA]
  have hxB : B x.val = 0 := congrArg Subtype.val hx
  have hxD : (A - B) x.val = x.val := by simp [hxA, hxB]
  have hn := (A - B).le_opNorm x.val
  rw [hxD] at hn
  apply Subtype.ext
  change x.val = 0
  by_contra hne
  exact (not_lt_of_ge hn) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) h)

theorem projectorRestriction : projectorRestrictionType := by
  intro q A B hA hB h
  have hi := restrict_injective hA h
  have hj : Function.Injective (restrictProjector B A) :=
    restrict_injective hB (by simpa only [norm_sub_rev B A] using h)
  refine ⟨hi, ?_⟩
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi]
  exact (LinearMap.finrank_le_finrank_of_injective hi).antisymm
    (LinearMap.finrank_le_finrank_of_injective hj)

private theorem invertible_of_norm_sub_id_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] E) (hD : ‖D - ContinuousLinearMap.id ℝ E‖ < 1) :
    D.IsInvertible := by
  have h : ‖(1 : E →L[ℝ] E) - D‖ < 1 := by
    rwa [norm_sub_rev]
  have hu := isUnit_one_sub_of_norm_lt_one h
  have hunit : IsUnit D := by simpa only [sub_sub_cancel] using hu
  obtain ⟨u, huD⟩ := hunit
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := ↑u⁻¹)
    (by rw [← huD]; exact u.mul_inv) (by rw [← huD]; exact u.inv_mul)

private theorem existsUnique_small_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) (f : E → E)
    (hd : ∀ z ∈ closedBall (0 : E) r, DifferentiableAt ℝ f z)
    (hD : ∀ z ∈ closedBall (0 : E) r, ‖fderiv ℝ f z‖ ≤ 1 / 2)
    (hval : ∀ z ∈ closedBall (0 : E) r, ‖f z‖ < r) :
    ∃! z, ‖z‖ < r ∧ f z = z := by
  let K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let s := closedBall (0 : E) r
  have hK : K < 1 := by change (1 : ℝ) / 2 < 1; norm_num
  have hs : MapsTo f s s := fun z hz => mem_closedBall_zero_iff.mpr (hval z hz).le
  have hl : LipschitzOnWith K f s :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le hd (fun z hz => hD z hz) (convex_closedBall _ _)
  have hcon : ContractingWith K (hs.restrict f s s) := ⟨hK, hl.mapsToRestrict hs⟩
  obtain ⟨y, hy, hfy, _⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hs
    (show (0 : E) ∈ s by simpa [s] using hr.le) (edist_ne_top _ _)
  refine ⟨y, ⟨by simpa only [hfy.eq] using hval y hy, hfy.eq⟩, ?_⟩
  rintro z ⟨hz, hfz⟩
  have hzs : z ∈ s := mem_closedBall_zero_iff.mpr hz.le
  have hd' := hl.dist_le_mul z hzs y hy
  rw [hfz, hfy.eq] at hd'
  simpa [dist_eq_zero] using
    (show dist z y = 0 by nlinarith [dist_nonneg (x := z) (y := y), show (K : ℝ) = 1 / 2 by rfl])

open JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.MapData

open private ambientBaseExtension norm_sq_le_squareLength contDiff_squareLength
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube

section Tube

variable {n q : ℕ} {Q : Set (Euclidean q)} {S : Manifold n .euclidean Q}
  {T : Manifold q .euclidean (Euclidean q)} (U : UniformTube S T)

private theorem base_on (x : U.neighborhood) : base U x.val = (U.base x).val := by
  simp [base, x.property]

private theorem projector_on (x : U.neighborhood) : projector U x.val = U.projector (U.base x) := by
  simp [projector, x.property]

private theorem base_at_base (p : Q) : base U p.val = p.val := by
  rw [base_on U ⟨p.val, U.containsBase p.property⟩, U.fixesBase]

private theorem projector_at_base (p : Q) : projector U p.val = U.projector p := by
  rw [projector_on U ⟨p.val, U.containsBase p.property⟩, U.fixesBase]

private theorem displacement_in_fiber (x : U.neighborhood) :
    displacement U x.val ∈ normalFiber S Subtype.val (U.base x) := by
  let z := U.addition.symm x
  have he : x.val = z.val.val.1.val + z.val.val.2 := by
    rw [← U.addition.apply_symm_apply x, U.addition_eq]
    rfl
  have hd : displacement U x.val = z.val.val.2 := by
    rw [displacement, base_on U x, U.base_eq x, he]
    exact add_sub_cancel_left _ _
  rw [hd, U.base_eq x]
  exact z.val.property

private theorem normalAddition_data {p : Q} {z : Euclidean q}
    (hz : z ∈ normalFiber S Subtype.val p) (h : dotProduct z z < U.radius ^ 2) :
    p.val + z ∈ U.neighborhood ∧ base U (p.val + z) = p.val ∧
      projector U (p.val + z) = U.projector p ∧ displacement U (p.val + z) = z := by
  let d : normalDisk S U.radius := ⟨⟨(p, z), hz⟩, h⟩
  have he : (U.addition d).val = p.val + z := U.addition_eq d
  have hb : U.base (U.addition d) = p := by
    rw [U.base_eq, U.addition.symm_apply_apply]
  refine ⟨he ▸ (U.addition d).property, ?_, ?_, ?_⟩
  · rw [← he, base_on, hb]
  · rw [← he, projector_on, hb]
  · rw [displacement, ← he, base_on, hb, he, add_sub_cancel_left]

private theorem closedTube_add {η : ℝ} (hη : 0 < η) (hr : η < U.radius)
    {p : Q} {z : Euclidean q} (hz : z ∈ normalFiber S Subtype.val p)
    (hd : dotProduct z z ≤ η ^ 2) : p.val + z ∈ closedTube U η := by
  have h := normalAddition_data U hz
    (hd.trans_lt ((sq_lt_sq₀ hη.le U.positive.le).mpr hr))
  exact ⟨h.1, by rwa [h.2.2.2]⟩

private theorem smooth_base (ht : euclideanChart q ∈ T.smoothStructure.val)
    (hj : IsSmoothEmbedding S T Subtype.val) :
    ContDiffOn ℝ (⊤ : ℕ∞) (base U) U.neighborhood := by
  obtain ⟨F, hF, hFeq⟩ := ambientBaseExtension S T ht hj.1 U
  exact hF.congr (fun x hx => (base_on U ⟨x, hx⟩).trans (hFeq ⟨x, hx⟩).symm)

private theorem smooth_projector (ht : euclideanChart q ∈ T.smoothStructure.val) (u : Euclidean q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => projector U x u) U.neighborhood := by
  intro x hx
  let y : U.neighborhood := ⟨x, hx⟩
  obtain ⟨e, he, hy⟩ := S.smoothStructure.property.1.1 (U.base y)
  -- In the standard ambient chart the tube base and projector extensions compose.
  let b := (euclideanChart q).subtypeRestr (s := ⟨U.neighborhood, U.openNeighborhood⟩) ⟨y⟩
  have hb : b ∈ openSubsetAtlas T.smoothStructure.val U.neighborhood U.openNeighborhood :=
    ⟨⟨y⟩, euclideanChart q, ht, rfl⟩
  have hby : y ∈ b.source := by
    dsimp only [b]
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _
  obtain ⟨V, hV, hxV, F, hF, heqF⟩ := (U.smoothBase y).2 b hb e he hby hy
  change x ∈ V at hxV
  change (fun z : U.neighborhood => F z.val) =ᶠ[𝓝 y]
    (fun z => (e (U.base z)).val) at heqF
  obtain ⟨W, hW, hyW, G, hG, heqG⟩ := (U.isProjector.2.2.2 u (U.base y)).2 e he hy
  have heq := (heqG.comp_tendsto (U.smoothBase y).1.tendsto)
  have hcomp : (fun z : U.neighborhood => G (F z.val)) =ᶠ[𝓝 y]
      (fun z => projector U z.val u) :=
    (heqF.fun_comp G).trans (heq.trans (Eventually.of_forall fun z => congrArg (fun L : Euclidean q →L[ℝ] Euclidean q => L u) (projector_on U z).symm))
  have hmem : F x ∈ W := by
    have hh : F x = (e (U.base y)).val := heqF.self_of_nhds
    rwa [hh]
  have hs := (hG.contDiffAt (hW.mem_nhds hmem)).comp x (hF.contDiffAt (hV.mem_nhds hxV))
  obtain ⟨D, hD, heD⟩ := (mem_nhds_subtype U.neighborhood y _).mp hcomp
  have hh : G ∘ F =ᶠ[𝓝 x] (fun z => projector U z u) := by
    filter_upwards [hD, U.openNeighborhood.mem_nhds hx] with z hzD hzU
    exact heD (show (⟨z, hzU⟩ : U.neighborhood).val ∈ D from hzD)
  exact (hs.congr_of_eventuallyEq hh.symm).contDiffWithinAt

private theorem smooth_projector_family (ht : euclideanChart q ∈ T.smoothStructure.val) :
    ContDiffOn ℝ (⊤ : ℕ∞) (projector U) U.neighborhood :=
  contDiffOn_clm_apply.mpr (smooth_projector U ht)

private theorem dotProduct_le_dim_mul_norm_sq (z : Euclidean q) :
    dotProduct z z ≤ (q : ℝ) * ‖z‖ ^ 2 := by
  unfold dotProduct
  calc
    _ ≤ ∑ _i : Fin q, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      have hi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
      simpa [pow_two] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hi
    _ = _ := by simp [nsmul_eq_mul]

private theorem norm_le_euclideanLength (z : Euclidean q) :
    ‖z‖ ≤ euclideanLength z := by
  unfold euclideanLength
  have h := norm_sq_le_squareLength z
  change ‖z‖ ^ 2 ≤ dotProduct z z at h
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h)).mpr h

private theorem euclideanLength_le_dim_mul_norm (z : Euclidean q) :
    euclideanLength z ≤ ((q : ℝ) + 1) * ‖z‖ := by
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  unfold euclideanLength
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    _ ≤ (q : ℝ) * ‖z‖ ^ 2 := dotProduct_le_dim_mul_norm_sq z
    _ ≤ ((q : ℝ) + 1) ^ 2 * ‖z‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hq, sq_nonneg (q : ℝ)]) (sq_nonneg _)
    _ = _ := by ring

private theorem closedTube_compact (hQ : IsCompact Q)
    (ht : euclideanChart q ∈ T.smoothStructure.val) {η : ℝ} (hη : 0 < η)
    (hr : η < U.radius) : IsCompact (closedTube U η) := by
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let K : Set (Q × Euclidean q) :=
    {z | U.projector z.1 z.2 = z.2} ∩ {z | dotProduct z.2 z.2 ≤ η ^ 2}
  have hBP : Continuous U.projector := by
    have hP := (smooth_projector_family U ht).continuousOn.comp_continuous
      continuous_subtype_val (fun p => U.containsBase p.property)
    exact hP.congr (fun p => (projector_at_base U p))
  have hK : IsClosed K := (isClosed_eq
      ((hBP.comp continuous_fst).clm_apply continuous_snd) continuous_snd).inter
      (isClosed_le (contDiff_squareLength.continuous.comp continuous_snd) continuous_const)
  have hKb : K ⊆ (univ : Set Q) ×ˢ closedBall (0 : Euclidean q) η := by
    intro z hz
    exact ⟨mem_univ _, mem_closedBall_zero_iff.mpr
      ((sq_le_sq₀ (norm_nonneg _) hη.le).mp ((norm_sq_le_squareLength z.2).trans hz.2))⟩
  have hKi := (isCompact_univ.prod (isCompact_closedBall (0 : Euclidean q) η)).of_isClosed_subset hK hKb
  let f : Q × Euclidean q → Euclidean q := fun z => z.1.val + z.2
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).add continuous_snd
  have heq : f '' K = closedTube U η := by
    ext x
    constructor
    · rintro ⟨⟨p, z⟩, ⟨hfix, hd⟩, rfl⟩
      exact closedTube_add U hη hr (hfix ▸ U.isProjector.1 p z) hd
    · intro hx
      let y : U.neighborhood := ⟨x, hx.1⟩
      refine ⟨(U.base y, displacement U x), ⟨U.isProjector.2.2.1 _ _ (displacement_in_fiber U y), hx.2⟩, ?_⟩
      change (U.base y).val + displacement U x = x
      rw [displacement, base_on U y, add_sub_cancel]
  exact heq ▸ hKi.image hf

end Tube

private theorem norm_fderiv_clm_apply_le {q : ℕ}
    {f : Euclidean q → Euclidean q →L[ℝ] Euclidean q} {g : Euclidean q → Euclidean q}
    {x : Euclidean q} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y (g y)) x‖ ≤
      ‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖ := by
  rw [fderiv_clm_apply hf hg]
  apply (norm_add_le _ _).trans
  gcongr
  · exact ContinuousLinearMap.opNorm_comp_le _ _
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖(fderiv ℝ f x v) (g x)‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ f x v‖ * ‖g x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ f x‖ * ‖v‖) * ‖g x‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring

section Error

variable {n q : ℕ} {Q : Set (Euclidean q)} {S : Manifold n .euclidean Q}
  {T : Manifold q .euclidean (Euclidean q)} (U : UniformTube S T)

private def normalError (A : Euclidean q → Euclidean q →L[ℝ] Euclidean q)
    (v : Euclidean q → Euclidean q) (x : Euclidean q) : Euclidean q :=
  A x (v x) - displacement U x

private theorem small_error (hQ : IsCompact Q)
    (ht : euclideanChart q ∈ T.smoothStructure.val) (hj : IsSmoothEmbedding S T Subtype.val)
    {η α : ℝ} (hη : 0 < η) (hr : η < U.radius) (hα : 0 < α) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ Ω : Set (Euclidean q), IsOpen Ω → closedTube U η ⊆ Ω → ∀ A v,
      ContDiffOn ℝ (⊤ : ℕ∞) A Ω →
      ContDiffOn ℝ (⊤ : ℕ∞) v Ω →
      C1CloseOn (closedTube U η) δ A (projector U) →
      C1CloseOn (closedTube U η) δ v (displacement U) →
      ∀ x ∈ closedTube U η, ‖normalError U A v x‖ < α ∧
        ‖fderiv ℝ (normalError U A v) x‖ < α := by
  let P := projector U
  let d := displacement U
  let K := closedTube U η
  have hK : IsCompact K := closedTube_compact U hQ ht hη hr
  have hKW : K ⊆ U.neighborhood := fun _ hx => hx.1
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) P U.neighborhood := smooth_projector_family U ht
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) d U.neighborhood :=
    contDiffOn_id.sub (smooth_base U ht hj)
  have hPD := (hP.fderiv_of_isOpen (m := (0 : ℕ∞ω)) U.openNeighborhood (by simp)).continuousOn
  have hdD := (hd.fderiv_of_isOpen (m := (0 : ℕ∞ω)) U.openNeighborhood (by simp)).continuousOn
  let B := fun x => ‖P x‖ + ‖fderiv ℝ P x‖ + ‖d x‖ + ‖fderiv ℝ d x‖
  have hB : ContinuousOn B U.neighborhood :=
    ((hP.continuousOn.norm.add hPD.norm).add hd.continuousOn.norm).add hdD.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hB.mono hKW)
  let C := |M| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbounds (x : Euclidean q) (hx : x ∈ K) :
      ‖P x‖ ≤ C ∧ ‖fderiv ℝ P x‖ ≤ C ∧ ‖d x‖ ≤ C ∧ ‖fderiv ℝ d x‖ ≤ C := by
    have hm := hM x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [B]; positivity)] at hm
    have hab := le_abs_self M
    dsimp [B] at hm
    dsimp [C]
    constructor
    · linarith [norm_nonneg (fderiv ℝ P x), norm_nonneg (d x), norm_nonneg (fderiv ℝ d x)]
    constructor
    · linarith [norm_nonneg (P x), norm_nonneg (d x), norm_nonneg (fderiv ℝ d x)]
    constructor
    · linarith [norm_nonneg (P x), norm_nonneg (fderiv ℝ P x), norm_nonneg (fderiv ℝ d x)]
    · linarith [norm_nonneg (P x), norm_nonneg (fderiv ℝ P x), norm_nonneg (d x)]
  let δ := min 1 (α / (8 * (C + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδα : δ * (8 * (C + 1)) ≤ α :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro Ω hΩ hKΩ A v hA hv hAc hvc x hx
  let G := A - P
  let e := v - d
  have hxW := hKW hx
  have hn := U.openNeighborhood.mem_nhds hxW
  have hAd := (hA.contDiffAt (hΩ.mem_nhds (hKΩ hx))).differentiableAt (by simp)
  have hvd := (hv.contDiffAt (hΩ.mem_nhds (hKΩ hx))).differentiableAt (by simp)
  have hPd := (hP.contDiffAt hn).differentiableAt (by simp)
  have hdd := (hd.contDiffAt hn).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G x := hAd.sub hPd
  have hed : DifferentiableAt ℝ e x := hvd.sub hdd
  have hGe : ‖G x‖ < δ ∧ ‖fderiv ℝ G x‖ < δ := by
    obtain ⟨h₁, h₂⟩ := hAc x hx
    exact ⟨h₁, by rwa [show fderiv ℝ G x = _ from fderiv_sub hAd hPd]⟩
  have hee : ‖e x‖ < δ ∧ ‖fderiv ℝ e x‖ < δ := by
    obtain ⟨h₁, h₂⟩ := hvc x hx
    exact ⟨h₁, by rwa [show fderiv ℝ e x = _ from fderiv_sub hvd hdd]⟩
  obtain ⟨hP₁, hP₂, hd₁, hd₂⟩ := hbounds x hx
  have hv₁ : ‖v x‖ ≤ C + 1 := by
    have hsum : v x = e x + d x := (sub_add_cancel _ _).symm
    rw [hsum]
    linarith [norm_add_le (e x) (d x), hee.1]
  have hv₂ : ‖fderiv ℝ v x‖ ≤ C + 1 := by
    have hsum : fderiv ℝ v x = fderiv ℝ e x + fderiv ℝ d x := by
      rw [show fderiv ℝ e x = _ from fderiv_sub hvd hdd, sub_add_cancel]
    rw [hsum]
    linarith [norm_add_le (fderiv ℝ e x) (fderiv ℝ d x), hee.2]
  have heq : normalError U A v =ᶠ[𝓝 x] (fun y => G y (v y) + P y (e y)) := by
    filter_upwards [hn] with y hy
    have hp : P y (d y) = d y := by
      change projector U y (displacement U y) = displacement U y
      rw [projector_on U ⟨y, hy⟩]
      exact U.isProjector.2.2.1 _ _ (displacement_in_fiber U ⟨y, hy⟩)
    change A y (v y) - d y = A y (v y) - P y (v y) + P y (v y - d y)
    rw [map_sub, hp]
    abel
  constructor
  · rw [heq.self_of_nhds]
    have hval : ‖G x (v x) + P x (e x)‖ ≤ δ * (C + 1) + C * δ := by
      apply (norm_add_le _ _).trans
      exact add_le_add ((G x).le_opNorm _ |>.trans (by gcongr; exact hGe.1.le))
        ((P x).le_opNorm _ |>.trans (by gcongr; exact hee.1.le))
    nlinarith
  · rw [heq.fderiv_eq]
    change ‖fderiv ℝ ((fun y => G y (v y)) + (fun y => P y (e y))) x‖ < α
    rw [fderiv_add (hGd.clm_apply hvd) (hPd.clm_apply hed)]
    have hder : ‖fderiv ℝ (fun y => G y (v y)) x + fderiv ℝ (fun y => P y (e y)) x‖
        ≤ δ * (C + 1) + δ * (C + 1) + (C * δ + C * δ) := by
      apply (norm_add_le _ _).trans
      exact add_le_add ((norm_fderiv_clm_apply_le hGd hvd).trans (by gcongr <;> first | exact hGe.1.le | exact hGe.2.le))
        ((norm_fderiv_clm_apply_le hPd hed).trans (by gcongr <;> first | exact hee.1.le | exact hee.2.le))
    nlinarith

end Error

private theorem smooth_unique_roots
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : Set E} (hW : IsOpen W) (F : E → E → E) (r : ℝ)
    (hroot : ∀ x ∈ W, ∃! z, ‖z‖ < r ∧ F x z = 0)
    (hsmooth : ∀ x ∈ W, ∀ z, ‖z‖ < r → ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (x, z))
    (hinv : ∀ x ∈ W, ∀ z, ‖z‖ < r → (fderiv ℝ (F x) z).IsInvertible) :
    ∃ w : E → E, ContDiffOn ℝ (⊤ : ℕ∞) w W ∧
      ∀ x ∈ W, (‖w x‖ < r ∧ F x (w x) = 0) ∧
      (fderiv ℝ (F x) (w x)).comp (fderiv ℝ w x) =
        -fderiv ℝ (fun y => F y (w x)) x := by
  classical
  let w : E → E := fun x => if hx : x ∈ W then (hroot x hx).choose else 0
  have hw (x : E) (hx : x ∈ W) :
      (‖w x‖ < r ∧ F x (w x) = 0) ∧ ∀ z, (‖z‖ < r ∧ F x z = 0) → z = w x := by
    simpa only [w, dite_eq_left hx] using (hroot x hx).choose_spec
  have localProof (x : E) (hx : x ∈ W) :
      ContDiffAt ℝ (⊤ : ℕ∞) w x ∧
      (fderiv ℝ (F x) (w x)).comp (fderiv ℝ w x) =
        -fderiv ℝ (fun y => F y (w x)) x := by
    let G := Function.uncurry F
    let p : E × E := (x, w x)
    have hG : ContDiffAt ℝ (⊤ : ℕ∞) G p := hsmooth x hx (w x) (hw x hx).1.1
    have hGd := (hG.differentiableAt (by simp)).hasFDerivAt
    let L := fderiv ℝ G p
    have hf₁ : fderiv ℝ (fun y => F y (w x)) x = L.comp (ContinuousLinearMap.inl ℝ E E) := by
      have hp₁ : HasFDerivAt (fun y => (y, w x)) (ContinuousLinearMap.inl ℝ E E) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const (w x) x)
      exact (hGd.comp x hp₁).fderiv
    have hf₂ : fderiv ℝ (F x) (w x) = L.comp (ContinuousLinearMap.inr ℝ E E) := by
      have hp₂ : HasFDerivAt (fun y => (x, y)) (ContinuousLinearMap.inr ℝ E E) (w x) :=
        (hasFDerivAt_const x (w x)).prodMk (hasFDerivAt_id (w x))
      exact (hGd.comp (w x) hp₂).fderiv
    have hI : (L.comp (ContinuousLinearMap.inr ℝ E E)).IsInvertible :=
      hf₂ ▸ hinv x hx (w x) (hw x hx).1.1
    let g := hG.implicitFunction (by simp) hI
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) g x := hG.contDiffAt_implicitFunction (by simp) hI
    have hgx : g x = w x := hG.implicitFunction_apply_self (by simp) hI
    have hgzero : ∀ᶠ y in 𝓝 x, F y (g y) = 0 := by
      simpa [G, p, g, (hw x hx).1.2] using hG.eventually_apply_implicitFunction (by simp) hI
    have hgnorm : ∀ᶠ y in 𝓝 x, ‖g y‖ < r := by
      exact (hg.continuousAt.norm.eventually_lt continuousAt_const) (hgx ▸ (hw x hx).1.1)
    have heq : g =ᶠ[𝓝 x] w := by
      filter_upwards [hW.mem_nhds hx, hgzero, hgnorm] with y hy hy₁ hy₂
      exact (hw y hy).2 (g y) ⟨hy₂, hy₁⟩
    refine ⟨hg.congr_of_eventuallyEq heq.symm, ?_⟩
    have hdg := (hG.hasStrictFDerivAt_implicitFunction (by simp) hI).hasFDerivAt.fderiv
    rw [← heq.fderiv_eq, hdg, hf₁, hf₂]
    obtain ⟨e, he⟩ := hI
    rw [← he, ContinuousLinearMap.inverse_equiv]
    ext y
    simp [L]
  exact ⟨w, fun x hx => (localProof x hx).1.contDiffWithinAt,
    fun x hx => ⟨(hw x hx).1, (localProof x hx).2⟩⟩

private theorem norm_le_of_implicit_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L D K : E →L[ℝ] E} (hL : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    (hD : L.comp D = -K) : ‖D‖ ≤ 2 * ‖K‖ := by
  have heq : D = -K - (L - ContinuousLinearMap.id ℝ E).comp D := by
    rw [← hD, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
    abel
  have hh := norm_sub_le (-K) ((L - ContinuousLinearMap.id ℝ E).comp D)
  rw [← heq, norm_neg] at hh
  have hcomp := ContinuousLinearMap.opNorm_comp_le (L - ContinuousLinearMap.id ℝ E) D
  nlinarith [mul_le_mul_of_nonneg_right hL (norm_nonneg D)]

section Estimates

variable {n q : ℕ} {Q : Set (Euclidean q)} {S : Manifold n .euclidean Q}
  {T : Manifold q .euclidean (Euclidean q)} (U : UniformTube S T)

private theorem small_ball_in_tube (hQ : IsCompact Q) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ b > 0, b < ε ∧ ∀ (p : Q) (z : Euclidean q), ‖z‖ ≤ b →
      p.val + z ∈ closedTube U η ∧ dotProduct z z < η ^ 2 := by
  obtain ⟨a, ha, hAW⟩ := hQ.exists_cthickening_subset_open U.openNeighborhood U.containsBase
  let b := min a (min ε (η / (q + 1))) / 2
  have hb : 0 < b := by
    apply div_pos _ (by norm_num)
    exact lt_min ha (lt_min hε (div_pos hη (by positivity)))
  have hba : b ≤ a := by
    have hh := min_le_left a (min ε (η / (q + 1)))
    dsimp [b]
    linarith
  have hbε : b < ε := by
    have hh := (min_le_right a (min ε (η / (q + 1)))).trans (min_le_left _ _)
    dsimp [b]
    linarith
  have hbd : b ≤ η / (q + 1) / 2 := by
    unfold b
    exact div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hmul : b * (q + 1) ≤ η / 2 := by
    apply (le_div_iff₀ (show 0 < (q : ℝ) + 1 by positivity)).mp
    convert hbd using 1
    ring
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hqb : (q : ℝ) * b ≤ η / 2 := by linarith
  have hbn : b < η := by nlinarith
  refine ⟨b, hb, hbε, ?_⟩
  intro p z hz
  have hsum : p.val + z ∈ U.neighborhood := by
    apply hAW (closedBall_subset_cthickening p.property a ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hz.trans hba
  have hdot : dotProduct z z < η ^ 2 := by
    calc
      _ ≤ (q : ℝ) * ‖z‖ ^ 2 := dotProduct_le_dim_mul_norm_sq z
      _ ≤ (q : ℝ) * b ^ 2 := by gcongr
      _ = ((q : ℝ) * b) * b := by ring
      _ ≤ (η / 2) * b := mul_le_mul_of_nonneg_right hqb hb.le
      _ < η ^ 2 := by nlinarith
  refine ⟨⟨hsum, ?_⟩, hdot⟩
  let x : U.neighborhood := ⟨p.val + z, hsum⟩
  have hnear := U.nearestBase x p
  change dotProduct (p.val + z - (U.base x).val) (p.val + z - (U.base x).val) ≤
    dotProduct (p.val + z - p.val) (p.val + z - p.val) at hnear
  rw [add_sub_cancel_left] at hnear
  have hx : (p.val + z) - base U (p.val + z) = p.val + z - (U.base x).val := by
    rw [show base U (p.val + z) = (U.base x).val from base_on U x]
  change dotProduct (displacement U (p.val + z)) (displacement U (p.val + z)) ≤ η ^ 2
  exact (by rw [displacement, hx]; exact hnear.trans hdot.le)

private theorem derivative_bounds_on_base (hQ : IsCompact Q)
    (ht : euclideanChart q ∈ T.smoothStructure.val) (hj : IsSmoothEmbedding S T Subtype.val) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ p : Q, ‖U.projector p‖ ≤ M ∧
      ‖fderiv ℝ (projector U) p.val‖ ≤ M ∧ ‖fderiv ℝ (base U) p.val‖ ≤ M := by
  let B := fun x => ‖projector U x‖ + ‖fderiv ℝ (projector U) x‖ + ‖fderiv ℝ (base U) x‖
  have hP := smooth_projector_family U ht
  have hR := smooth_base U ht hj
  have hB : ContinuousOn B U.neighborhood :=
    (hP.continuousOn.norm.add
      (hP.fderiv_of_isOpen (m := (0 : ℕ∞ω)) U.openNeighborhood (by simp)).continuousOn.norm).add
      (hR.fderiv_of_isOpen (m := (0 : ℕ∞ω)) U.openNeighborhood (by simp)).continuousOn.norm
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hB.mono U.containsBase)
  refine ⟨|M| + 1, by linarith [abs_nonneg M], ?_⟩
  intro p
  have h := hM p.val p.property
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ B p.val by dsimp [B]; positivity)] at h
  rw [← projector_at_base U p]
  dsimp [B] at h
  constructor
  · linarith [le_abs_self M, norm_nonneg (fderiv ℝ (projector U) p.val),
      norm_nonneg (fderiv ℝ (base U) p.val)]
  constructor
  · linarith [le_abs_self M, norm_nonneg (projector U p.val), norm_nonneg (fderiv ℝ (base U) p.val)]
  · linarith [le_abs_self M, norm_nonneg (projector U p.val),
      norm_nonneg (fderiv ℝ (projector U) p.val)]

set_option maxHeartbeats 500000 in
private theorem fiber_derivative
    {A : Euclidean q → Euclidean q →L[ℝ] Euclidean q} {v : Euclidean q → Euclidean q}
    (p : Q) (z : normalFiber S Subtype.val p)
    (hz : dotProduct z.val z.val < U.radius ^ 2)
    (hH : DifferentiableAt ℝ (normalError U A v) (p.val + z.val)) :
    ‖fderiv ℝ (fiberEquation U A v p) z - ContinuousLinearMap.id ℝ _‖ ≤
      ‖U.projector p‖ * ‖fderiv ℝ (normalError U A v) (p.val + z.val)‖ := by
  let N := normalFiber S Subtype.val p
  let B : Euclidean q →L[ℝ] N := (U.projector p).codRestrict N (U.isProjector.1 p)
  let H := normalError U A v
  have hB : ‖B‖ ≤ ‖U.projector p‖ :=
    B.opNorm_le_bound (norm_nonneg _) (fun u => (U.projector p).le_opNorm u)
  have heq : fiberEquation U A v p =ᶠ[𝓝 z] (fun u : N => u + B (H (p.val + u.val))) := by
    have hdot : Continuous (fun u : N => dotProduct u.val u.val) :=
      contDiff_squareLength.continuous.comp continuous_subtype_val
    filter_upwards [(isOpen_lt hdot continuous_const).mem_nhds hz] with u hu
    have hd := (normalAddition_data U u.property hu).2.2.2
    apply Subtype.ext
    change U.projector p (A (p.val + u.val) (v (p.val + u.val))) =
      u.val + U.projector p (H (p.val + u.val))
    rw [show H (p.val + u.val) =
      A (p.val + u.val) (v (p.val + u.val)) - displacement U (p.val + u.val) from rfl,
      hd, map_sub, U.isProjector.2.2.1 p u.val u.property]
    abel
  have hshift : HasFDerivAt (fun u : N => p.val + u.val) N.subtypeL z :=
    N.subtypeL.hasFDerivAt.const_add p.val
  have hder := (hasFDerivAt_id z).add (B.hasFDerivAt.comp z (hH.hasFDerivAt.comp z hshift))
  rw [heq.fderiv_eq]
  rw [show fderiv ℝ (fun u : N => u + B (H (p.val + u.val))) z = _ from hder.fderiv]
  change ‖ContinuousLinearMap.id ℝ N + B.comp ((fderiv ℝ H _).comp N.subtypeL) -
    ContinuousLinearMap.id ℝ N‖ ≤ _
  rw [show ContinuousLinearMap.id ℝ N + B.comp ((fderiv ℝ H (p.val + z.val)).comp N.subtypeL) -
    ContinuousLinearMap.id ℝ N = B.comp ((fderiv ℝ H (p.val + z.val)).comp N.subtypeL) by
    exact add_sub_cancel_left (ContinuousLinearMap.id ℝ N)
      (B.comp ((fderiv ℝ H (p.val + z.val)).comp N.subtypeL))]
  calc
    _ ≤ ‖B‖ * ‖(fderiv ℝ H _).comp N.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖U.projector p‖ * (‖fderiv ℝ H _‖ * ‖N.subtypeL‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := by
      have hh := Submodule.norm_subtypeL_le N
      gcongr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (norm_nonneg (fderiv ℝ H _))

private theorem derivative_range_at_zero
    {A : Euclidean q → Euclidean q →L[ℝ] Euclidean q} {v : Euclidean q → Euclidean q}
    {Ω : Set (Euclidean q)} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A Ω)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v Ω)
    (hAA : ∀ x ∈ Ω, ∀ y, A x (A x y) = A x y)
    (p : Q) (z : normalFiber S Subtype.val p)
    (hx : p.val + z.val ∈ Ω)
    (hzero : A (p.val + z.val) (v (p.val + z.val)) = 0)
    (hB : Function.Injective (restrictProjector (A (p.val + z.val)) (U.projector p)))
    (hD : (fderiv ℝ (fiberEquation U A v p) z).IsInvertible) :
    LinearMap.range (fderiv ℝ
      (fun u : normalFiber S Subtype.val p => A (p.val + u.val) (v (p.val + u.val))) z).toLinearMap =
        LinearMap.range (A (p.val + z.val)).toLinearMap := by
  let N := normalFiber S Subtype.val p
  let x := p.val + z.val
  let g : N → Euclidean q := fun u => p.val + u.val
  let f : N → Euclidean q := fun u => A (g u) (v (g u))
  let B : Euclidean q →L[ℝ] N := (U.projector p).codRestrict N (U.isProjector.1 p)
  let D := fderiv ℝ f z
  have hn := hΩ.mem_nhds hx
  have hg : HasFDerivAt g N.subtypeL z := N.subtypeL.hasFDerivAt.const_add p.val
  have hAd : DifferentiableAt ℝ (A ∘ g) z :=
    ((hA.contDiffAt hn).differentiableAt (by simp)).comp z hg.differentiableAt
  have hvd : DifferentiableAt ℝ (v ∘ g) z :=
    ((hv.contDiffAt hn).differentiableAt (by simp)).comp z hg.differentiableAt
  have hfd : DifferentiableAt ℝ f z := hAd.clm_apply hvd
  have hfix : (fun u => A (g u) (f u)) =ᶠ[𝓝 z] f := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds hn] with u hu
    exact hAA (g u) hu _
  have heq : (A x).comp D = D := by
    have hder := (hAd.hasFDerivAt.clm_apply hfd.hasFDerivAt).fderiv
    change fderiv ℝ (fun u => A (g u) (f u)) z =
      (A x).comp D + (fderiv ℝ (A ∘ g) z).flip (f z) at hder
    rw [hfix.fderiv_eq, show f z = 0 from hzero, map_zero, add_zero] at hder
    exact hder.symm
  have hImage (u : N) : D u ∈ LinearMap.range (A x).toLinearMap :=
    ⟨D u, congrArg (fun L : N →L[ℝ] Euclidean q => L u) heq⟩
  have hcompose : fderiv ℝ (fiberEquation U A v p) z = B.comp D :=
    (B.hasFDerivAt.comp z hfd.hasFDerivAt).fderiv
  obtain ⟨e, he⟩ := hD
  change LinearMap.range D.toLinearMap = LinearMap.range (A x).toLinearMap
  apply le_antisymm
  · rintro y ⟨u, rfl⟩
    exact hImage u
  · intro y hy
    obtain ⟨u, hu⟩ := e.surjective (B y)
    have hEq : B (D u) = B y := by
      rw [← ContinuousLinearMap.comp_apply, ← hcompose, ← he]
      exact hu
    refine ⟨u, ?_⟩
    have hEq' : restrictProjector (A x) (U.projector p) ⟨D u, hImage u⟩ =
        restrictProjector (A x) (U.projector p) ⟨y, hy⟩ :=
      Subtype.ext (congrArg (fun v : N => v.val) hEq)
    exact congrArg Subtype.val (hB hEq')

end Estimates

theorem normalGraph : normalGraphType := by
  intro n q Q S T hQ ht hj U η ε hη hr hε
  obtain ⟨b, hb, hbε, hball⟩ := small_ball_in_tube U hQ hη hε
  obtain ⟨M, hM, hMbase⟩ := derivative_bounds_on_base U hQ ht hj
  let β := min b (min (η / 2) (min (1 / 2) (ε / 2)))
  let C := M + M * M
  let K : ℝ := (q : ℝ) + 1
  let α := β / (2 * C * K)
  have hK : 1 ≤ K := le_add_of_nonneg_left (Nat.cast_nonneg q)
  have hKp : 0 < K := by linarith
  have hMp : 0 < M := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hβ : 0 < β := lt_min hb (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hα : 0 < α := by dsimp [α]; positivity
  have hscale : K * (α * C) = β / 2 := by
    dsimp only [α]
    field_simp
  have hαC : α * C ≤ β / 2 := by
    rw [← hscale]
    exact le_mul_of_one_le_left (mul_nonneg hα.le hC.le) hK
  have hmα : M * α ≤ α * C := by
    rw [mul_comm M α]
    apply mul_le_mul_of_nonneg_left _ hα.le
    dsimp [C]
    nlinarith
  have hαb : M * α < b := by
    have h := min_le_left b (min (η / 2) (min (1 / 2) (ε / 2)))
    change β ≤ b at h
    linarith
  have hscaled : K * (M * α) ≤ β / 2 := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_left hmα hKp.le
  have hαη : K * (M * α) < η / 2 := by
    have h : β ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hαD₂ : K * (M * α) < 1 / 2 := by
    have h : β ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hαD : M * α < 1 / 2 :=
    (le_mul_of_one_le_left (mul_nonneg hMp.le hα.le) hK).trans_lt hαD₂
  have hαε : α * C < ε / 2 := by
    have h : β ≤ ε / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨δ, hδ, hδ₁, hsmall⟩ := small_error U hQ ht hj hη hr hα
  refine ⟨δ, hδ, ?_⟩
  intro Ω hΩ hKΩ A v hA hv hAA hcloseA hclosev
  let H := normalError U A v
  let F := ambientEquation U A v
  let W := U.neighborhood
  have hW : IsOpen W := U.openNeighborhood
  have hR := smooth_base U ht hj
  have hP := smooth_projector_family U ht
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H (Ω ∩ W) :=
    ((hA.clm_apply hv).mono inter_subset_left).sub (contDiffOn_id.sub (hR.mono inter_subset_right))
  have hHs (x : Euclidean q) (hx : x ∈ closedTube U η) : ContDiffAt ℝ (⊤ : ℕ∞) H x :=
    hH.contDiffAt ((hΩ.inter hW).mem_nhds ⟨hKΩ hx, hx.1⟩)
  have hHd (x : Euclidean q) (hx : x ∈ closedTube U η) : DifferentiableAt ℝ H x :=
    (hHs x hx).differentiableAt (by simp)
  have hHe := hsmall Ω hΩ hKΩ A v hA hv hcloseA hclosev
  have hProj (x : Euclidean q) (hx : x ∈ closedTube U η) :
      Function.Bijective (restrictProjector (A x) (projector U x)) := by
    apply projectorRestriction q _ _ (hAA x (hKΩ hx)) _ ((hcloseA x hx).1.trans_le hδ₁)
    rw [projector_on U ⟨x, hx.1⟩]
    exact fun y => U.isProjector.2.2.1 _ _ (U.isProjector.1 _ y)
  have hnorm (x : Euclidean q) (hx : x ∈ W) :
      ‖projector U x‖ ≤ M := by
    rw [projector_on U ⟨x, hx⟩]
    exact (hMbase (U.base ⟨x, hx⟩)).1
  have hball' (x : Euclidean q) (hx : x ∈ W) (z : Euclidean q) (hz : ‖z‖ ≤ b) :
      base U x + z ∈ closedTube U η := by
    rw [base_on U ⟨x, hx⟩]
    exact (hball (U.base ⟨x, hx⟩) z hz).1
  have hvalue (x : Euclidean q) (hx : x ∈ W) (z : Euclidean q)
      (hz : base U x + z ∈ closedTube U η) :
      ‖projector U x (H (base U x + z))‖ ≤ M * α :=
    (projector U x).le_opNorm _ |>.trans
      (mul_le_mul (hnorm x hx) (hHe _ hz).1.le (norm_nonneg _) hMp.le)
  have hdiffShift (x z : Euclidean q) (hz : base U x + z ∈ closedTube U η) :
      HasFDerivAt (fun u => H (base U x + u)) (fderiv ℝ H (base U x + z)) z := by
    have hd := (hHd _ hz).hasFDerivAt.comp z ((hasFDerivAt_id z).const_add (base U x))
    rw [ContinuousLinearMap.comp_id] at hd
    exact hd
  have hfDz (x z : Euclidean q) (hz : base U x + z ∈ closedTube U η) :
      fderiv ℝ (F x) z =
        ContinuousLinearMap.id ℝ _ + (projector U x).comp (fderiv ℝ H (base U x + z)) := by
    exact ((hasFDerivAt_id z).add
      ((projector U x).hasFDerivAt.comp z (hdiffShift x z hz))).fderiv
  have hfDzBound (x : Euclidean q) (hx : x ∈ W) (z : Euclidean q)
      (hz : base U x + z ∈ closedTube U η) :
      ‖fderiv ℝ (F x) z - ContinuousLinearMap.id ℝ _‖ ≤ M * α := by
    rw [hfDz x z hz, add_sub_cancel_left]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hnorm x hx) (hHe _ hz).2.le (norm_nonneg _) hMp.le)
  have hfiber (p : Q) (z : normalFiber S Subtype.val p)
      (hz : dotProduct z.val z.val ≤ η ^ 2) :
      let D := fderiv ℝ (fiberEquation U A v p) z
      EuclideanOpNormLT _ (D - ContinuousLinearMap.id ℝ _) (1 / 2) ∧ D.IsInvertible := by
    let D := fderiv ℝ (fiberEquation U A v p) z
    let L := D - ContinuousLinearMap.id ℝ _
    have hzK := closedTube_add U hη hr z.property hz
    have hDz := fiber_derivative U p z
      (hz.trans_lt ((sq_lt_sq₀ hη.le U.positive.le).mpr hr)) (hHd _ hzK)
    have hL : ‖L‖ ≤ M * α := hDz.trans
      (mul_le_mul (hMbase p).1 (hHe _ hzK).2.le (norm_nonneg _) hMp.le)
    refine ⟨⟨K * (M * α), by positivity, hαD₂, ?_⟩,
      invertible_of_norm_sub_id_lt_one D (hL.trans_lt (hαD.trans (by norm_num)))⟩
    intro u
    calc
      _ ≤ K * ‖L u‖ := euclideanLength_le_dim_mul_norm _
      _ ≤ K * ((M * α) * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          ((L.le_opNorm u).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg u))) hKp.le
      _ = (K * (M * α)) * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_euclideanLength u.val) (by positivity)
  refine ⟨hProj, ?_, ?_⟩
  · intro p
    have hpW := U.containsBase p.property
    refine ⟨?_, hfiber p⟩
    have h := hvalue p.val hpW 0 (hball' p.val hpW 0 (by simp [hb.le]))
    rw [base_at_base U p, add_zero, projector_at_base U p] at h
    have hdisp : displacement U p.val = 0 := by rw [displacement, base_at_base, sub_self]
    rw [show H p.val = A p.val (v p.val) - displacement U p.val from rfl, hdisp, sub_zero] at h
    apply (euclideanLength_le_dim_mul_norm _).trans_lt
    exact (mul_le_mul_of_nonneg_left (by simpa [fiberEquation] using h) hKp.le).trans_lt hαη
  have hroot (x : Euclidean q) (hx : x ∈ W) : ∃! z, ‖z‖ < b ∧ F x z = 0 := by
    let g := fun z => -projector U x (H (base U x + z))
    have hdg (z : Euclidean q) (hz : z ∈ closedBall 0 b) :
        HasFDerivAt g (-(projector U x).comp (fderiv ℝ H (base U x + z))) z :=
      ((projector U x).hasFDerivAt.comp z
        (hdiffShift x z (hball' x hx z (mem_closedBall_zero_iff.mp hz)))).neg
    have heq (z : Euclidean q) : F x z = 0 ↔ g z = z := by
      change z + projector U x (H (base U x + z)) = 0 ↔ -projector U x (H (base U x + z)) = z
      exact ⟨fun h => (eq_neg_of_add_eq_zero_left h).symm, fun h => (congrArg (fun a => a + projector U x (H (base U x + z))) h.symm).trans
        (neg_add_cancel _)⟩
    simpa only [heq] using existsUnique_small_fixedPoint hb g
      (fun z hz => (hdg z hz).differentiableAt)
      (fun z hz => by
        rw [(hdg z hz).fderiv, norm_neg]
        exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          (hnorm x hx) (hHe _ (hball' x hx z (mem_closedBall_zero_iff.mp hz))).2.le
          (norm_nonneg _) hMp.le)).trans hαD.le)
      (fun z hz => (norm_neg _).trans_le
        (hvalue x hx z (hball' x hx z (mem_closedBall_zero_iff.mp hz))) |>.trans_lt hαb)
  have hsmooth (x : Euclidean q) (hx : x ∈ W) (z : Euclidean q) (hz : ‖z‖ < b) :
      ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry F) (x, z) := by
    have h₁ := hW.mem_nhds hx
    have h₂ := hHs (base U x + z) (hball' x hx z hz.le)
    have hr' := (hR.contDiffAt h₁).comp (x, z) (contDiffAt_fst (n := (⊤ : ℕ∞)))
    have hp' := (hP.contDiffAt h₁).comp (x, z) (contDiffAt_fst (n := (⊤ : ℕ∞)))
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : Euclidean q × Euclidean q => H (base U u.1 + u.2)) (x, z) :=
      ContDiffAt.fun_comp (g := H) (x, z)
        h₂ (hr'.add contDiffAt_snd)
    exact contDiffAt_snd.add (hp'.clm_apply hc)
  have hinv (x : Euclidean q) (hx : x ∈ W) (z : Euclidean q) (hz : ‖z‖ < b) :
      (fderiv ℝ (F x) z).IsInvertible :=
    invertible_of_norm_sub_id_lt_one _ ((hfDzBound x hx z (hball' x hx z hz.le)).trans_lt
      (hαD.trans (by norm_num)))
  obtain ⟨w, hw, hwe⟩ := smooth_unique_roots hW F b hroot hsmooth hinv
  refine ⟨w, hw, ?_⟩
  intro p
  have hpW := U.containsBase p.property
  obtain ⟨⟨hwb, hzero⟩, hchain⟩ := hwe p.val hpW
  have hfeq (z : Euclidean q) :
      F p.val z = z + U.projector p (H (p.val + z)) := by
    change z + projector U p.val (H (base U p.val + z)) = _
    rw [base_at_base U p, projector_at_base U p]
  have hwn : w p.val ∈ normalFiber S Subtype.val p := by
    rw [hfeq] at hzero
    rw [eq_neg_of_add_eq_zero_left hzero]
    exact Submodule.neg_mem _ (U.isProjector.1 p _)
  have hFbase : ‖fderiv ℝ (fun y => F y (w p.val)) p.val‖ ≤ α * C := by
    let x := p.val
    let z := w x
    have hxnh := hW.mem_nhds hpW
    have hxz : base U x + z ∈ closedTube U η := hball' x hpW z hwb.le
    have hshift : DifferentiableAt ℝ (fun y => H (base U y + z)) x :=
      DifferentiableAt.fun_comp' (g := H) x (hHd (base U x + z) hxz)
        (((hR.contDiffAt hxnh).differentiableAt (by simp)).add_const z)
    have hPs := (hP.contDiffAt hxnh).differentiableAt (by simp)
    have hshiftD : fderiv ℝ (fun y => H (base U y + z)) x =
        (fderiv ℝ H (base U x + z)).comp (fderiv ℝ (base U) x) :=
      (HasFDerivAt.comp (g := H) (f := fun y => base U y + z) x (hHd (base U x + z) hxz).hasFDerivAt
        (((hR.contDiffAt hxnh).differentiableAt (by simp)).hasFDerivAt.add_const z)).fderiv
    change ‖fderiv ℝ (fun y => z + projector U y (H (base U y + z))) x‖ ≤ _
    rw [fderiv_const_add]
    apply (norm_fderiv_clm_apply_le hPs hshift).trans
    rw [hshiftD]
    calc
      _ ≤ M * (α * M) + M * α := by
        apply add_le_add
        · exact mul_le_mul (hnorm x hpW)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hHe _ hxz).2.le
              (hMbase p).2.2 (norm_nonneg _) hα.le)) (norm_nonneg _) hMp.le
        · exact mul_le_mul (hMbase p).2.1 (hHe _ hxz).1.le (norm_nonneg _) hMp.le
      _ = _ := by dsimp [C]; ring
  have hD := (hfDzBound p.val hpW (w p.val) (hball' p.val hpW (w p.val) hwb.le)).trans hαD.le
  have hderBound : ‖fderiv ℝ w p.val‖ < ε := by
    have hd := norm_le_of_implicit_derivative hD hchain
    linarith
  have hInv := hinv p.val hpW _ hwb
  have hInvNorm : ‖(fderiv ℝ (F p.val) (w p.val)).inverse‖ ≤ 2 := by
    let L := fderiv ℝ (F p.val) (w p.val)
    have hcomp : L.comp L.inverse = -(-ContinuousLinearMap.id ℝ _) := by
      obtain ⟨e, he⟩ := hInv
      change (e : Euclidean q →L[ℝ] Euclidean q) = L at he
      rw [← he, ContinuousLinearMap.inverse_equiv, neg_neg]
      ext y
      simp
    have hn := norm_le_of_implicit_derivative hD hcomp
    rw [norm_neg] at hn
    linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euclidean q)]
  have hdot := (hball p (w p.val) hwb.le).2
  have hgraph (z : Euclidean q) (hz : z ∈ normalFiber S Subtype.val p)
      (hzd : dotProduct z z ≤ η ^ 2) : A (p.val + z) (v (p.val + z)) = 0 ↔ z = w p.val := by
    have hzK := closedTube_add U hη hr hz hzd
    have hdata := normalAddition_data U hz (hzd.trans_lt ((sq_lt_sq₀ hη.le U.positive.le).mpr hr))
    have hzero_iff : F p.val z = 0 ↔ A (p.val + z) (v (p.val + z)) = 0 := by
      rw [hfeq]
      have he : z + U.projector p (H (p.val + z)) =
          U.projector p (A (p.val + z) (v (p.val + z))) := by
        rw [show H (p.val + z) =
          A (p.val + z) (v (p.val + z)) - displacement U (p.val + z) from rfl,
          hdata.2.2.2, map_sub, U.isProjector.2.2.1 p z hz]
        abel
      rw [he]
      constructor
      · intro heq
        let y := p.val + z
        let a : LinearMap.range (A y).toLinearMap := ⟨A y (v y), ⟨v y, rfl⟩⟩
        have hj := (hProj y hzK).1
        have heq' : restrictProjector (A y) (projector U y) a =
            restrictProjector (A y) (projector U y) 0 := by
          rw [map_zero]
          apply Subtype.ext
          change projector U y (A y (v y)) = 0
          rwa [hdata.2.2.1]
        exact congrArg Subtype.val (hj heq')
      · intro heq
        rw [heq, map_zero]
    rw [← hzero_iff]
    constructor
    · intro h
      have hn : ‖z‖ < b := by
        rw [hfeq] at h
        have hh := hvalue p.val hpW z (by rwa [base_at_base U p])
        rw [base_at_base U p, projector_at_base U p] at hh
        rw [eq_neg_of_add_eq_zero_left h, norm_neg]
        exact hh.trans_lt hαb
      obtain ⟨u, _, hu⟩ := hroot p.val hpW
      exact (hu z ⟨hn, h⟩).trans (hu _ ⟨hwb, hzero⟩).symm
    · rintro rfl
      exact hzero
  refine ⟨hwn, hdot, hwb.trans hbε, hderBound, hgraph, ?_, ?_,
    hInv, hInvNorm, hFbase.trans_lt hαε, hchain⟩
  · intro z hz
    have hdot' : dotProduct z.val z.val ≤ η ^ 2 := by rw [hz]; exact hdot.le
    have hK := closedTube_add U hη hr z.property hdot'
    have hdata := normalAddition_data U z.property
      (hdot'.trans_lt ((sq_lt_sq₀ hη.le U.positive.le).mpr hr))
    have hInject := (hProj _ hK).1
    rw [hdata.2.2.1] at hInject
    rw [← hz]
    exact derivative_range_at_zero U hΩ hA hv hAA p z (hKΩ hK)
      ((hgraph z.val z.property hdot').mpr hz) hInject (hfiber p z hdot').2
  · intro _ hv0
    have hz0 : F p.val 0 = 0 := by
      have hd : displacement U p.val = 0 := by rw [displacement, base_at_base, sub_self]
      rw [hfeq, add_zero]
      simp only [H, normalError, hv0, map_zero, hd, sub_zero, zero_add]
    obtain ⟨u, _, hu⟩ := hroot p.val hpW
    exact (hu _ ⟨hwb, hzero⟩).trans (hu 0 ⟨by simpa using hb, hz0⟩).symm

end
end JointGeometry.NormalGraph
