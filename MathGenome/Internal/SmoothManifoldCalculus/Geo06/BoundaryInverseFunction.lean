import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.AmbientExtensionDerivatives
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Geo06.BoundaryInverseFunction

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.BoundaryData SmoothManifolds.FiniteRegularityData
open Specs.Geo06.BoundaryInverseFunction
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Set Filter
open scoped Topology ContDiff

universe u v

private theorem normal_derivative_pos {n : ℕ}
    {F : Euclidean (n + 1) → Euclidean (n + 1)} {p : Euclidean (n + 1)}
    (hp : p (Fin.last n) = 0) {L : Euclidean (n + 1) →L[ℝ] Euclidean (n + 1)}
    (hL : HasFDerivAt F L p) (hsur : Function.Surjective L)
    (hface : ∀ᶠ x in 𝓝 p, x (Fin.last n) = 0 → F x (Fin.last n) = 0)
    (hhalf : ∀ᶠ x in 𝓝 p, 0 ≤ x (Fin.last n) → 0 ≤ F x (Fin.last n)) :
    0 < L (Pi.single (Fin.last n) 1) (Fin.last n) := by
  let j := Fin.last n
  let normal : Euclidean (n + 1) := Pi.single j 1
  have hn : normal j = 1 := by simp [normal]
  have hFp : F p j = 0 := hface.self_of_nhds hp
  have hline (v : Euclidean (n + 1)) :
      HasDerivAt (fun t : ℝ => F (p + t • v) j) (L v j) 0 := by
    have hv : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    have hbase : HasFDerivAt F L (p + (0 : ℝ) • v) := by simpa using hL
    exact ((ContinuousLinearMap.proj j).hasFDerivAt.comp _ hbase).comp_hasDerivAt 0 hv
  have hpath (v : Euclidean (n + 1)) : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have hcont : Continuous (fun t : ℝ => p + t • v) := by fun_prop
    simpa using hcont.tendsto (0 : ℝ)
  have htangent (v : Euclidean (n + 1)) (hv : v j = 0) : L v j = 0 := by
    have heq : (fun t : ℝ => F (p + t • v) j) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
      filter_upwards [(hpath v).eventually hface] with t h
      exact h (by simp [Pi.add_apply, Pi.smul_apply, hp, hv, j])
    exact ((hline v).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const 0 0)
  change 0 < L normal j
  have hnonneg : 0 ≤ L normal j := by
    apply ge_of_tendsto (hline normal).tendsto_slope_zero_right
    filter_upwards [((hpath normal).eventually hhalf).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hpos
    simp only [zero_add, zero_smul, add_zero, hFp, sub_zero, smul_eq_mul]
    apply mul_nonneg (inv_nonneg.mpr (le_of_lt hpos))
    exact ht (by simpa [Pi.add_apply, Pi.smul_apply, hp, hn, j] using le_of_lt hpos)
  refine lt_of_le_of_ne hnonneg ?_
  intro hz
  obtain ⟨v, hv⟩ := hsur (fun _ => 1)
  have ht := htangent (v - v j • normal) (by simp [hn])
  simp [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, ← hz, hv] at ht

/-- The normal coordinate is strictly increasing along short normal segments.
Together with its vanishing on the face, this gives the two-sided sign test. -/
private theorem halfSpace_membership_near {n : ℕ}
    {r : ℕ∞} (hr : 1 ≤ r)
    {F : Euclidean (n + 1) → Euclidean (n + 1)} {U : Set (Euclidean (n + 1))}
    (hU : IsOpen U) (hF : ContDiffOn ℝ r F U) {p : Euclidean (n + 1)} (hpU : p ∈ U)
    (hp : p (Fin.last n) = 0) (hsur : Function.Surjective (fderiv ℝ F p))
    (hface : ∀ᶠ x in 𝓝 p, x (Fin.last n) = 0 → F x (Fin.last n) = 0)
    (hhalf : ∀ᶠ x in 𝓝 p, 0 ≤ x (Fin.last n) → 0 ≤ F x (Fin.last n)) :
    ∀ᶠ x in 𝓝 p, F x ∈ halfSpaceSet (n + 1) ↔ x ∈ halfSpaceSet (n + 1) := by
  let j := Fin.last n
  let normal : Euclidean (n + 1) := Pi.single j 1
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hd := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt hr0).hasFDerivAt
  have hpos : ∀ᶠ x in 𝓝 p, 0 < fderiv ℝ F x normal j := by
    have hcont := ((hF.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast hr)).continuousAt
      (hU.mem_nhds hpU)).clm_apply (continuousAt_const (y := normal))
    exact ((continuous_apply j).continuousAt.comp hcont).eventually
      (Ioi_mem_nhds (normal_derivative_pos hp hd hsur hface hhalf))
  obtain ⟨δ, hδ, hδall⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hpU) (hface.and hpos))
  filter_upwards [Metric.ball_mem_nhds p hδ] with x hx
  let q : ℝ → Euclidean (n + 1) := fun t => Function.update x j t
  have hq (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : q t ∈ Metric.ball p δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    by_cases hi : i = j
    · subst i
      simpa [q, hp, j, Real.dist_eq, abs_lt] using ht
    · simpa [q, Function.update_of_ne hi] using (dist_pi_lt_iff hδ).mp hx i
  have hqd (t : ℝ) : HasDerivAt q normal t := by
    have heq : q = (fun s : ℝ => x + (s - x j) • normal) := by
      funext s
      ext i
      by_cases hi : i = j
      · subst i
        simp [q, normal]
      · simp [q, normal, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    rw [heq]
    simpa using (((hasDerivAt_id t).sub_const (x j)).smul_const normal).const_add x
  have hder (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt (fun s => F (q s) j) (fderiv ℝ F (q t) normal j) t := by
    have hdt := ((hF.contDiffAt (hU.mem_nhds (hδall (hq t ht)).1)).differentiableAt hr0).hasFDerivAt
    exact ((ContinuousLinearMap.proj j).hasFDerivAt.comp _ hdt).comp_hasDerivAt t (hqd t)
  have hmono : StrictMonoOn (fun t => F (q t) j) (Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t ht
      exact (hder t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hder t (interior_subset ht)).deriv]
      exact (hδall (hq t (interior_subset ht))).2.2
  have hzero : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_iff_pos.mpr hδ, hδ⟩
  have hq0 : F (q 0) j = 0 := (hδall (hq 0 hzero)).2.1 (by simp [q, j])
  have hxj : x j ∈ Ioo (-δ) δ := by
    simpa [Real.dist_eq, hp, j, abs_lt] using (dist_pi_lt_iff hδ).mp hx j
  have hcmp := hmono.le_iff_le hzero hxj
  change F (q 0) j ≤ F (q (x j)) j ↔ 0 ≤ x j at hcmp
  rwa [hq0, show q (x j) = x from Function.update_eq_self j x] at hcmp

/-- Restrict an ambient open partial homeomorphism to an invariant subspace. -/
private noncomputable def restrictToSubspace {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X X) (s : Set X) (hs : e.IsImage s s) (p : s) :
    OpenPartialHomeomorph s s := by
  classical
  let f : s → s := fun x => if hx : e x.val ∈ s then ⟨e x.val, hx⟩ else p
  let g : s → s := fun x => if hx : e.symm x.val ∈ s then ⟨e.symm x.val, hx⟩ else p
  have hf (x : s) (hx : x.val ∈ e.source) : (f x).val = e x.val := by
    simp [f, (hs hx).mpr x.property]
  have hg (x : s) (hx : x.val ∈ e.target) : (g x).val = e.symm x.val := by
    simp [g, (hs.symm hx).mpr x.property]
  exact {
    toFun := f
    invFun := g
    source := Subtype.val ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := fun x hx => by change (f x).val ∈ e.target; rw [hf x hx]; exact e.map_source hx
    map_target' := fun x hx => by change (g x).val ∈ e.source; rw [hg x hx]; exact e.map_target hx
    left_inv' := fun x hx => by
      apply Subtype.ext
      rw [hg (f x) (by rw [hf x hx]; exact e.map_source hx), hf x hx, e.left_inv hx]
    right_inv' := fun x hx => by
      apply Subtype.ext
      rw [hf (g x) (by rw [hg x hx]; exact e.map_target hx), hg x hx, e.right_inv hx]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr hf)
    continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr hg) }

private theorem restrictToSubspace_apply {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X X) (s : Set X) (hs : e.IsImage s s) (p x : s)
    (hx : x.val ∈ e.source) : (restrictToSubspace e s hs p x).val = e x.val := by
  classical
  simp [restrictToSubspace, (hs hx).mpr x.property]

private theorem restrictToSubspace_symm_apply {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X X) (s : Set X) (hs : e.IsImage s s) (p x : s)
    (hx : x.val ∈ e.target) : ((restrictToSubspace e s hs p).symm x).val = e.symm x.val := by
  classical
  simp [restrictToSubspace, (hs.symm hx).mpr x.property]

private theorem ambient_inverse {n : ℕ} {r : ℕ∞} (hr : 1 ≤ r)
    {F : Euclidean n → Euclidean n} {U : Set (Euclidean n)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ r F U) {p : Euclidean n} (hp : p ∈ U)
    (hbij : Function.Bijective (fderiv ℝ F p)) :
    ∃ j : OpenPartialHomeomorph (Euclidean n) (Euclidean n),
      p ∈ j.source ∧ (j : Euclidean n → Euclidean n) = F ∧
      ContDiffOn ℝ r j.symm j.target := by
  let E : Euclidean n ≃L[ℝ] Euclidean n :=
    (LinearEquiv.ofBijective (fderiv ℝ F p).toLinearMap hbij).toContinuousLinearEquiv
  have hE : (E : Euclidean n →L[ℝ] Euclidean n) = fderiv ℝ F p := by ext x i; rfl
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hFp := hF.contDiffAt (hU.mem_nhds hp)
  have hd : HasFDerivAt F (E : Euclidean n →L[ℝ] Euclidean n) p := by
    rw [hE]
    exact (hFp.differentiableAt hr0).hasFDerivAt
  let j₀ := hFp.toOpenPartialHomeomorph F hd hr0
  let W := U ∩ (fderiv ℝ F) ⁻¹' range
    (fun e : Euclidean n ≃L[ℝ] Euclidean n => (e : Euclidean n →L[ℝ] Euclidean n))
  have hW : IsOpen W :=
    (hF.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast hr)).isOpen_inter_preimage
      hU ContinuousLinearEquiv.isOpen
  let j := j₀.restrOpen W hW
  refine ⟨j, ⟨hFp.mem_toOpenPartialHomeomorph_source hd hr0, hp, E, hE⟩, rfl, ?_⟩
  intro y hy
  have hsy := j.map_target hy
  obtain ⟨D, hD⟩ := hsy.2.2
  have hFsy := hF.contDiffAt (hU.mem_nhds hsy.2.1)
  have hdf : HasFDerivAt F (D : Euclidean n →L[ℝ] Euclidean n) (j.symm y) := by
    change (D : Euclidean n →L[ℝ] Euclidean n) = _ at hD
    rw [hD]
    exact (hFsy.differentiableAt hr0).hasFDerivAt
  exact (j.contDiffAt_symm hy hdf hFsy).contDiffWithinAt

private theorem coordinateDerivative_of_extension {n m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {e : ModelChart n a M} {g : M → Euclidean m} {p : M}
    (hp : p ∈ e.source) {L : Euclidean n →L[ℝ] Euclidean m}
    (hL : HasCoordinateDerivative e g p L) : coordinateDerivative e g p = L := by
  classical
  have hex : ∃ K, HasCoordinateDerivative e g p K := ⟨L, hL⟩
  unfold coordinateDerivative
  rw [dite_eq_left hex]
  obtain ⟨F, hF, heF⟩ := Classical.choose_spec hex
  obtain ⟨G, hG, heG⟩ := hL
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp (heF.trans heG.symm)
  let s : Set (ModelSpace n a) := e.target ∩ e.symm ⁻¹' V
  have hs : IsOpen s := e.symm.isOpen_inter_preimage hV
  have hps : e p ∈ s := ⟨e.map_source hp, by simpa only [mem_preimage, e.left_inv hp] using hpV⟩
  have hFG : EqOn F G (Subtype.val '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    have hh := hVsub hx.2
    change F (e (e.symm x)).val = G (e (e.symm x)).val at hh
    simpa only [e.right_inv hx.1] using hh
  have hpoint : (e p).val ∈ Subtype.val '' s := mem_image_of_mem Subtype.val hps
  exact (Geo06.AmbientExtensionDerivatives.uniqueDiffOn_modelDomain hs).eq hpoint
    hF.hasFDerivWithinAt (hG.hasFDerivWithinAt.congr' hFG hpoint)

private theorem boundary_inverse_in_charts {n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} (hr : 1 ≤ r)
    {e : ModelChart (n + 1) .halfSpace M} {d : ModelChart (n + 1) .halfSpace N}
    {f : M → N} {p : M} (hpe : p ∈ e.source) (hpd : f p ∈ d.source)
    (hpface : (e p).val (Fin.last n) = 0) (hf : ContinuousAt f p)
    (hcd : ChartContDiffAt r e d f p) (hbij : Function.Bijective (chartDerivative e d f p))
    (hface : ∀ᶠ x in 𝓝 p, (e x).val (Fin.last n) = 0 → (d (f x)).val (Fin.last n) = 0) :
    ∃ h : OpenPartialHomeomorph M N,
      p ∈ h.source ∧ EqOn h f h.source ∧ h.source ⊆ e.source ∧ h.target ⊆ d.source ∧
      ∀ y ∈ h.target, ChartContDiffAt r d e h.symm y := by
  obtain ⟨U, hU, hpU, F, hF, hEq⟩ := hcd
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hdF := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt hr0).hasFDerivAt
  have hderiv : chartDerivative e d f p = fderiv ℝ F (e p).val :=
    coordinateDerivative_of_extension hpe ⟨F, hdF, hEq⟩
  rw [hderiv] at hbij
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [ContinuousAt, e.left_inv hpe] using e.symm.continuousAt (e.map_source hpe)
  have hmodel : ∀ᶠ z : ModelSpace (n + 1) .halfSpace in 𝓝 (e p),
      0 ≤ F z.val (Fin.last n) ∧ (z.val (Fin.last n) = 0 → F z.val (Fin.last n) = 0) := by
    filter_upwards [hEq.comp_tendsto ht, ht.eventually hface,
      e.open_target.mem_nhds (e.map_source hpe)] with z hz hzf hzt
    change F (e (e.symm z)).val = (d (f (e.symm z))).val at hz
    rw [e.right_inv hzt] at hz hzf
    rw [hz]
    exact ⟨(d (f (e.symm z))).property, hzf⟩
  have hamb : ∀ᶠ x in 𝓝 (e p).val,
      x ∈ halfSpaceSet (n + 1) →
        0 ≤ F x (Fin.last n) ∧ (x (Fin.last n) = 0 → F x (Fin.last n) = 0) := by
    apply eventually_nhdsWithin_iff.mp
    have hm : map (Subtype.val : ModelSpace (n + 1) .halfSpace → Euclidean (n + 1))
        (𝓝 (e p)) = 𝓝[halfSpaceSet (n + 1)] (e p).val := map_nhds_subtype_val _
    rw [← hm]
    exact hmodel
  have hhalf : ∀ᶠ x in 𝓝 (e p).val, 0 ≤ x (Fin.last n) → 0 ≤ F x (Fin.last n) :=
    hamb.mono fun _ hx h => (hx h).1
  have hzero : ∀ᶠ x in 𝓝 (e p).val, x (Fin.last n) = 0 → F x (Fin.last n) = 0 :=
    hamb.mono fun _ hx h => (hx (show _ ∈ halfSpaceSet (n + 1) from h.ge)).2 h
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp
    (halfSpace_membership_near hr hU hF hpU hpface hbij.2 hzero hhalf)
  obtain ⟨j₀, hpj₀, hj₀, hji₀⟩ := ambient_inverse hr hU hF hpU hbij
  let j := j₀.restrOpen W hW
  have hpj : (e p).val ∈ j.source := ⟨hpj₀, hpW⟩
  have hj : (j : Euclidean (n + 1) → Euclidean (n + 1)) = F := hj₀
  have hji : ContDiffOn ℝ r j.symm j.target := hji₀.mono inter_subset_left
  have hinvariant : j.IsImage (halfSpaceSet (n + 1)) (halfSpaceSet (n + 1)) := by
    intro x hx
    rw [hj]
    exact hWsub hx.2
  let k := restrictToSubspace j (halfSpaceSet (n + 1)) hinvariant (e p)
  have hk (x : ModelSpace (n + 1) .halfSpace) (hx : x ∈ k.source) : (k x).val = F x.val :=
    (restrictToSubspace_apply j _ hinvariant (e p) x hx).trans (congrFun hj _)
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp
    (hEq.and (hf.preimage_mem_nhds (d.open_source.mem_nhds hpd)))
  let h₀ := (e.trans k).trans d.symm
  let h := h₀.restrOpen V hV
  have hkp : k (e p) = d (f p) :=
    Subtype.ext ((hk (e p) hpj).trans hEq.eq_of_nhds)
  have hph₀ : p ∈ h₀.source := by
    refine ⟨⟨hpe, hpj⟩, ?_⟩
    change k (e p) ∈ d.target
    rw [hkp]
    exact d.map_source hpd
  refine ⟨h, ⟨hph₀, hpV⟩, ?_, (fun _ hx => hx.1.1.1), (fun _ hy => hy.1.1), ?_⟩
  · intro x hx
    have hxV := hVsub hx.2
    change d.symm (k (e x)) = f x
    have hgx : k (e x) = d (f x) :=
      Subtype.ext ((hk (e x) hx.1.1.2).trans hxV.1)
    rw [hgx, d.left_inv hxV.2]
  · intro y hy
    refine ⟨j.target, j.open_target, hy.1.2.1, j.symm, hji, ?_⟩
    filter_upwards [h.open_target.mem_nhds hy] with z hz
    have hzE : k.symm (d z) ∈ e.target := hz.1.2.2
    change j.symm (d z).val = (e (e.symm (k.symm (d z)))).val
    rw [e.right_inv hzE]
    exact (restrictToSubspace_symm_apply j _ hinvariant (e p) (d z) hz.1.2.1).symm

/-- Boundary inversion in mixed ordinary atlases, derived directly from the
ambient inverse function theorem and the half-space membership test. -/
theorem mixed_boundary_inverse_conditional : mixed_boundary_inverseType.{u,v} := by
  intro n M N _ _ r hr A B hA hB f hf p hp hfp hbd e d he hd hpe hpd hbij
  have hpface := (Geo06.IntrinsicBoundary.mixedIntrinsicBoundary_iff_chart
    hr hA e he p hpe).mp hp
  have hfpface := (Geo06.IntrinsicBoundary.mixedIntrinsicBoundary_iff_chart
    hr hB d hd (f p) hpd).mp hfp
  rcases e with ⟨a, e⟩
  rcases d with ⟨b, d⟩
  cases a with
  | euclidean => exact False.elim hpface
  | halfSpace =>
    cases b with
    | euclidean => exact False.elim hfpface
    | halfSpace =>
      cases n with
      | zero => exact False.elim hpface
      | succ n =>
        have hface : ∀ᶠ x in 𝓝 p,
            (e x).val (Fin.last n) = 0 → (d (f x)).val (Fin.last n) = 0 := by
          filter_upwards [hbd, e.open_source.mem_nhds hpe,
            (hf p).1.preimage_mem_nhds (d.open_source.mem_nhds hpd)] with x hx hxe hxd
          intro hzero
          exact (Geo06.IntrinsicBoundary.mixedIntrinsicBoundary_iff_chart
            hr hB ⟨.halfSpace, d⟩ hd (f x) hxd).mp
            (hx ⟨⟨.halfSpace, e⟩, he, hxe, hzero⟩)
        obtain ⟨h, hph, hforward, hsource, htarget, hinverse⟩ := boundary_inverse_in_charts
          hr hpe hpd hpface (hf p).1 ((hf p).2 _ he _ hd hpe hpd) hbij hface
        have hfph : f p ∈ h.target := hforward hph ▸ h.map_source hph
        refine ⟨h, hph, hfph, hforward, fun x _ => hf x, ?_⟩
        apply (Geo06.ManifoldMaps.mixedManifoldContDiffOn_iff_localChartTest
          r B A hB hA h.symm h.target h.open_target h.symm.continuousOn).mpr
        intro y hy
        exact ⟨⟨.halfSpace, d⟩, hd, ⟨.halfSpace, e⟩, he, h.target,
          h.open_target, hy, htarget, fun _ hz => hsource (h.map_target hz), hinverse⟩

private theorem mixed_atlas_of_uniform {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} {A : Set (ModelChart n a M)} (hA : IsContDiffAtlas r A) :
    IsMixedContDiffAtlas r ((fun e => (⟨a, e⟩ : MixedModelChartValue n M)) '' A) := by
  constructor
  · intro p
    obtain ⟨e, he, hpe⟩ := hA.1 p
    exact ⟨⟨a, e⟩, mem_image_of_mem _ he, hpe⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    exact ⟨(Geo06.SmoothAtlases.contDiffOnModel_iff_modelMapContDiffOn _ _ _).mp (hA.2 e he d hd).1,
      (Geo06.SmoothAtlases.contDiffOnModel_iff_modelMapContDiffOn _ _ _).mp (hA.2 e he d hd).2⟩

private theorem mixed_contDiffAt_iff_uniform {n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞} {f : M → N} {x : M}
    {A : Set (ModelChart n a M)} {B : Set (ModelChart n b N)} :
    mixedManifoldContDiffAtValue r
      ((fun e => (⟨a, e⟩ : MixedModelChartValue n M)) '' A)
      ((fun d => (⟨b, d⟩ : MixedModelChartValue n N)) '' B) f x ↔
      ManifoldContDiffAt r A B f x := by
  constructor
  · intro h
    exact ⟨h.1, fun e he d hd => h.2 ⟨a, e⟩ (mem_image_of_mem _ he) ⟨b, d⟩ (mem_image_of_mem _ hd)⟩
  · intro h
    refine ⟨h.1, ?_⟩
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩
    exact h.2 e he d hd

set_option linter.style.haveILetI false in
/-- The same result for the coordinate quotient tangent differential. -/
theorem boundary_inverse_conditional : boundary_inverseType.{u,v} := by
  intro n a b M N _ _ r hr A B hA hB A' B' f hf p hp hfp hbd S T
  letI := S.group
  letI := S.module
  letI := T.group
  letI := T.module
  intro hbij
  let e := (hA.1 p).choose
  let d := (hB.1 (f p)).choose
  let he := (hA.1 p).choose_spec.1
  let hd := (hB.1 (f p)).choose_spec.1
  let hpe := (hA.1 p).choose_spec.2
  let hpd := (hB.1 (f p)).choose_spec.2
  let E := S.coordinates e he hpe
  let D := T.coordinates d hd hpd
  change Function.Bijective (D.symm ∘ (chartDerivative e d f p ∘ E)) at hbij
  have hchart : Function.Bijective (chartDerivative e d f p) :=
    (Function.Bijective.of_comp_iff _ E.bijective).mp
      ((Function.Bijective.of_comp_iff' D.symm.bijective _).mp hbij)
  obtain ⟨h, hph, hfph, hEq, _, hInv⟩ := mixed_boundary_inverse_conditional r hr
    (mixed_atlas_of_uniform hA) (mixed_atlas_of_uniform hB) f
    (fun x => mixed_contDiffAt_iff_uniform.mpr (hf x)) p hp hfp hbd
    ⟨a, e⟩ ⟨b, d⟩ (mem_image_of_mem _ he) (mem_image_of_mem _ hd) hpe hpd hchart
  exact ⟨h, hph, hfph, hEq, fun x _ => hf x, fun y hy => mixed_contDiffAt_iff_uniform.mp (hInv y hy)⟩

end Geo06.BoundaryInverseFunction

universe v8_closure_a2f07b134c1e1a95_u0 v8_closure_a2f07b134c1e1a95_u1
theorem _root_.«Geo06».«BoundaryInverseFunction».«boundary_inverse» : _root_.«Specs».«Geo06».«BoundaryInverseFunction».«boundary_inverseType».{v8_closure_a2f07b134c1e1a95_u0, v8_closure_a2f07b134c1e1a95_u1} :=
  @_root_.«Geo06».«BoundaryInverseFunction».«boundary_inverse_conditional».{v8_closure_a2f07b134c1e1a95_u0, v8_closure_a2f07b134c1e1a95_u1}
theorem _root_.«Geo06».«BoundaryInverseFunction».«mixed_boundary_inverse» : _root_.«Specs».«Geo06».«BoundaryInverseFunction».«mixed_boundary_inverseType».{v8_closure_a2f07b134c1e1a95_u0, v8_closure_a2f07b134c1e1a95_u1} :=
  @_root_.«Geo06».«BoundaryInverseFunction».«mixed_boundary_inverse_conditional».{v8_closure_a2f07b134c1e1a95_u0, v8_closure_a2f07b134c1e1a95_u1}
