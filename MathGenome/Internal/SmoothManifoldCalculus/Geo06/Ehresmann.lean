import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.Ehresmann
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.HorizontalLift
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleMetrics
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompactSupportCompleteness
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
import Mathlib.Topology.Connected.Clopen
import Batteries.Tactic.OpenPrivate

/-! The Ehresmann trivialization for proper submersions of boundaryless manifolds. -/
namespace Geo06.Ehresmann

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.MapClassData SmoothManifolds.BoundaryData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
  SmoothManifolds.BundleOperationsData SmoothManifolds.SectionExtensionData
  SmoothManifolds.PartitionData SmoothManifolds.SliceData
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.SubmersionCoordinateTransport
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.MaximalIntegralCurves (IsIntegralCurveOnValue)
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle)
open Set Filter
open scoped Topology ContDiff

set_option linter.style.haveILetI false

universe u

open private smooth_comp smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private manifoldContDiffAt_congr from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps

private theorem smooth_id {n : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E]
    (S : SmoothManifold n a E) : IsSmoothMap S S id :=
  Geo06.ManifoldMaps.manifoldContDiff_id _ _ S.smoothStructure.property.1

private theorem embedded_fiber_map
    {n r : ℕ} {a k : ModelKind} {E B : Type u} [TopologicalSpace E]
    (S : SmoothManifold n a E) (hS : intrinsicBoundary S = ∅)
    (p : E → B) (b : B) (A : SmoothManifold r k (fiber p b))
    (hA : IsSmoothEmbedding A S Subtype.val) : FiberMapProperty S p b A := by
  refine ⟨⟨hA.1, fun z => (Geo06.ManifoldMapClasses.smooth_tangent_invariants
    A S Subtype.val hA.1 z).2.1.mp (hA.2.2.1 z)⟩, ?_⟩
  intro d l Q _ D f hf x
  obtain ⟨hrn, e, he, hx, c, hc, hxc, V, hV, hxV, _, hform⟩ :=
    SmoothManifolds.SliceStructures.immersion_coordinates A S Subtype.val hA.1
      (f x) (hA.2.2.1 (f x))
      (SmoothManifolds.SliceStructures.interior_of_boundary_empty S hS (f x).val)
  obtain ⟨j, hj, hxj⟩ := D.smoothStructure.property.1.1 x
  obtain ⟨i, hi, hxi⟩ := S.smoothStructure.property.1.1 (f x).val
  have hcont : ContinuousAt f x :=
    (continuousAt_codRestrict_iff (fun q => (f q).property)).mpr (hf x).1
  have hjc : LocalCoordinateExtension ⊤ (fun q => (j q).val)
      (fun q => (c (f q).val).val) x :=
    SmoothManifolds.LocalCoordinateExtension.comp
      (SmoothManifolds.LocalCoordinateExtension.precomp
        (ι := fun y : E => (i y).val) (f := fun y : E => (c y).val)
        (hc i hi _ hxc hxi).2 (hf x).1 rfl)
      ((hf x).2 j hj i hi hxj hxi)
  have hce : LocalCoordinateExtension ⊤ (fun q => (c (f q).val).val)
      (fun q => (e (f q)).val) x := by
    refine ⟨univ, isOpen_univ, mem_univ _, sliceProjection hrn,
      (SmoothManifolds.SliceStructures.contDiff_sliceProjection hrn).contDiffOn, ?_⟩
    filter_upwards [hcont.preimage_mem_nhds (hV.mem_nhds hxV)] with y hy
    rw [(hform (f y) hy).2, SmoothManifolds.SliceStructures.sliceProjection_embedding]
  exact (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart _ _ _
    D.smoothStructure.property.1 A.smoothStructure.property.1 f x).mpr
    ⟨hcont, j, hj, e, he, hxj, hx, SmoothManifolds.LocalCoordinateExtension.comp hce hjc⟩

private theorem projected_integral_curve
    {n m : ℕ} {a k : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold n a E} {T : SmoothManifold m k B}
    {VE : TangentBundleStructure S} {VB : TangentBundleStructure T}
    {p : E → B} (hp : IsSmoothMap S T p) {X : SmoothField VB} {Y : SmoothField VE}
    (hrelated : ∀ q, differentialValue S T p hp q (Y.val q) = X.val (p q))
    {γ : ℝ → E} (hγ : IsIntegralCurveOnValue Y univ γ) :
    IsIntegralCurveOnValue X univ (p ∘ γ) := by
  have hγc := continuousOn_univ.mp hγ.1
  refine ⟨((continuous_iff_continuousAt.mpr fun q => (hp q).1).comp hγc).continuousOn, ?_⟩
  intro t _ d hd hdt
  obtain ⟨e, he, het⟩ := S.smoothStructure.property.1.1 (γ t)
  obtain ⟨V, hV, hvt, H, hH, hHeq⟩ := (hp (γ t)).2 e he d hd het hdt
  have heγ := hγ.2 t (mem_univ t) e he het
  have hcomp : (fun s => H (e (γ s)).val) =ᶠ[𝓝 t] (fun s => (d (p (γ s))).val) :=
    hHeq.comp_tendsto hγc.continuousAt
  have hHAt := hH.contDiffAt (hV.mem_nhds hvt)
  have hHD := (hHAt.differentiableAt (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0)).hasFDerivAt
  have hJac := Geo06.TangentDifferential.differential_jacobian S T p hp (γ t)
    (differentialValue S T p hp (γ t))
    (Geo06.TangentDifferential.differential_spec S T p hp (γ t))
    e d he hd het hdt _ _ (VE.fiberCoordinates.isCoordinates e he _ het)
    (VB.fiberCoordinates.isCoordinates d hd _ hdt) V H hV hvt hH hHeq (Y.val (γ t))
  rw [hrelated] at hJac
  exact ⟨(hHAt.comp t heγ.1).congr_of_eventuallyEq hcomp.symm,
    (hHD.comp_hasDerivAt t heγ.2).congr_of_eventuallyEq hcomp.symm |>.congr_deriv hJac.symm⟩


private theorem cutoff_coordinate_field
    {m : ℕ} {B : Type u} [TopologicalSpace B]
    {T : SmoothManifold m .euclidean B} (VB : TangentBundleStructure T)
    (c : ModelChart m .euclidean B) (hc : c ∈ T.smoothStructure.val)
    (χ : B → ℝ) (hχ : ScalarSmooth T.smoothStructure.val χ)
    (hχsub : sectionSupport χ ⊆ c.source) (e : Euclidean m) :
    ∃ X : SmoothField VB,
      sectionSupport X.val ⊆ sectionSupport χ ∧
      ∀ b (hb : b ∈ c.source), VB.fiberCoordinates.equiv c hc b hb (X.val b) = χ b • e := by
  classical
  let w : (b : B) → TangentSpace T b := fun b =>
    if hb : b ∈ c.source then (VB.fiberCoordinates.equiv c hc b hb).symm (χ b • e) else 0
  have hzero : ∀ b, χ b = 0 → w b = 0 := by
    intro b hb
    by_cases h : b ∈ c.source <;> simp [w, h, hb]
  have hsupp : sectionSupport w ⊆ sectionSupport χ :=
    closure_minimal (fun b hb => subset_closure (fun h => hb (hzero b h))) isClosed_closure
  have hcoord (b : B) (hb : b ∈ c.source) :
      VB.fiberCoordinates.equiv c hc b hb (w b) = χ b • e := by
    simp [w, hb]
  refine ⟨⟨w, ?_⟩, hsupp, hcoord⟩
  letI := VB.topology
  intro b
  by_cases hb : b ∈ c.source
  · apply Geo06.TangentBundleStructure.lift_smoothAt_of_coeff T VB T
      (fun y => ⟨y, w y⟩) b c hc hb (fun y => χ y • e) (smooth_id T b)
    · have hs := (SmoothManifolds.scalarContDiffAt_iff
        (⊤ : ℕ∞) T.smoothStructure.val χ b).mp (hχ b)
      refine ⟨hs.1.smul continuousAt_const, ?_⟩
      intro j hj hbj
      obtain ⟨V, hV, hbV, G, hG, heq⟩ := hs.2 j hj hbj
      exact ⟨V, hV, hbV, fun z => G z • e, hG.smul_const e,
        heq.fun_comp (fun r : ℝ => r • e)⟩
    · filter_upwards [c.open_source.mem_nhds hb] with y hy
      exact ⟨hy, (hcoord y hy).symm⟩
  · have hbc : b ∈ (sectionSupport χ)ᶜ := fun h => hb (hχsub h)
    apply manifoldContDiffAt_congr (f := fun y => (⟨y, 0⟩ : TotalSpace T))
      (g := fun y => (⟨y, w y⟩ : TotalSpace T)) (Geo06.TangentBundleStructure.zero_smooth T VB b)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hbc] with y hy
    rw [hzero y (by
      by_contra hn
      exact hy (subset_closure hn))]

private theorem centered_chart_and_cube
    {m : ℕ} {B : Type u} [TopologicalSpace B] (T : SmoothManifold m .euclidean B) (b : B) :
    ∃ (c : ModelChart m .euclidean B) (_ : c ∈ T.smoothStructure.val),
      b ∈ c.source ∧ (c b).val = 0 ∧
      ∃ radius : ℝ, 0 < radius ∧
        (∀ x : ModelSpace m .euclidean, (∀ i, |x.val i| ≤ radius) → x ∈ c.target) ∧
        ∃ K : Set B, IsCompact K ∧ K ⊆ c.source ∧ coordinateCube c radius ⊆ K := by
  obtain ⟨d, hd, hbd⟩ := T.smoothStructure.property.1.1 b
  let e := Homeomorph.Set.univ (Euclidean m)
  let h := Homeomorph.subRight (d b).val
  let c : ModelChart m .euclidean B := d.transHomeomorph ((e.trans h).trans e.symm)
  have hbc : b ∈ c.source := hbd
  have hc₀ : (c b).val = 0 := sub_self _
  have hcompat : SmoothManifolds.SliceData.CompatibleChart T c := by
    apply SmoothManifolds.SliceStructures.compatibleChart_of_change T d hd c
      h.toOpenPartialHomeomorph
    · exact (contDiff_id.sub contDiff_const).contDiffOn
    · exact (contDiff_id.add contDiff_const).contDiffOn
    · exact fun _ hz => hz
    · exact fun _ _ => ⟨mem_univ _, rfl⟩
  have hc : c ∈ T.smoothStructure.val := by
    have hmax := T.smoothStructure.property.2 _
      (SmoothManifolds.maximalExtension_isContDiffAtlas T.smoothStructure.property.1)
      (SmoothManifolds.subset_maximalExtension T.smoothStructure.property.1)
    rw [← hmax]
    intro j hj
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun x hx hjx => (hcompat j hj x hx hjx).1)
      (fun x hx hcx => (hcompat j hj x hcx hx).2)
  let V : Set (Euclidean m) := e.symm ⁻¹' c.target
  have hV : IsOpen V := c.open_target.preimage e.symm.continuous
  have hV₀ : (0 : Euclidean m) ∈ V := by
    have heq : e.symm 0 = c b := Subtype.ext hc₀.symm
    change e.symm 0 ∈ c.target
    rw [heq]
    exact c.map_source hbc
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV 0 hV₀
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let D := Metric.closedBall (0 : Euclidean m) r
  have hDV : D ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδV
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDtarget : e.symm '' D ⊆ c.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact hDV hx
  let K := c.symm '' (e.symm '' D)
  have hK : IsCompact K :=
    (hD.image e.symm.continuous).image_of_continuousOn (c.symm.continuousOn.mono hDtarget)
  have hnorm (x : Euclidean m) (hx : ∀ i, |x i| ≤ r) : x ∈ D := by
    simpa only [D, Metric.mem_closedBall, dist_zero_right] using
      (pi_norm_le_iff_of_nonneg hr.le).mpr (fun i => by simpa [Real.norm_eq_abs] using hx i)
  refine ⟨c, hc, hbc, hc₀, r, hr, fun x hx => ?_, K, hK, ?_, ?_⟩
  · exact hDtarget ⟨x.val, hnorm _ hx, Subtype.ext rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact c.map_target (hDtarget hx)
  · intro x hx
    refine ⟨c x, ⟨(c x).val, hnorm _ (fun i => (hx.2 i).le), Subtype.ext rfl⟩, c.left_inv hx.1⟩



private theorem open_subset_inclusion
    {n : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E]
    {S : SmoothManifold n a E} {U : Set E} {hU : IsOpen U} {R : SmoothManifold n a U}
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val U hU)) :
    IsSmoothMap R S Subtype.val := by
  obtain ⟨R', _, hR', hinc, _⟩ := Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold S U hU
  unfold IsSmoothMap at hinc ⊢
  rwa [hR, ← hR']

private theorem smooth_const
    {n m : ℕ} {a k : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold n a E) (T : SmoothManifold m k B) (b : B) :
    IsSmoothMap S T (fun _ => b) := by
  intro x
  refine ⟨continuousAt_const, fun e _ d _ _ _ => ?_⟩
  exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (d b).val, contDiffOn_const, EventuallyEq.rfl⟩

private theorem exists_coordinate_lifts
    {n m : ℕ} {a : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold n a E) (T : SmoothManifold m .euclidean B) (p : E → B)
    (hS : intrinsicBoundary S = ∅) (hp : IsSmoothMap S T p)
    (hsub : IsSubmersion S T p) (hproper : IsProper p)
    (c : ModelChart m .euclidean B) (hc : c ∈ T.smoothStructure.val)
    (r : ℝ) (K : Set B) (hK : IsCompact K) (hKsub : K ⊆ c.source)
    (hcube : coordinateCube c r ⊆ K) :
    ∃ (VE : TangentBundleStructure S) (VB : TangentBundleStructure T)
      (F : Fin m → CurveFamily E), Nonempty (CoordinateLifts p c hc r VE VB F) := by
  classical
  letI := T.topologicalManifold.hausdorff
  have hT := SmoothManifolds.intrinsicBoundary_euclidean T
  obtain ⟨⟨V⟩, hLift⟩ := Geo06.HorizontalLift.horizontal_lift S T p hS hT hp hsub
  letI := V.source.realization.space.topology
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  obtain ⟨g⟩ := Geo06.SmoothBundleMetrics.exists_smoothFiberMetric V.source.realization.space.bundle
  obtain ⟨W, e, _, hLift⟩ := hLift V g
  let VE := V.source.tangent
  let VB := V.target.tangent
  letI := W.right.topology
  letI := VE.topology
  letI := VB.topology
  obtain ⟨χ, hχ, hχcompact⟩ := SmoothManifolds.exists_compactly_supported_smooth_cutoff
    T K c.source hK c.open_source hKsub
  obtain ⟨O, _, hKO, hχone⟩ := hχ.2.2.1
  have hFields (i : Fin m) := cutoff_coordinate_field VB c hc χ hχ.1 hχ.2.2.2 (Pi.single i 1)
  choose X hXs hXc using hFields
  let y (i : Fin m) (q : E) : TangentSpace S q := ((e.equiv q).symm ((X i).val (p q))).val
  have hX (i : Fin m) : SmoothSection V.target.realization.space.bundle (X i).val :=
    smooth_comp (X i).smooth V.target.realization.smooth_from_original
  have hY (i : Fin m) : SmoothSection V.source.realization.space.bundle (y i) :=
    (hLift (X i).val (hX i)).2.2.1
  let Y (i : Fin m) : SmoothField VE :=
    ⟨y i, smooth_comp (hY i) V.source.realization.smooth_to_original⟩
  have hRelated (i : Fin m) (q : E) :
      differentialValue S T p hp q ((Y i).val q) = (X i).val (p q) :=
    (hLift (X i).val (hX i)).2.2.2.1 q
  have hpc : Continuous p := continuous_iff_continuousAt.mpr (fun q => (hp q).1)
  have hYcompact (i : Fin m) : IsCompact (sectionSupport (Y i).val) := by
    apply (hproper (sectionSupport χ) hχcompact).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_closure.preimage hpc)
    intro q hq
    by_contra hn
    have hz : (X i).val (p q) = 0 := by
      by_contra h
      exact hn (hXs i (subset_closure h))
    exact hq (by simp [Y, y, hz])
  choose F hF using fun i => Geo06.MaximalSmoothFlow.maximal_family_exists S VE hS (Y i)
  have hcomplete (i : Fin m) (q : E) : ((F i).interval q).carrier = univ :=
    Geo06.CompactSupportCompleteness.compact_support_complete S VE hS (Y i) (hYcompact i)
      q ((F i).interval q) ((F i).curve q) (hF i q)
  refine ⟨VE, VB, F, ⟨⟨X, Y, fun i => hχcompact.of_isClosed_subset isClosed_closure (hXs i),
    ?_, hF, hcomplete, ?_⟩⟩⟩
  · intro i z hz
    rw [hXc i z hz.1, hχone (hKO (hcube hz)), one_smul]
  · intro i q
    apply projected_integral_curve hp (hRelated i)
    have hcurve := (hF i q).2.2.1
    rwa [hcomplete i q] at hcurve

private theorem euclidean_base_submersion
    {n m : ℕ} {a k : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold n a E} {T : SmoothManifold m k B}
    {R : SmoothManifold m .euclidean B} {p : E → B}
    (hp : IsSmoothMap S T p) (hsub : IsSubmersion S T p)
    (hTR : IsSmoothMap T R id) (hRT : IsSmoothMap R T id) :
    IsSubmersion S R p := by
  have hp' : IsSmoothMap S R p := smooth_comp (f := p) (g := id) hp hTR
  intro q
  obtain ⟨_, hright⟩ := Geo06.TangentDifferential.differential_comp_eq R T R id id hRT hTR (p q)
  obtain ⟨_, hid⟩ := Geo06.TangentDifferential.differential_id_eq R (p q)
  have hsur : Function.Surjective (differentialValue T R id hTR (p q)) := by
    intro w
    refine ⟨differentialValue R T id hRT (p q) w, ?_⟩
    change ((differentialValue T R id hTR (p q)).comp
      (differentialValue R T id hRT (p q))) w = w
    exact LinearMap.congr_fun (hright.symm.trans hid) w
  obtain ⟨_, hcomp⟩ := Geo06.TangentDifferential.differential_comp_eq S T R p id hp hTR q
  apply (Geo06.ManifoldMapClasses.smooth_tangent_invariants S R p hp' q).2.2.mpr
  have heq : differentialValue S R p hp' q =
      (differentialValue T R id hTR (p q)).comp (differentialValue S T p hp q) := hcomp
  rw [heq]
  exact hsur.comp
    ((Geo06.ManifoldMapClasses.smooth_tangent_invariants S T p hp q).2.2.mp (hsub q))

private theorem local_trivialization
    {n m r : ℕ} {a k j : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold n a E) (T : SmoothManifold m k B) (p : E → B)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (hp : IsSmoothMap S T p) (hsub : IsSubmersion S T p) (hproper : IsProper p)
    (b : B) (A : SmoothManifold r j (fiber p b)) (hA : FiberMapProperty S p b A) :
    ∃ (U : Set B) (hU : IsOpen U), b ∈ U ∧
      ∃ (hW : IsOpen (p ⁻¹' U)) (U₀ : SmoothManifold m k U)
        (W₀ : SmoothManifold n a (p ⁻¹' U)) (l : ModelKind)
        (P : SmoothManifold (m + r) l (U × fiber p b)),
        U₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (openSubsetAtlas T.smoothStructure.val U hU) ∧
        W₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW) ∧
        ProductMapProperty.{u,u,u} U₀ A P ∧
        ∃ Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val,
          (∀ z, p (Φ.toEquiv z).val = z.1.val) ∧
          (∀ z, z.1.val = b → (Φ.toEquiv z).val = z.2.val) := by
  obtain ⟨R, hTR, hRT⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_boundaryless_euclidean_smoothManifold T hT
  have hp' : IsSmoothMap S R p := smooth_comp (f := p) (g := id) hp hTR
  have hsub' := euclidean_base_submersion hp hsub hTR hRT
  have hsur (q : E) : Function.Surjective (differentialValue S R p hp' q) :=
    (Geo06.ManifoldMapClasses.smooth_tangent_invariants S R p hp' q).2.2.mp (hsub' q)
  obtain ⟨c, hc, hbc, hc₀, ρ, hρ, htarget, K, hK, hKsub, hcube⟩ :=
    centered_chart_and_cube R b
  obtain ⟨VE, VB, F, ⟨L⟩⟩ := exists_coordinate_lifts S R p hS hp' hsub' hproper
    c hc ρ K hK hKsub hcube
  let U := coordinateCube c ρ
  have hbU : b ∈ U := ⟨hbc, by simp [hc₀, hρ]⟩
  obtain ⟨R₀, W₀, ⟨hU, hR₀⟩, ⟨hW, hW₀⟩, C, P, _, hProd, Φ, hΦ, hCenter, _⟩ :=
    Geo06.SubmersionCoordinateTransport.coordinate_transport
      S R p hp' hsur b A hA c hc hbc hc₀ ρ hρ htarget VE VB F L
  obtain ⟨U₀, _, hU₀, hinc, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T U hU
  have hRinc : IsSmoothMap R₀ R Subtype.val := open_subset_inclusion hR₀
  have hRU : IsSmoothMap R₀ U₀ id := smooth_into_open hU₀ id (smooth_comp (f := Subtype.val) (g := id) hRinc hRT)
  have hUR : IsSmoothMap U₀ R₀ id := smooth_into_open hR₀ id (smooth_comp (f := Subtype.val) (g := id) hinc hTR)
  refine ⟨U, hU, hbU, hW, U₀, W₀, _, P, hU₀, hW₀, ?_, Φ, hΦ, hCenter⟩
  refine ⟨smooth_comp (f := Prod.fst) (g := id) hProd.1 hRU, hProd.2.1, fun Q f => (hProd.2.2 Q f).trans ?_⟩
  exact and_congr_left' ⟨fun h => smooth_comp (f := Prod.fst ∘ f) (g := id) h hRU,
    fun h => smooth_comp (f := Prod.fst ∘ f) (g := id) h hUR⟩

private theorem diffeomorph_fibers
    {n m r s t : ℕ} {a k j l h : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold n a E} {p : E → B} {b c : B}
    {A : SmoothManifold r j (fiber p b)} {D : SmoothManifold s l (fiber p c)}
    (hD : FiberMapProperty S p c D)
    {U : Set B} (hc : c ∈ U) {hW : IsOpen (p ⁻¹' U)}
    {U₀ : SmoothManifold m k U} {W₀ : SmoothManifold n a (p ⁻¹' U)}
    {P : SmoothManifold t h (U × fiber p b)}
    (hW₀ : W₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (hProd : ProductMapProperty.{u,u,u} U₀ A P)
    (Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val)
    (hΦ : ∀ z, p (Φ.toEquiv z).val = z.1.val) :
    Nonempty (Diffeomorph A.smoothStructure.val D.smoothStructure.val) := by
  let c₀ : U := ⟨c, hc⟩
  let incl : fiber p b → U × fiber p b := fun z => (c₀, z)
  let lift : fiber p c → p ⁻¹' U := fun w => ⟨w.val, by change p w.val ∈ U; rw [w.property]; exact hc⟩
  let f : fiber p b → fiber p c := fun z => ⟨(Φ.toEquiv (incl z)).val, hΦ (incl z)⟩
  let g : fiber p c → fiber p b := fun w => (Φ.toEquiv.symm (lift w)).2
  have hl (w : fiber p c) : (Φ.toEquiv.symm (lift w)).1 = c₀ := by
    apply Subtype.ext
    have heq := hΦ (Φ.toEquiv.symm (lift w))
    rw [Φ.toEquiv.apply_symm_apply] at heq
    exact heq.symm.trans w.property
  have hf₀ : IsSmoothMap A P incl := by
    apply (hProd.2.2 A incl).mpr
    exact ⟨smooth_const A U₀ c₀, smooth_id A⟩
  have hWinc : IsSmoothMap W₀ S Subtype.val := open_subset_inclusion hW₀
  have hf : IsSmoothMap A D f :=
    hD.2 A f (smooth_comp (f := Φ.toEquiv ∘ incl) (g := Subtype.val)
      (smooth_comp hf₀ Φ.contDiff_toFun) hWinc)
  obtain ⟨hj, _⟩ := hD.1
  have hg : IsSmoothMap D A g :=
    smooth_comp (f := Φ.toEquiv.symm ∘ lift) (g := Prod.snd)
      (smooth_comp (smooth_into_open hW₀ lift hj) Φ.contDiff_invFun) hProd.2.1
  refine ⟨⟨⟨f, g, ?_, ?_⟩, hf, hg⟩⟩
  · intro z
    exact congrArg Prod.snd (Φ.toEquiv.symm_apply_apply (incl z))
  · intro w
    apply Subtype.ext
    change (Φ.toEquiv (incl (g w))).val = w.val
    have heq : incl (g w) = Φ.toEquiv.symm (lift w) := Prod.ext (hl w).symm rfl
    rw [heq, Φ.toEquiv.apply_symm_apply]

theorem proper_submersion : Specs.Geo06.Ehresmann.proper_submersionType.{u} := by
  classical
  intro n m a k E B _ _ S T p hS hT hp hsub hproper _
  have hFiber (b : B) : ∃ A : SmoothManifold (n - m) a (fiber p b),
      IsCompact (fiber p b) ∧ intrinsicBoundary A = ∅ ∧ IsSmoothEmbedding A S Subtype.val := by
    obtain ⟨_, Bd, _, hreg⟩ := Geo06.RegularLevelSubmanifolds.smooth_fiber S T p hT hp b
    have hBreg : IsRegularValue Bd T (fun z => p z.val) b := by
      intro z
      have hEmpty : ∀ x : E, x ∉ intrinsicBoundary S := by simp [hS]
      exact (hEmpty z.val z.property).elim
    obtain ⟨_, _, A, _, _, hA, _, hface, _⟩ := hreg (fun x _ => hsub x) hBreg
    have hEmpty : intrinsicBoundary A = ∅ := by rw [hface, hS, preimage_empty]
    exact ⟨A, hproper {b} isCompact_singleton, hEmpty, hA⟩
  choose A hA using hFiber
  have hMaps (b : B) : FiberMapProperty S p b (A b) :=
    embedded_fiber_map S hS p b (A b) (hA b).2.2
  have hLoc := fun b => local_trivialization S T p hS hT hp hsub hproper b (A b) (hMaps b)
  refine ⟨A, hA, hLoc, ?_⟩
  have hNear (b : B) : ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∀ c ∈ U, Nonempty (Diffeomorph (A b).smoothStructure.val (A c).smoothStructure.val) := by
    obtain ⟨U, hU, hb, hW, U₀, W₀, l, P, _, hW₀, hProd, Φ, hΦ, _⟩ := hLoc b
    exact ⟨U, hU, hb, fun c hc => diffeomorph_fibers (hMaps c) hc hW₀ hProd Φ hΦ⟩
  intro b c hc
  let C : Set B := {z | Nonempty (Diffeomorph (A b).smoothStructure.val (A z).smoothStructure.val)}
  have hb : b ∈ C := ⟨⟨Equiv.refl _, smooth_id (A b), smooth_id (A b)⟩⟩
  have hOpen : IsOpen C := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨f⟩
    obtain ⟨U, hU, hz, hlocal⟩ := hNear z
    apply mem_of_superset (hU.mem_nhds hz)
    intro w hw
    obtain ⟨g⟩ := hlocal w hw
    exact ⟨⟨f.toEquiv.trans g.toEquiv, smooth_comp (f := f.toEquiv) (g := g.toEquiv) f.contDiff_toFun g.contDiff_toFun,
      smooth_comp (f := g.toEquiv.symm) (g := f.toEquiv.symm) g.contDiff_invFun f.contDiff_invFun⟩⟩
  have hClosed : IsClosed C := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨U, hU, hzU, hlocal⟩ := hNear z
    apply mem_of_superset (hU.mem_nhds hzU)
    rintro w hw ⟨f⟩
    obtain ⟨g⟩ := hlocal w hw
    exact hz ⟨⟨f.toEquiv.trans g.toEquiv.symm, smooth_comp (f := f.toEquiv) (g := g.toEquiv.symm) f.contDiff_toFun g.contDiff_invFun,
      smooth_comp (f := g.toEquiv) (g := f.toEquiv.symm) g.contDiff_toFun f.contDiff_invFun⟩⟩
  exact (show IsClopen C from ⟨hClosed, hOpen⟩).connectedComponent_subset hb hc

end Geo06.Ehresmann
