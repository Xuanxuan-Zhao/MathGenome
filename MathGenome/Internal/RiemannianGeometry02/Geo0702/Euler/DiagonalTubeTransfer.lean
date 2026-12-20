import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTubeTransfer
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalTube
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormSupport
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleTubularGlobalization
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Geo0702.Euler.DiagonalTubeTransfer

open Set Bundle TopologicalSpace Filter
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
  SmoothManifolds.BundleData SmoothManifolds.ExteriorData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.ConvexNormalData
open P202.Geometry.ConvexNormalNeighborhoods
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.DiagonalTubeTransfer
open scoped Topology

universe u

private theorem smoothAt_of_subatlases {a b : SmoothManifolds.ModelKind} {d e : ℕ}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {A A' : Set (ModelChart d a X)} {B B' : Set (ModelChart e b Y)}
    (hA : IsAtlas A) (hB : IsAtlas B)
    (hA' : IsContDiffAtlas ⊤ A') (hB' : IsContDiffAtlas ⊤ B')
    (hAA : A ⊆ A') (hBB : B ⊆ B') {f : X → Y} {x : X}
    (hf : ManifoldSmoothAt A B f x) : ManifoldSmoothAt A' B' f x := by
  obtain ⟨a, ha, hxa⟩ := hA x
  obtain ⟨b, hb, hfb⟩ := hB (f x)
  exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _ hA' hB' f x).2
    ⟨hf.1, a, hAA ha, b, hBB hb, hxa, hfb, hf.2 a ha b hb hxa hfb⟩

section Forms

variable {n m l : ℕ} {a b c : SmoothManifolds.ModelKind}
  {M N Q : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N} {P : SmoothManifold l c Q}

private theorem smooth_comp {f : M → N} {g : N → Q}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T P g) : IsSmoothMap S P (g ∘ f) :=
  fun x => SmoothManifolds.manifoldContDiffAt_comp T.smoothStructure.property.1.1
    (hf x) (hg (f x))

private theorem pull_comp {f : M → N} {g : N → Q} (hf : IsSmoothMap S T f)
    (hg : IsSmoothMap T P g) (k : ℕ) (ω : smoothFormValue P k) :
    (pullbackValue (g ∘ f) (smooth_comp hf hg) k).toFun ω =
      (pullbackValue f hf k).toFun ((pullbackValue g hg k).toFun ω) := by
  apply Subtype.ext
  exact _root_.Geo06.FormPullback.pullback_comp S T P f g hf hg
    _ _ _ (SmoothManifolds.differential_spec S T f hf)
    (SmoothManifolds.differential_spec T P g hg)
    (SmoothManifolds.differential_spec S P (g ∘ f) (smooth_comp hf hg)) k ω.val

private theorem pull_congr {f g : M → N} (h : f = g)
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap S T g) (k : ℕ) (ω : smoothFormValue T k) :
    (pullbackValue f hf k).toFun ω = (pullbackValue g hg k).toFun ω := by
  subst g
  rfl

private theorem pull_id (hf : IsSmoothMap S S id) (k : ℕ) (ω : smoothFormValue S k) :
    (pullbackValue id hf k).toFun ω = ω := by
  apply Subtype.ext
  exact _root_.Geo06.FormPullback.pullback_id S _
    (SmoothManifolds.differential_spec S S id hf) k ω.val

private theorem pull_closed {f : M → N} (hf : IsSmoothMap S T f) (k : ℕ)
    (ω : smoothFormValue T k) (hω : (exteriorDerivativeValue T k).toFun ω = 0) :
    (exteriorDerivativeValue S k).toFun ((pullbackValue f hf k).toFun ω) = 0 := by
  let F := _root_.Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
    (canonicalCalculusValue T) f hf
  calc
    _ = F.forms (k + 1) ((exteriorDerivativeValue T k) ω) := (F.comm k ω).symm
    _ = F.forms (k + 1) 0 := congrArg (fun x => (F.forms (k+1)).toFun x) hω
    _ = 0 := map_zero (F.forms (k+1))

private theorem pull_eq_at {f : M → N} (hf : IsSmoothMap S T f) (k : ℕ)
    (ω η : Field T k) (x : M) (h : ω (f x) = η (f x)) :
    _root_.Specs.Geo06.FormPullback.smoothPullbackValue S T f hf ω x =
    _root_.Specs.Geo06.FormPullback.smoothPullbackValue S T f hf η x := by
  unfold _root_.Specs.Geo06.FormPullback.smoothPullbackValue
    SmoothManifolds.FormPullbackData.pullbackField
  rw [h]

private theorem pull_through {d : ℕ} {kind : SmoothManifolds.ModelKind}
    {X : Type u} [TopologicalSpace X] {D : SmoothManifold d kind X}
    {f : M → N} {i : N → Q} {j : N → X} {g : M → Q} {v : M → X}
    (hf : IsSmoothMap S T f) (hi : IsSmoothMap T P i) (hj : IsSmoothMap T D j)
    (hg : IsSmoothMap S P g) (hv : IsSmoothMap S D v)
    (hgi : i ∘ f = g) (hvj : j ∘ f = v) (k : ℕ)
    (U : smoothFormValue P k) (θ : smoothFormValue D k)
    (hU : (pullbackValue i hi k).toFun U = (pullbackValue j hj k).toFun θ) :
    (pullbackValue g hg k).toFun U = (pullbackValue v hv k).toFun θ := by
  calc
    _ = (pullbackValue (i ∘ f) (smooth_comp hf hi) k).toFun U :=
      pull_congr hgi.symm hg (smooth_comp hf hi) k U
    _ = (pullbackValue f hf k).toFun ((pullbackValue i hi k).toFun U) :=
      pull_comp hf hi k U
    _ = (pullbackValue f hf k).toFun ((pullbackValue j hj k).toFun θ) :=
      congrArg (fun η => (pullbackValue f hf k).toFun η) hU
    _ = (pullbackValue (j ∘ f) (smooth_comp hf hj) k).toFun θ :=
      (pull_comp hf hj k θ).symm
    _ = _ := pull_congr hvj (smooth_comp hf hj) hv k θ

open private restrict_extension from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormSupport

/-- Extend a closed form from an open submanifold when its support is compact
in that submanifold. Pulling back the extension recovers the original form. -/
private theorem extend_closed_form {W : Set M} (hW : IsOpen W) {k : ℕ}
    (ω : smoothFormValue (frameDomainValue S W hW).manifold k)
    (hc : IsCompact (sectionSupport ω.val))
    (hω : (exteriorDerivativeValue (frameDomainValue S W hW).manifold k).toFun ω = 0) :
    let R := frameDomainValue S W hW
    ∃ η : smoothFormValue S k,
      sectionSupport η.val ⊆ W ∧
      (exteriorDerivativeValue S k).toFun η = 0 ∧
      (pullbackValue (S := R.manifold) (T := S) Subtype.val R.smooth_inclusion k).toFun η = ω := by
  intro R
  let V : Opens M := ⟨W, hW⟩
  let T : SmoothManifold n a V := R.manifold
  have hi : IsSmoothMap T S Subtype.val := R.smooth_inclusion
  have hT : T.smoothStructure.val =
      maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val V V.isOpen) := R.induced
  obtain ⟨E, hE⟩ := _root_.Geo06.FormSupport.open_tangent hi hT
  let α := _root_.Specs.Geo06.FormSupport.extendByZeroValue (U := V) E ω.val
  let C := cotangentValue S
  let D := cotangentValue T
  have hsω := ((canonicalCalculusValue T).val.mem_forms k ω.val).mp ω.property
  have hregular (r : ℕ∞) := SmoothManifolds.ExteriorDerivativeResults.smooth_regular
    D k (formBundleValue T k) ω.val r hsω
  refine ⟨⟨α, ((canonicalCalculusValue S).val.mem_forms k α).mpr
    ((_root_.Geo06.DifferentialForms.smooth_iff_regular C k (formBundleValue S k) α).mpr
      (_root_.Geo06.FormSupport.extension_regular hi hT E hE C D ⊤ k ω.val (hregular ⊤) hc))⟩,
    ?_, ?_, ?_⟩
  · change sectionSupport α ⊆ W
    rw [show sectionSupport α = Subtype.val '' sectionSupport ω.val from
      (_root_.Geo06.FormSupport.extension_support E k ω.val hc).1]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  · apply Subtype.ext
    change (canonicalCalculusValue S).val.D k α = 0
    have hz : (canonicalCalculusValue T).val.D k ω.val = 0 := congrArg Subtype.val hω
    rw [show (canonicalCalculusValue S).val.D k α =
        _root_.Specs.Geo06.FormSupport.extendByZeroValue E
          ((canonicalCalculusValue T).val.D k ω.val) from
      _root_.Geo06.FormSupport.extension_derivative hi hT E hE C D k ω.val (hregular 1) hc, hz]
    funext x
    by_cases hx : x ∈ W <;> simp [_root_.Specs.Geo06.FormSupport.extendByZeroValue, V, hx]
  · apply Subtype.ext
    exact restrict_extension hi E hE ω.val


private theorem smooth_into_open {V : Set N} (hV : IsOpen V)
    (f : M → V) (hf : IsSmoothMap S T (fun x => (f x).val)) :
    IsSmoothMap S (frameDomainValue T V hV).manifold f := by
  let R := frameDomainValue T V hV
  have hA := S.smoothStructure.property.1
  have hB := (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤
    T.smoothStructure.val T.smoothStructure.property.1 V hV)
  change ManifoldSmooth S.smoothStructure.val R.manifold.smoothStructure.val f
  intro x
  apply smoothAt_of_subatlases hA.1 hB.1 hA R.manifold.smoothStructure.property.1 Subset.rfl
  · rw [R.induced]
    exact SmoothManifolds.subset_maximalExtension hB
  · exact SmoothManifolds.BundleTubularGlobalization.smoothAt_codRestrict hV (hf x)

end Forms

open private positive_lower_bound scale_smoothAt from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalTube
open private pair_smooth from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

section Tube

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem radius_continuous (g : RiemannianMetric S) : Continuous (radius g) :=
  (phaseNorm_continuous g).comp (continuous_iff_continuousAt.mpr
    fun w => ((tangentRealization S).smooth_to_original w).1)

private theorem phase_closed_disk_compact (g : RiemannianMetric S)
    (hc : IsCompact (univ : Set M)) {ε : ℝ}
    (h : OpenPartialHomeomorph (Phase S) (M × M))
    (hzero : ∀ p : M, h ⟨p, 0⟩ = (p, p) ∧ (p, p) ∈ h.target)
    (hs : h.source = {w | P202.MetricData.tangentNorm g w.1 w.2 < ε}) (hε : 0 < ε)
    (r : ℝ) (hr : 0 < r) :
    IsCompact {w : Phase S | P202.MetricData.tangentNorm g w.1 w.2 ≤ r} := by
  let : T2Space M := S.topologicalManifold.hausdorff
  let : CompactSpace M := ⟨hc⟩
  -- Pull a compact neighborhood of the diagonal back into phase space.
  let D : Set (M × M) := Set.range (fun x : M => (x, x))
  have hD : IsCompact D := isCompact_range (continuous_id.prodMk continuous_id)
  obtain ⟨V, hVo, hDV, hVt⟩ := hD.exists_isOpen_closure_subset
    (h.open_target.mem_nhdsSet.mpr (by rintro _ ⟨p, rfl⟩; exact (hzero p).2))
  let W : Set (Phase S) := h.source ∩ h ⁻¹' V
  have hWo : IsOpen W := h.isOpen_inter_preimage hVo
  have hz (p : M) : (⟨p, 0⟩ : Phase S) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [hs]
      simpa only [mem_ofPred_eq, P202.Geometry.SmoothMetrics.tangentNorm_zero] using hε
    · change h ⟨p, 0⟩ ∈ V
      rw [(hzero p).1]
      exact hDV ⟨p, rfl⟩
  -- A finite cover of the base gives one smaller closed disk in that neighborhood.
  choose δ O hδ hO hp hball using fun p => uniform_fiber_ball g p W hWo (hz p)
  obtain ⟨s, hcover⟩ := hc.elim_finite_subcover O hO (fun p _ => mem_iUnion.mpr ⟨p, hp p⟩)
  obtain ⟨d, hd, hdO⟩ := positive_lower_bound s δ hδ
  have hsmall : {w : Phase S | P202.MetricData.tangentNorm g w.1 w.2 ≤ d} ⊆ W := by
    rintro ⟨p, v⟩ hv
    obtain ⟨i, hi, hpi⟩ : ∃ i ∈ s, p ∈ O i := by
      simpa only [mem_iUnion, exists_prop] using hcover (mem_univ p)
    exact hball i p hpi v (hv.trans (hdO i hi))
  have hcV : IsCompact (closure V) := isClosed_closure.isCompact
  have hcK : IsCompact (h.symm '' closure V) :=
    hcV.image_of_continuousOn (h.symm.continuousOn.mono hVt)
  have hcsmall : IsCompact {w : Phase S | P202.MetricData.tangentNorm g w.1 w.2 ≤ d} :=
    hcK.of_isClosed_subset (isClosed_le (phaseNorm_continuous g) continuous_const)
      (fun w hw => ⟨h w, subset_closure (hsmall hw).2, h.left_inv (hsmall hw).1⟩)
  -- Dilation transports compactness of the smaller disk to radius r.
  have hscale : Continuous (Specs.Geo0702.Euler.DiagonalTube.scale (S := S) (r / d)) :=
    continuous_iff_continuousAt.mpr (fun w => (scale_smoothAt S (r / d, w)).1.comp
      (continuousAt_const.prodMk continuousAt_id))
  refine (hcsmall.image hscale).of_isClosed_subset
    (isClosed_le (phaseNorm_continuous g) continuous_const) ?_
  rintro ⟨p, v⟩ hv
  refine ⟨⟨p, (d / r) • v⟩, ?_, ?_⟩
  · change P202.MetricData.tangentNorm g p ((d / r) • v) ≤ d
    calc
      _ = |d / r| * P202.MetricData.tangentNorm g p v :=
        P202.Geometry.SmoothMetrics.tangentNorm_smul (g := g) (p := p) (d / r) v
      _ = d / r * P202.MetricData.tangentNorm g p v := by rw [abs_of_pos (div_pos hd hr)]
      _ ≤ d / r * r :=
        mul_le_mul_of_nonneg_left hv (div_nonneg hd.le hr.le)
      _ = d := div_mul_cancel₀ _ hr.ne'
  · change (⟨p, (r / d) • ((d / r) • v)⟩ : Phase S) = ⟨p, v⟩
    rw [smul_smul, show r / d * (d / r) = 1 by field_simp, one_smul]

private theorem transfer_on_tube (g : RiemannianMetric S) (hc : IsCompact (univ : Set M))
    (ε : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M))
    (P : SmoothManifold (n + n) .euclidean (M × M)) (htube : IsDiagonalTube g ε h P)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hrr : r₀ < r₁) (hr₁ : r₁ < ε)
    (θ : smoothFormValue (tangentBundle S).totalManifold n) (e : smoothFormValue S n)
    (hsupp : sectionSupport θ.val ⊆ {w | radius g w ≤ r₁})
    (hclosed : (exteriorDerivativeValue (tangentBundle S).totalManifold n).toFun θ = 0)
    (hnear : ∀ w, radius g w < r₀ → θ.val w =
      ((pullbackValue (S := (tangentBundle S).totalManifold) (T := S) TotalSpace.proj
        (tangentBundle S).projection_smooth n).toFun e).val w) :
    ∃ U : smoothFormValue P n, IsDiagonalTubeTransfer g ε h P θ e U := by
  have tubeData := htube
  obtain ⟨hε, hsource, _, _, _, hzero, hP, hforward, hinverse⟩ := tubeData
  let R := tangentRealization S
  let T := (tangentBundle S).totalManifold
  let A := endpointAtlas S
  let C := (tangentStructure S).productCoordinates
  have hA : IsContDiffAtlas ⊤ A :=
    SmoothManifolds.productAtlas_isContDiffAtlas C ⊤ _ _
      S.smoothStructure.property.1 S.smoothStructure.property.1
  have hAP : A ⊆ P.smoothStructure.val := by
    rw [hP]
    exact SmoothManifolds.subset_maximalExtension hA
  let W := frameDomainValue P h.target h.open_target
  let i : h.target → M × M := Subtype.val
  have hi : IsSmoothMap W.manifold P i := W.smooth_inclusion
  let inv : h.target → TotalSpace (Euclidean n) (TangentSpace S) :=
    fun z => ⟨(h.symm z.val).1, (h.symm z.val).2⟩
  have hinv : IsSmoothMap W.manifold T inv := by
    intro z
    have hz := smoothAt_of_subatlases hA.1 (phaseManifold S).smoothStructure.property.1.1
      P.smoothStructure.property.1 (phaseManifold S).smoothStructure.property.1
      hAP Subset.rfl (hinverse z.val z.property)
    exact SmoothManifolds.manifoldContDiffAt_comp (phaseManifold S).smoothStructure.property.1.1
      (SmoothManifolds.manifoldContDiffAt_comp P.smoothStructure.property.1.1 (hi z) hz)
      (R.smooth_from_original (h.symm z.val))
  let ω := (pullbackValue inv hinv n).toFun θ
  have hω : (exteriorDerivativeValue W.manifold n).toFun ω = 0 := pull_closed hinv n θ hclosed
  have hcω : IsCompact (sectionSupport ω.val) := by
    let K : Set (Phase S) := {w | P202.MetricData.tangentNorm g w.1 w.2 ≤ r₁}
    have hK : IsCompact K := phase_closed_disk_compact g hc h hzero hsource hε r₁
      (hr₀.trans hrr)
    have hKs : K ⊆ h.source := by
      rw [hsource]
      exact fun w hw => lt_of_le_of_lt hw hr₁
    let F : K → h.target := fun w => ⟨h w.val, h.map_source (hKs w.property)⟩
    have hF : Continuous F :=
      (h.continuousOn.mono hKs).domRestrict.codRestrict _
    have hs : sectionSupport ω.val ⊆ Set.range F := by
      intro z hz
      have hz' : inv z ∈ sectionSupport θ.val :=
        (_root_.Geo06.FormSupport.support_smooth_pullback W.manifold T inv hinv n θ.val) hz
      refine ⟨⟨h.symm z.val, hsupp hz'⟩, ?_⟩
      exact Subtype.ext (h.right_inv z.property)
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact (isCompact_range hF).of_isClosed_subset isClosed_closure hs
  obtain ⟨U, hU, hdU, hrestrict⟩ := extend_closed_form h.open_target ω hcω hω
  have hD : IsOpen {w | radius g w < ε} := isOpen_lt (radius_continuous g) continuous_const
  let D := frameDomainValue T _ hD
  let j : {w | radius g w < ε} → TotalSpace (Euclidean n) (TangentSpace S) := Subtype.val
  let f : {w | radius g w < ε} → M × M := tubeMap h ∘ j
  have hj : IsSmoothMap D.manifold T j := D.smooth_inclusion
  have hmem (w : {w | radius g w < ε}) : (⟨w.val.1, w.val.2⟩ : Phase S) ∈ h.source := by
    rw [hsource]
    exact w.property
  have hf : IsSmoothMap D.manifold P f := by
    intro w
    have hw := smoothAt_of_subatlases (phaseManifold S).smoothStructure.property.1.1 hA.1
      (phaseManifold S).smoothStructure.property.1 P.smoothStructure.property.1
      Subset.rfl hAP (hforward _ (hmem w))
    exact SmoothManifolds.manifoldContDiffAt_comp (phaseManifold S).smoothStructure.property.1.1
      (SmoothManifolds.manifoldContDiffAt_comp T.smoothStructure.property.1.1
        (hj w) (R.smooth_to_original w.val)) hw
  let f' : {w | radius g w < ε} → h.target := fun w => ⟨f w, h.map_source (hmem w)⟩
  have hf' : IsSmoothMap D.manifold W.manifold f' := smooth_into_open _ f' hf
  have hcomp : inv ∘ f' = j := by
    funext w
    change (⟨(h.symm (h ⟨w.val.1, w.val.2⟩)).1,
      (h.symm (h ⟨w.val.1, w.val.2⟩)).2⟩ : TotalSpace (Euclidean n) (TangentSpace S)) = w.val
    rw [h.left_inv (hmem w)]
  have hpull :
      (pullbackValue f hf n).toFun U = (pullbackValue j hj n).toFun θ :=
    pull_through (S := D.manifold) (T := W.manifold) (P := P) (D := T)
      (f := f') (i := i) (j := inv) (g := f) (v := j)
      hf' hi hinv hf hj rfl hcomp n U θ hrestrict
  have hid : IsSmoothMap S S id :=
    SmoothManifolds.manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  let Δ : M → M × M := fun x => (x, x)
  have hΔ : IsSmoothMap S P Δ := pair_smooth S S S C P hP id id hid hid
  let Δ' : M → h.target := fun x => ⟨Δ x, (hzero x).2⟩
  have hΔ' : IsSmoothMap S W.manifold Δ' := smooth_into_open _ Δ' hΔ
  let z := inv ∘ Δ'
  have hz : IsSmoothMap S T z := smooth_comp hΔ' hinv
  have hz0 (x : M) : z x = ⟨x, 0⟩ := by
    change inv ⟨(x, x), (hzero x).2⟩ = _
    have hs : (⟨x, 0⟩ : Phase S) ∈ h.source := by
      rw [hsource]
      simpa only [mem_ofPred_eq, P202.Geometry.SmoothMetrics.tangentNorm_zero] using hε
    have hl : h.symm (x, x) = ⟨x, 0⟩ := by rw [← (hzero x).1, h.left_inv hs]
    change (⟨(h.symm (x, x)).1, (h.symm (x, x)).2⟩ :
      TotalSpace (Euclidean n) (TangentSpace S)) = _
    rw [hl]
  let p : TotalSpace (Euclidean n) (TangentSpace S) → M := TotalSpace.proj
  have hp : IsSmoothMap T S p := (tangentBundle S).projection_smooth
  have hproj : p ∘ z = id := funext fun x => congrArg p (hz0 x)
  let α := (pullbackValue p hp n).toFun e
  have ha : (pullbackValue z hz n).toFun θ = (pullbackValue z hz n).toFun α := by
    apply Subtype.ext
    funext x
    have hx : radius g (z x) < r₀ := by
      rw [hz0]
      simpa only [radius, P202.Geometry.SmoothMetrics.tangentNorm_zero] using hr₀
    exact pull_eq_at hz n θ.val α.val x (hnear (z x) hx)
  have hΔU : (pullbackValue Δ hΔ n).toFun U = e := by
    calc
      _ = (pullbackValue z hz n).toFun θ :=
        pull_through (S := S) (T := W.manifold) (P := P) (D := T)
          (f := Δ') (i := i) (j := inv) (g := Δ) (v := z)
          hΔ' hi hinv hΔ hz rfl rfl n U θ hrestrict
      _ = (pullbackValue z hz n).toFun α := ha
      _ = (pullbackValue (p ∘ z) (smooth_comp hz hp) n).toFun e :=
        (pull_comp (S := S) (T := T) (P := S) hz hp n e).symm
      _ = (pullbackValue id hid n).toFun e :=
        pull_congr (S := S) (T := S) hproj (smooth_comp hz hp) hid n e
      _ = e := pull_id (S := S) hid n e
  refine ⟨U, htube, hU, hdU, ⟨hD, hf, hpull⟩, ⟨hΔ, hΔU⟩, ?_⟩
  intro x
  exact pair_smooth S S S C P hP (fun _ => x) id
    (fun y => ⟨continuousAt_const, fun a ha b hb hya hxb =>
      ⟨univ, isOpen_univ, mem_univ _, fun _ => (b x).val, contDiffOn_const,
        Eventually.of_forall (fun _ => rfl)⟩⟩) hid

end Tube

private theorem tube_exists {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (hc : Geo0702.IsClosedManifold S) :
    ∃ (ε : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M))
      (P : SmoothManifold (n+n) .euclidean (M × M)), IsDiagonalTube g ε h P := by
  obtain ⟨ε, h, hε, hs, hd, he, ht, hz, hf, hi, _⟩ :=
    @Geo0702.diagonalTube_exists.{u} n M _ S g hc
  obtain ⟨P, _, hP⟩ := SmoothManifolds.exists_product_smoothManifold S S
    (tangentStructure S).productCoordinates
  exact ⟨ε, h, P, hε, hs, hd, he, ht, hz, hP, hf, hi⟩

theorem diagonalTubeTransfer : diagonalTubeTransferType.{u} := by
  intro m M instM S _hm g hc
  have tubes := @tube_exists.{u} (2*m) M instM S g hc
  rcases tubes with ⟨ε, h, P, htube⟩
  refine ⟨ε, h, P, htube, ?_⟩
  dsimp only
  intro r₀ r₁ h₀ hrr h₁ θ e hsupp hclosed hnear
  exact @transfer_on_tube.{u} (2*m) M instM S g hc.1 ε h P htube r₀ r₁
    h₀ hrr h₁ θ e hsupp hclosed hnear

end Geo0702.Euler.DiagonalTubeTransfer
