import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProduct
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage
import Batteries.Tactic.OpenPrivate

namespace Geo06.CornerFiberProduct

open Set Filter
open scoped Topology ContDiff
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerProductData
open _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.CornerManifolds
open Specs.Geo06.CornerDepth (depth Stratum IsStratumChart inactivePositive)
open Specs.Geo06.CornerTransverseInverseImage
open Specs.Geo06.CornerFiberProduct
open _root_.SmoothManifolds.CornerProducts
open Geo06.CornerTransverseInverseImage (regular_orthant_level_coordinates)

open private chart_domain_open mem_chart_domain mem_active stratum_restriction_range
  slice_chart_of_zero_tail composed_chart_compatible embedded_subset_of_slices
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage

universe u v w t

private theorem one_le_smooth : (1 : ℕ∞) ≤ ⊤ := le_top

section Product

variable {m n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {C : ProductCoordinateFamily m n} {a : CornerChart m M} {b : CornerChart n N}

private theorem product_lineality (L : ProductLabels (C a.1 b.1)) (z : M × N)
    (v : Euclidean m × Euclidean n) :
    (C a.1 b.1).linearEquiv v ∈ modelLineality ((productChart C a b).2 z) ↔
      v.1 ∈ modelLineality (a.2 z.1) ∧ v.2 ∈ modelLineality (b.2 z.2) := by
  change (∀ i : Fin (m+n), i.val < a.1.val + b.1.val →
    ((productChart C a b).2 z).val i = 0 → (C a.1 b.1).linearEquiv v i = 0) ↔ _
  simp only [(product_chart C a b).2, L.coordinate]
  simp_rw [L.constrained]
  constructor
  · intro h
    refine ⟨fun i hi hz => ?_, fun i hi hz => ?_⟩
    · have h' := h (L.indexEquiv.symm (.inl i))
      rw [L.indexEquiv.apply_symm_apply] at h'
      exact h' hi hz
    · have h' := h (L.indexEquiv.symm (.inr i))
      rw [L.indexEquiv.apply_symm_apply] at h'
      exact h' hi hz
  · rintro ⟨hl, hr⟩ i
    cases hi : L.indexEquiv i with
    | inl j => exact hl j
    | inr j => exact hr j

private theorem product_depth (L : ProductLabels (C a.1 b.1)) (z : M × N) :
    modelDepth ((productChart C a b).2 z) =
      modelDepth (a.2 z.1) + modelDepth (b.2 z.2) := by
  simpa only [Fintype.card_sum, Fintype.card_coe, modelDepth] using
    Fintype.card_congr (activeSumEquiv C a b L z)

end Product

section Normal

variable {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {A : Set (CornerChart m M)} {B : Set (CornerChart n N)}
  {D : Set (ModelChart p .euclidean P)} {f : M → P} {g : N → P}

private theorem matching_lineality (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B)
    (hf : CornerOrdinaryContDiff ⊤ A D f) (hg : CornerOrdinaryContDiff ⊤ B D g)
    (h : StratumwiseMatching A B D f g)
    {z : fiberProduct f g} {a : CornerChart m M} (ha : a ∈ A) (hza : z.val.1 ∈ a.2.source)
    {b : CornerChart n N} (hb : b ∈ B) (hzb : z.val.2 ∈ b.2.source)
    {d : ModelChart p .euclidean P} (hd : d ∈ D) (hzd : f z.val.1 ∈ d.source) :
    Submodule.map (ordinaryChartDerivative a d f z.val.1).toLinearMap (modelLineality (a.2 z.val.1)) ⊔
      Submodule.map (ordinaryChartDerivative b d g z.val.2).toLinearMap (modelLineality (b.2 z.val.2)) = ⊤ := by
  let j := depth A z.val.1
  let k := depth B z.val.2
  let x : Stratum A j := ⟨z.val.1, rfl⟩
  let y : Stratum B k := ⟨z.val.2, rfl⟩
  obtain ⟨a', ha', hxa', _⟩ := Geo06.CornerTransverseInverseImage.stratum_tangent_image
    one_le_smooth hA (p := x) ha hza
  obtain ⟨b', hb', hyb', _⟩ := Geo06.CornerTransverseInverseImage.stratum_tangent_image
    one_le_smooth hB (p := y) hb hzb
  have hzg : g z.val.2 ∈ d.source := z.property ▸ hzd
  simpa only [stratum_restriction_range one_le_smooth hA hf ha' hxa' ha hza hd hzd,
    stratum_restriction_range one_le_smooth hB hg hb' hyb' hb hzb hd hzg] using
      h j k x y z.property a' ha' hxa' b' hb' hyb' d hd hzd

private noncomputable def localDifference (C : ProductCoordinateFamily m n) (a : CornerChart m M)
    (b : CornerChart n N) (d : ModelChart p .euclidean P) (z : M × N) :
    Euclidean (m+n) →L[ℝ] Euclidean p :=
  ((ordinaryChartDerivative a d f z.1).comp (ContinuousLinearMap.fst ℝ _ _) -
    (ordinaryChartDerivative b d g z.2).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (C a.1 b.1).linearEquiv.symm.toContinuousLinearMap

private theorem difference_surjective_on_lineality
    {C : ProductCoordinateFamily m n} {a : CornerChart m M} {b : CornerChart n N}
    (L : ProductLabels (C a.1 b.1)) {d : ModelChart p .euclidean P} {z : M × N}
    (h : Submodule.map (ordinaryChartDerivative a d f z.1).toLinearMap (modelLineality (a.2 z.1)) ⊔
      Submodule.map (ordinaryChartDerivative b d g z.2).toLinearMap (modelLineality (b.2 z.2)) = ⊤) :
    ∀ y : Euclidean p, ∃ v ∈ modelLineality ((productChart C a b).2 z),
      localDifference (f := f) (g := g) C a b d z v = y := by
  intro y
  have hy : y ∈ _ ⊔ _ := h.symm ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule ℝ (Euclidean p)))
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
  refine ⟨(C a.1 b.1).linearEquiv (u, -v),
    (product_lineality L z (u, -v)).mpr ⟨hu, Submodule.neg_mem _ hv⟩, ?_⟩
  simp [localDifference, sub_neg_eq_add]

private theorem local_difference_extension
    (hf : CornerOrdinaryContDiff ⊤ A D f) (hg : CornerOrdinaryContDiff ⊤ B D g)
    (C : ProductCoordinateFamily m n) {a : CornerChart m M} (ha : a ∈ A)
    {b : CornerChart n N} (hb : b ∈ B)
    {d : ModelChart p .euclidean P} (hd : d ∈ D)
    {z : fiberProduct f g} (hza : z.val.1 ∈ a.2.source) (hzb : z.val.2 ∈ b.2.source)
    (hzd : f z.val.1 ∈ d.source) :
    let e := productChart C a b
    ∃ (U : Set (Orthant (m+n) e.1)) (W : Set (Euclidean (m+n)))
      (F : Euclidean (m+n) → Euclidean p),
      IsOpen U ∧ IsOpen W ∧ e.2 z.val ∈ U ∧ (e.2 z.val).val ∈ W ∧
      U ⊆ e.2.target ∧ ContDiffOn ℝ (⊤ : ℕ∞) F W ∧
      (∀ y ∈ U, e.2.symm y ∈ fiberProduct f g ↔ F y.val = 0) ∧
      fderiv ℝ F (e.2 z.val).val = localDifference (f := f) (g := g) C a b d z.val := by
  let e := productChart C a b
  let L := (C a.1 b.1).linearEquiv
  let x := e.2 z.val
  have hzg : g z.val.2 ∈ d.source := z.property ▸ hzd
  have hxa := mem_chart_domain a hza hzd
  have hxb := mem_chart_domain b hzb hzg
  obtain ⟨V₁, hV₁, hx₁, F₁, hF₁, hEq₁⟩ := hf.2 a ha d hd ⟨a.2 z.val.1, hxa⟩
  obtain ⟨V₂, hV₂, hx₂, F₂, hF₂, hEq₂⟩ := hg.2 b hb d hd ⟨b.2 z.val.2, hxb⟩
  let W := (fun v => (L.symm v).1) ⁻¹' V₁ ∩ (fun v => (L.symm v).2) ⁻¹' V₂
  let s := cornerDomain e (d.source ×ˢ d.source) (fun z : M × N => (f z.1, g z.2))
  let U := s ∩ Subtype.val ⁻¹' W
  let F (y : Euclidean (m+n)) := F₁ (L.symm y).1 - F₂ (L.symm y).2
  have hW : IsOpen W := (hV₁.preimage L.symm.continuous.fst).inter
    (hV₂.preimage L.symm.continuous.snd)
  have hs : IsOpen s := chart_domain_open e (d.open_source.prod d.open_source)
    ((hf.1.comp continuous_fst).prodMk (hg.1.comp continuous_snd))
  have hsource : z.val ∈ e.2.source := by rw [(product_chart C a b).1]; exact ⟨hza, hzb⟩
  have hLx : L.symm x.val = ((a.2 z.val.1).val, (b.2 z.val.2).val) := by
    change L.symm ((e.2 z.val).val) = _
    rw [(product_chart C a b).2, L.symm_apply_apply]
  have hxW : x.val ∈ W := by
    change (L.symm x.val).1 ∈ V₁ ∧ (L.symm x.val).2 ∈ V₂
    rw [hLx]
    exact ⟨hx₁, hx₂⟩
  have hF₁d := (hF₁.contDiffAt (hV₁.mem_nhds hx₁)).differentiableAt (by simp)
  have hF₂d := (hF₂.contDiffAt (hV₂.mem_nhds hx₂)).differentiableAt (by simp)
  have hD₁ : ordinaryChartDerivative a d f z.val.1 = fderiv ℝ F₁ (a.2 z.val.1).val :=
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv (chart_domain_open _ d.open_source hf.1)
      hxa hV₁ hx₁ hF₁d (fun y hy hyV => hEq₁ ⟨y, hy⟩ hyV)
  have hD₂ : ordinaryChartDerivative b d g z.val.2 = fderiv ℝ F₂ (b.2 z.val.2).val :=
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv (chart_domain_open _ d.open_source hg.1)
      hxb hV₂ hx₂ hF₂d (fun y hy hyV => hEq₂ ⟨y, hy⟩ hyV)
  refine ⟨U, W, F, hs.inter (hW.preimage continuous_subtype_val), hW,
    ⟨mem_chart_domain e hsource ⟨hzd, hzg⟩, hxW⟩, hxW,
    fun _ hy => hy.1.1,
    (hF₁.comp L.symm.contDiff.fst.contDiffOn (fun _ hy => hy.1)).sub
      (hF₂.comp L.symm.contDiff.snd.contDiffOn (fun _ hy => hy.2)), ?_, ?_⟩
  · intro y hy
    let q := e.2.symm y
    have hq : q ∈ a.2.source ×ˢ b.2.source := by
      rw [← (product_chart C a b).1]
      exact e.2.map_target hy.1.1
    have hq₁ : f q.1 ∈ d.source := hy.1.2.1
    have hq₂ : g q.2 ∈ d.source := hy.1.2.2
    have hLy := productChart_inverse C a b y hy.1.1
    have hyW : (L.symm y.val).1 ∈ V₁ ∧ (L.symm y.val).2 ∈ V₂ := hy.2
    rw [hLy] at hyW
    have h₁ := hEq₁ ⟨a.2 q.1, mem_chart_domain a hq.1 hq₁⟩ hyW.1
    have h₂ := hEq₂ ⟨b.2 q.2, mem_chart_domain b hq.2 hq₂⟩ hyW.2
    change F₁ (a.2 q.1).val = (d (f (a.2.symm (a.2 q.1)))).val at h₁
    change F₂ (b.2 q.2).val = (d (g (b.2.symm (b.2 q.2)))).val at h₂
    rw [a.2.left_inv hq.1] at h₁
    rw [b.2.left_inv hq.2] at h₂
    change f q.1 = g q.2 ↔ F₁ (L.symm y.val).1 - F₂ (L.symm y.val).2 = 0
    rw [hLy, h₁, h₂, sub_eq_zero]
    exact ⟨fun h => congrArg (fun a => (d a).val) h,
      fun h => d.injOn hq₁ hq₂ (Subtype.ext h)⟩
  · have h₁ := (coordinate_tangent_sum C a b).2.1 x.val |>.1
    have h₂ := (coordinate_tangent_sum C a b).2.1 x.val |>.2
    have hF₁' : HasFDerivAt F₁ (ordinaryChartDerivative a d f z.val.1) (L.symm x.val).1 := by
      rw [hLx, hD₁]
      exact hF₁d.hasFDerivAt
    have hF₂' : HasFDerivAt F₂ (ordinaryChartDerivative b d g z.val.2) (L.symm x.val).2 := by
      rw [hLx, hD₂]
      exact hF₂d.hasFDerivAt
    refine ((hF₁'.comp x.val h₁).sub (hF₂'.comp x.val h₂)).fderiv.trans ?_
    ext v i
    rfl

private theorem exists_fiber_slice
    (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B) (hD : IsAtlas D)
    (hf : CornerOrdinaryContDiff ⊤ A D f) (hg : CornerOrdinaryContDiff ⊤ B D g)
    (htrans : StratumwiseMatching A B D f g) (C : ProductCoordinateFamily m n)
    (hC : ∀ k l, Nonempty (ProductLabels (C k l))) (z : fiberProduct f g) :
    ∃ (a : CornerChart (m+n) (M × N)) (b : CornerChart (m+n-p) (fiberProduct f g)),
      z ∈ b.2.source ∧
      a ∈ maximalExtensionAt ⊤ (productAtlas C A B) ∧
      IsCornerSlice (fiberProduct f g) a b ∧
      p + depth A z.val.1 + depth B z.val.2 ≤ m+n := by
  obtain ⟨a, ha, hza⟩ := hA.1 z.val.1
  obtain ⟨b, hb, hzb⟩ := hB.1 z.val.2
  obtain ⟨d, hd, hzd⟩ := hD (f z.val.1)
  let e := productChart C a b
  have hze : z.val ∈ e.2.source := by rw [(product_chart C a b).1]; exact ⟨hza, hzb⟩
  obtain ⟨L⟩ := hC a.1 b.1
  obtain ⟨U, W, F, hU, hW, hxU, hxW, hUt, hF, hzero, hDF⟩ :=
    local_difference_extension hf hg C ha hb hd hza hzb hzd
  have hsurj := difference_surjective_on_lineality L
    (matching_lineality hA hB hf hg htrans ha hza hb hzb hd hzd)
  obtain ⟨l, labels, hl, H, hxH, hHU, _, hH, hHinv, hform⟩ :=
    regular_orthant_level_coordinates one_le_smooth hU hxU hW hxW F hF (hDF ▸ hsurj)
  let a' : CornerChart (m+n) (M × N) := ⟨l, e.2.trans H⟩
  have ha' : a' ∈ maximalExtensionAt ⊤ (productAtlas C A B) :=
    composed_chart_compatible (product_atlas C A B hA hB)
      ⟨a, ha, b, hb, rfl⟩ H hH hHinv
  have hs (q : M × N) (hq : q ∈ a'.2.source) :
      q ∈ fiberProduct f g ↔ ∀ i : Fin (m+n), m+n-p ≤ i.val → (a'.2 q).val i = 0 := by
    have ht := hzero (e.2 q) (hHU hq.2)
    rw [e.2.left_inv hq.1] at ht
    exact ht.trans (hform _ hq.2).2.symm
  obtain ⟨b', hb', hpair⟩ := slice_chart_of_zero_tail a' (Nat.sub_le _ _) hl hs z ⟨hze, hxH⟩
  have hdim : p ≤ m+n := by
    have h := LinearMap.finrank_le_finrank_of_surjective
      (f := (localDifference (f := f) (g := g) C a b d z.val).toLinearMap)
      (fun y => let ⟨v, _, hv⟩ := hsurj y; ⟨v, hv⟩)
    simpa [Euclidean, Module.finrank_pi_fintype] using h
  have hlabels : l.val = modelDepth (e.2 z.val) := by
    simpa [modelDepth] using Fintype.card_congr labels
  rw [product_depth L, ← Geo06.CornerDepth.depth_eq_chart one_le_smooth hA ha hza,
    ← Geo06.CornerDepth.depth_eq_chart one_le_smooth hB hb hzb] at hlabels
  exact ⟨a', b', hb', ha', hpair, by omega⟩

end Normal

open private extend_comp extend_mono contDiff_keepLeading keepLeading
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage
open private coordinate_of_cover from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary

private theorem corner_comp
    {n m k : ℕ} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set (CornerChart n X)} {B : Set (CornerChart m Y)} {D : Set (CornerChart k Z)}
    (hB : IsCornerAtlas ⊤ B) {f : X → Y} {g : Y → Z}
    (hf : CornerMapContDiffIn ⊤ A B f) (hg : CornerMapContDiffIn ⊤ B D g) :
    CornerMapContDiffIn ⊤ A D (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun a ha d hd x => ?_⟩
  obtain ⟨b, hb, hxb⟩ := hB.1 (f (a.2.symm x.val))
  let s := cornerDomain a b.2.source f
  let t := cornerDomain a d.2.source (g ∘ f)
  let F (y : Orthant n a.1) := b.2 (f (a.2.symm y))
  let G (y : Orthant m b.1) := (d.2 (g (b.2.symm y))).val
  have hs : IsOpen s := chart_domain_open a b.2.open_source hf.1
  have hmaps : MapsTo F (s ∩ t) (cornerDomain b d.2.source g) :=
    fun _ hy => mem_chart_domain b hy.1.2 hy.2.2
  have hF : OrthantContDiffOn ⊤ s (fun y => (F y.val).val) := hf.2 a ha b hb
  have hF' : OrthantMapContDiffOn ⊤ (s ∩ t) (fun y => F y.val) :=
    extend_mono (f := fun y => (F y).val) (g := fun y => (F y).val)
      inter_subset_left (fun _ _ => rfl) hF
  have hG : OrthantContDiffOn ⊤ (cornerDomain b d.2.source g) (fun y => G y.val) :=
    hg.2 b hb d hd
  obtain ⟨U, hU, hxU, H, hH, hHeq⟩ := extend_comp hmaps hF' hG
    ⟨x.val, ⟨x.property.1, hxb⟩, x.property⟩
  obtain ⟨V, hV, hVs⟩ := isOpen_induced_iff.mp hs
  have hxV : x.val.val ∈ V := (Set.ext_iff.mp hVs x.val).mpr ⟨x.property.1, hxb⟩
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, H, hH.mono inter_subset_left, ?_⟩
  intro y hy
  have hys : y.val ∈ s := (Set.ext_iff.mp hVs y.val).mp hy.2
  have h := hHeq ⟨y.val, hys, y.property⟩ hy.1
  change H y.val.val = (d.2 (g (b.2.symm (b.2 (f (a.2.symm y.val)))))).val at h
  rwa [b.2.left_inv hys.2] at h

section SmoothProduct

variable {m n r : ℕ} {M : Type u} {N : Type v} {X : Type t}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {A : Set (CornerChart m M)} {B : Set (CornerChart n N)} {K : Set (CornerChart r X)}

private theorem product_projections_smooth (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B)
    (C : ProductCoordinateFamily m n) :
    CornerMapContDiffIn ⊤ (cornerMaximalExtension (productAtlas C A B)) A Prod.fst ∧
    CornerMapContDiffIn ⊤ (cornerMaximalExtension (productAtlas C A B)) B Prod.snd := by
  have hP := product_atlas C A B hA hB
  refine ⟨⟨continuous_fst, ?_⟩, ⟨continuous_snd, ?_⟩⟩
  · intro c hc d hd
    apply coordinate_of_cover hP.1 c hc d Prod.fst
    rintro e ⟨a, ha, b, hb, rfl⟩
    exact generating_fst_smooth C a b d (hA.2 a ha d hd)
  · intro c hc d hd
    apply coordinate_of_cover hP.1 c hc d Prod.snd
    rintro e ⟨a, ha, b, hb, rfl⟩
    exact generating_snd_smooth C a b d (hB.2 b hb d hd)

private theorem pair_smooth (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B)
    (C : ProductCoordinateFamily m n) {f : X → M} {g : X → N}
    (hf : CornerMapContDiffIn ⊤ K A f) (hg : CornerMapContDiffIn ⊤ K B g) :
    CornerMapContDiffIn ⊤ K (cornerMaximalExtension (productAtlas C A B))
      (fun x => (f x, g x)) := by
  refine ⟨hf.1.prodMk hg.1, fun a ha c hc => ?_⟩
  apply coordinateSmooth_target_of_cover (product_atlas C A B hA hB).1 a c hc _
    (hf.1.prodMk hg.1)
  rintro d ⟨b, hb, e, he, rfl⟩ x
  have hx (y : cornerDomain a (productChart C b e).2.source (fun x => (f x,g x))) :
      y.val ∈ cornerDomain a b.2.source f ∧ y.val ∈ cornerDomain a e.2.source g := by
    have h := (Set.ext_iff.mp (product_chart C b e).1 _).mp y.property.2
    exact ⟨⟨y.property.1, h.1⟩, ⟨y.property.1, h.2⟩⟩
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := hf.2 a ha b hb ⟨x.val, (hx x).1⟩
  obtain ⟨V, hV, hxV, G, hG, hGeq⟩ := hg.2 a ha e he ⟨x.val, (hx x).2⟩
  let L := (C b.1 e.1).linearEquiv
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun z => L (F z, G z),
    L.contDiff.comp_contDiffOn ((hF.mono inter_subset_left).prodMk
      (hG.mono inter_subset_right)), ?_⟩
  intro y hy
  change L (F y.val.val, G y.val.val) = _
  have h₁ := hFeq ⟨y.val, (hx y).1⟩ hy.1
  have h₂ := hGeq ⟨y.val, (hx y).2⟩ hy.2
  change F y.val.val = _ at h₁
  change G y.val.val = _ at h₂
  rw [h₁, h₂]
  exact ((product_chart C b e).2 (f (a.2.symm y.val), g (a.2.symm y.val))).symm

end SmoothProduct

private theorem smooth_into_slice
    {m n r : ℕ} {M : Type u} {X : Type t}
    [TopologicalSpace M] [TopologicalSpace X]
    {A : Set (CornerChart m M)} {K : Set (CornerChart r X)} {Z : Set M}
    (E : EmbeddedCornerSubset ⊤ A Z n) {f : X → Z}
    (hf : CornerMapContDiffIn ⊤ K A (Subtype.val ∘ f))
    (hA : IsCornerAtlas ⊤ A) :
    CornerMapContDiffIn ⊤ K E.manifold.atlas f := by
  have hfC : Continuous f := continuous_induced_rng.mpr hf.1
  let B := {b ∈ E.manifold.atlas | ∃ a ∈ maximalExtensionAt ⊤ A, IsCornerSlice Z a b}
  have hB : ∀ z : Z, ∃ b ∈ B, z ∈ b.2.source := by
    intro z
    obtain ⟨a, b, hb, hz, ha, h⟩ := E.slices z
    exact ⟨b, ⟨hb, a, ha, h⟩, hz⟩
  refine ⟨hfC, fun c hc d hd => coordinateSmooth_target_of_cover hB c d
    (fun b hb => E.manifold.maximal.1.2 d hd b hb.1) f hfC ?_⟩
  rintro b ⟨_, a, ha, hslice⟩ x
  obtain ⟨hle, _, hsource, _, hcoord⟩ := hslice
  have hs : cornerDomain c a.2.source (Subtype.val ∘ f) = cornerDomain c b.2.source f := by
    ext y
    simp only [cornerDomain, hsource, mem_ofPred_eq, mem_preimage, Function.comp_apply]
  have hFa : OrthantMapContDiffOn ⊤ (cornerDomain c a.2.source (Subtype.val ∘ f))
      (fun z => a.2 ((Subtype.val ∘ f) (c.2.symm z.val))) :=
    coordinateSmooth_target_of_cover hA.1 c a ha _ hf.1 (hf.2 c hc)
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := hFa ⟨x.val, hs.symm ▸ x.property⟩
  refine ⟨U, hU, hxU, fun y => keepLeading hle (F y),
    (contDiff_keepLeading hle ((⊤ : ℕ∞) : ℕ∞ω)).comp_contDiffOn hF, ?_⟩
  intro y hy
  change keepLeading hle (F y.val.val) = _
  have hy' := hFeq ⟨y.val, hs.symm ▸ y.property⟩ hy
  change F y.val.val = (a.2 (f (c.2.symm y.val)).val).val at hy'
  rw [hy']
  exact (funext (hcoord _ y.property.2)).symm

open private isOpen_positive active_subset center_positive from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerDepth
open private symm_transition compatible_symm from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerManifolds

private theorem depth_le_near
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A : Set (CornerChart n M)} (hA : IsCornerAtlas ⊤ A) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, depth A y ≤ depth A x := by
  obtain ⟨a, ha, hx⟩ := hA.1 x
  let V : Set (Orthant n a.1) := {y | inactivePositive (a.2 x) y}
  have hV : IsOpen V := (isOpen_positive a.1 (activeCoordinates (a.2 x))).preimage
    continuous_subtype_val
  refine ⟨a.2.source ∩ a.2 ⁻¹' V, a.2.isOpen_inter_preimage hV,
    ⟨hx, center_positive _⟩, fun y hy => ?_⟩
  rw [Geo06.CornerDepth.depth_eq_chart one_le_smooth hA ha hx,
    Geo06.CornerDepth.depth_eq_chart one_le_smooth hA ha hy.1]
  exact Finset.card_le_card (active_subset hy.2)

private theorem precomposed_chart_compatible
    {d : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (H : OpenPartialHomeomorph X Y) {a b : CornerChart d Y}
    (h : CornerCompatibleAt ⊤ a b) :
    CornerCompatibleAt ⊤ (⟨a.1, H.trans a.2⟩ : CornerChart d X) ⟨b.1, H.trans b.2⟩ := by
  have forwards {a b : CornerChart d Y} (hab : CornerCompatibleAt ⊤ a b) :
      let e := (H.trans a.2).symm.trans (H.trans b.2)
      OrthantMapContDiffOn ⊤ e.source (fun z => e z.val) := by
    let e := (H.trans a.2).symm.trans (H.trans b.2)
    let e' := a.2.symm.trans b.2
    have he (z : Orthant d a.1) (hz : z ∈ e.source) :
        z ∈ e'.source ∧ e z = e' z := by
      have hz₁ : z ∈ a.2.target := hz.1.1
      have hz₂ : a.2.symm z ∈ H.target := hz.1.2
      have hEq := H.right_inv hz₂
      have hz₃ : H (H.symm (a.2.symm z)) ∈ b.2.source := hz.2.2
      rw [hEq] at hz₃
      refine ⟨⟨hz₁, hz₃⟩, ?_⟩
      change b.2 (H (H.symm (a.2.symm z))) = b.2 (a.2.symm z)
      rw [hEq]
    apply extend_mono (fun z hz => (he z hz).1)
      (fun z hz => congrArg Subtype.val (he z hz).2)
    exact hab.1
  refine ⟨forwards h, ?_⟩
  rw [← symm_transition]
  exact forwards (compatible_symm h)

private theorem induced_piece_atlas {m n q : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] {f : M → P} {g : N → P}
    {A : Set (CornerChart m M)} {B : Set (CornerChart n N)}
    (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B)
    (E : CornerManifoldAt ⊤ q (fiberProduct f g))
    (hdepth : ∀ z : fiberProduct f g, depth E.atlas z = depth A z.val.1 + depth B z.val.2)
    (j k : ℕ) : HasInducedPieceAtlas A B E.atlas j k := by
  let W := piece (f := f) (g := g) A B j k
  let i (z : W) : Stratum E.atlas (j+k) :=
    ⟨z.val, by rw [hdepth, z.property.1, z.property.2]⟩
  have hi : Topology.IsEmbedding i :=
    (Topology.IsEmbedding.of_comp_iff (f := i) Topology.IsEmbedding.subtypeVal).mp
      Topology.IsEmbedding.subtypeVal
  have hOpen : IsOpen (range i) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, rfl⟩
    obtain ⟨U, hU, hzU, hdepthU⟩ := depth_le_near hA z.val.val.1
    obtain ⟨V, hV, hzV, hdepthV⟩ := depth_le_near hB z.val.val.2
    let F (x : Stratum E.atlas (j+k)) := x.val.val
    have hF : Continuous F := continuous_subtype_val.comp continuous_subtype_val
    have hN : F ⁻¹' (U ×ˢ V) ∈ 𝓝 (i z) :=
      ((hU.prod hV).preimage hF).mem_nhds ⟨hzU, hzV⟩
    refine mem_of_superset hN (fun y hy => ?_)
    have h₁ := hdepthU y.val.val.1 hy.1
    have h₂ := hdepthV y.val.val.2 hy.2
    have hsum := (hdepth y.val).symm.trans y.property
    rw [z.property.1] at h₁
    rw [z.property.2] at h₂
    have hy' : y.val ∈ W := ⟨by omega, by omega⟩
    exact ⟨⟨y.val, hy'⟩, Subtype.ext rfl⟩
  have hI : Topology.IsOpenEmbedding i := ⟨hi, hOpen⟩
  refine ⟨i, fun _ => rfl, hI, ?_⟩
  let := E.hausdorff
  let := E.secondCountable
  by_cases h : Nonempty W
  · let := h
    let H := hI.toOpenPartialHomeomorph i
    let d := q - (j + k)
    let pull (b : CornerChart d (Stratum E.atlas (j+k))) : CornerChart d W :=
      ⟨b.1, H.trans b.2⟩
    have hsrc (b : CornerChart d (Stratum E.atlas (j+k))) :
        (pull b).2.source = i ⁻¹' b.2.source := by
      simp [pull, H]
    let C := {b | IsStratumChart E.atlas (j+k) b}
    have hC : IsCornerAtlas ⊤ C :=
      Geo06.CornerDepth.isCornerAtlas_stratum one_le_smooth E.maximal.1 _
    let C' := pull '' C
    have hC' : IsCornerAtlas ⊤ C' := by
      constructor
      · intro z
        obtain ⟨b, hb, hz⟩ := hC.1 (i z)
        refine ⟨pull b, mem_image_of_mem _ hb, ?_⟩
        rwa [hsrc]
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact precomposed_chart_compatible H (hC.2 a ha b hb)
    have hmax := (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hC').1
    refine ⟨⟨inferInstance, inferInstance, _, hmax⟩, C', hC', rfl, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨hb.1, b, hb, hsrc b, fun _ _ => rfl⟩
  · let C : Set (CornerChart (q-(j+k)) W) := ∅
    have hC : IsCornerAtlas ⊤ C := ⟨fun z => (h ⟨z⟩).elim, fun _ e => e.elim⟩
    have hmax := (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hC).1
    exact ⟨⟨inferInstance, inferInstance, _, hmax⟩, C, hC, rfl, fun _ e => e.elim⟩

open private ordinary_derivative_change_target ordinary_derivative_comp corner_derivative_change
  coordinate_derivative_comp all_slice_inclusion_injective derivative_zero_on_preimage
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage
open _root_.SmoothManifolds.FiniteRegularity (fiber_coordinates_change)

private theorem corner_tangent_map
    {n m : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (CornerChart n X)} {B : Set (CornerChart m Y)}
    (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B)
    {f : X → Y} (hf : CornerMapContDiffIn ⊤ A B f) (x : X) :
    ∃ L : tangentFiber A x →ₗ[ℝ] tangentFiber B (f x),
      ∀ (a : CornerChartAt A x) (b : CornerChartAt B (f x)) (v : tangentFiber A x),
        (L v).val b = cornerChartDerivative a.val b.val f x (v.val a) := by
  obtain ⟨⟨a⟩, hA₀⟩ := Geo06.CornerManifolds.tangentFiber_coordinates one_le_smooth hA x
  obtain ⟨⟨b⟩, hB₀⟩ := Geo06.CornerManifolds.tangentFiber_coordinates one_le_smooth hB (f x)
  obtain ⟨E, hE, _⟩ := hA₀ a
  obtain ⟨F, _, hFs⟩ := hB₀ b
  let J := cornerChartDerivative a.val b.val f x
  refine ⟨F.symm.toLinearMap.comp (J.toLinearMap.comp E.toLinearMap), fun a' b' v => ?_⟩
  have h := corner_derivative_change one_le_smooth hA hB hf a' a b' b
  rw [h]
  change (F.symm (J (E v))).val b' = transitionDerivative b.val b'.val (f x)
    (J (transitionDerivative a'.val a.val x (v.val a')))
  rw [hFs, hE, v.property a' a]

private theorem ordinary_tangent_map
    {n m : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (CornerChart n X)} {B : Set (ModelChart m .euclidean Y)}
    (hA : IsCornerAtlas ⊤ A) (hB : IsContDiffAtlas ⊤ B)
    {f : X → Y} (hf : CornerOrdinaryContDiff ⊤ A B f) (x : X)
    {y : Y} (hy : f x = y) (G : FiberModel B y) :
    letI := G.group
    letI := G.module
    ∃ L : tangentFiber A x →ₗ[ℝ] CoordinateTangent B y,
      ∀ (a : CornerChartAt A x) (b : ModelChart m .euclidean Y) (hb : b ∈ B)
        (hby : y ∈ b.source) (v : tangentFiber A x),
        G.coordinates b hb hby (L v) = ordinaryChartDerivative a.val b f x (v.val a) := by
  subst y
  let := G.group
  let := G.module
  obtain ⟨⟨a⟩, hA₀⟩ := Geo06.CornerManifolds.tangentFiber_coordinates one_le_smooth hA x
  obtain ⟨E, hE, _⟩ := hA₀ a
  obtain ⟨b, hb, hby⟩ := hB.1 (f x)
  let F := G.coordinates b hb hby
  let J := ordinaryChartDerivative a.val b f x
  let L := F.symm.toLinearMap.comp (J.toLinearMap.comp E.toLinearMap)
  refine ⟨L, fun a' b' hb' hby' v => ?_⟩
  have hSource := ordinary_derivative_comp one_le_smooth a'.val a.val b (g := id) (f := f)
    continuous_id hf.1 (hA.2 _ a'.property.1 _ a.property.1).1
    (hf.2 _ a.property.1 _ hb) a'.property.2 a.property.2 hby
  change ordinaryChartDerivative a'.val b f x =
    J.comp (transitionDerivative a'.val a.val x) at hSource
  have hTarget := ordinary_derivative_change_target one_le_smooth hf hB
    a'.property.1 a'.property.2 hb hb' hby hby'
  have hBase : F (L v) = J (v.val a) := by
    change F (F.symm (J (E v))) = _
    rw [F.apply_symm_apply, hE]
  rw [fiber_coordinates_change _ one_le_smooth B (f x) G b b' hb hb' hby hby',
    hBase, hTarget, hSource]
  change chartDerivative b b' id (f x) (J (v.val a)) =
    chartDerivative b b' id (f x) (J (transitionDerivative a'.val a.val x (v.val a')))
  rw [v.property a' a]

private theorem product_projection_derivatives
    {m n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (C : ProductCoordinateFamily m n) (a : CornerChart m M) (b : CornerChart n N)
    {z : M × N} (hza : z.1 ∈ a.2.source) (hzb : z.2 ∈ b.2.source) :
    let c := productChart C a b
    let L := (C a.1 b.1).linearEquiv.symm.toContinuousLinearMap
    cornerChartDerivative c a Prod.fst z = (ContinuousLinearMap.fst ℝ _ _).comp L ∧
    cornerChartDerivative c b Prod.snd z = (ContinuousLinearMap.snd ℝ _ _).comp L := by
  let c := productChart C a b
  have hzc : z ∈ c.2.source := by rw [(product_chart C a b).1]; exact ⟨hza, hzb⟩
  have h₁ := ((coordinate_tangent_sum C a b).2.1 (c.2 z).val).1
  have h₂ := ((coordinate_tangent_sum C a b).2.1 (c.2 z).val).2
  constructor
  · unfold cornerChartDerivative
    rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv
      (chart_domain_open c a.2.open_source continuous_fst) (mem_chart_domain c hzc hza)
      isOpen_univ (mem_univ _) h₁.differentiableAt (fun y hy _ => ?_), h₁.fderiv]
    exact congrArg Prod.fst (productChart_inverse C a b y hy.1)
  · unfold cornerChartDerivative
    rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv
      (chart_domain_open c b.2.open_source continuous_snd) (mem_chart_domain c hzc hzb)
      isOpen_univ (mem_univ _) h₂.differentiableAt (fun y hy _ => ?_), h₂.fderiv]
    exact congrArg Prod.snd (productChart_inverse C a b y hy.1)

section FullTangent

variable {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {A : Set (CornerChart m M)} {B : Set (CornerChart n N)}
  {D : Set (ModelChart p .euclidean P)} {f : M → P} {g : N → P}

private theorem fiber_tangent
    (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B) (hD : IsContDiffAtlas ⊤ D)
    (hf : CornerOrdinaryContDiff ⊤ A D f) (hg : CornerOrdinaryContDiff ⊤ B D g)
    (htrans : StratumwiseMatching A B D f g)
    (C : ProductCoordinateFamily m n) (hC : ∀ k l, Nonempty (ProductLabels (C k l)))
    (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C A B))
      (fiberProduct f g) (m+n-p))
    (hI : CornerMapContDiffIn ⊤ E.manifold.atlas
      (maximalExtensionAt ⊤ (cornerMaximalExtension (productAtlas C A B)))
      (Subtype.val : fiberProduct f g → M × N))
    (hp : CornerMapContDiffIn ⊤ E.manifold.atlas A (fun z => z.val.1))
    (hq : CornerMapContDiffIn ⊤ E.manifold.atlas B (fun z => z.val.2)) :
    HasFiberProductTangent A B D f g E.manifold.atlas := by
  intro z G
  let := G.group
  let := G.module
  let K := E.manifold.atlas
  let H := cornerMaximalExtension (productAtlas C A B)
  have hK := E.manifold.maximal.1
  have hH := Geo06.CornerManifolds.maximalExtensionAt_isMaximal (product_atlas C A B hA hB)
  obtain ⟨L, hL⟩ := ordinary_tangent_map hA hD hf z.val.1 rfl G
  have hz : f z.val.1 = g z.val.2 := z.property
  obtain ⟨R, hR⟩ := ordinary_tangent_map hB hD hg z.val.2 hz.symm G
  obtain ⟨I₁, h₁⟩ := corner_tangent_map hK hA hp z
  obtain ⟨I₂, h₂⟩ := corner_tangent_map hK hB hq z
  let I := I₁.prod I₂
  let F := L.comp (LinearMap.fst ℝ (tangentFiber A z.val.1) (tangentFiber B z.val.2)) -
    R.comp (LinearMap.snd ℝ (tangentFiber A z.val.1) (tangentFiber B z.val.2))
  refine ⟨L, R, I, hL, hR, h₁, h₂, ?_⟩
  obtain ⟨⟨a⟩, hA₀⟩ := Geo06.CornerManifolds.tangentFiber_coordinates one_le_smooth hA z.val.1
  obtain ⟨⟨b⟩, hB₀⟩ := Geo06.CornerManifolds.tangentFiber_coordinates one_le_smooth hB z.val.2
  obtain ⟨⟨e⟩, hE₀⟩ := Geo06.CornerManifolds.tangentFiber_coordinates one_le_smooth hK z
  obtain ⟨A₀, hAeq, _⟩ := hA₀ a
  obtain ⟨B₀, hBeq, _⟩ := hB₀ b
  obtain ⟨E₀, hEeq, _⟩ := hE₀ e
  obtain ⟨d, hd, hzd⟩ := hD.1 (f z.val.1)
  let G₀ := G.coordinates d hd hzd
  let c := productChart C a.val b.val
  have hc : c ∈ H := hH.2 ⟨a.val, a.property.1, b.val, b.property.1, rfl⟩
  have hzc : z.val ∈ c.2.source := by
    rw [(product_chart C a.val b.val).1]
    exact ⟨a.property.2, b.property.2⟩
  let S := cornerChartDerivative e.val c (Subtype.val : fiberProduct f g → M × N) z
  let C₀ := (C a.val.1 b.val.1).linearEquiv.symm
  have hS : Function.Injective S := all_slice_inclusion_injective one_le_smooth hH.1.1 E hI
    e.property.1 e.property.2 hc hzc
  have ⟨h₁p, h₂p⟩ := product_projections_smooth hA hB C
  have ⟨h₁c, h₂c⟩ := product_projection_derivatives C a.val b.val a.property.2 b.property.2
  have h₁comp := coordinate_derivative_comp one_le_smooth e.val c a.val.2.source
    a.val.2.open_source (fun y => (a.val.2 y).val)
    (g := (Subtype.val : fiberProduct f g → M × N)) (f := Prod.fst)
    continuous_subtype_val continuous_fst (E.inclusion.2 _ e.property.1 _ hc)
    (h₁p.2 _ hc _ a.property.1) e.property.2 hzc a.property.2
  have h₂comp := coordinate_derivative_comp one_le_smooth e.val c b.val.2.source
    b.val.2.open_source (fun y => (b.val.2 y).val)
    (g := (Subtype.val : fiberProduct f g → M × N)) (f := Prod.snd)
    continuous_subtype_val continuous_snd (E.inclusion.2 _ e.property.1 _ hc)
    (h₂p.2 _ hc _ b.property.1) e.property.2 hzc b.property.2
  change cornerChartDerivative e.val a.val (fun z : fiberProduct f g => z.val.1) z =
    (cornerChartDerivative c a.val Prod.fst z.val).comp S at h₁comp
  change cornerChartDerivative e.val b.val (fun z : fiberProduct f g => z.val.2) z =
    (cornerChartDerivative c b.val Prod.snd z.val).comp S at h₂comp
  rw [h₁c] at h₁comp
  rw [h₂c] at h₂comp
  have hcoord (v : tangentFiber K z) :
      (A₀ (I v).1, B₀ (I v).2) = C₀ (S (E₀ v)) := by
    apply Prod.ext
    · rw [hAeq, hEeq]
      change (I₁ v).val a = _
      rw [h₁ e a v, h₁comp]
      rfl
    · rw [hBeq, hEeq]
      change (I₂ v).val b = _
      rw [h₂ e b v, h₂comp]
      rfl
  have hinj : Function.Injective I := by
    intro v w heq
    apply E₀.injective (hS (C₀.injective ?_))
    rw [← hcoord v, ← hcoord w, heq]
  let J := localDifference (f := f) (g := g) C a.val b.val d z.val
  have hFcoord (v : tangentFiber A z.val.1 × tangentFiber B z.val.2) :
      G₀ (F v) = J (C₀.symm (A₀ v.1, B₀ v.2)) := by
    change G₀ (L v.1 - R v.2) = _
    rw [map_sub, hL a d hd hzd, hR b d hd hzd, hAeq, hBeq]
    simp [J, localDifference, C₀]
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨l⟩ := hC a.val.1 b.val.1
    obtain ⟨v, _, hv⟩ := difference_surjective_on_lineality l
      (matching_lineality hA hB hf hg htrans a.property.1 a.property.2
        b.property.1 b.property.2 hd hzd) (G₀ y)
    refine ⟨(A₀.symm (C₀ v).1, B₀.symm (C₀ v).2), G₀.injective ?_⟩
    simpa only [hFcoord, LinearEquiv.apply_symm_apply,
      Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] using hv
  obtain ⟨U, W, H', hU, hW, hxU, hxW, _, hH', hzero, hderiv⟩ :=
    local_difference_extension hf hg C a.property.1 b.property.1 hd a.property.2 b.property.2 hzd
  have hJ0 := derivative_zero_on_preimage one_le_smooth e.property.2 hzc
    (E.inclusion.2 _ e.property.1 _ hc) hU hxU
    ((hH'.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp))
    (fun y hy hz => (hzero y hy).mp hz)
  change (fderiv ℝ H' (c.2 z.val).val).comp S = 0 at hJ0
  rw [hderiv] at hJ0
  have hsub : LinearMap.range I ≤ LinearMap.ker F := by
    rintro _ ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply G₀.injective
    rw [hFcoord, hcoord, C₀.symm_apply_apply, map_zero]
    exact DFunLike.congr_fun hJ0 (E₀ v)
  have : Module.Finite ℝ (tangentFiber A z.val.1) := Module.Finite.of_injective A₀.toLinearMap A₀.injective
  have : Module.Finite ℝ (tangentFiber B z.val.2) := Module.Finite.of_injective B₀.toLinearMap B₀.injective
  have hn := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
    A₀.finrank_eq, B₀.finrank_eq, G₀.finrank_eq] at hn
  have hrange : Module.finrank ℝ (LinearMap.range I) = m+n-p := by
    rw [← (LinearEquiv.ofInjective I hinj).finrank_eq, E₀.finrank_eq]
    simp [Euclidean]
  have hdim : p + Module.finrank ℝ ↥(LinearMap.ker F) = m + n := by
    simpa [Euclidean] using hn
  refine ⟨hinj, ?_⟩
  change LinearMap.range I = LinearMap.ker F
  apply Submodule.eq_of_le_of_finrank_le hsub
  rw [hrange, ← hdim, Nat.add_sub_cancel_left]

end FullTangent

/-- The fiber product for stratumwise transverse maps to a boundaryless
manifold, obtained by straightening the local defining equation for the diagonal. -/
theorem fiber_product : fiber_productType.{u,v,w,t} := by
  intro m n p M N P _ _ _ _ _ S T D hD f g hf hg htrans C hC
  let := S.hausdorff
  let := S.secondCountable
  let := T.hausdorff
  let := T.secondCountable
  let A := S.atlas
  let B := T.atlas
  let H := cornerMaximalExtension (productAtlas C A B)
  have hA : IsCornerAtlas ⊤ A := S.maximal.1
  have hB : IsCornerAtlas ⊤ B := T.maximal.1
  have hGen := product_atlas C A B hA hB
  have hHmax : IsMaximalCornerAtlas ⊤ H :=
    (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hGen).1
  have hsub : productAtlas C A B ⊆ H :=
    (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hGen).2
  have hSlices := exists_fiber_slice hA hB hD.1 hf hg htrans C hC
  obtain ⟨E, hI, _, hDepth⟩ := embedded_subset_of_slices one_le_smooth hHmax.1 (by
    intro z
    obtain ⟨a, b, hz, ha, hb, _⟩ := hSlices z
    exact ⟨a, b, hz, (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hHmax.1).2 ha, hb⟩)
  have hdepth (z : fiberProduct f g) :
      depth E.manifold.atlas z = depth A z.val.1 + depth B z.val.2 := by
    obtain ⟨a, ha, hza⟩ := hA.1 z.val.1
    obtain ⟨b, hb, hzb⟩ := hB.1 z.val.2
    have hc : productChart C a b ∈ H := hsub ⟨a, ha, b, hb, rfl⟩
    have hzc : z.val ∈ (productChart C a b).2.source := by
      rw [(product_chart C a b).1]
      exact ⟨hza, hzb⟩
    obtain ⟨L⟩ := hC a.1 b.1
    rw [hDepth, Geo06.CornerDepth.depth_eq_chart one_le_smooth hHmax.1 hc hzc,
      product_depth L, Geo06.CornerDepth.depth_eq_chart one_le_smooth hA ha hza,
      Geo06.CornerDepth.depth_eq_chart one_le_smooth hB hb hzb]
  obtain ⟨hp, hq⟩ := product_projections_smooth hA hB C
  have hP := corner_comp hHmax.1 E.inclusion hp
  have hQ := corner_comp hHmax.1 E.inclusion hq
  refine ⟨E, fun z => (hSlices z).elim (fun a h => h.elim (fun b h => h.2.2.2)),
    hP, hQ, ?_, fiber_tangent hA hB hD hf hg htrans C hC E hI hP hQ,
    hdepth, induced_piece_atlas hA hB E.manifold hdepth⟩
  intro r X _ X' a b ha hb heq
  let h (x : X) : fiberProduct f g := ⟨(a x, b x), congrFun heq x⟩
  refine ⟨h, ⟨smooth_into_slice E (pair_smooth hA hB C ha hb) hHmax.1, fun _ => ⟨rfl,rfl⟩⟩, ?_⟩
  intro k hk
  funext x
  exact Subtype.ext (Prod.ext (hk.2 x).1 (hk.2 x).2)

end Geo06.CornerFiberProduct
