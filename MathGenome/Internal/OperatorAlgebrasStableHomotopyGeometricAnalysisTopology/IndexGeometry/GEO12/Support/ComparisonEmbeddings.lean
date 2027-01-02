import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LimitAtlas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ComparisonEmbeddings
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointed reference-slice comparison embeddings

We use chart interpolation as in Graham Smith, *An Arzela-Ascoli Theorem
for Immersed Submanifolds*, Appendix B, Proposition B.9
(https://arxiv.org/pdf/math/0510231). Here we work with all derivatives,
keep a locally finite subcover and apply the marked chart last. This
avoids the need for estimates on a joint logarithm in varying metrics.

First we prove the embedding criterion on compact closures. Then we prove
the local calculus, construct the maps, and pass to an exhaustion.
-/

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData Filter Set Metric
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.ComparisonEmbeddings
variable {n : ℕ} {Y : Type} [MetricSpace Y] {X : ℕ → Type} [∀ i, TopologicalSpace (X i)]
abbrev V (n : ℕ) := Euclidean n

theorem uniformOnCompact {A : Type} [TopologicalSpace A] {K : Set A}
    (hc : IsCompact K) {P : ℕ → A → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ i in atTop, ∀ y ∈ K, P i y := by
  have H : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝ˢ K, P z.1 z.2 :=
    hc.mem_prod_nhdsSet_of_forall h
  exact H.curry.mono fun _ hi => hi.self_of_nhdsSet

omit [∀ i, TopologicalSpace (X i)] in
theorem eventualInjOn {K : Set Y} (hc : IsCompact K) (e : ∀ i, Y → X i)
    (u : ∀ i, X i → Y)
    (near : ∀ y ∈ K, Tendsto (fun z : ℕ × Y => u z.1 (e z.1 z.2)) (atTop ×ˢ 𝓝 y) (𝓝 y))
    (loc : ∀ y ∈ K, ∃ W ∈ 𝓝 y, ∀ᶠ i in atTop, InjOn (e i) W) :
    ∀ᶠ i in atTop, InjOn (e i) K := by
  suffices H : ∀ᶠ i in atTop, ∀ z ∈ K ×ˢ K, e i z.1 = e i z.2 → z.1 = z.2 by
    exact H.mono fun _ hi x hx y hy => hi (x,y) ⟨hx,hy⟩
  apply uniformOnCompact (hc.prod hc)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rw [nhds_prod_eq]
  by_cases he : x = y
  · subst y
    obtain ⟨W,hW,hi⟩ := loc x hx
    filter_upwards [hi.prod_mk ((eventually_mem_set.mpr hW).prod_mk
      (eventually_mem_set.mpr hW))] with z hz
    exact hz.1 hz.2.1 hz.2.2
  obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation he
  have a := (near x hx).eventually (eventually_mem_set.mpr (hU.mem_nhds hu))
  have b := (near y hy).eventually (eventually_mem_set.mpr (hV.mem_nhds hv))
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp a
  obtain ⟨r,hr,s,hs,k⟩ := eventually_prod_iff.mp b
  filter_upwards [(hp.and hr).prod_mk (hq.prod_mk hs)] with z hz
  intro eq
  have hm : u z.1 (e z.1 z.2.1) ∈ U := h hz.1.1 hz.2.1
  change e z.1 z.2.1 = e z.1 z.2.2 at eq
  rw [eq] at hm
  exact (disjoint_left.mp hd hm (k hz.1.2 hz.2.2)).elim

theorem linearInj {A : V n →L[ℝ] V n}
    (h : ‖A - ContinuousLinearMap.id ℝ (V n)‖ < 1) : Function.Injective A := by
  intro x y he
  by_contra hn
  have a := (A - ContinuousLinearMap.id ℝ (V n)).le_opNorm (x-y)
  change ‖A (x-y) - (x-y)‖ ≤ _ at a
  rw [map_sub, he, sub_self, zero_sub, norm_neg] at a
  exact (not_lt.mpr a) (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hn) h)

theorem segmentInj {f : V n → V n} {W : Set (V n)} (hw : Convex ℝ W)
    (hf : ∀ x ∈ W, ContDiffAt ℝ ∞ f x ∧
      ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (V n)‖ ≤ 1/2) : InjOn f W := by
  intro x hx y hy he
  have H := hw.norm_image_sub_le_of_norm_fderiv_le'
    (fun x h => (hf x h).1.differentiableAt (by simp)) (fun x h => (hf x h).2) hx hy
  rw [he, sub_self, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at H
  by_contra hn
  exact (not_lt.mpr H) (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr (Ne.symm hn)) (by norm_num))

def chartCoord {Z : Type} [TopologicalSpace Z] (c : ModelChart n .euclidean Z) (y : Z) :=
  (c y).val

theorem chartNhds {Z : Type} [TopologicalSpace Z] (c : ModelChart n .euclidean Z)
    {y : Z} (hy : y ∈ c.source) : map (chartCoord c) (𝓝 y) = 𝓝 (chartCoord c y) := by
  have ho : IsOpen (modelSet n .euclidean) := by simp [modelSet]
  change map (Subtype.val ∘ c) _ = _
  rw [← map_map, c.map_nhds_eq hy, ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
  rfl

def Regular {Z : Type} [TopologicalSpace Z] (S : SmoothManifold n .euclidean Y)
    (T : SmoothManifold n .euclidean Z) (e : Y → Z) (y : Y) : Prop :=
  ∃ c ∈ S.smoothStructure.val, ∃ d ∈ T.smoothStructure.val,
    y ∈ c.source ∧ (∀ᶠ x in 𝓝 y, e x ∈ d.source) ∧
    ContDiffAt ℝ ∞ (coordMap c d e) (c y).val ∧
    Function.Injective (fderiv ℝ (coordMap c d e) (c y).val)

theorem Regular.map_eq {Z : Type} [TopologicalSpace Z] {S : SmoothManifold n .euclidean Y}
    {T : SmoothManifold n .euclidean Z} {e : Y → Z} {y : Y} (h : Regular S T e y) :
    map e (𝓝 y) = 𝓝 (e y) := by
  obtain ⟨c,_,d,_,hy,hd,hs,hi⟩ := h
  let z := coordMap c d e
  let inv := fun v : V n => d.symm ⟨v,by simp [modelSet]⟩
  have hsur : (fderiv ℝ z (c y).val).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)
  have hz : map z (𝓝 (chartCoord c y)) = 𝓝 (z (chartCoord c y)) :=
    (hs.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsur
  have he : e =ᶠ[𝓝 y] inv ∘ z ∘ chartCoord c := by
    filter_upwards [hd,c.open_source.mem_nhds hy] with x hx hxc
    change e x = d.symm (d (e (c.symm (c x))))
    rw [c.left_inv hxc,d.left_inv hx]
  have he' : z (chartCoord c y) = chartCoord d (e y) := by
    change chartCoord d (e (c.symm (c y))) = _
    rw [c.left_inv hy]
  rw [map_congr he, ← map_map, ← map_map, chartNhds c hy, hz, he',
    ← chartNhds d hd.self_of_nhds, map_map]
  have h' : inv ∘ chartCoord d =ᶠ[𝓝 (e y)] id := by
    filter_upwards [d.open_source.mem_nhds hd.self_of_nhds] with x hx
    exact d.left_inv hx
  rw [map_congr h',map_id]

theorem embedding_of_regular {Z : Type} [TopologicalSpace Z] {S : SmoothManifold n .euclidean Y}
    {T : SmoothManifold n .euclidean Z} {e : Y → Z} {U : Set Y}
    (ho : IsOpen U) (hin : InjOn e U) (hr : ∀ y ∈ U, Regular S T e y) :
    embedding S T U e := by
  let f : U → Z := e ∘ Subtype.val
  have he (x : U) : map f (𝓝 x) = 𝓝 (f x) := by
    rw [show f = e ∘ Subtype.val from rfl, ← map_map,
      ho.isOpenEmbedding_subtypeVal.map_nhds_eq, (hr x x.property).map_eq]
    rfl
  have hf : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (he x).le)
    (fun x y eq => Subtype.ext (hin x.property y.property eq))
    (IsOpenMap.of_nhds_le fun x => (he x).ge)
  refine ⟨?_,hf.toIsEmbedding,fun y hy => ?_⟩
  · simpa [f,range_comp] using hf.isOpen_range
  · obtain ⟨c,hc,d,hd,hx,hmem,hs,hi⟩ := hr y hy
    exact ⟨c,hc,d,hd,hx,hmem.self_of_nhds,hs,hi⟩

variable {S : SmoothManifold n .euclidean Y} {T : ∀ i, SmoothManifold n .euclidean (X i)}
    {e : ∀ i, Y → X i}

def ChartControl (S : SmoothManifold n .euclidean Y)
    (T : ∀ i, SmoothManifold n .euclidean (X i)) (e : ∀ i, Y → X i) (y : Y) : Prop :=
  ∃ c ∈ S.smoothStructure.val, ∃ d : ∀ i, ModelChart n .euclidean (X i),
    (∀ i, d i ∈ (T i).smoothStructure.val) ∧ y ∈ c.source ∧
    (∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 y, e z.1 z.2 ∈ (d z.1).source) ∧
    (∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 (c y).val,
      ContDiffAt ℝ ∞ (coordMap c (d z.1) (e z.1)) z.2) ∧
    Tendsto (fun z : ℕ × V n => fderiv ℝ (coordMap c (d z.1) (e z.1)) z.2)
      (atTop ×ˢ 𝓝 (c y).val) (𝓝 (ContinuousLinearMap.id ℝ (V n)))

theorem ChartControl.local_result {y : Y} (h : ChartControl S T e y) :
    ∃ W ∈ 𝓝 y, ∀ᶠ i in atTop, InjOn (e i) W ∧ ∀ x ∈ W, Regular S (T i) (e i) x := by
  obtain ⟨c,hc,d,hd,hy,hs,hsm,hj⟩ := h
  let f := fun i => coordMap c (d i) (e i)
  have H : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 (c y).val, ContDiffAt ℝ ∞ (f z.1) z.2 ∧
      ‖fderiv ℝ (f z.1) z.2 - ContinuousLinearMap.id ℝ (V n)‖ ≤ 1/2 := by
    filter_upwards [hsm,hj.eventually (ball_mem_nhds _ (show (0:ℝ)<1/2 by norm_num))]
      with z hz hb
    exact ⟨hz,le_of_lt (by simpa only [mem_ball,dist_eq_norm] using hb)⟩
  obtain ⟨I,hI,B,hB,hf⟩ := mem_prod_iff.mp H
  obtain ⟨J,hJ,D,hD,hm⟩ := mem_prod_iff.mp hs
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hB
  let W := (c.source ∩ interior D) ∩ chartCoord c ⁻¹' ball (c y).val r
  have hw : W ∈ 𝓝 y := inter_mem
    (inter_mem (c.open_source.mem_nhds hy) (interior_mem_nhds.mpr hD))
    ((show Tendsto (chartCoord c) (𝓝 y) (𝓝 (c y).val) from (chartNhds c hy).le)
      (ball_mem_nhds _ hr))
  refine ⟨W,hw,?_⟩
  filter_upwards [hI,hJ] with i hi hj'
  have hcoord (x) (hx : x ∈ W) : f i (chartCoord c x) = (d i (e i x)).val := by
    change (d i (e i (c.symm (c x)))).val = _
    rw [c.left_inv hx.1.1]
  have hin : InjOn (f i) (ball (c y).val r) := segmentInj (convex_ball _ _)
    fun x hx => hf (a := (i,x)) ⟨hi,hrB hx⟩
  constructor
  · intro x hx z hz eq
    apply c.injOn hx.1.1 hz.1.1
    apply Subtype.ext
    apply hin hx.2 hz.2
    rw [hcoord x hx,hcoord z hz,eq]
  · intro x hx
    have hh := hf (a := (i,chartCoord c x)) ⟨hi,hrB hx.2⟩
    refine ⟨c,hc,d i,hd i,hx.1.1,?_,hh.1,linearInj (hh.2.trans_lt (by norm_num))⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hx.1.2] with z hz
    exact hm (a := (i,z)) ⟨hj',hz⟩

theorem eventually_embedding {U : Set Y} (ho : IsOpen U) (hc : IsCompact (closure U))
    (u : ∀ i, X i → Y)
    (near : ∀ y ∈ closure U,
      Tendsto (fun z : ℕ × Y => u z.1 (e z.1 z.2)) (atTop ×ˢ 𝓝 y) (𝓝 y))
    (ctrl : ∀ y ∈ closure U, ChartControl S T e y) :
    ∀ᶠ i in atTop, embedding S (T i) U (e i) := by
  have hin := eventualInjOn hc e u near fun y hy => by
    obtain ⟨W,hW,h⟩ := (ctrl y hy).local_result
    exact ⟨W,hW,h.mono fun _ a => a.1⟩
  have hr : ∀ᶠ i in atTop, ∀ y ∈ closure U, Regular S (T i) (e i) y := by
    apply uniformOnCompact hc
    intro y hy
    obtain ⟨W,hW,h⟩ := (ctrl y hy).local_result
    filter_upwards [h.prod_mk (eventually_mem_set.mpr hW)] with z hz
    exact hz.1.2 _ hz.2
  filter_upwards [hin,hr] with i hi h
  exact embedding_of_regular ho (hi.mono subset_closure) fun x hx => h x (subset_closure hx)

section Jets
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev joint {A : Type} [TopologicalSpace A] (x : A) := (atTop : Filter ℕ) ×ˢ 𝓝 x

structure Base (x : E) (f : ℕ → E → F) (g : E → F) : Prop where
  smooth : ∀ᶠ z in joint x, ContDiffAt ℝ ∞ (f z.1) z.2
  limit : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y
  value : Tendsto (fun z : ℕ × E => f z.1 z.2) (joint x) (𝓝 (g x))

/-- At order zero we require smoothness near the test point and convergence
when the space variable and sequence index move together. Repeating this
for derivatives gives the local form of smooth convergence on compacts. -/
def Jets {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (x : E) (f : ℕ → E → F) (g : E → F) : Prop :=
  match k with
  | 0 => Base x f g
  | k+1 => Base x f g ∧ Jets k x (fun i => fderiv ℝ (f i)) (fderiv ℝ g)

variable {x : E} {f f' : ℕ → E → F} {g g' : E → F} {k : ℕ}

theorem Jets.base (h : Jets k x f g) : Base x f g := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem Jets.deriv (h : Jets (k+1) x f g) :
    Jets k x (fun i => fderiv ℝ (f i)) (fderiv ℝ g) := h.2

theorem Jets.lower (h : Jets (k+1) x f g) : Jets k x f g := by
  induction k generalizing F with
  | zero => exact h.base
  | succ k ih => exact ⟨h.base,ih h.deriv⟩

theorem Jets.congr (h : Jets k x f g)
    (he : ∀ᶠ z in joint x, f z.1 z.2 = f' z.1 z.2)
    (hl : g =ᶠ[𝓝 x] g') : Jets k x f' g' := by
  induction k generalizing F with
  | zero | succ m ih =>
    have he' : ∀ᶠ z in joint x, f z.1 =ᶠ[𝓝 z.2] f' z.1 := by
      obtain ⟨I,hI,W,hW,H⟩ := mem_prod_iff.mp he
      filter_upwards [(eventually_mem_set.mpr hI).prod_mk (eventually_mem_set.mpr
        (interior_mem_nhds.mpr hW))] with z hz
      filter_upwards [mem_interior_iff_mem_nhds.mp hz.2] with y hy
      exact H (a := (z.1,y)) ⟨hz.1,hy⟩
    have hl' : ∀ᶠ y in 𝓝 x, g =ᶠ[𝓝 y] g' := eventually_eventually_nhds.mpr hl
    have b : Base x f' g' := by
      refine ⟨?_,?_,?_⟩
      · filter_upwards [h.base.smooth,he'] with z hs hz
        exact hs.congr_of_eventuallyEq hz.symm
      · filter_upwards [h.base.limit,hl'] with y hs hy
        exact hs.congr_of_eventuallyEq hy.symm
      · rw [← hl.self_of_nhds]
        exact h.base.value.congr' he
    first | exact b | exact ⟨b,ih h.deriv (he'.mono fun _ a => a.fderiv_eq) (hl'.mono fun _ a => a.fderiv_eq)⟩

theorem Jets.add (h : Jets k x f g) (h' : Jets k x f' g') :
    Jets k x (fun i y => f i y + f' i y) (fun y => g y + g' y) := by
  have b : Base x (fun i y => f i y + f' i y) (fun y => g y + g' y) :=
    ⟨(h.base.smooth.and h'.base.smooth).mono fun _ a => a.1.add a.2,
     (h.base.limit.and h'.base.limit).mono fun _ a => a.1.add a.2,
     h.base.value.add h'.base.value⟩
  induction k generalizing F with
  | zero => exact b
  | succ k ih =>
    refine ⟨b,?_⟩
    have a := ih h.deriv h'.deriv
    apply Jets.congr (a ⟨(h.deriv.base.smooth.and h'.deriv.base.smooth).mono fun _ t => t.1.add t.2,
      (h.deriv.base.limit.and h'.deriv.base.limit).mono fun _ t => t.1.add t.2,
      h.deriv.base.value.add h'.deriv.base.value⟩)
    · filter_upwards [h.base.smooth,h'.base.smooth] with z p q
      exact (fderiv_fun_add (p.differentiableAt (by simp)) (q.differentiableAt (by simp))).symm
    · filter_upwards [h.base.limit,h'.base.limit] with y p q
      exact (fderiv_fun_add (p.differentiableAt (by simp)) (q.differentiableAt (by simp))).symm

theorem Base.bilinear {p : ℕ → E → G} {q : E → G}
    (h : Base x f g) (a : Base x p q) (B : F →L[ℝ] G →L[ℝ] H) :
    Base x (fun i y => B (f i y) (p i y)) (fun y => B (g y) (q y)) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h.smooth,a.smooth] with z hf hp
    exact (B.contDiff.contDiffAt.comp _ hf).clm_apply hp
  · filter_upwards [h.limit,a.limit] with z hf hp
    exact (B.contDiff.contDiffAt.comp _ hf).clm_apply hp
  · exact (B.isBoundedBilinearMap.continuous.tendsto _).comp (h.value.prodMk_nhds a.value)

theorem Jets.bilinear {p : ℕ → E → G} {q : E → G}
    (h : Jets k x f g) (a : Jets k x p q) (B : F →L[ℝ] G →L[ℝ] H) :
    Jets k x (fun i y => B (f i y) (p i y)) (fun y => B (g y) (q y)) := by
  induction k generalizing F G H with
  | zero => exact h.base.bilinear a.base B
  | succ k ih =>
    refine ⟨h.base.bilinear a.base B,?_⟩
    apply Jets.congr ((ih h.lower a.deriv (B.precompR E)).add
      (ih h.deriv a.lower (B.precompL E)))
    · filter_upwards [h.base.smooth,a.base.smooth] with z u v
      exact (B.fderiv_of_bilinear (u.differentiableAt (by simp)) (v.differentiableAt (by simp))).symm
    · filter_upwards [h.base.limit,a.base.limit] with y u v
      exact (B.fderiv_of_bilinear (u.differentiableAt (by simp)) (v.differentiableAt (by simp))).symm

theorem Base.comp {p : ℕ → F → G} {q : F → G}
    (a : Base (g x) p q) (h : Base x f g) :
    Base x (fun i => p i ∘ f i) (q ∘ g) := by
  have ht := tendsto_fst.prodMk h.value
  refine ⟨?_,?_,a.value.comp ht⟩
  · filter_upwards [h.smooth,ht.eventually a.smooth] with z u v
    exact v.comp _ u
  · filter_upwards [h.limit,h.limit.self_of_nhds.continuousAt.eventually a.limit] with y u v
    exact v.comp _ u

theorem Jets.comp {p : ℕ → F → G} {q : F → G}
    (a : Jets k (g x) p q) (h : Jets k x f g) :
    Jets k x (fun i => p i ∘ f i) (q ∘ g) := by
  induction k generalizing G with
  | zero => exact a.base.comp h.base
  | succ k ih =>
    refine ⟨a.base.comp h.base,?_⟩
    apply Jets.congr ((ih a.deriv h.lower).bilinear h.deriv (ContinuousLinearMap.compL ℝ E F G))
    · filter_upwards [h.base.smooth,(tendsto_fst.prodMk h.base.value).eventually a.base.smooth]
        with z u v
      exact (fderiv_comp _ (v.differentiableAt (by simp)) (u.differentiableAt (by simp))).symm
    · filter_upwards [h.base.limit,h.base.limit.self_of_nhds.continuousAt.eventually a.base.limit]
        with y u v
      exact (fderiv_comp _ (v.differentiableAt (by simp)) (u.differentiableAt (by simp))).symm

theorem Jets.fixed (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) :
    Jets k x (fun _ => g) g := by
  induction k generalizing F with
  | zero => exact ⟨h.prod_inr _,h,h.self_of_nhds.continuousAt.tendsto.comp tendsto_snd⟩
  | succ k ih =>
    exact ⟨⟨h.prod_inr _,h,h.self_of_nhds.continuousAt.tendsto.comp tendsto_snd⟩,
      ih (h.mono fun _ a => a.fderiv_right (by simp))⟩

theorem Jets.iterated (h : Jets k x f g) :
    Tendsto (fun z : ℕ × E => iteratedFDeriv ℝ k (f z.1) z.2) (joint x)
      (𝓝 (iteratedFDeriv ℝ k g x)) := by
  induction k generalizing F with
  | zero =>
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp h.base.value ε he] with z hz
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map] using hz
  | succ k ih =>
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (ih h.deriv) ε he] with z hz
    simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.dist_map] using hz

theorem jets_of_iterated (h : Base x f g)
    (a : ∀ m : ℕ, Tendsto (fun z : ℕ × E => iteratedFDeriv ℝ m (f z.1) z.2)
      (joint x) (𝓝 (iteratedFDeriv ℝ m g x))) : Jets k x f g := by
  induction k generalizing F with
  | zero => exact h
  | succ k ih =>
    have hd (m : ℕ) : Tendsto
        (fun z : ℕ × E => iteratedFDeriv ℝ m (fderiv ℝ (f z.1)) z.2)
        (joint x) (𝓝 (iteratedFDeriv ℝ m (fderiv ℝ g) x)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [Metric.tendsto_nhds.mp (a (m+1)) ε he] with z hz
      simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.dist_map] using hz
    refine ⟨h,ih ⟨h.smooth.mono fun _ b => b.fderiv_right (by simp),
      h.limit.mono fun _ b => b.fderiv_right (by simp),?_⟩ hd⟩
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (hd 0) ε he] with z hz
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map] using hz


open LimitAtlas
variable {D : Set (V n)} {a : V n} {p : ℕ → V n → F} {q : V n → F}

theorem jets_of_smooth (ho : IsOpen D) (ha : a ∈ D) (h : smoothOnCompacts D p q) :
    Jets k a p q := by
  obtain ⟨A,hA,haA,hAD⟩ := exists_compact_between isCompact_singleton ho
    (singleton_subset_iff.mpr ha)
  have hN := mem_interior_iff_mem_nhds.mp (haA (mem_singleton a))
  have hs : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ q x := by
    filter_upwards [ho.mem_nhds ha] with x hx
    exact h.1.contDiffAt (ho.mem_nhds hx)
  have ht (m : ℕ) : Tendsto (fun z : ℕ × V n => iteratedFDeriv ℝ m (p z.1) z.2)
      (joint a) (𝓝 (iteratedFDeriv ℝ m q a)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hc := hs.self_of_nhds.continuousAt_iteratedFDeriv (k := m) (by simp)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp ((h.2 A hA hAD).2 m) _
      (half_pos he)).prod_mk ((eventually_mem_set.mpr hN).and
        (Metric.tendsto_nhds.mp hc.tendsto _ (half_pos he)))] with z hz
    exact lt_of_le_of_lt (dist_triangle _ (iteratedFDeriv ℝ m q z.2) _)
      ((add_lt_add (by rw [dist_comm]; exact hz.1 z.2 hz.2.1) hz.2.2).trans_eq (add_halves _))
  refine jets_of_iterated ⟨?_,hs,?_⟩ ht
  · filter_upwards [((h.2 A hA hAD).1).prod_mk (eventually_mem_set.mpr hN)] with z hz
    exact hz.1 z.2 hz.2
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (ht 0) ε he] with z hz
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map] using hz

theorem smooth_of_jets (h : ∀ x ∈ D, ∀ m, Jets m x p q) : smoothOnCompacts D p q := by
  refine ⟨fun x hx => (h x hx 0).base.limit.self_of_nhds.contDiffWithinAt,?_⟩
  intro A hc hs
  refine ⟨uniformOnCompact hc fun x hx => (h x (hs hx) 0).base.smooth,fun m =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  apply uniformOnCompact hc
  intro x hx
  have H := h x (hs hx) m
  have ht := (H.base.limit.self_of_nhds.continuousAt_iteratedFDeriv
    (k := m) (by simp)).tendsto.comp (tendsto_snd (f := atTop (α := ℕ)))
  have hd := ht.dist H.iterated
  rw [dist_self] at hd
  exact hd.eventually (gt_mem_nhds he)

theorem Jets.sum {ι : Type} (s : Finset ι) {u : ι → ℕ → E → F} {v : ι → E → F}
    (h : ∀ j, Jets k x (u j) (v j)) :
    Jets k x (fun i y => ∑ j ∈ s, u j i y) (fun y => ∑ j ∈ s, v j y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Jets.fixed (.of_forall fun _ => contDiffAt_const)
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

theorem Jets.mul {f f' : ℕ → E → ℝ} {g g' : E → ℝ}
    (h : Jets k x f g) (b : Jets k x f' g') :
    Jets k x (fun i y => f i y * f' i y) (fun y => g y * g' y) :=
  h.bilinear b (ContinuousLinearMap.mul ℝ ℝ)

theorem Jets.linear (h : Jets k x f g) (L : F →L[ℝ] G) :
    Jets k x (fun i y => L (f i y)) (fun y => L (g y)) :=
  (Jets.fixed (g := L) (.of_forall fun _ => L.contDiff.contDiffAt)).comp h

theorem Jets.jac {z : ℕ → V n → V n} (h : Jets (k+1) a z id) (r u : Fin n) :
    Jets k a (fun i x => fderiv ℝ (z i) x (Pi.single r 1) u)
      (fun _ => (Pi.single r (1:ℝ) : V n) u) := by
  have b := (h.deriv.linear (ContinuousLinearMap.apply ℝ (V n) (Pi.single r 1))).linear
    (ContinuousLinearMap.proj u)
  apply b.congr (.of_forall fun _ => rfl)
  filter_upwards with y
  simp

open NormalBounds MetricLimit
theorem jets_pulled {ρ : ℝ} {K : ℕ → ℝ} {s : ℕ → Slice n ρ K}
    {d : ∀ i, ModelChart n .euclidean (s i).X}
    {hd : ∀ i, d i ∈ (s i).S.smoothStructure.val}
    {M : V n → Matrix (Fin n) (Fin n) ℝ} {z : ℕ → V n → V n}
    (h : Jets (k+1) a z id)
    (hm : ∀ r t, Jets k a (fun i x => coefficients (s i).g (d i) (hd i) x r t)
      (fun x => M x r t)) (r t : Fin n) :
    Jets k a (fun i => pulled (s i).g (d i) (hd i) (z i) r t) (fun x => M x r t) := by
  have H := Jets.sum Finset.univ fun u => Jets.sum Finset.univ fun v =>
    (h.jac r u).mul ((h.jac t v).mul ((hm u v).comp h.lower))
  apply H.congr (.of_forall fun _ => rfl)
  filter_upwards with y
  simp [Pi.single_apply]

end Jets

open LimitAtlas MetricLimit
section Glue
variable {Z : ℕ → Type} [∀ i, MetricSpace (Z i)] {o : ∀ i, Z i} {p : Y}
  {u : ∀ i, Z i → Y} {a L : ℝ}

structure Cover (F : ℕ → Series (n := n) o p u a L) : Prop where
  ha : 0 < a
  hL : 0 < L
  dense : DenseRange fun j => (F j).q
  approx : Maps Z o p u
  transitions : ∀ j k, smoothOnCompacts (overlap a (F j).h (F k).q)
      (fun i => changeOfChart a ((F j).f i) ((F k).f i))
      (changeOfChart a (F j).h (F k).h)

variable {F : ℕ → Series (n := n) o p u a L} (C : Cover F) {b : ∀ i, Y → Z i}
  {y : Y} {j l : ℕ}

def encode (A : Series (n := n) o p u a L) := Function.invFunOn A.h (disk n a)

/-- On a neighborhood of the limiting coordinate, the comparison is represented
eventually by coordinate functions whose jets converge to those of the identity. -/
def InChart (A : Series (n := n) o p u a L) (b : ∀ i, Y → Z i) (y : Y) : Prop :=
  ∃ z : ℕ → V n → V n, (∀ k, Jets k (encode A y) z id) ∧
    ∀ᶠ w in joint (encode A y), b w.1 (A.h w.2) = A.f w.1 (z w.1 w.2)

def Good (F : ℕ → Series (n := n) o p u a L) (b : ∀ i, Y → Z i) (y : Y) :=
  ∀ j, y ∈ ball (F j).q a → InChart (F j) b y

theorem disk_open : IsOpen (disk n a) := isOpen_lt (by unfold radial; fun_prop) continuous_const

theorem Jets.into {x : V n} {z : ℕ → V n → V n} (h : Jets 0 x z id) (hx : x ∈ disk n a) :
    ∀ᶠ w in joint x, z w.1 w.2 ∈ disk n a :=
  h.base.value.eventually (disk_open.mem_nhds hx)

theorem encode_eq (A : Series (n := n) o p u a L) {x} (hx : x ∈ disk n a) :
    encode A (A.h x) = x := by
  exact (inner_inj A.limit).leftInvOn_invFunOn hx

include C in
theorem Cover.h_cont {x} (hx : x ∈ disk n a) : ContinuousAt (F j).h x := by
  have h : LipschitzOnWith ⟨L,C.hL.le⟩ (F j).h (disk n a) :=
    LipschitzOnWith.of_dist_le_mul fun v hv w hw =>
      ((F j).limit.2.2.1 v w (le_of_lt hv) (le_of_lt hw)).2
  exact h.continuousOn.continuousAt (disk_open.mem_nhds hx)

include C in
theorem Cover.enc_cont (hy : y ∈ ball (F j).q a) : ContinuousAt (encode (F j)) y :=
  (chartNhds (localChart C.hL (F j).limit) hy).le

include C in
theorem Cover.transfer (hy : y ∈ ball (F j).q a) (h : InChart (F j) b y) :
    Good F b y := by
  intro l hl
  obtain ⟨z,hz,he⟩ := h
  let A := F j
  let B := F l
  let r := changeOfChart a B.h A.h
  let t := changeOfChart a A.h B.h
  let s := fun i => changeOfChart a (A.f i) (B.f i)
  let x := encode B y
  have hx : x ∈ overlap a B.h A.q := ⟨(inverse_spec B.limit hl).1,by
    change B.h x ∈ ball A.q a
    rw [show B.h x = y from (inverse_spec B.limit hl).2]
    exact hy⟩
  have er : r x = encode A y := congrArg (encode A) (inverse_spec B.limit hl).2
  have hr : ∀ᶠ v in 𝓝 x, v ∈ overlap a B.h A.q :=
    (open_overlap C.hL B.limit).mem_nhds hx
  have ht : encode A y ∈ overlap a A.h B.q := ⟨(inverse_spec A.limit hy).1,by
    change A.h (encode A y) ∈ ball B.q a
    rw [show A.h (encode A y) = y from (inverse_spec A.limit hy).2]
    exact hl⟩
  have jr (k) : Jets k x (fun _ => r) r := Jets.fixed (hr.mono fun _ hv =>
    (C.transitions l j).1.contDiffAt ((open_overlap C.hL B.limit).mem_nhds hv))
  have js (k) : Jets k (id (r x)) s t := by
    rw [id,er]
    exact jets_of_smooth (open_overlap C.hL A.limit) ht (C.transitions j l)
  have jz (k) : Jets k (r x) z id := er.symm ▸ hz k
  refine ⟨fun i => s i ∘ z i ∘ r,fun k => ?_,?_⟩
  · apply ((js k).comp (g := id ∘ r) (x := x) ((jz k).comp (jr k))).congr (.of_forall fun _ => rfl)
    filter_upwards [hr] with v hv
    change encode B (A.h (r v)) = v
    rw [show A.h (r v) = B.h v from (change_spec A.limit hv).2]
    exact encode_eq B hv.1
  · obtain ⟨K,hK,hin,hsub⟩ := exists_compact_between isCompact_singleton
      (open_overlap C.hL A.limit) (singleton_subset_iff.mpr ht)
    have hK' : K ∈ 𝓝 (id (r x)) := by
      rw [id,er]
      exact mem_interior_iff_mem_nhds.mp (hin (mem_singleton _))
    have he' : ∀ᶠ w in joint (r x), b w.1 (A.h w.2) = A.f w.1 (z w.1 w.2) := by
      rw [er]; exact he
    have ht' := ((jz 0).comp (jr 0)).base.value
    filter_upwards [(tendsto_fst.prodMk (jr 0).base.value).eventually he',
      ht'.eventually (eventually_mem_set.mpr hK'),
      (A.eventualOverlap B C.ha C.hL C.approx hK hsub).prod_mk hr] with w hw hw' hw''
    change b w.1 (A.h (r w.2)) = _ at hw
    rw [show A.h (r w.2) = B.h w.2 from (change_spec A.limit hw''.2).2] at hw
    exact hw.trans (change_spec (B.inner w.1) (hw''.1 hw')).2.symm

def weight (a : ℝ) (v : V n) :=
  Real.smoothTransition (((∑ i, v i ^ 2) - (a/3)^2) / ((a/2)^2 - (a/3)^2))

theorem smooth_weight : ContDiff ℝ ∞ (weight (n := n) a) := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

theorem core_weight (ha : 0 < a) {v : V n} (h : radial v < a/3) : weight a v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · rw [← radial_sq]
    have hh : 0 ≤ radial v := Real.sqrt_nonneg _
    nlinarith
  · nlinarith

theorem outer_weight (ha : 0 < a) {v : V n} (h : a/2 ≤ radial v) : weight a v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith : 0 < (a/2)^2 - (a/3)^2), ← radial_sq]
  nlinarith

def blend (A : Series (n := n) o p u a L) (b : ∀ i, Y → Z i) (i : ℕ) (v : V n) :=
  (1 - weight a v) • v + weight a v • Function.invFunOn (A.f i) (disk n a) (b i (A.h v))

open Classical in
def extendChart (A : Series (n := n) o p u a L) (b : ∀ i, Y → Z i) (i : ℕ) (x : Y) :=
  if dist x A.q ≤ a/2 then A.f i (blend A b i (encode A x)) else b i x

theorem blend_jets (A : Series (n := n) o p u a L) (h : InChart A b y)
    (hy : y ∈ ball A.q a) (k : ℕ) : Jets k (encode A y) (blend A b) id := by
  obtain ⟨z,hz,he⟩ := h
  have hw : Jets k (encode A y) (fun _ => weight a) (weight a) :=
    Jets.fixed (.of_forall fun _ => smooth_weight.contDiffAt)
  have hw' : Jets k (encode A y) (fun _ v => 1 - weight a v) (fun v => 1 - weight a v) :=
    Jets.fixed (.of_forall fun _ => contDiffAt_const.sub smooth_weight.contDiffAt)
  have hI : Jets k (encode A y) (fun _ => id) id := Jets.fixed (.of_forall fun _ => contDiffAt_id)
  apply ((hw'.bilinear hI (ContinuousLinearMap.lsmul ℝ ℝ)).add
    (hw.bilinear (hz k) (ContinuousLinearMap.lsmul ℝ ℝ))).congr
  · filter_upwards [he,(hz 0).into (inverse_spec A.limit hy).1] with w h1 h2
    unfold blend
    rw [h1,(inner_inj (A.inner w.1)).leftInvOn_invFunOn h2]
    rfl
  · filter_upwards with v
    change (1 - weight a v) • v + weight a v • v = v
    rw [← add_smul,sub_add_cancel,one_smul]

theorem radial_dist (A : Series (n := n) o p u a L) (hy : y ∈ ball A.q a) :
    radial (encode A y) = dist y A.q := by
  obtain ⟨h,e⟩ := inverse_spec A.limit hy
  exact (A.limit.2.1 _ h.le).symm.trans (congrArg (fun z => dist z A.q) e)

include C in
theorem Cover.extend (j : ℕ) (h : Good F b y ∨ y ∈ ball (F j).q (a/3)) :
    Good F (extendChart (F j) b) y := by
  let A := F j
  have ha := C.ha
  by_cases hy : y ∈ ball A.q a
  · apply C.transfer (j := j) hy
    have hx : encode A y ∈ disk n a := (inverse_spec A.limit hy).1
    have hd := (disk_open (a := a)).mem_nhds hx
    rcases h with h|h
    · have H := h j hy
      obtain ⟨z,hz,he⟩ := H
      refine ⟨blend A b,blend_jets A ⟨z,hz,he⟩ hy,?_⟩
      filter_upwards [he,(hz 0).into hx,(eventually_mem_set.mpr hd).prod_inr
        (atTop : Filter ℕ)] with w h1 h2 h3
      change extendChart A b w.1 (A.h w.2) = _
      unfold extendChart
      rw [encode_eq A h3]
      split
      · rfl
      · rename_i hn
        rw [A.limit.2.1 _ (le_of_lt h3)] at hn
        change b w.1 (A.h w.2) = A.f w.1 (z w.1 w.2) at h1
        unfold blend
        rw [outer_weight ha (le_of_not_ge hn),h1,(inner_inj (A.inner w.1)).leftInvOn_invFunOn h2]
        simp
        rfl
    · have hh : encode A y ∈ disk n (a/3) := by
        change radial _ < _
        rw [radial_dist A hy]
        exact h
      refine ⟨fun _ => id,fun _ => Jets.fixed (.of_forall fun _ => contDiffAt_id),?_⟩
      filter_upwards [((eventually_mem_set.mpr hd).and
        (eventually_mem_set.mpr (disk_open.mem_nhds hh))).prod_inr (atTop : Filter ℕ)] with w hw
      have hs : radial w.2 < a/3 := hw.2
      have ht : dist (A.h w.2) A.q ≤ a/2 := by rw [A.limit.2.1 _ (le_of_lt hw.1)]; linarith
      change extendChart A b w.1 (A.h w.2) = A.f w.1 w.2
      simp [extendChart,ht,encode_eq A hw.1,blend,core_weight ha hs]
  · have hfar : a ≤ dist y A.q := le_of_not_gt hy
    have H := h.resolve_right (by change ¬ dist y A.q < a/3; linarith)
    intro l hl
    obtain ⟨z,hz,he⟩ := H l hl
    have ht := (C.h_cont (j := l) (x := encode (F l) y) (inverse_spec (F l).limit hl).1).tendsto
    rw [show (F l).h (encode (F l) y) = y from (inverse_spec (F l).limit hl).2] at ht
    have hf := (ht.dist tendsto_const_nhds).eventually
      (lt_mem_nhds (show a/2 < dist y A.q by linarith))
    refine ⟨z,hz,?_⟩
    filter_upwards [he,hf.prod_inr (atTop : Filter ℕ)] with w hw hh
    exact (ite_eq_right (not_le.mpr hh)).trans hw


/-- Retain a chart if it is first to cover some point by its inner third.
For charts affecting a fixed ball, all such witnesses lie in a larger
compact ball, which is covered by a finite prefix of the inner thirds. -/
def selected (F : ℕ → Series (n := n) o p u a L) (j : ℕ) : Prop :=
  ∃ y ∈ ball (F j).q (a/3), ∀ l, y ∈ ball (F l).q (a/3) → j ≤ l

include C in
theorem Cover.small (x : Y) : ∃ j, x ∈ ball (F j).q (a/3) := by
  obtain ⟨j,h⟩ := Metric.denseRange_iff.mp C.dense x (a/3) (by have := C.ha; positivity)
  exact ⟨j,mem_ball.mpr (by simpa only [dist_comm] using h)⟩

include C in
theorem Cover.finite [ProperSpace Y] (y : Y) :
    ∃ N : ℕ, ∀ j ≥ N, selected F j → ∀ x ∈ ball y a, a/2 < dist x (F j).q := by
  obtain ⟨s,hs⟩ := (isCompact_closedBall y (2*a)).elim_finite_subcover
    (fun j => ball (F j).q (a/3)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr (C.small x))
  refine ⟨s.sup id + 1,?_⟩
  rintro j hj ⟨w,hw,hmin⟩ x hx
  by_contra! hn
  have hwy : w ∈ closedBall y (2*a) := by
    apply mem_closedBall.mpr
    have H := dist_triangle4 w (F j).q x y
    rw [dist_comm (F j).q x] at H
    linarith [C.ha,mem_ball.mp hw,mem_ball.mp hx]
  obtain ⟨l,hl,hw'⟩ := mem_iUnion₂.mp (hs hwy)
  have hle : l ≤ s.sup id := Finset.le_sup (f := id) hl
  exact (Nat.not_succ_le_self _) (hj.trans ((hmin l hw').trans hle))

open Classical in
/-- Each stage replaces the map on a core and interpolates on the annulus.
Only the behavior near already covered points and new core points matters. -/
def stage (F : ℕ → Series (n := n) o p u a L) : ℕ → ∀ i, Y → Z i
  | 0 => fun i _ => o i
  | j+1 => if selected F j then extendChart (F j) (stage F j) else stage F j

include C in
theorem Cover.stage_good (y : Y) : ∃ N, ∀ m ≥ N, Good F (stage F m) y := by
  classical
  let j := Nat.find (C.small y)
  have hj : y ∈ ball (F j).q (a/3) := Nat.find_spec (C.small y)
  have hs : selected F j := ⟨y,hj,fun _ h => Nat.find_min' (C.small y) h⟩
  refine ⟨j+1,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    rw [stage,ite_eq_left hs]
    exact C.extend j (.inr hj)
  | succ m _ ih =>
    rw [stage]
    split
    · exact C.extend m (.inl ih)
    · exact ih

include C in
theorem Cover.glued [ProperSpace Y] :
    ∃ b : ∀ i, Y → Z i, ∀ y, Good F b y := by
  refine ⟨fun i => stage F i i,?_⟩
  intro y j hy
  obtain ⟨N,hN⟩ := C.finite y
  obtain ⟨M,hM⟩ := C.stage_good y
  let R := max M N
  have he (m : ℕ) (hm : R ≤ m) (i : ℕ) (x : Y) (hx : x ∈ ball y a) :
      stage F m i x = stage F R i x := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [stage]
      split
      · rename_i hs
        unfold extendChart
        rw [ite_eq_right (not_le.mpr (hN m ((le_max_right M N).trans hm) hs x hx))]
        exact ih
      · exact ih
  obtain ⟨z,hz,hh⟩ := hM R (le_max_left _ _) j hy
  refine ⟨z,hz,?_⟩
  have ht := (C.h_cont (j := j) (x := encode (F j) y) (inverse_spec (F j).limit hy).1).tendsto
  rw [show (F j).h (encode (F j) y) = y from (inverse_spec (F j).limit hy).2] at ht
  filter_upwards [hh,(eventually_ge_atTop R).prod_mk
    (ht.eventually (eventually_mem_set.mpr (ball_mem_nhds y C.ha)))] with w h1 h2
  exact (he _ h2.1 _ _ h2.2).trans h1

include C in
theorem Cover.pointed [ProperSpace Y] (h0 : (F 0).q = p) (hb : ∀ i, (F 0).b i = o i) :
    ∃ b : ∀ i, Y → Z i, (∀ i, b i p = o i) ∧ ∀ y, Good F b y := by
  obtain ⟨b,h⟩ := C.glued
  refine ⟨extendChart (F 0) b,?_,fun y => C.extend 0 (.inl (h y))⟩
  intro i
  have ha := C.ha
  have hp : encode (F 0) p = 0 := by
    apply (congrArg (encode (F 0)) (((F 0).limit.1.trans h0).symm)).trans
    exact encode_eq _ (by simpa [disk,radial] using ha)
  have hw := core_weight (n := n) ha (v := 0) (by simpa [radial] using (show 0 < a/3 by positivity))
  simp [extendChart,h0,show 0 ≤ a/2 by positivity,hp,blend,hw,((F 0).inner i).1,hb]

include C in
theorem Cover.near (h : Good F b y) :
    Tendsto (fun z : ℕ × Y => u z.1 (b z.1 z.2)) (joint y) (𝓝 y) := by
  obtain ⟨j,hj⟩ := C.small y
  have hy : y ∈ ball (F j).q a := mem_ball.mpr (by linarith [mem_ball.mp hj,C.ha])
  obtain ⟨z,hz,he⟩ := h j hy
  have ht := (tendsto_fst (f := (atTop : Filter ℕ))).prodMk
    ((C.enc_cont hy).tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ))))
  have hx : encode (F j) y ∈ disk n a := (inverse_spec (F j).limit hy).1
  have hl := (C.h_cont (j := j) hx).tendsto.comp ((hz 0).base.value.comp ht)
  rw [show (F j).h (encode (F j) y) = y from (inverse_spec (F j).limit hy).2] at hl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually he, ht.eventually ((hz 0).into hx),
    (Metric.tendstoUniformlyOn_iff.mp (F j).uniform _ (half_pos hε)).prod_mk
      (eventually_mem_set.mpr (isOpen_ball.mem_nhds hy)),
    Metric.tendsto_nhds.mp hl _ (half_pos hε)] with w h1 h2 h3 h4
  let v := z w.1 (encode (F j) w.2)
  have eq : b w.1 w.2 = (F j).f w.1 v := by
    change b w.1 ((F j).h (encode (F j) w.2)) = _ at h1
    rw [show (F j).h (encode (F j) w.2) = w.2 from (inverse_spec (F j).limit h3.2).2] at h1
    exact h1
  rw [eq]
  apply (dist_triangle _ ((F j).h v) _).trans_lt
  rw [dist_comm _ ((F j).h v)]
  exact (add_lt_add (h3.1 v (le_of_lt h2)) h4).trans_eq (add_halves _)


theorem InChart.coordinates (A : Series (n := n) o p u a L)
    [τ : ∀ i, TopologicalSpace (Z i)]
    (c : ModelChart n .euclidean Y)
    (d : ∀ i, @ModelChart n .euclidean (Z i) (τ i))
    (hc : Parametrizes c a A.h)
    (hd : ∀ i, Parametrizes (d i) a (A.f i))
    {x : V n} (hx : x ∈ disk n a) (h : InChart A b (A.h x)) :
    (∀ᶠ w in joint x, b w.1 (c.symm (point w.2)) ∈ (d w.1).source) ∧
    ∀ k, Jets k x (fun i => coordMap c (d i) (b i)) id := by
  obtain ⟨z,hz,he⟩ := h
  rw [encode_eq A hx] at hz he
  have H : ∀ᶠ w in joint x, b w.1 (c.symm (point w.2)) ∈ (d w.1).source ∧
      z w.1 w.2 = coordMap c (d w.1) (b w.1) w.2 := by
    filter_upwards [he,(hz 0).into hx,(eventually_mem_set.mpr
      (disk_open.mem_nhds hx)).prod_inr (atTop : Filter ℕ)] with w h1 h2 h3
    obtain ⟨hv,ev⟩ := hd w.1 _ h2
    change _ ∧ _ = (d w.1 (b w.1 (c.symm (point w.2)))).val
    rw [(hc _ h3).2,h1,← ev,(d w.1).right_inv hv]
    exact ⟨(d w.1).map_target hv,rfl⟩
  exact ⟨H.mono fun _ t => t.1,fun k =>
    (hz k).congr (H.mono fun _ t => t.2) EventuallyEq.rfl⟩

theorem chart_control_of_coords {c : ModelChart n .euclidean Y}
    {d : ∀ i, ModelChart n .euclidean (X i)}
    (hc : c ∈ S.smoothStructure.val) (hd : ∀ i, d i ∈ (T i).smoothStructure.val)
    (hy : y ∈ c.source)
    (h : ∀ᶠ w in joint (c y).val, e w.1 (c.symm (point w.2)) ∈ (d w.1).source)
    (hz : Jets 1 (c y).val (fun i => coordMap c (d i) (e i)) id) :
    ChartControl S T e y := by
  refine ⟨c,hc,d,hd,hy,?_,hz.base.smooth,?_⟩
  · have ht : Tendsto (chartCoord c) (𝓝 y) (𝓝 (c y).val) := (chartNhds c hy).le
    have H := (tendsto_fst.prodMk (ht.comp (tendsto_snd (f := atTop (α := ℕ))))).eventually h
    filter_upwards [H,(eventually_mem_set.mpr (c.open_source.mem_nhds hy)).prod_inr
      (atTop : Filter ℕ)] with w hw hw'
    change e w.1 (c.symm (c w.2)) ∈ (d w.1).source at hw
    rwa [c.left_inv hw'] at hw
  · simpa using hz.deriv.base.value

theorem extract_indices {P : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ j in atTop, P i j) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, P i (ψ i) := by
  choose N hN using fun i => eventually_atTop.1 (h i)
  let M := fun i => (Finset.range (i+1)).sup N
  refine ⟨fun i => i + M i,fun i j hij => Nat.add_lt_add_of_lt_of_le hij ?_,
    fun i => hN i _ ((Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
      (Nat.le_add_left _ _))⟩
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij.le))

theorem smooth_subseq {D : Set (V n)} {f : ℕ → V n → ℝ} {g : V n → ℝ}
    (h : smoothOnCompacts D f g) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    smoothOnCompacts D (fun i => f (ψ i)) g := by
  refine ⟨h.1,fun A hc hs => ⟨hψ.tendsto_atTop.eventually (h.2 A hc hs).1,fun k => ?_⟩⟩
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
    hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp ((h.2 A hc hs).2 k) ε he)

end Glue
end IndexGeometry.GEO12.ComparisonEmbeddings

namespace IndexGeometry.GEO12.Support.ComparisonEmbeddings
open IndexGeometry.GEO12.ComparisonEmbeddings
open IndexGeometry.GEO12.LimitAtlas IndexGeometry.GEO12.MetricLimit IndexGeometry.GEO12.NormalBounds
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_norm_formula)

set_option maxHeartbeats 1600000 in
theorem compactness : Specs.IndexGeometry.GEO12.ComparisonEmbeddings.compactnessType := by
  intro n ρ hρ K s
  obtain ⟨φ,m,Y,my,py,p,u,a,L,F,hφ,_,_,hm,ha,har,hL,h0,hb,dense,
    S,g,c,hc,d,hd,hlen,hcomplete,charts,tr⟩ :=
    IndexGeometry.GEO12.Support.LimitAtlas.extraction n ρ hρ K s
  let t := fun i => s (φ i)
  have C : Cover F := ⟨ha,hL,dense,hm,tr⟩
  obtain ⟨e,hpoint,hgood⟩ := C.pointed h0 hb
  have pc (j) : Parametrizes (c j) a (F j).h := by
    intro x hx
    refine ⟨?_,(charts j).2.2.1 x hx⟩
    rw [(charts j).2.1]
    exact hx
  have pd (j i) : Parametrizes (d i j) a ((F j).f i) := by
    intro x hx
    obtain ⟨⟨E,he,hE⟩,eq⟩ := (charts j).2.2.2.1 i
    refine ⟨?_,eq x⟩
    rw [hE.2.2.2.2.1]
    change P202.MetricData.tangentNorm (t i).g _ (E.symm x) < ρ
    rw [orthonormal_norm_formula _ _ _ he]
    exact lt_trans (show radial x < a from hx) (by linarith)
  have coords (j : ℕ) (x : V n) (hx : x ∈ disk n a) :
      (∀ᶠ w in joint x, e w.1 ((c j).symm (point w.2)) ∈ (d w.1 j).source) ∧
      ∀ k, Jets k x (fun i => coordMap (c j) (d i j) (e i)) id := by
    have hy : (F j).h x ∈ ball (F j).q a := by
      rw [← (F j).limit.2.2.2]
      exact ⟨x,hx,rfl⟩
    exact InChart.coordinates (F j) (τ := fun i => (t i).top) (c j) (fun i => d i j)
      (pc j) (pd j) hx (hgood _ j hy)
  have cov (y : Y) : ∃ j, y ∈ (c j).source := by
    obtain ⟨j,hj⟩ := C.small y
    refine ⟨j,?_⟩
    rw [(charts j).1]
    exact mem_ball.mpr (by linarith [mem_ball.mp hj])
  have ctrl (y : Y) : ChartControl S (fun i => (t i).S) e y := by
    obtain ⟨j,hj⟩ := cov y
    have hx := (c j).map_source hj
    rw [(charts j).2.1] at hx
    have H := coords j (c j y).val hx
    exact chart_control_of_coords (T := fun i => (t i).S) (e := e)
      (hc j) (fun i => hd i j) hj H.1 (H.2 1)
  let U := fun i : ℕ => ball p ((i:ℝ)+1)
  have hu (i) : IsCompact (closure (U i)) :=
    (isCompact_closedBall p _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hemb (i : ℕ) : ∀ᶠ k in atTop, embedding S (t k).S (U i) (e k) :=
    eventually_embedding (T := fun i => (t i).S) (e := e) isOpen_ball (hu i) u
      (fun y _ => C.near (hgood y)) (fun y _ => ctrl y)
  obtain ⟨ψ,hψ,heψ⟩ := extract_indices hemb
  refine ⟨φ ∘ ψ,Y,my,py,p,S,g,U,fun i => e (ψ i),c,hc,fun i => d (ψ i),
    fun i => hd (ψ i),hφ.comp hψ,hlen,hcomplete,?_,?_,?_,cov,?_⟩
  · exact fun i j hij => ball_subset_ball (by gcongr)
  · intro A hA
    obtain ⟨R,hR⟩ := hA.isBounded.subset_ball p
    obtain ⟨N,hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with i hi
    exact hR.trans (ball_subset_ball (by linarith [Nat.cast_le (α := ℝ) |>.mpr hi]))
  · exact fun i => ⟨isOpen_ball,hu i,mem_ball_self (by positivity),hpoint _,heψ i⟩
  · intro j
    dsimp only
    rw [(charts j).2.1]
    constructor
    · intro A hA hs
      apply hψ.tendsto_atTop.eventually (p := fun i => ∀ x ∈ A, e i ((c j).symm (point x)) ∈ (d i j).source)
      apply uniformOnCompact hA
      exact fun x hx => (coords j x (hs hx)).1
    · intro r v
      apply smooth_subseq (f := fun i =>
        pulled (t i).g (d i j) (hd i j) (coordMap (c j) (d i j) (e i)) r v) _ hψ
      apply smooth_of_jets
      intro x hx k
      exact jets_pulled (s := t) (d := fun i => d i j) (hd := fun i => hd i j)
        (M := coefficients g (c j) (hc j)) ((coords j x hx).2 (k+1))
        (fun l q => jets_of_smooth disk_open hx ((charts j).2.2.2.2 l q)) r v

end IndexGeometry.GEO12.Support.ComparisonEmbeddings
