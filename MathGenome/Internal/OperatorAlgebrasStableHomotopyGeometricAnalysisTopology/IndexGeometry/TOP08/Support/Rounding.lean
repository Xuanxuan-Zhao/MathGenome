import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingTraceCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingLevelCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingCollarTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingOrientation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open scoped ContDiff Topology
open Set JointTopology.HandleData IndexGeometry.TOP08.Surgery
namespace IndexGeometry.TOP08.Rounding

/-- Rescale the upper ray about -b by a positive factor. -/
def stretch (b k u : ℝ) := min (u+b) 0 + max (u+b) 0 * k - b

lemma stretch_low {b u : ℝ} (h : u ≤ -b) (k : ℝ) : stretch b k u = u := by
  have e : u+b ≤ 0 := by linarith
  simp [stretch, min_eq_left e, max_eq_right e]

lemma stretch_high {b u : ℝ} (h : -b ≤ u) (k : ℝ) :
    stretch b k u = -b + (u+b)*k := by
  have e : 0 ≤ u+b := by linarith
  rw [stretch, min_eq_right e, max_eq_left e]
  ring

lemma unstretch (b u : ℝ) {k : ℝ} (hk : 0 < k) :
    stretch b k⁻¹ (stretch b k u) = u := by
  rcases le_total u (-b) with h|h
  · rw [stretch_low h, stretch_low h]
  have ht : -b ≤ -b + (u+b)*k := le_add_of_nonneg_right (mul_nonneg (by linarith) hk.le)
  rw [stretch_high h, stretch_high ht]
  field_simp
  ring

def rescale (b : ℝ) (k : ℝ → ℝ) (hc : Continuous k) (hp : ∀ x, 0 < k x) :
    Plane ≃ₜ Plane where
  toFun z := (z.1, stretch b (k z.1) z.2)
  invFun z := (z.1, stretch b (k z.1)⁻¹ z.2)
  left_inv z := Prod.ext rfl (unstretch b z.2 (hp z.1))
  right_inv z := Prod.ext rfl (by simpa using unstretch b z.2 (inv_pos.mpr (hp z.1)))
  continuous_toFun := by unfold stretch; fun_prop
  continuous_invFun := by
    have hi : Continuous (fun v => (k v)⁻¹) := hc.inv₀ (fun v => (hp v).ne')
    unfold stretch
    fun_prop (disch := exact fun x => (hp _).ne')

def reflectGraph (g : ℝ → ℝ) (hc : Continuous g) : Plane ≃ₜ Plane where
  toFun z := (z.1, g z.1 - z.2)
  invFun z := (z.1, g z.1 - z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem graphComparison : Surgery.Rounding.graphComparison := by
  intro a ha
  let d := fun v : ℝ => (v^2-a^2)/(3*a^2)
  let χ := Real.smoothTransition ∘ d
  have hd : ContDiff ℝ ∞ d := by unfold d; fun_prop
  have hs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hd
  have he : Function.Even χ := by intro x; simp [χ,d]
  have hi (v : ℝ) (h : |v| ≤ a) : χ v = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs v, abs_nonneg v]) (by positivity)
  have ho (v : ℝ) (h : 2*a ≤ |v|) : χ v = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ (by positivity : 0 < 3*a^2)).mpr
    nlinarith [sq_abs v]
  let g := fun v : ℝ => χ v * |v|
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds
        (gt_mem_nhds (show |(0:ℝ)| < a by simpa))] with v hv
      simp [g, hi v (le_of_lt (show |v| < a from hv))]
    exact hs.contDiffAt.mul (by
      simpa only [Real.norm_eq_abs, id_eq] using
        (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := x)).norm ℝ hx)
  let b := 3*a
  have hb : 0 < b := by unfold b; positivity
  let k := fun v : ℝ => (g v+b)/(|v|+b)
  have hk (v : ℝ) : 0 < k v := by
    have h : 0 ≤ g v := mul_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg v)
    unfold k
    positivity
  have hc : Continuous k := (hg.continuous.add continuous_const).div
    (continuous_abs.add continuous_const) (fun x => by positivity)
  refine ⟨χ, rescale b k hc hk, reflectGraph g hg.continuous, hs, he,
    fun v => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    hi, ho, hg, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro v u
    refine ⟨rfl, ?_⟩
    change stretch b (k v) u ≤ g v ↔ u ≤ |v|
    have htop : (|v|+b)*k v = g v+b := mul_div_cancel₀ _ (by positivity)
    rcases le_total u (-b) with h|h
    · rw [stretch_low h]
      have hn : 0 ≤ g v := mul_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg v)
      exact iff_of_true (by linarith) (by linarith [abs_nonneg v])
    rw [stretch_high h]
    have hiff : (u+b)*k v ≤ (|v|+b)*k v ↔ u+b ≤ |v|+b := mul_le_mul_iff_left₀ (hk v)
    rw [htop, add_le_add_iff_right] at hiff
    exact Iff.trans (by constructor <;> intro <;> linarith) hiff
  · intro v
    refine Prod.ext rfl ?_
    change stretch b (k v) |v| = g v
    rw [stretch_high (by linarith [abs_nonneg v] : -b ≤ |v|)]
    unfold k
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  · intro v u h
    refine Prod.ext rfl ?_
    change stretch b (k v) u = u
    rcases h with h|h
    · have h1 : k v = 1 := by simp [k,g,ho v h,div_self (by positivity : |v|+b ≠ 0)]
      rw [h1, stretch, mul_one, min_add_max]
      ring
    exact stretch_low h _
  · exact fun _ _ h => stretch_high h.1 _
  · exact contDiff_fst.prodMk ((hg.comp contDiff_fst).sub contDiff_snd)
  · exact contDiff_fst.prodMk ((hg.comp contDiff_fst).sub contDiff_snd)

open scoped Manifold
open Filter Geometry
variable {M : Space} {p q : ℕ} (A : Datum M p q)

lemma disk_open_at (z : S p × V (q+1)) (hz : ‖z.2‖ < 1) :
    map (Surgery.extend (M := M) A.a) (𝓝 z) = 𝓝 (Surgery.extend (M := M) A.a z) := by
  let f := Surgery.extend (M := M) A.a
  let I := model p q
  have hcut : cut p q ∈ 𝓝 z :=
    mem_of_superset (isOpen_lt continuous_snd.norm continuous_const |>.mem_nhds hz)
      (fun w h => show ‖w.2‖ ≤ 1 from le_of_lt (show ‖w.2‖ < 1 from h))
  have hs : ContMDiffAt I M.model ∞ f z := A.smooth.contMDiffAt hcut
  have hr := A.rank z (mem_of_mem_nhds hcut)
  change Function.Bijective (mfderivWithin I M.model f (cut p q) z) at hr
  have hu : range I ∈ 𝓝 (extChartAt I z z) :=
    range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint
  rw [mfderivWithin_of_mem_nhds hcut, mfderiv, ite_eq_left (hs.mdifferentiableAt (by simp)),
    fderivWithin_of_mem_nhds hu] at hr
  let g := writtenInExtChartAt I M.model z f
  have hc : ContDiffAt ℝ ∞ g (extChartAt I z z) :=
    (contMDiffAt_iff.mp hs).2.contDiffAt hu
  have sur : Function.Surjective (fderiv ℝ g (extChartAt I z z)) := hr.2
  have he := (hc.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr sur)
  have hi : M.model.IsInteriorPoint (f z) := by
    apply A.inside
    refine ⟨(z.1,⟨z.2,hz.le⟩),?_⟩
    simp [f,Surgery.extend,hz.le]
  have hv := range_mem_nhds_isInteriorPoint hi
  have he' : map (extChartAt M.model (f z)) (map f (𝓝 z)) =
      𝓝[range M.model] (extChartAt M.model (f z) (f z)) := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := I) z, map_map, map_map,
      nhdsWithin_eq_nhds.mpr hu, nhdsWithin_eq_nhds.mpr hv]
    refine he.trans ?_
    simp only [g,writtenInExtChartAt,Function.comp_apply, (extChartAt I z).left_inv (mem_extChartAt_source z)]
  rw [← map_extChartAt_symm_nhdsWithin_range (I := M.model) (f z), ← he', map_map]
  change map f (𝓝 z) = _
  rw [map_map]
  apply Filter.map_congr
  filter_upwards [hs.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := M.model) (f z))] with y hy
  exact ((extChartAt M.model (f z)).left_inv hy).symm

lemma exterior_closed : IsClosed (exterior A) := by
  apply IsOpen.isClosed_compl
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨x,y⟩,hy,rfl⟩
  let z : S p × V (q+1) := (x,y.val)
  have hz : ‖z.2‖ < 1 := hy
  have e : A.a (x,y) = Surgery.extend (M := M) A.a z := by
    simp [Surgery.extend,z,y.property]
  rw [e, ← disk_open_at A z hz]
  apply mem_map.mpr
  filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz] with w hw
  refine ⟨(w.1,⟨w.2,le_of_lt hw⟩),hw,?_⟩
  simp [Surgery.extend,le_of_lt hw]

lemma compact_quotients [CompactSpace M] : CompactSpace (Outgoing A) ∧ CompactSpace (Trace A) := by
  have disks (n : ℕ) : CompactSpace (D n) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using!
      isCompact_closedBall (0 : V (n+1)) 1
  have : CompactSpace (D p) := disks p
  have : CompactSpace (D q) := disks q
  have : CompactSpace (exterior A) := isCompact_iff_compactSpace.mp (exterior_closed A).isCompact
  constructor
  · unfold Outgoing; infer_instance
  · unfold Trace; infer_instance

open Topology
section
variable {X Y Z : Type} {f : Z → X} {g : Z → Y}

private theorem glued_left (hg : Function.Injective g) (x : X) :
    ∃ t : Quot (glue f g) → Prop,
      (∀ a, t (Quot.mk _ (.inl a)) ↔ x = a) ∧
      ∀ b, t (Quot.mk _ (.inr b)) ↔ ∃ z, x = f z ∧ b = g z := by
  let u : X ⊕ Y → Prop := Sum.elim (fun a => x = a) (fun b => ∃ z, x = f z ∧ b = g z)
  have h : ∀ a b, glue f g a b → u a = u b := by
    rintro _ _ ⟨z,rfl,rfl⟩
    apply propext
    exact ⟨fun e => ⟨z,e,rfl⟩, by
      rintro ⟨w,hw,he⟩
      exact hw.trans (congrArg f (hg he).symm)⟩
  exact ⟨Quot.lift u h,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

lemma glued_meet (hg : Function.Injective g) (x : X) (y : Y) :
    Quot.mk (glue f g) (.inl x) = Quot.mk _ (.inr y) ↔ ∃ z, x = f z ∧ y = g z := by
  obtain ⟨t,h,k⟩ := glued_left (f := f) hg x
  constructor
  · intro e
    rw [← k, ← e, h]
  · rintro ⟨z,rfl,rfl⟩
    exact Quot.sound ⟨z,rfl,rfl⟩

theorem closed_legs [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g) :
    IsClosedEmbedding (fun x => Quot.mk (glue f g) (.inl x)) ∧
    IsClosedEmbedding (fun y => Quot.mk (glue f g) (.inr y)) := by
  let l := fun x => Quot.mk (glue f g) (.inl x)
  let r := fun y => Quot.mk (glue f g) (.inr y)
  have hl : Function.Injective l := by
    intro x a h
    obtain ⟨t,u,_⟩ := glued_left (f := f) hg.injective x
    rw [← u]
    change t (l a)
    rw [← h]
    exact (u x).mpr rfl
  have hr : Function.Injective r := by
    let swap : Quot (glue f g) → Quot (glue g f) :=
      Quot.lift (fun a => Quot.mk _ a.swap) (by
        rintro _ _ ⟨z,rfl,rfl⟩
        exact (Quot.sound ⟨z,rfl,rfl⟩).symm)
    intro y b h
    obtain ⟨t,u,_⟩ := glued_left (f := g) hf.injective y
    rw [← u]
    change t (swap (r b))
    rw [← h]
    exact (u y).mpr rfl
  refine ⟨.of_continuous_injective_isClosedMap (continuous_quot_mk.comp continuous_inl) hl ?_,
    .of_continuous_injective_isClosedMap (continuous_quot_mk.comp continuous_inr) hr ?_⟩
  · intro s hs
    apply isQuotientMap_quot_mk.isCoinducing.isClosed_preimage.mp
    rw [isClosed_sum_iff]
    change IsClosed (l ⁻¹' (l '' s)) ∧ IsClosed (r ⁻¹' (l '' s))
    rw [preimage_image_eq _ hl]
    refine ⟨hs, ?_⟩
    have e : r ⁻¹' (l '' s) = g '' (f ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨x,hx,h⟩
        obtain ⟨z,rfl,rfl⟩ := (glued_meet (f := f) hg.injective x y).mp h
        exact ⟨z,hx,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,hz,Quot.sound ⟨z,rfl,rfl⟩⟩
    rw [e]
    exact hg.isClosedMap _ (hs.preimage hf.continuous)
  · intro s hs
    apply isQuotientMap_quot_mk.isCoinducing.isClosed_preimage.mp
    rw [isClosed_sum_iff]
    change IsClosed (l ⁻¹' (r '' s)) ∧ IsClosed (r ⁻¹' (r '' s))
    rw [preimage_image_eq _ hr]
    refine ⟨?_,hs⟩
    have e : l ⁻¹' (r '' s) = f '' (g ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y,hy,h⟩
        obtain ⟨z,rfl,rfl⟩ := (glued_meet (f := f) hg.injective x y).mp h.symm
        exact ⟨z,hy,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,hz,(Quot.sound ⟨z,rfl,rfl⟩).symm⟩
    rw [e]
    exact hf.isClosedMap _ (hs.preimage hg.continuous)
end

lemma edge_closed (n : ℕ) : IsClosedEmbedding (@edge n) :=
  Continuous.isClosedEmbedding (continuous_subtype_val.subtype_mk _)
    (fun _ _ h => Subtype.ext (congrArg (fun z : D n => z.val) h))

lemma slice_closed {X : Type} [TopologicalSpace X] (t : unitInterval) :
    IsClosedEmbedding (fun x : X => (x,t)) := by
  refine ⟨isEmbedding_prodMkLeft t, ?_⟩
  rw [show range (fun x : X => (x,t)) = Prod.snd ⁻¹' {t} by ext ⟨x,u⟩; simp [eq_comm]]
  exact isClosed_singleton.preimage continuous_snd

lemma trace_legs : IsClosedEmbedding (cylinder A) ∧ IsClosedEmbedding (block A) := by
  have : CompactSpace (D q) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (q+1)) 1
  exact closed_legs ((slice_closed 1).comp
    (A.embedding.continuous.isClosedEmbedding A.embedding.injective))
    ((edge_closed p).prodMap IsClosedEmbedding.id)

lemma incoming_closed : IsClosedEmbedding (incoming A) :=
  (trace_legs A).1.comp (slice_closed 0)

lemma cross (x : ↥(exterior A)) (y : D p × S q)
    (h : cylinder A (x.val,1) = block A (y.1,edge y.2)) :
    keep A x = insertFace A y := by
  have hi := ((edge_closed p).prodMap (IsClosedEmbedding.id (X := D q))).injective
  obtain ⟨z,hx,hy⟩ := (glued_meet (f := fun z => (A.a z,(1 : unitInterval)))
    hi (x.val,1) (y.1,edge y.2)).mp h
  have h1 : y.1 = edge z.1 := congrArg Prod.fst hy
  have h2 : edge y.2 = z.2 := congrArg Prod.snd hy
  apply Quot.sound
  refine ⟨(z.1,y.2),congrArg Sum.inl (Subtype.ext ?_),congrArg Sum.inr (Prod.ext h1 rfl)⟩
  change x.val = A.a (z.1,edge y.2)
  rw [h2]
  exact congrArg Prod.fst hx

lemma outgoing_closed : IsClosedEmbedding (outgoingMap A) := by
  have hl : IsClosedEmbedding (outgoingMap A ∘ keep A) :=
    (trace_legs A).1.comp ((slice_closed 1).comp (exterior_closed A).isClosedEmbedding_subtypeVal)
  have hr : IsClosedEmbedding (outgoingMap A ∘ insertFace A) :=
    (trace_legs A).2.comp (IsClosedEmbedding.id.prodMap (edge_closed q))
  have hk : Continuous (keep A) := continuous_quot_mk.comp continuous_inl
  have hi : Continuous (insertFace A) := continuous_quot_mk.comp continuous_inr
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sum_dom.mpr
      ⟨hl.continuous,hr.continuous⟩)
  · intro x y
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y =>
        cases x with
        | inl x =>
          cases y with
          | inl y => exact fun h => congrArg (keep A) (hl.injective h)
          | inr y => exact cross A x y
        | inr x =>
          cases y with
          | inl y => exact fun h => (cross A y x h.symm).symm
          | inr y => exact fun h => congrArg (insertFace A) (hr.injective h)
  · intro s hs
    have e : outgoingMap A '' s =
        (outgoingMap A ∘ keep A) '' (keep A ⁻¹' s) ∪
        (outgoingMap A ∘ insertFace A) '' (insertFace A ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        induction x using Quot.inductionOn with
        | _ x =>
          cases x with
          | inl y => exact Or.inl ⟨y,hx,rfl⟩
          | inr y => exact Or.inr ⟨y,hx,rfl⟩
      · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
        · exact ⟨keep A y,hy,rfl⟩
        · exact ⟨insertFace A y,hy,rfl⟩
    rw [e]
    exact (hl.isClosedMap _ (hs.preimage hk)).union (hr.isClosedMap _ (hs.preimage hi))

lemma ends_disjoint : Disjoint (range (incoming A)) (range (outgoingMap A)) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  induction y using Quot.inductionOn with
  | _ z =>
    cases z with
    | inl u =>
      have e : (1 : unitInterval) = 0 := congrArg Prod.snd
        ((trace_legs A).1.injective (a₁ := (u.val,1)) (a₂ := (x,0)) h)
      exact one_ne_zero e
    | inr u =>
      have hi := ((edge_closed p).prodMap (IsClosedEmbedding.id (X := D q))).injective
      obtain ⟨w,hw,_⟩ := (glued_meet (f := fun z => (A.a z,(1 : unitInterval)))
        hi (x,0) (u.1,edge u.2)).mp h.symm
      exact zero_ne_one (congrArg Prod.snd hw)


section Rim
variable {A} (G : Germs A)

lemma scaled_norm {n : ℕ} (z : S n) {t : ℝ} (ht : -1 < t) :
    ‖(1+t) • z.val‖ = 1+t := by
  exact TraceCharts.scaled z (by linarith)

lemma scaled_inj {n : ℕ} {x y : S n} {s t : ℝ} (hs : -1 < s) (ht : -1 < t)
    (h : (1+s) • x.val = (1+t) • y.val) : s = t ∧ x = y := by
  have e := TraceCharts.scaled_inj (v := x) (w := y)
    (show 0 < 1+s by linarith) (show 0 < 1+t by linarith) h
  exact ⟨add_left_cancel e.1,e.2⟩

def box (z : Plane) := z.1 ∈ Ioo (-G.width) G.width ∧ z.2 ∈ Ioo (-G.width) G.width

/-- The second coordinate in Surgery.corner is depth, hence y = -depth. -/
def vu (z : Plane) : Plane := (z.1 + z.2,z.1 - z.2)

lemma side_of_graph (u : Plane) :
    (vu u).2 ≤ |(vu u).1| ↔ 0 ≤ u.2 ∨ u.1 ≤ 0 := by
  simp only [vu,abs_eq_max_neg,le_max_iff]
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

lemma corner_exists (z : RingFace p q) (u : Plane) (h : box G u) :
    (∃ b, corner A G z u b) ↔ (vu u).2 ≤ |(vu u).1| := by
  have h1 : -1 < u.1 := by linarith [G.small.2,h.1.1]
  have h2 : -1 < u.2 := by linarith [G.small.2,h.2.1]
  rw [side_of_graph]
  constructor
  · rintro ⟨b, (⟨v,t,_,ht,_⟩|⟨w,_,hw,_⟩)⟩
    · left; linarith [t.property.2]
    · right
      have e := w.2.property
      rw [hw,scaled_norm _ h1] at e
      linarith
  · rintro (hu|hu)
    · have ht : 1-u.2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [G.small.2,h.2.2],by linarith⟩
      exact ⟨_,Or.inl ⟨⟨u.1,h.1⟩,⟨1-u.2,ht⟩,rfl,rfl,rfl⟩⟩
    · by_cases hd : 0 ≤ u.2
      · have ht : 1-u.2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [G.small.2,h.2.2],by linarith⟩
        exact ⟨_,Or.inl ⟨⟨u.1,h.1⟩,⟨1-u.2,ht⟩,rfl,rfl,rfl⟩⟩
      let x : D p := ⟨(1+u.2) • z.1.val,by rw [scaled_norm _ h2]; linarith⟩
      let y : D q := ⟨(1+u.1) • z.2.val,by rw [scaled_norm _ h1]; linarith⟩
      exact ⟨_,Or.inr ⟨(x,y),rfl,rfl,rfl⟩⟩

lemma on_wall (z : RingFace p q) (r : Ioo (-G.width) G.width) (w : D p × D q)
    (hx : w.1.val = (1+(0:ℝ)) • z.1.val) (hy : w.2.val = (1+r.val) • z.2.val) :
    cylinder A (G.radial (z,r),1) = block A w := by
  rw [G.agrees (z,r) w.2 hy]
  apply Quot.sound
  have e : w.1 = edge z.1 := Subtype.ext (by simpa [edge] using hx)
  exact ⟨(z.1,w.2),rfl,congrArg Sum.inr (Prod.ext e rfl)⟩

lemma corner_unique {z : RingFace p q} {u : Plane} {b c : Trace A}
    (hb : corner A G z u b) (hc : corner A G z u c) : b = c := by
  have aux (r : Ioo (-G.width) G.width) (t : unitInterval) (w : D p × D q)
      (hr : r.val = u.1) (ht : t.val = 1-u.2)
      (hx : w.1.val = (1+u.2) • z.1.val) (hy : w.2.val = (1+u.1) • z.2.val) :
      cylinder A (G.radial (z,r),t) = block A w := by
    have ht' : 0 ≤ u.2 := by linarith [t.property.2]
    have e := w.1.property
    rw [hx, scaled_norm _ (by linarith)] at e
    have h0 : u.2 = 0 := by linarith
    rw [show t = 1 from Subtype.ext (by change t.val = 1; linarith)]
    exact on_wall G z r w (by rwa [h0] at hx) (by rw [hr]; exact hy)
  rcases hb with ⟨r,t,hr,ht,rfl⟩|⟨w,hx,hy,rfl⟩ <;>
    rcases hc with ⟨s,v,hs,hv,rfl⟩|⟨a,ha,hb,rfl⟩
  · rw [show r = s from Subtype.ext (hr.trans hs.symm),
        show t = v from Subtype.ext (ht.trans hv.symm)]
  · exact aux r t a hr ht ha hb
  · exact (aux s v w hs hv hx hy).symm
  · exact congrArg (block A) (Prod.ext (Subtype.ext (hx.trans ha.symm))
      (Subtype.ext (hy.trans hb.symm)))

lemma corner_cross {z w : RingFace p q} {u v : Plane} (hv : box G v)
    (r : Ioo (-G.width) G.width) (t : unitInterval) (a : D p × D q)
    (hr : r.val = u.1) (ht : t.val = 1-u.2)
    (hx : a.1.val = (1+v.2) • w.1.val) (hy : a.2.val = (1+v.1) • w.2.val)
    (e : cylinder A (G.radial (z,r),t) = block A a) : z = w ∧ u = v := by
  have hi := ((edge_closed p).prodMap (IsClosedEmbedding.id (X := D q))).injective
  obtain ⟨b,hb,ha⟩ := (glued_meet (f := fun z => (A.a z,(1 : unitInterval)))
    hi (G.radial (z,r),t) a).mp e
  have ht1 : t = 1 := congrArg Prod.snd hb
  have ht2 : u.2 = 0 := by rw [ht1] at ht; change (1:ℝ) = _ at ht; linarith
  have h0 : v.2 = 0 := by
    have hn : ‖a.1.val‖ = 1 := by
      rw [show a.1 = edge b.1 from congrArg Prod.fst ha]
      exact mem_sphere_zero_iff_norm.mp b.1.property
    rw [hx,scaled_norm _ (by linarith [hv.2.1,G.small.2])] at hn
    linarith
  let s : Ioo (-G.width) G.width := ⟨v.1,hv.1⟩
  have h := on_wall G w s a (by rwa [h0] at hx) hy
  rw [ht1] at e
  have he : (z,r) = (w,s) :=
    G.patch.1.injective (congrArg Prod.fst ((trace_legs A).1.injective (e.trans h.symm)))
  have h1 : r = s := congrArg Prod.snd he
  exact ⟨congrArg Prod.fst he,Prod.ext (hr.symm.trans (congrArg Subtype.val h1))
    (ht2.trans h0.symm)⟩

lemma corner_injective {z w : RingFace p q} {u v : Plane} {b : Trace A}
    (hu : box G u) (hv : box G v) (h : corner A G z u b) (k : corner A G w v b) :
    z = w ∧ u = v := by
  rcases h with ⟨r,t,hr,ht,rfl⟩|⟨a,hx,hy,rfl⟩ <;>
    rcases k with ⟨s,l,hs,hl,e⟩|⟨c,hc,hd,e⟩
  · have he := (trace_legs A).1.injective e
    have hzw : (z,r) = (w,s) := G.patch.1.injective (congrArg Prod.fst he)
    have hrs : r = s := congrArg Prod.snd hzw
    have htl : t = l := congrArg Prod.snd he
    rw [hrs] at hr
    rw [htl] at ht
    exact ⟨congrArg Prod.fst hzw,Prod.ext (hr.symm.trans hs) (by linarith)⟩
  · exact corner_cross G hv r t c hr ht hc hd e
  · obtain ⟨h1,h2⟩ := corner_cross G hu s l a hs hl hx hy e.symm
    exact ⟨h1.symm,h2.symm⟩
  · have he := (trace_legs A).2.injective e
    subst c
    obtain ⟨h2,hz⟩ := scaled_inj (by linarith [hu.2.1,G.small.2])
      (by linarith [hv.2.1,G.small.2]) (hx.symm.trans hc)
    obtain ⟨h1,hw⟩ := scaled_inj (by linarith [hu.1.1,G.small.2])
      (by linarith [hv.1.1,G.small.2]) (hy.symm.trans hd)
    exact ⟨Prod.ext hz hw,Prod.ext h1 h2⟩

lemma trace_t2 : T2Space (Trace A) := by
  apply t2_iff_isClosed_diagonal.mpr
  have e : diagonal (Trace A) =
      Prod.map (cylinder A) (cylinder A) '' diagonal (M × unitInterval) ∪
      Prod.map (block A) (block A) '' diagonal (D p × D q) := by
    ext ⟨x,y⟩
    constructor
    · rintro (h : x = y)
      subst y
      induction x using Quot.inductionOn with
      | _ z =>
        cases z with
        | inl w => exact Or.inl ⟨(w,w),rfl,rfl⟩
        | inr w => exact Or.inr ⟨(w,w),rfl,rfl⟩
    · rintro (⟨⟨a,b⟩,h,e⟩|⟨⟨a,b⟩,h,e⟩) <;> change a = b at h <;> subst b <;>
        simp only [Prod.map_apply,Prod.mk.injEq] at e <;> exact e.1.symm.trans e.2
  rw [e]
  obtain ⟨hl,hr⟩ := trace_legs A
  exact ((hl.prodMap hl).isClosedMap _ isClosed_diagonal).union
    ((hr.prodMap hr).isClosedMap _ isClosed_diagonal)

lemma corner_continuous {X : Type} [TopologicalSpace X]
    {z : X → RingFace p q} {u : X → Plane} {b : X → Trace A}
    (hz : Continuous z) (hu : Continuous u) (hb : ∀ x, box G (u x))
    (hc : ∀ x, corner A G (z x) (u x) (b x)) : Continuous b := by
  let C := {x | 0 ≤ (u x).2}
  let H := {x | (u x).2 ≤ 0 ∧ (u x).1 ≤ 0}
  have hC : IsClosed C := isClosed_le continuous_const hu.snd
  have hH : IsClosed H := (isClosed_le hu.snd continuous_const).inter
    (isClosed_le hu.fst continuous_const)
  have cover : C ∪ H = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : 0 ≤ (u x).2
    · exact Or.inl h
    have e := (side_of_graph _).mp ((corner_exists G _ _ (hb x)).mp ⟨_,hc x⟩)
    exact Or.inr ⟨le_of_not_ge h,e.resolve_left h⟩
  rw [← continuousOn_univ, ← cover, continuousOn_union_iff_of_isClosed hC hH,
    continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
  constructor
  · let r : C → Ioo (-G.width) G.width := fun x => ⟨(u x.val).1,(hb x.val).1⟩
    let t : C → unitInterval := fun x => ⟨1-(u x.val).2,
      by constructor <;> linarith [G.small.2,(hb x.val).2.2,
        show 0 ≤ (u x.val).2 from x.property]⟩
    have hr : Continuous r := (hu.fst.comp continuous_subtype_val).subtype_mk _
    have ht : Continuous t :=
      (continuous_const.sub (hu.snd.comp continuous_subtype_val)).subtype_mk _
    have e : C.domRestrict b = fun x => cylinder A (G.radial (z x.val,r x),t x) := by
      funext x
      exact corner_unique G (hc x.val) (Or.inl ⟨r x,t x,rfl,rfl,rfl⟩)
    rw [e]
    exact (trace_legs A).1.continuous.comp
      ((G.patch.1.continuous.comp ((hz.comp continuous_subtype_val).prodMk hr)).prodMk ht)
  · let a : H → D p := fun x => ⟨(1+(u x.val).2) • (z x.val).1.val, by
      rw [scaled_norm _ (by linarith [G.small.2,(hb x.val).2.1])]
      linarith [show (u x.val).2 ≤ 0 from x.property.1]⟩
    let d : H → D q := fun x => ⟨(1+(u x.val).1) • (z x.val).2.val, by
      rw [scaled_norm _ (by linarith [G.small.2,(hb x.val).1.1])]
      linarith [show (u x.val).1 ≤ 0 from x.property.2]⟩
    have ha : Continuous a := by unfold a; fun_prop
    have hd : Continuous d := by unfold d; fun_prop
    have e : H.domRestrict b = fun x => block A (a x,d x) := by
      funext x
      exact corner_unique G (hc x.val) (Or.inr ⟨(a x,d x),rfl,rfl,rfl⟩)
    rw [e]
    exact (trace_legs A).2.continuous.comp (ha.prodMk hd)

theorem compact_rim_chart (K : Set Plane) (hK : IsCompact K)
    (hb : ∀ u ∈ K, box G u) (hs : ∀ u ∈ K, (vu u).2 ≤ |(vu u).1|) :
    ∃ j : RingFace p q × K → Trace A, IsClosedEmbedding j ∧
      ∀ x, corner A G x.1 x.2.val (j x) := by
  have he (x : RingFace p q × K) : ∃ b, corner A G x.1 x.2.val b :=
    (corner_exists G _ _ (hb _ x.2.property)).mpr (hs _ x.2.property)
  choose j hj using he
  have : T2Space (Trace A) := trace_t2
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨j,Continuous.isClosedEmbedding ?_ ?_,hj⟩
  · exact corner_continuous G continuous_fst (continuous_subtype_val.comp continuous_snd)
      (fun x => hb _ x.2.property) hj
  · intro x y e
    have h := hj x
    rw [e] at h
    obtain ⟨h1,h2⟩ := corner_injective G (hb _ x.2.property) (hb _ y.2.property) h (hj y)
    exact Prod.ext h1 (Subtype.ext h2)


def axes (s : Plane) : Plane := ((s.1+s.2)/2,(s.1-s.2)/2)

lemma vu_axes (s : Plane) : vu (axes s) = s := by
  ext <;> simp [vu,axes] <;> ring

def strip (a : ℝ) (g : ℝ → ℝ) : Set Plane :=
  {s | |s.1| ≤ 2*a ∧ -(3*a) ≤ s.2 ∧ s.2 ≤ g s.1}

lemma strip_compact (a : ℝ) : IsCompact (strip a abs) := by
  have hc : IsClosed (strip a abs) :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_fst.abs))
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-(2*a)) (2*a) ×ˢ Icc (-(3*a)) (2*a))).of_isClosed_subset hc
  exact fun s h => ⟨abs_le.mp h.1,h.2.1,h.2.2.trans h.1⟩

lemma strip_chart (a : ℝ) (hw : 3*a < G.width) :
    ∃ j : RingFace p q × strip a abs → Trace A, IsClosedEmbedding j ∧
      ∀ x, corner A G x.1 (axes x.2.val) (j x) := by
  have hb (s : strip a abs) : box G (axes s.val) := by
    have h := abs_le.mp s.property.1
    have h' := s.property.2.2.trans s.property.1
    unfold box axes
    simp only [mem_Ioo]
    constructor <;> constructor <;> linarith [s.property.2.1]
  have he (x : RingFace p q × strip a abs) : ∃ b, corner A G x.1 (axes x.2.val) b := by
    apply (corner_exists G _ _ (hb x.2)).mpr
    rw [vu_axes]
    exact x.2.property.2.2
  choose j hj using he
  have : T2Space (Trace A) := trace_t2
  have : CompactSpace (strip a abs) := isCompact_iff_compactSpace.mp (strip_compact a)
  refine ⟨j,Continuous.isClosedEmbedding ?_ ?_,hj⟩
  · exact corner_continuous G continuous_fst
      (show Continuous (fun x : RingFace p q × strip a abs => axes x.2.val) by
        unfold axes; fun_prop) (fun x => hb x.2) hj
  · intro x y e
    have h := hj x
    rw [e] at h
    obtain ⟨h1,h2⟩ := corner_injective G (hb x.2) (hb y.2) h (hj y)
    exact Prod.ext h1 (Subtype.ext (by simpa only [vu_axes] using congrArg vu h2))

/-- On a compact rim patch, the comparison acts trivially in the
rim parameters and along the three edges that meet the unchanged trace. -/
theorem rounded_patch (a : ℝ) (ha : 0 < a) (hw : 3*a < G.width) :
    ∃ (g : ℝ → ℝ) (e : strip a abs ≃ₜ strip a g)
      (j : RingFace p q × strip a g → Trace A),
      ContDiff ℝ ∞ g ∧ (∀ v, g v ≤ |v|) ∧ (∀ v, |v| ≤ a → g v = 0) ∧
      (∀ v, 2*a ≤ |v| → g v = |v|) ∧ IsClosedEmbedding j ∧
      (∀ z s, corner A G z (axes s.val) (j (z,e s))) ∧
      (∀ s, (e s).val.1 = s.val.1) ∧
      (∀ s, s.val.2 = |s.val.1| → (e s).val.2 = g s.val.1) ∧
      ∀ s, |s.val.1| = 2*a ∨ s.val.2 = -(3*a) → (e s).val = s.val := by
  obtain ⟨χ,f,c,_,_,hb,h0,h1,hg,hsub,hend,hfix,_⟩ := graphComparison a ha
  let g := fun v : ℝ => χ v * |v|
  have hlow (v u : ℝ) : -(3*a) ≤ u ↔ -(3*a) ≤ (f (v,u)).2 := by
    constructor
    · intro hu
      by_contra! h
      have he := hfix v (f (v,u)).2 (Or.inr h.le)
      have e : (v,(f (v,u)).2) = (v,u) :=
        f.injective (he.trans (Prod.ext (hsub v u).1.symm rfl))
      exact (h.trans_le hu).ne (congrArg Prod.snd e)
    · intro h
      by_contra! hu
      rw [hfix v u (Or.inr hu.le)] at h
      exact hu.not_ge h
  have hiff (s : Plane) : s ∈ strip a abs ↔ f s ∈ strip a g := by
    rcases s with ⟨v,u⟩
    change (|v| ≤ 2*a ∧ -(3*a) ≤ u ∧ u ≤ |v|) ↔
      (|(f (v,u)).1| ≤ 2*a ∧ -(3*a) ≤ (f (v,u)).2 ∧ (f (v,u)).2 ≤ g (f (v,u)).1)
    rw [(hsub v u).1,hlow v u,(hsub v u).2]
  let e : strip a abs ≃ₜ strip a g := f.subtype hiff
  obtain ⟨i,hi,he⟩ := strip_chart G a hw
  let E := (Homeomorph.refl (RingFace p q)).prodCongr e.symm
  refine ⟨g,e,i ∘ E,hg,fun v => mul_le_of_le_one_left (abs_nonneg v) (hb v).2,fun v h => by simp [g,h0 v h],fun v h => by simp [g,h1 v h],
    hi.comp E.isClosedEmbedding,?_,fun s => (hsub _ _).1,?_,?_⟩
  · intro z s
    change corner A G z (axes s.val) (i (z,e.symm (e s)))
    rw [e.symm_apply_apply]
    exact he (z,s)
  · rintro ⟨⟨v,u⟩,hs⟩ h
    change u = |v| at h
    change (f (v,u)).2 = g v
    rw [h,hend]
  · rintro ⟨⟨v,u⟩,hs⟩ h
    exact hfix v u (h.imp (fun h => h.ge) (fun h => h.le))

end Rim
end IndexGeometry.TOP08.Rounding

namespace IndexGeometry.TOP08.Rounding
open Geometry Surgery Filter Topology
open IndexGeometry.GEO12.Support.AtlasComparison
open scoped Manifold
variable {M : Space} {p q : ℕ}

section Extension
open SmoothManifolds.ModelData
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]

lemma extend_half {x : E × ℝ} {s : Set (E × ℝ)} {f : E × ℝ → F}
    (hs : s ∈ 𝓝[{z : E × ℝ | 0 ≤ z.2}] x) (hf : ContDiffOn ℝ ∞ f s) :
    ∃ g : E × ℝ → F, (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z) ∧
      g =ᶠ[𝓝[{z : E × ℝ | 0 ≤ z.2}] x] f := by
  let n := Module.finrank ℝ E
  let J : Euclidean n ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,n])
  let L := (Atlas.splitLast n).trans (J.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  have hh (w) : w ∈ halfSpaceSet (n+1) ↔ 0 ≤ (L w).2 := Iff.rfl
  have ht : Tendsto L (𝓝[halfSpaceSet (n+1)] (L.symm x))
      (𝓝[{z : E × ℝ | 0 ≤ z.2}] x) := by
    conv_rhs => rw [← L.apply_symm_apply x]
    exact L.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun w h => (hh w).mp h)
  obtain ⟨U,ho,hu,H,hd,he⟩ := localizeExtension (Seeley.halfSpaceExtension n) (L.symm x)
    F (f ∘ L) _ (ht hs) (hf.comp L.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hi : Tendsto L.symm (𝓝[{z : E × ℝ | 0 ≤ z.2}] x)
      (𝓝[halfSpaceSet (n+1)] (L.symm x)) :=
    L.symm.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun w h => (hh _).mpr (by rwa [L.apply_symm_apply]))
  refine ⟨H ∘ L.symm, ?_, ?_⟩
  · filter_upwards [L.symm.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hu)] with z hz
    exact (hd.contDiffAt (ho.mem_nhds hz)).comp z L.symm.contDiff.contDiffAt
  · filter_upwards [hi.eventually he] with z hz
    simpa only [Function.comp_apply,L.apply_symm_apply] using hz


lemma extend_disk {x : E × V (q+1)} (hx : ‖x.2‖ = 1)
    {s : Set (E × V (q+1))} {f : E × V (q+1) → F}
    (hs : s ∈ 𝓝[{z : E × V (q+1) | ‖z.2‖ ≤ 1}] x) (hf : ContDiffOn ℝ ∞ f s) :
    ∃ g : E × V (q+1) → F, (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z) ∧
      g =ᶠ[𝓝[{z : E × V (q+1) | ‖z.2‖ ≤ 1}] x] f := by
  let D := {z : E × V (q+1) | ‖z.2‖ ≤ 1}
  let H := {w : (E × V (q+1)) × ℝ | 0 ≤ w.2}
  let t := fun z : E × V (q+1) => (z,1-‖z.2‖)
  let r := fun w : (E × V (q+1)) × ℝ => (w.1.1,((1-w.2)/‖w.1.2‖) • w.1.2)
  have hn : x.2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have rt (z : E × V (q+1)) (hz : z.2 ≠ 0) : r (t z) = z := by
    simp [r,t,div_self (norm_ne_zero_iff.mpr hz)]
  have ht : Tendsto t (𝓝[D] x) (𝓝[H] (t x)) :=
    (show Continuous t by unfold t; fun_prop).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun z h => show 0 ≤ 1 - ‖z.2‖ from sub_nonneg.mpr h)
  have hr (w : (E × V (q+1)) × ℝ) (hw : w.1.2 ≠ 0) : ContDiffAt ℝ ∞ r w :=
    contDiffAt_fst.fst.prodMk (((contDiffAt_const.sub contDiffAt_snd).div
      (contDiffAt_fst.snd.norm ℝ hw) (norm_ne_zero_iff.mpr hw)).smul contDiffAt_fst.snd)
  have hn' : ∀ᶠ w in 𝓝 (t x), w.1.2 ≠ 0 :=
    (continuous_fst.snd.continuousAt.eventually_ne hn)
  have hlt : ∀ᶠ w in 𝓝 (t x), w.2 < 1 :=
    continuous_snd.continuousAt.eventually (gt_mem_nhds (by simp [t,hx] : (t x).2 < 1))
  have hr' : Tendsto r (𝓝[H] (t x)) (𝓝[D] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [rt x hn] using ((hr (t x) hn).continuousAt.continuousWithinAt (s := H)).tendsto
    filter_upwards [hn'.filter_mono nhdsWithin_le_nhds,hlt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hl hp
    change ‖((1-w.2)/‖w.1.2‖) • w.1.2‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl.le)
      (norm_nonneg _)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
    exact sub_le_self _ hp
  have hmem : {w | w.1.2 ≠ 0} ∩ r ⁻¹' s ∈ 𝓝[H] (t x) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hn') (hr' hs)
  obtain ⟨g,hg,he⟩ := extend_half hmem (hf.comp
    (fun w hw => (hr w hw.1).contDiffWithinAt) (fun w hw => hw.2))
  have hnz : ∀ᶠ z in 𝓝 x, z.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hn
  refine ⟨g ∘ t,?_,?_⟩
  · filter_upwards [hnz,(show Continuous t by unfold t; fun_prop).continuousAt.eventually hg]
      with z hz h
    exact h.comp z (contDiffAt_id.prodMk (contDiffAt_const.sub (contDiffAt_snd.norm ℝ hz)))
  · filter_upwards [ht.eventually he,hnz.filter_mono nhdsWithin_le_nhds] with z hz h
    simpa only [Function.comp_apply,rt z h] using hz

end Extension

abbrev domain (p q : ℕ) := S p × V (q+1)
abbrev coords (p q : ℕ) := V p × V (q+1)

variable (A : Datum M p q)
abbrev attachment := Surgery.extend (M := M) A.a

lemma attachment_val (x : domain p q) (hx : x ∈ cut p q) :
    attachment A x = A.a (x.1,⟨x.2,hx⟩) := by
  exact congrArg (fun y => A.a (x.1,y)) (dite_eq_left (show ‖x.2‖ ≤ 1 from hx))

lemma attachment_interior (x : domain p q) (hx : x ∈ cut p q) :
    M.model.IsInteriorPoint (attachment A x) := by
  rw [attachment_val A x hx]
  exact A.inside (mem_range_self _)

lemma disk_chart_extension (x : domain p q) (hx : ‖x.2‖ = 1) :
    ∃ g : domain p q → SmoothManifolds.ModelData.Euclidean M.dim,
      (∀ᶠ y in 𝓝 x, ContMDiffAt (model p q) 𝓘(ℝ,SmoothManifolds.ModelData.Euclidean M.dim) ∞ g y) ∧
      g =ᶠ[𝓝[cut p q] x] extChartAt M.model (attachment A x) ∘ attachment A := by
  let e := extChartAt (model p q) x
  let a := attachment A
  let c := extChartAt M.model (a x)
  let B := {z : coords p q | ‖z.2‖ ≤ 1}
  have hx' : x ∈ cut p q := hx.le
  have hn : e.target ∈ 𝓝 (e x) := extChartAt_target_mem_nhds x
  have ht : Tendsto e.symm (𝓝[B] (e x)) (𝓝[cut p q] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h : ContinuousAt e.symm (e x) :=
      ((contMDiffOn_extChartAt_symm (I := model p q) (n := ∞) x).contMDiffAt hn).continuousAt
    refine ⟨?_,self_mem_nhdsWithin⟩
    simpa only [e, (extChartAt (model p q) x).left_inv (mem_extChartAt_source x)] using
      h.tendsto.mono_left (nhdsWithin_le_nhds (s := B))
  have hmc : a ⁻¹' c.source ∈ 𝓝[cut p q] x :=
    (A.smooth x hx').continuousWithinAt (extChartAt_source_mem_nhds (I := M.model) (a x))
  have hs : e.target ∩ e.symm ⁻¹' (cut p q ∩ a ⁻¹' c.source) ∈ 𝓝[B] (e x) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hn) (ht (inter_mem self_mem_nhdsWithin hmc))
  obtain ⟨g,hg,he⟩ := extend_disk (show ‖(e x).2‖ = 1 from hx) hs
    ((contMDiffOn_iff.mp A.smooth).2 x (a x))
  have hc : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have hu : Tendsto e (𝓝[cut p q] x) (𝓝[B] (e x)) :=
    hc.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)
  refine ⟨g ∘ e,?_,?_⟩
  · filter_upwards [hc.eventually hg,extChartAt_source_mem_nhds (I := model p q) x] with y hy h
    rw [extChartAt_source] at h
    exact hy.contMDiffAt.comp y (contMDiffAt_extChartAt' h)
  · filter_upwards [hu.eventually he,
      mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := model p q) x)] with y hy h
    change g (e y) = c (a (e.symm (e y))) at hy
    rw [e.left_inv h] at hy
    exact hy

open SmoothManifolds.ModelData
def SmoothNear (u : domain p q → M) (x : domain p q) :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt (model p q) M.model ∞ u y

lemma smoothNear_congr {u v : domain p q → M} {x : domain p q}
    (h : SmoothNear (M := M) u x) (e : v =ᶠ[𝓝 x] u) : SmoothNear (M := M) v x := by
  filter_upwards [h,eventually_eventually_nhds.mpr e] with y hy he
  exact hy.congr_of_eventuallyEq he

lemma smoothNear_inverse_chart (m : M) {x : domain p q}
    {g : domain p q → Euclidean M.dim}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt (model p q) 𝓘(ℝ,Euclidean M.dim) ∞ g y)
    (ht : (extChartAt M.model m).target ∈ 𝓝 (g x)) :
    SmoothNear (M := M) ((extChartAt M.model m).symm ∘ g) x := by
  have hi := (h.self_of_nhds.continuousAt).preimage_mem_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ht))
  filter_upwards [h,hi] with y hy hiy
  exact ((contMDiffOn_extChartAt_symm (I := M.model) m).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hiy)).comp y hy

lemma local_extend_coordinates (x : domain p q) (hx : x ∈ cut p q) :
    ∃ (m : M) (g : domain p q → Euclidean M.dim),
      (∀ᶠ y in 𝓝 x, ContMDiffAt (model p q) 𝓘(ℝ,Euclidean M.dim) ∞ g y) ∧
      (∀ᶠ y in 𝓝[cut p q] x, attachment A y ∈ (extChartAt M.model m).source ∧
        g y = extChartAt M.model m (attachment A y) ∧
        (extChartAt M.model m).target ∈ 𝓝 (g y)) := by
  let m := attachment A x
  let c := extChartAt M.model m
  have hsrc : ∀ᶠ y in 𝓝[cut p q] x, attachment A y ∈ c.source :=
    (A.smooth x hx).continuousWithinAt (extChartAt_source_mem_nhds m)
  have ht : c.target ∈ 𝓝 (c m) := by
    have h := extChartAt_target_mem_nhdsWithin (I := M.model) m
    rw [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint (attachment_interior A x hx))] at h
    exact h
  have he : ∃ g : domain p q → Euclidean M.dim,
      (∀ᶠ y in 𝓝 x, ContMDiffAt (model p q) 𝓘(ℝ,Euclidean M.dim) ∞ g y) ∧
      g =ᶠ[𝓝[cut p q] x] c ∘ attachment A := by
    rcases lt_or_eq_of_le (show ‖x.2‖ ≤ 1 from hx) with h|h
    · have hn : cut p q ∈ 𝓝 x := mem_of_superset
        ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds h)
        (fun y hy => show ‖y.2‖ ≤ 1 from le_of_lt hy)
      have hh := hsrc
      rw [nhdsWithin_eq_nhds.mpr hn] at hh
      refine ⟨_,?_,EventuallyEq.rfl⟩
      filter_upwards [hh,isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hn)] with y hy hi
      unfold c at hy
      rw [extChartAt_source] at hy
      exact (contMDiffAt_extChartAt' hy).comp y (A.smooth.contMDiffAt
        (mem_interior_iff_mem_nhds.mp hi))
    exact disk_chart_extension A x h
  obtain ⟨g,hg,he⟩ := he
  have h0 : g x = c m := he.eq_of_nhdsWithin hx
  rw [← h0] at ht
  have hit := hg.self_of_nhds.continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ht))
  refine ⟨m,g,hg,?_⟩
  filter_upwards [hsrc,he,mem_nhdsWithin_of_mem_nhds hit] with y hy hy' hi
  exact ⟨hy,hy',mem_interior_iff_mem_nhds.mp hi⟩

/-- A local improvement preserves the values on the entire footprint and
all the neighborhoods on which a previous extension was already smooth. -/
def Improve (s : Set (domain p q)) :=
  ∀ u : domain p q → M, EqOn u (attachment A) (cut p q) →
  ∃ v : domain p q → M, EqOn v (attachment A) (cut p q) ∧
    ∀ x ∈ cut p q, x ∈ s ∨ SmoothNear (M := M) u x → SmoothNear (M := M) v x

lemma improve_local (x : domain p q) (hx : x ∈ cut p q) :
    ∃ s ∈ 𝓝[cut p q] x, Improve A s := by
  classical
  obtain ⟨m,g,hg,he⟩ := local_extend_coordinates A x hx
  let c := extChartAt M.model m
  obtain ⟨U,hU,hxU,hu⟩ := mem_nhdsWithin.mp he
  obtain ⟨W,hW,hw,hxW⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hxU) hg)
  obtain ⟨φ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (model p q)
    hw.isClosed_compl (isClosed_singleton (x := x)) (by simpa using hxW) (n := ⊤)
  have hone : ∀ᶠ y in 𝓝 x, φ y = 1 := by simpa using h1
  refine ⟨{y | ∀ᶠ z in 𝓝 y, φ z = 1},mem_nhdsWithin_of_mem_nhds hone.eventually_nhds,?_⟩
  intro u h
  let b := fun z => φ z • (g z - c (u z)) + c (u z)
  let v := fun z => if φ z = 0 then u z else c.symm (b z)
  have values (y : domain p q) (hy : y ∈ cut p q) (hw' : y ∈ W) :
      u y ∈ c.source ∧ g y = c (u y) ∧ c.target ∈ 𝓝 (g y) := by
    rw [h hy]
    exact hu ⟨(hW hw').1,hy⟩
  have zero (y : domain p q) (hy : y ∉ W) : ∀ᶠ z in 𝓝 y, φ z = 0 :=
    (eventually_nhdsSet_iff_forall.mp h0) y hy
  have same (y : domain p q) (hy : y ∈ cut p q) (hw' : y ∈ W) : b y = g y := by
    simp [b,(values y hy hw').2.1]
  refine ⟨v,?_,?_⟩
  · intro y hy
    unfold v
    split_ifs with hφ
    · exact h hy
    have hwy : y ∈ W := by_contra fun k => hφ (zero y k).self_of_nhds
    rw [same y hy hwy,(values y hy hwy).2.1,c.left_inv (values y hy hwy).1,h hy]
  intro y hy hold
  by_cases hwy : y ∈ W
  · have hgood := values y hy hwy
    have hgs : ∀ᶠ z in 𝓝 y,
        ContMDiffAt (model p q) 𝓘(ℝ,Euclidean M.dim) ∞ g z :=
      mem_of_superset (hw.mem_nhds hwy) fun z hz => (hW hz).2
    rcases hold with hφ|hprev
    · apply smoothNear_congr (smoothNear_inverse_chart m hgs hgood.2.2)
      change ∀ᶠ z in 𝓝 y, φ z = 1 at hφ
      filter_upwards [hφ] with z hz
      change v z = c.symm (g z)
      simp [v,b,hz]
    · have hsrc : ∀ᶠ z in 𝓝 y, u z ∈ c.source :=
        hprev.self_of_nhds.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hgood.1)
      have hb : ∀ᶠ z in 𝓝 y, ContMDiffAt (model p q) 𝓘(ℝ,Euclidean M.dim) ∞ b z := by
        filter_upwards [hgs,hprev,hsrc] with z hz hu' hc
        unfold c at hc
        rw [extChartAt_source] at hc
        have hd := (contMDiffAt_extChartAt' (I := M.model) (n := ∞) hc).comp z hu'
        exact ((φ.contMDiff z).smul (hz.sub hd)).add hd
      apply smoothNear_congr (smoothNear_inverse_chart m hb (by rw [same y hy hwy]; exact hgood.2.2))
      filter_upwards [hsrc] with z hz
      change v z = c.symm (b z)
      unfold v
      split_ifs with hφ
      · simp [b,hφ,c.left_inv hz]
      rfl
  · have hprev := hold.resolve_left (fun he' =>
      zero_ne_one ((zero y hwy).self_of_nhds.symm.trans
        (show ∀ᶠ z in 𝓝 y, φ z = 1 from he').self_of_nhds))
    apply smoothNear_congr hprev
    filter_upwards [zero y hwy] with z hz
    simp [v,hz]

lemma compact_cut (p q : ℕ) : IsCompact (cut p q) := by
  have he : cut p q = (univ : Set (S p)) ×ˢ Metric.closedBall (0 : V (q+1)) 1 := by
    ext z
    simp [cut,Metric.mem_closedBall]
  rw [he]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem smooth_extension :
    ∃ u : domain p q → M, EqOn u (attachment A) (cut p q) ∧
      ∀ x ∈ cut p q, SmoothNear (M := M) u x := by
  have hi : Improve A (cut p q) := by
    refine (compact_cut p q).induction_on ?_ ?_ ?_ (improve_local A)
    · exact fun u h => ⟨u,h,fun _ _ h' => h'.resolve_left id⟩
    · intro s t hst ht u h
      obtain ⟨v,hv,he⟩ := ht u h
      exact ⟨v,hv,fun y hy h' => he y hy (h'.imp_left (@hst y))⟩
    · intro s t hs ht u h
      obtain ⟨v,hv,he⟩ := hs u h
      obtain ⟨w,hw,hf⟩ := ht v hv
      refine ⟨w,hw,fun y hy h' => hf y hy ?_⟩
      rcases h' with (h'|h')|h'
      · exact Or.inr (he y hy (.inl h'))
      · exact Or.inl h'
      · exact Or.inr (he y hy (.inr h'))
  obtain ⟨u,h,hu⟩ := hi (attachment A) (fun _ _ => rfl)
  exact ⟨u,h,fun x hx => hu x hx (.inl hx)⟩


lemma cut_unique (p q : ℕ) : UniqueMDiffOn (model p q) (cut p q) := by
  rw [show cut p q = (univ : Set (S p)) ×ˢ Metric.closedBall (0 : V (q+1)) 1 by
    ext z; simp [cut,Metric.mem_closedBall]]
  exact uniqueMDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩).uniqueMDiffOn

lemma extension_rank {u : domain p q → M} (h : EqOn u (attachment A) (cut p q))
    (x : domain p q) (hx : x ∈ cut p q) (hu : SmoothNear (M := M) u x) :
    Function.Bijective (mfderiv (model p q) M.model u x) := by
  rw [← mfderivWithin_eq_mfderiv (cut_unique p q x hx)
    (hu.self_of_nhds.mdifferentiableAt (by simp)),mfderivWithin_congr_of_mem (fun _ h' => h h') hx]
  exact (tangentSpaceCast M.model (attachment A x) (u x)).bijective.comp (A.rank x hx)

lemma inverse_euclidean {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {x : E}
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) (hb : Function.Bijective (fderiv ℝ f x)) :
    ∃ v : F → E, (∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ v y) ∧
      (∀ᶠ z in 𝓝 x, v (f z) = z) ∧ ∀ᶠ y in 𝓝 (f x), f (v y) = y := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hf := hs.self_of_nhds
  have hd : HasFDerivAt f L.toContinuousLinearMap x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f hd hn
  have hx : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd hn
  have hy : f x ∈ e.target := e.map_source hx
  have he : Tendsto e.symm (𝓝 (f x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using! (e.symm.continuousAt (e.map_source hx)).tendsto
  have hi : (fderiv ℝ f x).IsInvertible := ⟨L,rfl⟩
  refine ⟨e.symm,?_,eventually_of_mem (e.open_source.mem_nhds hx) (fun _ h => e.left_inv h),
    eventually_of_mem (e.open_target.mem_nhds hy) (fun _ h => e.right_inv h)⟩
  filter_upwards [e.open_target.mem_nhds hy,he.eventually hs,
    he.eventually ((hf.continuousAt_fderiv hn).eventually hi.eventually_nhds)] with y h h' h''
  obtain ⟨J,hJ⟩ := h''
  apply e.contDiffAt_symm (f₀' := J) h _ h'
  rw [hJ]
  exact (h'.differentiableAt (by simp)).hasFDerivAt

def Branch (M : Space) (u : domain p q → M) (x : domain p q) : Prop :=
  SmoothNear (M := M) u x ∧ ∃ v : M → domain p q,
    (∀ᶠ y in 𝓝 (u x), ContMDiffAt M.model (model p q) ∞ v y) ∧
    (∀ᶠ z in 𝓝 x, v (u z) = z) ∧ ∀ᶠ y in 𝓝 (u x), u (v y) = y

lemma Branch.eventually {u : domain p q → M} {x : domain p q} (h : Branch M u x) :
    ∀ᶠ z in 𝓝 x, Branch M u z := by
  obtain ⟨hu,v,hv,hl,hr⟩ := h
  have ht := hu.self_of_nhds.continuousAt
  filter_upwards [hu.eventually_nhds,ht.eventually hv.eventually_nhds,
    hl.eventually_nhds,ht.eventually hr.eventually_nhds] with z h1 h2 h3 h4
  exact ⟨h1,v,h2,h3,h4⟩

lemma Branch.open_at {u : domain p q → M} {x : domain p q} (h : Branch M u x) :
    map u (𝓝 x) = 𝓝 (u x) := by
  obtain ⟨hu,v,hv,hl,hr⟩ := h
  refine le_antisymm hu.self_of_nhds.continuousAt ?_
  have ht : Tendsto v (𝓝 (u x)) (𝓝 x) := by
    simpa only [hl.self_of_nhds] using hv.self_of_nhds.continuousAt.tendsto
  have h2 : map (u ∘ v) (𝓝 (u x)) ≤ map u (𝓝 x) := by
    rw [← map_map]
    exact map_mono ht
  rwa [map_congr (show u ∘ v =ᶠ[𝓝 (u x)] id from hr),map_id] at h2


lemma extension_branch {u : domain p q → M} (h : EqOn u (attachment A) (cut p q))
    (x : domain p q) (hx : x ∈ cut p q) (hu : SmoothNear (M := M) u x) :
    Branch M u x := by
  let e := extChartAt (model p q) x
  let c := extChartAt M.model (u x)
  let f := c ∘ u ∘ e.symm
  have ex : x ∈ e.source := mem_extChartAt_source x
  have cx : u x ∈ c.source := mem_extChartAt_source _
  have ef : f (e x) = c (u x) := by
    change c (u (e.symm (e x))) = _
    rw [e.left_inv ex]
  have hn : e.target ∈ 𝓝 (e x) := extChartAt_target_mem_nhds x
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have hc : ContinuousAt e.symm (e x) :=
      ((contMDiffOn_extChartAt_symm (I := model p q) (n := ∞) x).contMDiffAt hn).continuousAt
    simpa only [e.left_inv ex] using hc.tendsto
  have hs : ∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ f z := by
    filter_upwards [hn,he.eventually hu,he.eventually
      (hu.self_of_nhds.continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := M.model) (u x)))] with z hz hu' hc
    rw [extChartAt_source] at hc
    have hz' := (contMDiffOn_extChartAt_symm (I := model p q) (n := ∞) x).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
    exact ((contMDiffAt_extChartAt' (I := M.model) hc).comp z (hu'.comp z hz')).contDiffAt
  have hb := extension_rank A h x hx hu
  rw [mfderiv, ite_eq_left (hu.self_of_nhds.mdifferentiableAt (by simp)),
    fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint
      BoundarylessManifold.isInteriorPoint)] at hb
  obtain ⟨g,hg,hl,hr⟩ := inverse_euclidean hs hb
  rw [ef] at hg hr
  have h0 : g (c (u x)) = e x := ef ▸ hl.self_of_nhds
  have hc : ContinuousAt c (u x) := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have hgc : Tendsto (g ∘ c) (𝓝 (u x)) (𝓝 (e x)) := by
    simpa only [h0] using hg.self_of_nhds.continuousAt.tendsto.comp hc.tendsto
  refine ⟨hu,e.symm ∘ g ∘ c,?_,?_,?_⟩
  · filter_upwards [hc.eventually hg,hgc hn,extChartAt_source_mem_nhds (I := M.model) (u x)]
      with y hy hy' hcy
    rw [extChartAt_source] at hcy
    exact ((contMDiffOn_extChartAt_symm (I := model p q) x).contMDiffAt
      (extChartAt_target_mem_nhds' hy')).comp y
        (hy.contMDiffAt.comp y (contMDiffAt_extChartAt' hcy))
  · have ht : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
    filter_upwards [ht.eventually hl,extChartAt_source_mem_nhds (I := model p q) x] with z hz hze
    change g (c (u (e.symm (e z)))) = e z at hz
    rw [e.left_inv hze] at hz
    change e.symm (g (c (u z))) = z
    rw [hz,e.left_inv hze]
  · have ht := hu.self_of_nhds.continuousAt.tendsto.comp (he.comp hgc)
    filter_upwards [hc.eventually hr,ht (extChartAt_source_mem_nhds (I := M.model) (u x)),
      extChartAt_source_mem_nhds (I := M.model) (u x)] with y hy hy' hcy
    exact c.injOn hy' hcy hy

lemma injective_extension :
    ∃ (u : domain p q → M) (U : Set (domain p q)), IsOpen U ∧ cut p q ⊆ U ∧
      EqOn u (attachment A) (cut p q) ∧ InjOn u U ∧ ∀ x ∈ U, Branch M u x := by
  obtain ⟨u,h,hu⟩ := smooth_extension A
  have hi : InjOn u (cut p q) := by
    intro x hx y hy e
    rw [h hx,h hy,attachment_val A x hx,attachment_val A y hy] at e
    have eq := A.embedding.injective e
    exact Prod.ext (congrArg (fun z : Foot p q => z.1) eq) (congrArg (fun z : Foot p q => z.2.val) eq)
  have hb (x) (hx : x ∈ cut p q) := extension_branch A h x hx (hu x hx)
  have hl (x) (hx : x ∈ cut p q) : ∃ s ∈ 𝓝 x, InjOn u s := by
    obtain ⟨_,v,_,hv,_⟩ := hb x hx
    exact ⟨{z | v (u z) = z},hv,fun y hy z hz e =>
      Eq.trans (Eq.symm hy) ((congrArg v e).trans hz)⟩
  obtain ⟨W,ho,hs,hw⟩ := hi.exists_isOpen_superset (compact_cut p q)
    (fun x hx => (hu x hx).self_of_nhds.continuousAt) hl
  exact ⟨u,W ∩ interior {x | Branch M u x},ho.inter isOpen_interior,
    fun x hx => ⟨hs hx,mem_interior_iff_mem_nhds.mpr (hb x hx).eventually⟩,
    h,hw.mono inter_subset_left,fun _ hx => (interior_subset (s := {x | Branch M u x})) hx.2⟩


abbrev ambientSpace (p q : ℕ) := V (p+1) × V (q+1)
def inc (x : domain p q) : ambientSpace p q := (x.1.val,x.2)

lemma smooth_inc (p q : ℕ) :
    ContMDiff (model p q) 𝓘(ℝ,ambientSpace p q) ∞ (@inc p q) := by
  have : Fact (Module.finrank ℝ (V (p+1)) = p+1) := ⟨by simp [V]⟩
  exact (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd

def normalizeFirst (x : S p) (w : ambientSpace p q) : domain p q :=
  (if h : w.1 = 0 then x else
    ⟨‖w.1‖⁻¹ • w.1,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩, w.2)

lemma normalize_inc (x : S p) (w : domain p q) : normalizeFirst x (inc w) = w := by
  have h := mem_sphere_zero_iff_norm.mp w.1.property
  have hn : w.1.val ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  simp [normalizeFirst,inc,hn,h]

lemma smooth_normalize (x : S p) {w : ambientSpace p q} (hw : w.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ,ambientSpace p q) (model p q) ∞ (normalizeFirst x) w := by
  let U : TopologicalSpace.Opens (ambientSpace p q) :=
    ⟨{z | z.1 ≠ 0},isOpen_ne_fun continuous_fst continuous_const⟩
  let g := fun z : U => ‖z.val.1‖⁻¹ • z.val.1
  have hg : ContMDiff 𝓘(ℝ,ambientSpace p q) 𝓘(ℝ,V (p+1)) ∞ g := by
    intro z
    have h : ContDiffAt ℝ ∞ (fun y : ambientSpace p q => ‖y.1‖⁻¹ • y.1) z.val :=
      ((contDiffAt_fst.norm ℝ z.property).inv (norm_ne_zero_iff.mpr z.property)).smul contDiffAt_fst
    exact h.contMDiffAt.comp z (contMDiff_subtype_val z)
  have hge (z : U) : g z = (normalizeFirst x z.val).1.val := by
    have h : z.val.1 ≠ 0 := z.property
    simp [g,normalizeFirst,h]
  have hs (z : U) : g z ∈ Metric.sphere (0 : V (p+1)) 1 := by
    rw [hge]
    exact (normalizeFirst x z.val).1.property
  have : Fact (Module.finrank ℝ (V (p+1)) = p+1) := ⟨by simp [V]⟩
  have h1 : ContMDiff 𝓘(ℝ,ambientSpace p q) 𝓘(ℝ,V p) ∞
      (fun z : U => (normalizeFirst x z.val).1) := by
    rw [show (fun z : U => (normalizeFirst x z.val).1) = Set.codRestrict g _ hs by
      funext z; exact Subtype.ext (hge z).symm]
    exact hg.codRestrict_sphere hs
  rw [← contMDiffAt_subtype_iff (x := (⟨w,hw⟩ : U))]
  exact (h1 _).prodMk ((contDiffAt_snd (𝕜 := ℝ) (n := ∞)).contMDiffAt.comp _
    (contMDiff_subtype_val _))


open Atlas
section Plots
variable {d : ℕ} {s : Set (Euclidean d)} {x : s}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma plot_comp_near {g : s → E} {f : s → F} (h : Plot g x) {H : E → F}
    (hd : ∀ᶠ z in 𝓝 (g x), ContDiffAt ℝ ∞ H z) (he : H ∘ g =ᶠ[𝓝 x] f) : Plot f x := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hd
  exact h.comp ho hx (fun z hz => (show ContDiffAt ℝ ∞ H z from hU hz).contDiffWithinAt) he

lemma inc_ne (w : domain p q) : (inc w).1 ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp w.1.property).trans_ne one_ne_zero)

lemma domain_cont {g : s → domain p q} (h : Plot (inc ∘ g) x) : ContinuousAt g x := by
  let j := normalizeFirst (q := q) (g x).1
  have e : j ∘ (inc ∘ g) = g := funext fun _ => normalize_inc _ _
  exact ((smooth_normalize (g x).1 (inc_ne (g x))).continuousAt.comp (f := inc ∘ g) h.cont).congr
    (EventuallyEq.of_eq e)

lemma smooth_plot {g : s → domain p q} {u : domain p q → M}
    (hu : SmoothNear (M := M) u (g x)) (h : Plot (inc ∘ g) x) :
    charts M.presentation s (u ∘ g) x := by
  let j := normalizeFirst (q := q) (g x).1
  let c := extChartAt M.model (u (g x))
  have ht : Tendsto j (𝓝 (inc (g x))) (𝓝 (g x)) := by
    simpa only [normalize_inc] using (smooth_normalize (g x).1 (inc_ne (g x))).continuousAt.tendsto
  have hn : ∀ᶠ z in 𝓝 (inc (g x)), z.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne (inc_ne _)
  have hd : ∀ᶠ z in 𝓝 (inc (g x)), ContDiffAt ℝ ∞ (c ∘ u ∘ j) z := by
    filter_upwards [hn,ht.eventually hu,ht.eventually
      (hu.self_of_nhds.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds
        (I := M.model) (u (g x))))] with z hz hu' hsrc
    rw [extChartAt_source] at hsrc
    exact ((contMDiffAt_extChartAt' (I := M.model) hsrc).comp z
      (hu'.comp z (smooth_normalize (g x).1 hz))).contDiffAt
  apply chartPlot (hu.self_of_nhds.continuousAt.comp (domain_cont h))
  apply plot_comp_near h hd
  exact Eventually.of_forall fun z => congrArg (c ∘ u) (normalize_inc _ (g z))

lemma inverse_plot {g : s → domain p q} {u : domain p q → M}
    (hu : Branch M u (g x)) (hi : M.model.IsInteriorPoint (u (g x)))
    (hc : ContinuousAt g x) (h : charts M.presentation s (u ∘ g) x) : Plot (inc ∘ g) x := by
  obtain ⟨_,v,hv,hl,_⟩ := hu
  let c := extChartAt M.model (u (g x))
  have ht : c.target ∈ 𝓝 (c (u (g x))) := by
    have h0 := extChartAt_target_mem_nhdsWithin (I := M.model) (u (g x))
    rwa [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint hi)] at h0
  have htc : Tendsto c.symm (𝓝 (c (u (g x)))) (𝓝 (u (g x))) := by
    have hd : ContinuousAt c.symm (c (u (g x))) :=
      ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) _).contMDiffAt ht).continuousAt
    simpa only [c.left_inv (mem_extChartAt_source _)] using hd.tendsto
  have hd : ∀ᶠ z in 𝓝 (c (u (g x))), ContDiffAt ℝ ∞ (inc ∘ v ∘ c.symm) z := by
    filter_upwards [htc.eventually hv,isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ht)]
      with z hz hz'
    exact ((smooth_inc p q _).comp z (hz.comp z
      ((contMDiffOn_extChartAt_symm (I := M.model) _).contMDiffAt
        (mem_interior_iff_mem_nhds.mp hz')))).contDiffAt
  apply plot_comp_near (plotChart h) hd
  filter_upwards [hc.eventually hl,h.1.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := M.model) (u (g x)))] with z hz hs
  change inc (v (c.symm (c (u (g z))))) = inc (g z)
  change u (g z) ∈ c.source at hs
  rw [c.left_inv hs,hz]

end Plots

section Radial

abbrev Band (p q : ℕ) (w : ℝ) := RingFace p q × Ioo (-w) w

def polar (z : RingFace p q × ℝ) : domain p q :=
  (z.1.1,(1+z.2) • z.1.2.val)
def radialPoint {w : ℝ} (z : Band p q w) : domain p q := polar (z.1,z.2.val)
def bandInc {w : ℝ} (z : Band p q w) : V (p+1) × V (q+1) × ℝ :=
  (z.1.1.val,z.1.2.val,z.2.val)

lemma radial_open {w : ℝ} (hw : w < 1) :
    IsOpenEmbedding (@radialPoint p q w) := by
  let add : Ioo (-w) w → Ioi (0:ℝ) :=
    fun t => ⟨1+t.val,by change 0 < 1 + t.val; linarith [t.property.1]⟩
  have h : IsOpenEmbedding add :=
    IsOpenEmbedding.of_comp add isOpen_Ioi.isOpenEmbedding_subtypeVal
      ((Homeomorph.addLeft (1:ℝ)).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hr := (isClosed_singleton (x := (0 : V (q+1)))).isOpen_compl.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd (V (q+1))).symm.isOpenEmbedding.comp
      ((IsOpenEmbedding.id (X := S q)).prodMap h))
  exact ((IsOpenEmbedding.id (X := S p)).prodMap hr).comp
    (Homeomorph.prodAssoc (S p) (S q) (Ioo (-w) w)).isOpenEmbedding

lemma radial_plot {d : ℕ} {s : Set (Euclidean d)} {x : s} {w : ℝ} (hw : w < 1)
    (f : s → Band p q w) :
    Plot (bandInc ∘ f) x ↔ Plot (inc ∘ radialPoint ∘ f) x := by
  let r := fun z : V (p+1) × V (q+1) × ℝ => (z.1,(1+z.2.2) • z.2.1)
  let l := fun z : ambientSpace p q => (z.1,‖z.2‖⁻¹ • z.2,‖z.2‖-1)
  have pos (z : Band p q w) : -1 < z.2.val := by linarith [z.2.property.1]
  have hn (z : Band p q w) : ‖(inc (radialPoint z)).2‖ = 1+z.2.val :=
    scaled_norm z.1.2 (pos z)
  have he (z : Band p q w) : l (inc (radialPoint z)) = bandInc z := by
    unfold l
    rw [hn]
    have h : 1+z.2.val ≠ 0 := by linarith [pos z]
    simp [inc,radialPoint,polar,bandInc,inv_smul_smul₀ h]
  constructor
  · intro h
    have hd : ContDiff ℝ ∞ r := by unfold r; fun_prop
    exact h.comp isOpen_univ trivial hd.contDiffOn EventuallyEq.rfl
  · intro h
    have hne : (inc (radialPoint (f x))).2 ≠ 0 := norm_ne_zero_iff.mp
      (by rw [hn]; linarith [pos (f x)])
    have hd : ContDiffOn ℝ ∞ l {z | z.2 ≠ 0} := by
      intro z hz
      have ht : ContDiffAt ℝ ∞ (@Prod.snd (V (p+1)) (V (q+1))) z := contDiffAt_snd
      have hnorm := ht.norm ℝ hz
      exact (contDiffAt_fst.prodMk (((hnorm.inv (norm_ne_zero_iff.mpr hz)).smul ht).prodMk
        (hnorm.sub contDiffAt_const))).contDiffWithinAt
    exact h.comp (isOpen_ne_fun continuous_snd continuous_const) hne hd
      (Eventually.of_forall fun y => he (f y))

lemma exists_band {U : Set (domain p q)} (ho : IsOpen U) (hs : cut p q ⊆ U) :
    ∃ w : ℝ, w ∈ Ioo (0:ℝ) 1 ∧ ∀ z : Band p q w, radialPoint z ∈ U := by
  have hc : Continuous (@polar p q) := by unfold polar; fun_prop
  have h : (univ : Set (RingFace p q)) ×ˢ {(0:ℝ)} ⊆ polar ⁻¹' U := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    apply hs
    simp [cut,polar,mem_sphere_zero_iff_norm.mp z.2.property]
  obtain ⟨V,W,_,hw,hv,hw0,hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (ho.preimage hc) h
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hw0 rfl))
  refine ⟨min ε (1/2),⟨by positivity,lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,?_⟩
  intro z
  apply hsub (show (z.1,z.2.val) ∈ V ×ˢ W from ⟨hv trivial,hball ?_⟩)
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [z.2.property.1,z.2.property.2,min_le_left ε (1/2:ℝ)]

/-- The same extension works for every prescribed old boundary collar.
The outward part of the strip misses the entire attaching footprint. -/
theorem germs_with_side (B : Space) (i : BoundaryMarking B M)
    (hi : range i.incl = M.model.boundary M) (c : CollarChart i) :
    ∃ G : Germs A, G.B = B ∧ HEq G.side i ∧ HEq G.product c ∧
      (∀ z, G.radial z ∈ M.model.interior M) ∧
      ∀ z, 0 < z.2.val → G.radial z ∉ range A.a := by
  obtain ⟨u,U,ho,hs,he,hinj,hb⟩ := injective_extension A
  let O := U ∩ interior (u ⁻¹' M.model.interior M)
  have hos : cut p q ⊆ O := by
    intro x hx
    refine ⟨hs hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hi' : u x ∈ M.model.interior M := by
      rw [he hx]
      exact attachment_interior A x hx
    exact (hb x (hs hx)).1.self_of_nhds.continuousAt.preimage_mem_nhds
      ((M.model.isOpen_interior (n := ∞) (by simp)).mem_nhds hi')
  obtain ⟨w,hw,hr⟩ := exists_band (ho.inter isOpen_interior) hos
  let j := @radialPoint p q w
  have hj : IsOpenEmbedding j := radial_open hw.2
  have hjU (z) : j z ∈ U := (hr z).1
  have hji (z) : u (j z) ∈ M.model.interior M :=
    (interior_subset (s := u ⁻¹' M.model.interior M)) (hr z).2
  have hbr (z) : Branch M u (j z) := hb _ (hjU z)
  have hj' : IsOpenEmbedding (u ∘ j) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_iff_continuousAt.mpr fun z =>
        (hbr z).1.self_of_nhds.continuousAt.comp hj.continuous.continuousAt
    · exact fun a b h => hj.injective (hinj (hjU a) (hjU b) h)
    · apply isOpenMap_iff_nhds_le.mpr
      intro z
      rw [← map_map,hj.map_nhds_eq,(hbr z).open_at]
      exact le_rfl
  have hp : openProduct (ambient (@bandInc p q w)) (charts M.presentation) (u ∘ j) := by
    refine ⟨hj',?_⟩
    intro z d s f x _
    change Plot (bandInc ∘ f) x ↔ charts M.presentation s (u ∘ (j ∘ f)) x
    rw [radial_plot hw.2]
    constructor
    · exact smooth_plot (hbr (f x)).1
    intro h
    have hc : ContinuousAt f x := hj'.isInducing.continuousAt_iff.mpr h.1
    exact inverse_plot (hbr (f x)) (hji (f x)) (hj.continuous.continuousAt.comp hc) h
  have ha (z : Band p q w) (y : D q) (hy : y.val = (1+z.2.val) • z.1.2.val) :
      (u ∘ j) z = A.a (z.1.1,y) := by
    have h : j z = (z.1.1,y.val) := Prod.ext rfl hy.symm
    have hcut : (z.1.1,y.val) ∈ cut p q := y.property
    rw [Function.comp_apply,h,he hcut,attachment_val A _ hcut]
  let G : Germs A := ⟨w,hw,u ∘ j,hp,ha,B,i,hi,c⟩
  refine ⟨G,rfl,HEq.rfl,HEq.rfl,hji,?_⟩
  intro z hz
  rintro ⟨y,hy⟩
  have hcut : (y.1,y.2.val) ∈ cut p q := y.2.property
  have ey : u (y.1,y.2.val) = u (j z) := by
    rw [he hcut,attachment_val A _ hcut]
    exact hy
  have eq := hinj (hs hcut) (hjU z) ey
  have hn : ‖y.2.val‖ = 1+z.2.val :=
    (congrArg (fun v : domain p q => ‖v.2‖) eq).trans
      (scaled_norm z.1.2 (by linarith))
  linarith [y.2.property]

end Radial
end IndexGeometry.TOP08.Rounding

namespace IndexGeometry.TOP08.Rounding
open Geometry Filter Topology SmoothManifolds.ModelData
open SmoothManifolds.CollarData SmoothManifolds.BoundaryData
open IndexGeometry.TOP05.Collars IndexGeometry.TOP05.CollarSpec
open IndexGeometry.GEO12.Support.AtlasComparison
open scoped Manifold

def euclideanModel (n : ℕ) :
    ModelWithCorners ℝ (Euclidean n) (ModelSpace n .euclidean) :=
  let e : PartialEquiv (ModelSpace n .euclidean) (Euclidean n) := {
    toFun := Subtype.val
    invFun := fun y => ⟨y,trivial⟩
    source := univ
    target := univ
    map_source' := fun _ _ => trivial
    map_target' := fun _ _ => trivial
    left_inv' := fun _ _ => rfl
    right_inv' := fun _ _ => rfl }
  ModelWithCorners.ofConvexRange e rfl convex_univ continuous_subtype_val
    (continuous_id.subtype_mk _) (by simp [e])

/-- Boundary charts chosen by restricting the preferred ambient charts.
The last variable in the product coordinates is collar time. -/
structure BoundaryBase (W : Space) where
  B : Space
  dim : W.dim = B.dim + 1
  e : B ≃ₜ Boundary W
  empty : B.model.boundary B = ∅
  smooth : GEO12.Smooth B W (fun x => (e x).val)
  proj : Euclidean W.dim →L[ℝ] Euclidean B.dim
  J : (Euclidean B.dim × ℝ) ≃L[ℝ] Euclidean (W.dim-1+1)
  recover : ∀ x : B, ∀ᶠ y in 𝓝 x,
    proj (extChartAt W.model (e x).val (e y).val) = extChartAt B.model x y
  product : ∀ x : B, ∀ᶠ y in 𝓝 x, ∀ t : CollarTime,
    collarCoordinates (S := W.presentation) (chartAt (CSpace W) (e x).val) (e y,t) =
      J (extChartAt B.model x y,t.val)

lemma boundary_base (W : Space) (hw : 0 < W.dim) : Nonempty (BoundaryBase W) := by
  classical
  cases W with
  | @mk d k X top S I inc C comp reg =>
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ hw)
    | succ n =>
      let W : Space := @GEO12.Manifold.mk (n+1) k X top S I inc C comp reg
      obtain ⟨T,hi,hf⟩ := SmoothManifolds.exists_boundary_smoothManifold S
      have hrest (p : intrinsicBoundary S) :=
        hf (chartAt (ModelSpace (n+1) k) p.val) (comp (chart_mem_atlas _ _))
          ⟨p,mem_chart_source _ _⟩
      choose b hb hr using hrest
      let D : ChartedSpace (ModelSpace n .euclidean) (intrinsicBoundary S) := {
        atlas := T.smoothStructure.val
        chartAt := b
        mem_chart_source := fun x => by rw [(hr x).1]; exact mem_chart_source _ _
        chart_mem_atlas := hb }
      have hreg : @IsManifold ℝ _ _ _ _ _ _ (euclideanModel n) ∞ (intrinsicBoundary S) _
          D := by
        refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (euclideanModel n) ∞
          (intrinsicBoundary S) _ D ?_
        intro a a' ha ha'
        exact transition_smooth (fun _ => rfl) (T.smoothStructure.property.1.2 a ha a' ha').1
      let B : Space := @GEO12.Manifold.mk n .euclidean (intrinsicBoundary S) inferInstance T (euclideanModel n)
        (fun _ => rfl) D Subset.rfl hreg
      let e : B ≃ₜ Boundary W := Homeomorph.refl _
      have hnb : B.model.boundary B = ∅ := by
        rw [Atlas.boundary B]
        exact SmoothManifolds.intrinsicBoundary_euclidean T
      let proj : Euclidean (n+1) →L[ℝ] Euclidean n :=
        (ContinuousLinearMap.fst ℝ (Euclidean n) ℝ).comp (Atlas.splitLast n).toContinuousLinearMap
      refine ⟨⟨B,rfl,e,hnb,smoothOfGenome (M := B) (N := W) hi,proj,(Atlas.splitLast n).symm,?_,?_⟩⟩
      · intro x
        filter_upwards [(b x).open_source.mem_nhds (show x ∈ (b x).source from
          @mem_chart_source _ _ _ _ D x)] with y hy
        funext i
        rw [ext_value]
        change proj (I (chartAt (ModelSpace (n+1) k) (e x).val (e y).val)) i = _
        rw [inc]
        exact ((hr x).2.2 y hy i).symm
      · intro x
        filter_upwards [(b x).open_source.mem_nhds (show x ∈ (b x).source from
          @mem_chart_source _ _ _ _ D x)] with y hy
        intro t
        rw [ext_value]
        exact congrArg (fun a : Euclidean n => (Atlas.splitLast n).symm (a,t.val))
          (funext fun i => ((hr x).2.2 y hy i).symm)


namespace BoundaryBase
variable {W : Space} (D : BoundaryBase W)
def incl (x : D.B) : W := (D.e x).val

lemma full : range D.incl = W.model.boundary W := by
  rw [Atlas.boundary]
  exact (show D.incl = Subtype.val ∘ D.e from rfl) ▸
    (by rw [range_comp,D.e.surjective.range_eq,image_univ]; exact Subtype.range_val)

lemma embedding : GEO12.Embedding D.B W D.incl := by
  refine ⟨⟨D.smooth,?_⟩,IsEmbedding.subtypeVal.comp D.e.isEmbedding⟩
  intro x
  let f := D.proj ∘ extChartAt W.model (D.incl x)
  have hs : ContMDiffAt W.model 𝓘(ℝ,Euclidean D.B.dim) ∞ f (D.incl x) :=
    D.proj.contDiff.contDiffAt.contMDiffAt.comp _ contMDiffAt_extChartAt
  have he : f ∘ D.incl =ᶠ[𝓝 x] extChartAt D.B.model x := D.recover x
  have hh := he.mfderiv_eq (I := D.B.model) (I' := 𝓘(ℝ,Euclidean D.B.dim))
  rw [mfderiv_comp x (hs.mdifferentiableAt (by simp))
    ((D.smooth x).mdifferentiableAt (by simp)),mfderiv_extChartAt_self] at hh
  intro a b h
  have e := congrArg (fun L => L a) hh
  have e' := congrArg (fun L => L b) hh
  simp only [ContinuousLinearMap.comp_apply,h] at e e'
  exact e.symm.trans e'

def marking : BoundaryMarking D.B W where
  dim := D.dim
  noBoundary := D.empty
  incl := D.incl
  embedding := D.embedding
  face := ⟨univ,isOpen_univ,by rw [univ_inter,D.full]⟩

variable (c : TOP05.CollarSpec.Collar W)

open scoped Classical in
def clock (s : ℝ) : CollarTime := if h : s ∈ Ico (0:ℝ) 1 then ⟨s,h⟩ else timeZero

lemma clock_eq {s : ℝ} (h : s ∈ Ico (0:ℝ) 1) : (clock s).val = s := by simp [clock,h]

def arg (z : D.B × ℝ) : CollarSource W.presentation := (D.e z.1,clock z.2)
def enter (z : D.B × ℝ) : W := (c.toHomeomorph (D.arg z)).val

lemma forward : ContMDiffOn (D.B.model.prod 𝓘(ℝ)) W.model ∞ (D.enter c)
    {z | z.2 ∈ Ico (0:ℝ) 1} := by
  intro x hx
  let U := {z : D.B × ℝ | z.2 ∈ Ico (0:ℝ) 1}
  have ht : ContinuousWithinAt D.arg U x := by
    have hs : ContinuousWithinAt (fun z : D.B × ℝ => clock z.2) U x := by
      apply tendsto_subtype_rng.mpr
      rw [clock_eq hx]
      exact (continuous_snd.continuousWithinAt.tendsto).congr'
        (eventually_of_mem self_mem_nhdsWithin fun _ h => (clock_eq h).symm)
    exact (D.e.continuous.comp continuous_fst).continuousWithinAt.prodMk hs
  have hc : ContinuousWithinAt (D.enter c) U x :=
    (continuous_subtype_val.comp c.toHomeomorph.continuous).continuousAt.comp_continuousWithinAt ht
  apply contMDiffWithinAt_iff_target.mpr
  refine ⟨hc,?_⟩
  let a := chartAt (CSpace W) (D.e x.1).val
  let b := chartAt (CSpace W) (D.enter c x)
  obtain ⟨V,hV,hxV,F,hF,he⟩ := c.smooth_forward a b
    (W.compatible (chart_mem_atlas _ _)) (W.compatible (chart_mem_atlas _ _))
      (D.arg x) (mem_chart_source _ _) (mem_chart_source _ _)
  let g := fun z : D.B × ℝ => D.J (extChartAt D.B.model x.1 z.1,z.2)
  have hg : ContMDiffAt (D.B.model.prod 𝓘(ℝ)) 𝓘(ℝ,Euclidean (W.dim-1+1)) ∞ g x :=
    D.J.contDiff.contDiffAt.contMDiffAt.comp x
      ((contMDiffAt_extChartAt.comp x contMDiffAt_fst).prodMk_space contMDiffAt_snd)
  have harg : ∀ᶠ z in 𝓝[U] x, collarCoordinates a (D.arg z) = g z := by
    filter_upwards [(continuous_fst.continuousWithinAt (s := U) (x := x)).tendsto.eventually
      (D.product x.1),self_mem_nhdsWithin] with z hz hu
    exact (hz (clock z.2)).trans (by rw [clock_eq hu])
  have hv : g x ∈ V := by rw [← harg.self_of_nhdsWithin hx]; exact hxV
  apply ((hF.contDiffAt (hV.mem_nhds hv)).contMDiffAt.comp x hg).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [ht.tendsto.eventually he,harg] with z hz heq
  change F (collarCoordinates a (D.arg z)) = (b (D.enter c z)).val at hz
  rw [heq] at hz
  exact (ext_value _ _).trans hz.symm

def patch (c : TOP05.CollarSpec.Collar W) : TopologicalSpace.Opens W :=
  ⟨c.neighborhood,c.isOpen_neighborhood⟩

def coord (y : patch c) : D.B × ℝ :=
  (D.e.symm (c.toHomeomorph.symm y).1,(c.toHomeomorph.symm y).2.val)

lemma backward : ContMDiff W.model (D.B.model.prod 𝓘(ℝ)) ∞ (D.coord c) := by
  intro y
  let a := chartAt (CSpace W) (c.toHomeomorph.symm y).1.val
  let b := chartAt (CSpace W) y.val
  obtain ⟨U,hU,hy,F,hF,he⟩ := c.smooth_inverse b a
    (W.compatible (chart_mem_atlas _ _)) (W.compatible (chart_mem_atlas _ _)) y
    (mem_chart_source _ _) (mem_chart_source _ _)
  have hc : Continuous (D.coord c) :=
    (D.e.symm.continuous.comp c.toHomeomorph.symm.continuous.fst).prodMk
      (continuous_subtype_val.comp c.toHomeomorph.symm.continuous.snd)
  let g := fun z : patch c => extChartAt W.model y.val z.val
  have hg : ContMDiffAt W.model 𝓘(ℝ,Euclidean W.dim) ∞ g y :=
    contMDiffAt_extChartAt.comp y (contMDiff_subtype_val y)
  have hv : g y ∈ U := by unfold g; rw [ext_value]; exact hy
  have ht := (hF.contDiffAt (hU.mem_nhds hv)).contMDiffAt.comp y hg
  let k := fun z : patch c => (extChartAt D.B.model (D.coord c y).1 (D.coord c z).1,(D.coord c z).2)
  have hk : ContMDiffAt W.model 𝓘(ℝ,Euclidean D.B.dim × ℝ) ∞ k y := by
    apply (D.J.symm.contDiff.contDiffAt.contMDiffAt.comp y ht).congr_of_eventuallyEq
    filter_upwards [he,hc.fst.continuousAt.eventually (D.product (D.coord c y).1)] with z hz hp
    have e := hp (c.toHomeomorph.symm z).2
    change collarCoordinates (S := W.presentation)
      (chartAt (CSpace W) (D.e (D.coord c y).1).val)
      (D.e (D.coord c z).1,(c.toHomeomorph.symm z).2) = D.J (k z) at e
    have ee (w : patch c) : D.e (D.coord c w).1 = (c.toHomeomorph.symm w).1 :=
      D.e.apply_symm_apply _
    rw [ee,ee] at e
    change F (b z.val).val = collarCoordinates a (c.toHomeomorph.symm z) at hz
    change k z = D.J.symm (F (extChartAt W.model y.val z.val))
    rw [ext_value,show F (b z.val).val = D.J (k z) from hz.trans e,D.J.symm_apply_apply]
  have h1 := (contMDiffAt_prod_module_iff _).mp hk
  exact (contMDiffAt_iff_target.mpr ⟨hc.fst.continuousAt,h1.1⟩).prodMk h1.2


def collar : CollarChart D.marking where
  width := 1
  positive := one_pos
  enter := D.enter c
  zero x := by
    have h : clock 0 = timeZero := Subtype.ext (clock_eq ⟨le_rfl,one_pos⟩)
    unfold enter arg
    rw [h,c.zero_section]
    rfl
  smooth := D.forward c
  patch := patch c
  into z _ := (c.toHomeomorph (D.arg z)).property
  inside z hz := by
    apply interior_coord
    intro h
    let x : Boundary W := ⟨D.enter c z,h⟩
    have he : (x,timeZero) = D.arg z :=
      c.toHomeomorph.injective (Subtype.ext (c.zero_section x))
    have ht : (0:ℝ) = (clock z.2).val :=
      congrArg (fun t : CollarSource W.presentation => t.2.val) he
    rw [clock_eq ⟨hz.1.le,hz.2⟩] at ht
    exact hz.1.ne ht
  coord := D.coord c
  inverseSmooth := D.backward c
  bounds y := (c.toHomeomorph.symm y).2.property
  left z hz := by
    change (D.e.symm (c.toHomeomorph.symm (c.toHomeomorph (D.arg z))).1,
      (c.toHomeomorph.symm (c.toHomeomorph (D.arg z))).2.val) = z
    rw [c.toHomeomorph.symm_apply_apply]
    exact Prod.ext (D.e.symm_apply_apply _) (clock_eq hz)
  right y := by
    have h : D.arg (D.coord c y) = c.toHomeomorph.symm y :=
      Prod.ext (D.e.apply_symm_apply _) (Subtype.ext (clock_eq (c.toHomeomorph.symm y).2.property))
    unfold enter
    rw [h]
    exact congrArg (fun z : c.neighborhood => z.val) (c.toHomeomorph.apply_symm_apply y)

end BoundaryBase

lemma full_collar (W : Space) (hw : 0 < W.dim) :
    ∃ (B : Space) (i : BoundaryMarking B W), range i.incl = W.model.boundary W ∧
      Nonempty (CollarChart i) := by
  obtain ⟨D⟩ := boundary_base W hw
  obtain ⟨c⟩ := TOP05.Collars.collars W
  exact ⟨D.B,D.marking,D.full,⟨D.collar c⟩⟩

theorem germs {M : Space} {p q : ℕ} (A : Datum M p q) :
    ∃ G : Germs A, (∀ z, G.radial z ∈ M.model.interior M) ∧
      ∀ z, 0 < z.2.val → G.radial z ∉ range A.a := by
  obtain ⟨B,i,hi,⟨c⟩⟩ := full_collar M (by rw [A.dim]; omega)
  obtain ⟨G,_,_,_,h⟩ := germs_with_side A B i hi c
  exact ⟨G,h⟩

end IndexGeometry.TOP08.Rounding

namespace IndexGeometry.TOP08.Rounding
open Geometry Surgery Filter Topology

variable {M : Space} {p q : ℕ} {A : Datum M p q} (G : Germs A)

def OutwardFree : Prop := ∀ z, 0 < z.2.val → G.radial z ∉ range A.a

def rimRegion (r : ℝ) : Set (Trace A) :=
  {b | ∃ (z : RingFace p q) (u : Plane), |u.1| < r ∧ |u.2| < r ∧ corner A G z u b}

lemma disk_angular {n : ℕ} (x : D n) (hx : 0 < ‖x.val‖) :
    ∃ z : S n, x.val = (1+(‖x.val‖-1)) • z.val := by
  refine ⟨⟨‖x.val‖⁻¹ • x.val,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
  · simp [show 1+(‖x.val‖-1) = ‖x.val‖ by ring,smul_inv_smul₀ hx.ne']

lemma cylinder_rim {r : ℝ} (hr : r < G.width) (y : M × unitInterval) :
    cylinder A y ∈ rimRegion G r ↔
    y.1 ∈ G.radial '' {w | |w.2.val| < r} ∧ 1-r < y.2.val := by
  constructor
  · rintro ⟨z,u,h1,h2,⟨v,t,hv,ht,h⟩|⟨w,hx,hy,h⟩⟩
    · have e := (trace_legs A).1.injective h
      subst y
      exact ⟨⟨(z,v),by change |v.val| < r; rwa [hv],rfl⟩,
        show 1-r < t.val by linarith [(abs_lt.mp h2).2]⟩
    · have hi := ((edge_closed p).prodMap (IsClosedEmbedding.id (X := D q))).injective
      obtain ⟨b,hb,hw⟩ := (glued_meet (f := fun z => (A.a z,(1 : unitInterval)))
        hi y w).mp h
      have hu2 : u.2 = 0 := by
        have hn : ‖w.1.val‖ = 1 := by
          rw [show w.1 = edge b.1 from congrArg Prod.fst hw]
          exact mem_sphere_zero_iff_norm.mp b.1.property
        rw [hx,scaled_norm _ (by linarith [G.small.2,(abs_lt.mp h2).1])] at hn
        linarith
      let v : Ioo (-G.width) G.width := ⟨u.1,abs_lt.mp (h1.trans hr)⟩
      have eq := (trace_legs A).1.injective (h.trans
        (on_wall G z v w (by rwa [hu2] at hx) hy).symm)
      rw [eq]
      exact ⟨⟨(z,v),h1,rfl⟩,show 1-r < (1:ℝ) by linarith [abs_nonneg u.1]⟩
  · rintro ⟨⟨⟨z,v⟩,hv,he⟩,ht⟩
    refine ⟨z,(v.val,1-y.2.val),hv,?_,Or.inl ⟨v,y.2,rfl,?_,?_⟩⟩
    · change |1-y.2.val| < r
      rw [abs_of_nonneg (sub_nonneg.mpr y.2.property.2)]
      linarith
    · simp
    · rw [he]

lemma block_rim (hG : OutwardFree G) {r : ℝ} (hr : r < G.width) (y : D p × D q) :
    block A y ∈ rimRegion G r ↔ 1-r < ‖y.1.val‖ ∧ 1-r < ‖y.2.val‖ := by
  constructor
  · rintro ⟨z,u,h1,h2,h⟩
    have hu : -1 < u.1 := by linarith [(abs_lt.mp h1).1,G.small.2]
    rcases h with ⟨v,t,hv,_,h⟩|⟨w,hx,hy,h⟩
    · have hi := ((edge_closed p).prodMap (IsClosedEmbedding.id (X := D q))).injective
      obtain ⟨b,hb,hw⟩ := (glued_meet (f := fun z => (A.a z,(1 : unitInterval)))
        hi (G.radial (z,v),t) y).mp h.symm
      have h0 : v.val ≤ 0 := le_of_not_gt (fun hv' => hG (z,v) hv'
        ⟨b,(congrArg Prod.fst hb).symm⟩)
      let d : D q := ⟨(1+v.val) • z.2.val,by rw [scaled_norm _ (by linarith)]; linarith⟩
      have hbd : b = (z.1,d) := A.embedding.injective
        ((congrArg Prod.fst hb).symm.trans (G.agrees (z,v) d rfl))
      have he : y.1 = edge b.1 := congrArg Prod.fst hw
      have he' : y.2 = b.2 := congrArg Prod.snd hw
      rw [he,he',hbd]
      change 1-r < ‖z.1.val‖ ∧ 1-r < ‖(1+v.val) • z.2.val‖
      rw [mem_sphere_zero_iff_norm.mp z.1.property,scaled_norm _ (by linarith)]
      constructor <;> linarith [(abs_lt.mp h1).1,abs_nonneg u.1]
    · have e := (trace_legs A).2.injective h
      subst w
      rw [hx,hy,scaled_norm _ (by linarith [(abs_lt.mp h2).1,G.small.2]),scaled_norm _ hu]
      constructor <;> linarith [(abs_lt.mp h2).1,(abs_lt.mp h1).1]
  · rintro ⟨h1,h2⟩
    obtain ⟨x,hx⟩ := disk_angular y.1 (by linarith [G.small.2])
    obtain ⟨z,hz⟩ := disk_angular y.2 (by linarith [G.small.2])
    refine ⟨(x,z),(‖y.2.val‖-1,‖y.1.val‖-1),?_,?_,Or.inr ⟨y,hx,hz,rfl⟩⟩
    · exact abs_lt.mpr ⟨by dsimp; linarith,by dsimp; linarith [y.2.property]⟩
    · exact abs_lt.mpr ⟨by dsimp; linarith,by dsimp; linarith [y.1.property]⟩

lemma rim_open (hG : OutwardFree G) {r : ℝ} (hr : r < G.width) : IsOpen (rimRegion G r) := by
  apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  change IsOpen (cylinder A ⁻¹' rimRegion G r) ∧ IsOpen (block A ⁻¹' rimRegion G r)
  simp only [show cylinder A ⁻¹' rimRegion G r =
    {y | y.1 ∈ G.radial '' {w | |w.2.val| < r} ∧ 1-r < y.2.val} from
      Set.ext (cylinder_rim G hr),
    show block A ⁻¹' rimRegion G r =
    {y | 1-r < ‖y.1.val‖ ∧ 1-r < ‖y.2.val‖} from Set.ext (block_rim G hG hr)]
  have hc : IsOpen {y : M × unitInterval | 1-r < y.2.val} :=
    isOpen_lt continuous_const (by fun_prop)
  have ha : IsOpen {y : D p × D q | 1-r < ‖y.1.val‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hb : IsOpen {y : D p × D q | 1-r < ‖y.2.val‖} :=
    isOpen_lt continuous_const (by fun_prop)
  exact ⟨((G.patch.1.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage
    continuous_fst).inter hc,ha.inter hb⟩

def sectorBox (r : ℝ) : Set Plane :=
  {u | |u.1| < r ∧ |u.2| < r ∧ (vu u).2 ≤ |(vu u).1|}

/-- A full open chart of the unrounded trace, including both boundary rays. -/
theorem rim_chart (hG : OutwardFree G) {r : ℝ} (hr : r < G.width) :
    ∃ j : RingFace p q × sectorBox r → Trace A, IsOpenEmbedding j ∧
      range j = rimRegion G r ∧ ∀ x, corner A G x.1 x.2.val (j x) := by
  let K := (Icc (-r) r ×ˢ Icc (-r) r) ∩ {u : Plane | (vu u).2 ≤ |(vu u).1|}
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by unfold vu; fun_prop) (by unfold vu; fun_prop))
  have hb (u : Plane) (h : u ∈ K) : box G u :=
    ⟨⟨by linarith [h.1.1.1],by linarith [h.1.1.2]⟩,
      ⟨by linarith [h.1.2.1],by linarith [h.1.2.2]⟩⟩
  obtain ⟨j,hj,he⟩ := compact_rim_chart G K hk hb (fun _ h => h.2)
  have hs : sectorBox r ⊆ K := fun _ h =>
    ⟨⟨Ioo_subset_Icc_self (abs_lt.mp h.1),Ioo_subset_Icc_self (abs_lt.mp h.2.1)⟩,h.2.2⟩
  let i := Prod.map (id : RingFace p q → RingFace p q) (Set.inclusion hs)
  have hi : IsEmbedding i := IsEmbedding.id.prodMap
    ((show IsEmbedding (Subtype.val : K → Plane) from IsEmbedding.subtypeVal).of_comp_iff.mp
      (show IsEmbedding (Subtype.val : sectorBox r → Plane) from IsEmbedding.subtypeVal))
  have eq : range (j ∘ i) = rimRegion G r := by
    ext b
    constructor
    · rintro ⟨⟨z,u⟩,rfl⟩
      exact ⟨z,u.val,u.property.1,u.property.2.1,he (i (z,u))⟩
    · rintro ⟨z,u,h1,h2,h⟩
      have hbox : box G u := ⟨abs_lt.mp (h1.trans hr),abs_lt.mp (h2.trans hr)⟩
      let v : sectorBox r := ⟨u,h1,h2,(corner_exists G z u hbox).mp ⟨b,h⟩⟩
      exact ⟨(z,v),corner_unique G (he (i (z,v))) h⟩
  exact ⟨j ∘ i,⟨hj.isEmbedding.comp hi,eq.symm ▸ rim_open G hG hr⟩,eq,fun x => he (i x)⟩


/-- Extend a closed embedding of a patch into itself by the identity.
The overlap with the closed complement is fixed pointwise. -/
lemma patch_embedding {K X : Type} [TopologicalSpace K] [TopologicalSpace X]
    {j : K → X} {h : K → K} (hj : IsClosedEmbedding j) (hh : IsClosedEmbedding h)
    {U : Set X} (ho : IsOpen U) (hs : U ⊆ range j) (hfix : ∀ z, j z ∉ U → h z = z) :
    ∃ f : X → X, IsClosedEmbedding f ∧ f ∘ j = j ∘ h ∧ EqOn f id Uᶜ := by
  classical
  let f := Function.extend j (j ∘ h) id
  have he : f ∘ j = j ∘ h := funext fun z => hj.injective.extend_apply _ _ z
  have hev (z) : f (j z) = j (h z) := congrFun he z
  have hid : EqOn f id Uᶜ := by
    intro x hx
    by_cases h : x ∈ range j
    · obtain ⟨z,rfl⟩ := h
      rw [hev,hfix z hx]
      rfl
    exact Function.extend_apply' _ _ _ (not_exists.mpr (fun z hz => h ⟨z,hz⟩))
  have hf {x : X} (hx : x ∉ range j) : f x = x := hid (fun h => hx (hs h))
  refine ⟨f,IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ ?_ ?_,he,hid⟩
  · rw [continuous_iff_isClosed]
    intro s hsc
    have eq : f ⁻¹' s = j '' ((j ∘ h) ⁻¹' s) ∪ (s ∩ Uᶜ) := by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ range j
        · obtain ⟨z,rfl⟩ := h
          exact Or.inl ⟨z,show j _ ∈ s from hev z ▸ (show f (j z) ∈ s from hx),rfl⟩
        · exact Or.inr ⟨hf h ▸ (show f x ∈ s from hx),fun hu => h (hs hu)⟩
      · rintro (⟨z,hz,rfl⟩|⟨hx,hx'⟩)
        · rw [mem_preimage,hev]; exact hz
        · rw [mem_preimage,hid hx']; exact hx
    rw [eq]
    exact (hj.isClosedMap _ (hsc.preimage (hj.continuous.comp hh.continuous))).union
      (hsc.inter ho.isClosed_compl)
  · intro x y e
    by_cases hx : x ∈ range j <;> by_cases hy : y ∈ range j
    · obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      rw [hev,hev] at e
      exact congrArg j (hh.injective (hj.injective e))
    · obtain ⟨a,rfl⟩ := hx
      rw [hev,hf hy] at e
      exact (hy ⟨_,e⟩).elim
    · obtain ⟨b,rfl⟩ := hy
      rw [hf hx,hev] at e
      exact (hx ⟨_,e.symm⟩).elim
    · rwa [hf hx,hf hy] at e
  · intro s hsc
    have eq : f '' s = (j ∘ h) '' (j ⁻¹' s) ∪ (s ∩ Uᶜ) := by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases hx : a ∈ range j
        · obtain ⟨z,rfl⟩ := hx
          exact Or.inl ⟨z,ha,(hev z).symm⟩
        · rw [hf hx]
          exact Or.inr ⟨ha,fun hu => hx (hs hu)⟩
      · rintro (⟨z,hz,rfl⟩|⟨hx,hx'⟩)
        · exact ⟨j z,hz,hev z⟩
        · exact ⟨x,hx,hid hx'⟩
    rw [eq]
    exact ((hj.comp hh).isClosedMap _ (hsc.preimage hj.continuous)).union
      (hsc.inter ho.isClosed_compl)

lemma axes_vu (u : Plane) : axes (vu u) = u := by
  ext <;> simp [axes,vu]

lemma axes_sector (a : ℝ) (s : strip a abs) (ha : 0 < a) :
    axes s.val ∈ sectorBox (3*a) := by
  have h := abs_le.mp s.property.1
  have h' := s.property.2.2.trans s.property.1
  refine ⟨abs_lt.mpr ?_,abs_lt.mpr ?_,?_⟩
  · unfold axes; dsimp; constructor <;> linarith [s.property.2.1]
  · unfold axes; dsimp; constructor <;> linarith [s.property.2.1]
  · rw [vu_axes]; exact s.property.2.2

lemma strip_overlap (hG : OutwardFree G) {a : ℝ} (ha : 0 < a) (hw : 3*a < G.width)
    {j : RingFace p q × strip a abs → Trace A}
    (hj : ∀ x, corner A G x.1 (axes x.2.val) (j x)) :
    ∃ U : Set (Trace A), IsOpen U ∧ U ⊆ range j ∧
      ∀ x, j x ∉ U → |x.2.val.1| = 2*a ∨ x.2.val.2 = -(3*a) := by
  obtain ⟨i,hi,_,he⟩ := rim_chart G hG hw
  let V := {x : RingFace p q × sectorBox (3*a) |
    |(vu x.2.val).1| < 2*a ∧ -(3*a) < (vu x.2.val).2}
  have hv : IsOpen V := by
    have h1 : IsOpen {x : RingFace p q × sectorBox (3*a) | |(vu x.2.val).1| < 2*a} :=
      isOpen_lt (by unfold vu; fun_prop) continuous_const
    have h2 : IsOpen {x : RingFace p q × sectorBox (3*a) | -(3*a) < (vu x.2.val).2} :=
      isOpen_lt continuous_const (by unfold vu; fun_prop)
    exact h1.inter h2
  refine ⟨i '' V,hi.isOpenMap _ hv,?_,?_⟩
  · rintro _ ⟨⟨z,u⟩,⟨h1,h2⟩,rfl⟩
    let s : strip a abs := ⟨vu u.val,h1.le,h2.le,u.property.2.2⟩
    have h : corner A G z (axes (vu u.val)) (j (z,s)) := hj (z,s)
    rw [axes_vu] at h
    exact ⟨(z,s),corner_unique G h (he (z,u))⟩
  · rintro ⟨z,s⟩ hn
    by_contra! h
    apply hn
    let u : sectorBox (3*a) := ⟨axes s.val,axes_sector a s ha⟩
    refine ⟨(z,u),?_,corner_unique G (he (z,u)) (hj (z,s))⟩
    change |(vu (axes s.val)).1| < 2*a ∧ -(3*a) < (vu (axes s.val)).2
    rw [vu_axes]
    exact ⟨lt_of_le_of_ne s.property.1 h.1,lt_of_le_of_ne s.property.2.1 (Ne.symm h.2)⟩


lemma strip_in_region {a : ℝ} (ha : 0 < a)
    {j : RingFace p q × strip a abs → Trace A}
    (hj : ∀ x, corner A G x.1 (axes x.2.val) (j x)) :
    range j ⊆ rimRegion G (3*a) := by
  rintro _ ⟨x,rfl⟩
  have h := axes_sector a x.2 ha
  exact ⟨x.1,axes x.2.val,h.1,h.2.1,hj x⟩

lemma incoming_outside {a : ℝ} (hw : 3*a < G.width) (x : M) :
    incoming A x ∉ rimRegion G (3*a) := by
  intro h
  have he := ((cylinder_rim G hw (x,0)).mp h).2
  change 1-3*a < (0:ℝ) at he
  linarith [G.small.2]

lemma side_outside (hi : ∀ z, G.radial z ∈ M.model.interior M)
    {a : ℝ} (hw : 3*a < G.width) (x : G.B) (t : unitInterval) :
    cylinder A (G.side.incl x,t) ∉ rimRegion G (3*a) := by
  intro h
  obtain ⟨z,_,hz⟩ := ((cylinder_rim G hw (G.side.incl x,t)).mp h).1
  have hb : G.radial z ∈ M.model.boundary M := by
    rw [← G.full]; exact ⟨x,hz.symm⟩
  exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (hi z) hb

/-- Cut the tip out of the unrounded quotient. The embedding gives
a homeomorphism onto the resulting subspace, including for noncompact M. -/
theorem global_cut (hG : OutwardFree G) (hi : ∀ z, G.radial z ∈ M.model.interior M)
    (a : ℝ) (ha : 0 < a) (hw : 3*a < G.width) :
    ∃ (g : ℝ → ℝ) (e : strip a abs ≃ₜ strip a g)
      (j : RingFace p q × strip a abs → Trace A) (f : Trace A → Trace A),
      ContDiff ℝ ∞ g ∧ (∀ v, g v ≤ |v|) ∧ (∀ v, |v| ≤ a → g v = 0) ∧
      (∀ v, 2*a ≤ |v| → g v = |v|) ∧ IsClosedEmbedding j ∧
      (∀ x, corner A G x.1 (axes x.2.val) (j x)) ∧
      IsClosedEmbedding f ∧ EqOn f id (range j)ᶜ ∧
      (∀ x, f (incoming A x) = incoming A x) ∧
      (∀ x t, f (cylinder A (G.side.incl x,t)) = cylinder A (G.side.incl x,t)) ∧
      (∀ z s, corner A G z (axes (e s).val) (f (j (z,s)))) ∧
      (∀ z s, s.val.2 = |s.val.1| →
        corner A G z (axes (s.val.1,g s.val.1)) (f (j (z,s)))) ∧
      ∀ z s, j (z,s) ∈ range f ↔ s.val.2 ≤ g s.val.1 := by
  obtain ⟨g,e,_,hg,hb,h0,h1,_,_,he1,he2,hfix⟩ := rounded_patch G a ha hw
  obtain ⟨j,hj,hc⟩ := strip_chart G a hw
  obtain ⟨U,ho,hs,hout⟩ := strip_overlap G hG ha hw hc
  have sub : strip a g ⊆ strip a abs :=
    fun s h => ⟨h.1,h.2.1,h.2.2.trans (hb _)⟩
  let k := Set.inclusion sub ∘ e
  have hk : IsClosedEmbedding k := by
    have : CompactSpace (strip a abs) := isCompact_iff_compactSpace.mp (strip_compact a)
    exact Continuous.isClosedEmbedding (by unfold k; fun_prop)
      ((Set.inclusion_injective sub).comp e.injective)
  let H := Prod.map (id : RingFace p q → RingFace p q) k
  have hold (x) (hx : j x ∉ U) : H x = x :=
    Prod.ext rfl (Subtype.ext (hfix x.2 (hout x hx)))
  obtain ⟨f,hf,he,hout'⟩ := patch_embedding hj (IsClosedEmbedding.id.prodMap hk) ho hs hold
  have hfree : EqOn f id (range j)ᶜ := hout'.mono (compl_subset_compl.mpr hs)
  have hfree' : EqOn f id (rimRegion G (3*a))ᶜ :=
    hfree.mono (compl_subset_compl.mpr (strip_in_region G ha hc))
  have eq (x) : f (j x) = j (H x) := congrFun he x
  refine ⟨g,e,j,f,hg,hb,h0,h1,hj,hc,hf,hfree,
    fun x => hfree' (incoming_outside G hw x),
    fun x t => hfree' (side_outside G hi hw x t),?_,?_,?_⟩
  · intro z s
    rw [eq]
    exact hc (H (z,s))
  · intro z s h
    have htop : (e s).val = (s.val.1,g s.val.1) := Prod.ext (he1 s) (he2 s h)
    rw [← htop,eq]
    exact hc (H (z,s))
  · intro z s
    constructor
    · rintro ⟨b,h⟩
      have hr : b ∈ range j := by
        by_contra hn
        rw [hfree hn] at h
        exact hn ⟨(z,s),h.symm⟩
      obtain ⟨⟨z',t⟩,rfl⟩ := hr
      rw [eq] at h
      have es : k t = s := congrArg Prod.snd (hj.injective h)
      subst s
      exact (e t).property.2.2
    · intro h
      let s' : strip a g := ⟨s.val,s.property.1,s.property.2.1,h⟩
      refine ⟨j (z,e.symm s'),?_⟩
      rw [eq]
      apply congrArg j
      refine Prod.ext rfl (Subtype.ext ?_)
      change (e (e.symm s')).val = s.val
      rw [e.apply_symm_apply]


lemma rim_face_equation (u : Plane) :
    (vu u).2 = |(vu u).1| ↔ (0 ≤ u.1 ∧ u.2 = 0) ∨ (u.1 = 0 ∧ u.2 ≤ 0) := by
  unfold vu
  dsimp
  rcases le_total 0 (u.1+u.2) with h|h
  · rw [abs_of_nonneg h]
    constructor
    · intro he; left; constructor <;> linarith
    · rintro (⟨_,h'⟩|⟨_,h'⟩) <;> linarith
  · rw [abs_of_nonpos h]
    constructor
    · intro he; right; constructor <;> linarith
    · rintro (⟨h',_⟩|⟨h',_⟩) <;> linarith

lemma corner_outgoing (hG : OutwardFree G) (z : RingFace p q) (u : Plane)
    (hu : box G u) (b : Trace A) (hb : corner A G z u b) :
    b ∈ range (outgoingMap A) ↔ (vu u).2 = |(vu u).1| := by
  have ht : -1 < u.1 := by linarith [G.small.2,hu.1.1]
  have hs : -1 < u.2 := by linarith [G.small.2,hu.2.1]
  rw [rim_face_equation]
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Quot.inductionOn with
    | _ x =>
      cases x with
      | inl y =>
        change corner A G z u (cylinder A (y.val,1)) at hb
        have hr' : ∃ r, r < G.width ∧ cylinder A (y.val,1) ∈ rimRegion G r := by
          obtain ⟨r,h1,h2⟩ := exists_between
            (max_lt (abs_lt.mpr hu.1) (abs_lt.mpr hu.2))
          exact ⟨r,h2,z,u,(max_lt_iff.mp h1).1,(max_lt_iff.mp h1).2,hb⟩
        obtain ⟨r,hr0,hr1⟩ := hr'
        obtain ⟨⟨w,v⟩,_,he⟩ := ((cylinder_rim G hr0 (y.val,1)).mp hr1).1
        have hw : corner A G w (v.val,0) (cylinder A (y.val,1)) :=
          Or.inl ⟨v,1,rfl,by simp,congrArg (cylinder A) (Prod.ext he.symm rfl)⟩
        have hv0 : (0:ℝ) ∈ Ioo (-G.width) G.width := ⟨neg_neg_of_pos G.small.1,G.small.1⟩
        have eq := (corner_injective G hu ⟨v.property,hv0⟩ hb hw).2
        rw [eq]
        left
        refine ⟨?_,rfl⟩
        change 0 ≤ v.val
        by_contra! hv
        have hn : ‖(1+v.val) • w.2.val‖ < 1 := by
          rw [scaled_norm _ (by linarith [G.small.2,v.property.1])]
          linarith
        let d : D q := ⟨_,hn.le⟩
        exact y.property ⟨(w.1,d),hn,(G.agrees (w,v) d rfl).symm.trans he⟩
      | inr y =>
        change corner A G z u (block A (y.1,edge y.2)) at hb
        obtain ⟨r,h1,h2⟩ := exists_between (max_lt (abs_lt.mpr hu.1) (abs_lt.mpr hu.2))
        have hr : block A (y.1,edge y.2) ∈ rimRegion G r :=
          ⟨z,u,(max_lt_iff.mp h1).1,(max_lt_iff.mp h1).2,hb⟩
        have hn : 1-r < ‖y.1.val‖ := ((block_rim G hG h2 _).mp hr).1
        obtain ⟨w,hw⟩ := disk_angular y.1 (by linarith [G.small.2])
        have hw' : corner A G (w,y.2) (0,‖y.1.val‖-1) (block A (y.1,edge y.2)) :=
          Or.inr ⟨_,hw,by simp [edge],rfl⟩
        have hv : box G (0,‖y.1.val‖-1) := by
          unfold box
          simp only [mem_Ioo]
          constructor <;> constructor <;> linarith [G.small.1,y.1.property]
        rw [(corner_injective G hu hv hb hw').2]
        exact Or.inr ⟨rfl,sub_nonpos.mpr y.1.property⟩
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · let v : Ioo (-G.width) G.width := ⟨u.1,hu.1⟩
      have he : G.radial (z,v) ∈ exterior A := by
        rcases h1.eq_or_lt with e|h
        · rw [G.agrees (z,v) (edge z.2) (by change z.2.val = (1+u.1) • z.2.val; rw [← e]; simp)]
          exact (lip A z).property
        · exact fun ⟨d,_,hd⟩ => hG (z,v) h ⟨d,hd⟩
      exact ⟨keep A ⟨_,he⟩,corner_unique G (Or.inl ⟨v,1,rfl,by simp [h2],rfl⟩) hb⟩
    · let d : D p := ⟨(1+u.2) • z.1.val,by rw [scaled_norm _ hs]; linarith⟩
      exact ⟨insertFace A (d,z.2),corner_unique G (Or.inr
        ⟨(d,edge z.2),rfl,by simp [edge,h1],rfl⟩) hb⟩


lemma strip_outgoing (hG : OutwardFree G) {a : ℝ} (ha : 0 < a) (hw : 3*a < G.width)
    {j : RingFace p q × strip a abs → Trace A}
    (hj : ∀ x, corner A G x.1 (axes x.2.val) (j x))
    (x : RingFace p q × strip a abs) :
    j x ∈ range (outgoingMap A) ↔ x.2.val.2 = |x.2.val.1| := by
  have h := axes_sector a x.2 ha
  rw [corner_outgoing G hG _ _ ⟨abs_lt.mp (h.1.trans hw),abs_lt.mp (h.2.1.trans hw)⟩ _ (hj x),
    vu_axes]

/-- Both the trace and the surgered level are compact when the input is. -/
lemma presentation_compact (P : Presentation A G) (hc : CompactSpace M) :
    CompactSpace P.N ∧ CompactSpace P.W := by
  obtain ⟨_,_⟩ := compact_quotients A
  exact ⟨P.level.compactSpace,P.body.compactSpace⟩

/-- The prescribed and unprescribed cases reduce to the same atlas
construction. The radial extensions constructed above meet both side conditions. -/
theorem realization_of_presentations
    (build : ∀ {M : Space} {p q : ℕ} {A : Datum M p q} (G : Germs A),
      OutwardFree G → (∀ z, G.radial z ∈ M.model.interior M) →
      ∃ P : Presentation A G, Nonempty (Surgery.Rounding.Ends G P)) :
    Surgery.Rounding.realization := by
  intro M p q A
  constructor
  · obtain ⟨G,hi,hg⟩ := germs A
    exact ⟨G,build G hg hi⟩
  · intro B i hf c
    obtain ⟨G,hB,hj,hc,hi,hg⟩ := germs_with_side A B i hf c
    exact ⟨G,hB,hj,hc,build G hg hi⟩

end IndexGeometry.TOP08.Rounding

namespace IndexGeometry.TOP08.Rounding
open Geometry Filter Topology SmoothManifolds.ModelData
open IndexGeometry.TOP05.Collars SmoothManifolds.BoundaryData
open TopologicalSpace

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A local realization of a prescribed family of plot germs and face locus. -/
def adapted (P : Plots X) (B : Set X) (e : ModelChart (n+1) .halfSpace X) : Prop :=
  (∀ x ∈ e.source, x ∈ B ↔ (e x).val ∈ modelFace (n+1) .halfSpace) ∧
  ∀ {d : ℕ} (s : Set (Euclidean d)) (f : s → X) (x : s), f x ∈ e.source →
    (P s f x ↔ ContinuousAt f x ∧ Atlas.Plot (fun y => (e (f y)).val) x)

lemma adapted_transition {P : Plots X} {B : Set X}
    {e a : ModelChart (n+1) .halfSpace X} (he : adapted P B e) (ha : adapted P B a)
    {x : X} (hx : x ∈ e.source) (hy : x ∈ a.source) : ExtendsAt e a x := by
  have ht := e.map_source hx
  have hp := (he.2 (modelSet (n+1) .halfSpace) e.symm (e x)
    (by rwa [e.left_inv hx])).mpr
  have h := (ha.2 (modelSet (n+1) .halfSpace) e.symm (e x)
    (by rwa [e.left_inv hx])).mp (hp ⟨e.symm.continuousAt ht,by
      refine ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,?_⟩
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      exact congrArg Subtype.val (e.right_inv hz).symm⟩)
  obtain ⟨U,ho,hu,g,hg,eq⟩ := h.2
  refine ⟨U,ho,hu,g,hg,?_⟩
  filter_upwards [(e.continuousAt hx).eventually eq,e.open_source.mem_nhds hx] with z hz hs
  change g (e z).val = (a (e.symm (e z))).val at hz
  rwa [e.left_inv hs] at hz

def LocalModels (n : ℕ) (P : Plots X) (B : Set X) : Prop :=
  ∀ x : X, ∃ e : ModelChart (n+1) .halfSpace X, adapted P B e ∧ x ∈ e.source

theorem manifold_of_plots [T2Space X] [SecondCountableTopology X]
    (P : Plots X) (B : Set X) (h : LocalModels n P B) :
    ∃ (W : Space) (j : X ≃ₜ W), W.dim = n+1 ∧
      (∀ z, matchesAt P (charts W.presentation) j z) ∧ W.model.boundary W = j '' B := by
  let S : Set (ModelChart (n+1) .halfSpace X) := {e | adapted P B e}
  have hs := atlas_of_extends S h (fun _ he _ ha _ hx hy => adapted_transition he ha hx hy)
  let W := fromAtlas (lastModel n) (lastModel_val n) S hs
  let j : X ≃ₜ W := Homeomorph.refl X
  refine ⟨W,j,rfl,?_,?_⟩
  · intro z d s f x _
    let e : ModelChart (n+1) .halfSpace X := (gluedCharts S hs).chartAt (f x)
    have he : adapted P B e := (gluedCharts S hs).chart_mem_atlas (f x)
    have hx : f x ∈ e.source := (gluedCharts S hs).mem_chart_source (f x)
    rw [he.2 s f x hx]
    constructor
    · rintro ⟨hc,hp⟩
      exact Atlas.chartPlot (M := W) (g := j ∘ f) hc hp
    · intro ht
      exact ⟨ht.1,Atlas.plotChart (M := W) (g := j ∘ f) ht⟩
  · rw [Atlas.boundary W]
    ext y
    obtain ⟨x,rfl⟩ := j.surjective y
    obtain ⟨e,he,hx⟩ := h x
    rw [show j x ∈ j '' B ↔ x ∈ B from ⟨fun ⟨y,h,e⟩ => j.injective e ▸ h,fun h => ⟨x,h,rfl⟩⟩]
    exact (fromAtlas_boundary (lastModel n) (lastModel_val n) S hs he hx).trans
      (he.1 x hx).symm

/-- Basis sets for a closed piece can be empty when the center is elsewhere. -/
lemma piece_basis {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    {f : Y → X} (hf : IsClosedEmbedding f) {x : X} {U : Set X} (hx : x ∈ U)
    (ho : IsOpen U) :
    ∃ V ∈ insert ∅ (countableBasis Y), x ∉ f '' Vᶜ ∧ V ⊆ f ⁻¹' U := by
  by_cases h : x ∈ range f
  · obtain ⟨y,rfl⟩ := h
    obtain ⟨V,hV,hy,hs⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp
      ((ho.preimage hf.continuous).mem_nhds (show y ∈ f ⁻¹' U from hx))
    refine ⟨V,Or.inr hV,?_,hs⟩
    rintro ⟨z,hz,e⟩
    exact hz (hf.injective e ▸ hy)
  · exact ⟨∅,Or.inl rfl,fun ⟨y,_,e⟩ => h ⟨y,e⟩,empty_subset _⟩

lemma two_closed_pieces {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [SecondCountableTopology Y] [SecondCountableTopology Z]
    {f : Y → X} {g : Z → X} (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g)
    (h : ∀ x, x ∈ range f ∨ x ∈ range g) : SecondCountableTopology X := by
  have hb := ((countable_countableBasis Y).insert ∅).image2
    ((countable_countableBasis Z).insert ∅) (fun s t => (f '' sᶜ ∪ g '' tᶜ)ᶜ)
  apply IsTopologicalBasis.secondCountableTopology _ hb
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨s,hs,t,ht,rfl⟩
    have os : IsOpen s := by
      rcases hs with rfl|hs
      · exact isOpen_empty
      exact (isBasis_countableBasis Y).isOpen hs
    have ot : IsOpen t := by
      rcases ht with rfl|ht
      · exact isOpen_empty
      exact (isBasis_countableBasis Z).isOpen ht
    exact ((hf.isClosedMap _ os.isClosed_compl).union
      (hg.isClosedMap _ ot.isClosed_compl)).isOpen_compl
  · intro x U hx ho
    obtain ⟨s,hs,hxs,hsub⟩ := piece_basis hf hx ho
    obtain ⟨t,ht,hxt,htsub⟩ := piece_basis hg hx ho
    refine ⟨_,⟨s,hs,t,ht,rfl⟩,fun e => e.elim hxs hxt,?_⟩
    intro z hz
    rcases h z with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact hsub (show y ∈ s from by by_contra hn; exact hz (.inl ⟨y,hn,rfl⟩))
    · exact htsub (show y ∈ t from by by_contra hn; exact hz (.inr ⟨y,hn,rfl⟩))

variable {M : Space} {p q : ℕ} (A : Datum M p q)

lemma trace_second : SecondCountableTopology (Trace A) := by
  apply two_closed_pieces (trace_legs A).1 (trace_legs A).2
  intro x
  induction x using Quot.inductionOn with
  | _ z =>
    cases z with
    | inl y => exact Or.inl ⟨y,rfl⟩
    | inr y => exact Or.inr ⟨y,rfl⟩

def traceBoundary : Set (Trace A) := range (incoming A) ∪ range (outgoingMap A) ∪
    cylinder A '' {z | z.1 ∈ M.model.boundary M}

variable {A} (G : Germs A)

/-- Retain the identified face of the outgoing level for the old marking. -/
theorem presentation_of_local_models (B : Set (Outgoing A))
    (hN : LocalModels (p+q) (outgoingPlots A G) B)
    (hW : LocalModels M.dim (tracePlots A G) (traceBoundary A)) :
    ∃ P : Presentation A G, P.N.model.boundary P.N = P.level '' B := by
  let : T2Space (Trace A) := trace_t2
  let := trace_second A
  let := (outgoing_closed A).isEmbedding.t2Space
  let := (outgoing_closed A).isEmbedding.secondCountableTopology
  obtain ⟨N,j,d,hj,hb⟩ := manifold_of_plots _ _ hN
  obtain ⟨W,k,d',hk,hb'⟩ := manifold_of_plots _ _ hW
  obtain ⟨F,i,hi,⟨c⟩⟩ := full_collar W (by omega)
  refine ⟨⟨N,W,d.trans (by rw [A.dim]; omega),d',j,k,hj,hk,?_,F,i,hi,
    ⟨collarGerm c,mem_range_self c⟩⟩,hb⟩
  rw [hb',traceBoundary,image_union,image_union,image_image,range_comp,range_comp]
  rfl


open Surgery.Rounding
variable (P : Presentation A G)

lemma lift_face {Y : Type} [TopologicalSpace Y] (f : Y → P.W)
    (hf : IsEmbedding f) (hb : range f ⊆ P.W.model.boundary P.W) :
    ∃ j : Y → P.face, IsEmbedding j ∧ P.marking.incl ∘ j = f := by
  rw [← P.covers] at hb
  choose j hj using fun y => hb (mem_range_self y)
  have e : P.marking.incl ∘ j = f := funext hj
  exact ⟨j,(P.marking.embedding.2.of_comp_iff).mp (e.symm ▸ hf),e⟩

lemma lift_bottom :
    ∃ j : M → P.face, IsEmbedding j ∧ P.marking.incl ∘ j = bottom G P := by
  apply lift_face G P _ (P.body.isEmbedding.comp (incoming_closed A).isEmbedding)
  rw [P.boundary]
  exact fun _ h => Or.inl (Or.inl h)

lemma lift_top :
    ∃ j : P.N → P.face, IsEmbedding j ∧ P.marking.incl ∘ j = topEnd G P := by
  apply lift_face G P _
    (P.body.isEmbedding.comp ((outgoing_closed A).isEmbedding.comp P.level.symm.isEmbedding))
  rw [P.boundary]
  rintro _ ⟨x,rfl⟩
  exact Or.inl (Or.inr ⟨P.level.symm x,rfl⟩)

lemma lift_side :
    ∃ j : G.B × unitInterval → P.face, IsEmbedding j ∧ P.marking.incl ∘ j = sideMap G P := by
  apply lift_face G P _ (P.body.isEmbedding.comp ((trace_legs A).1.isEmbedding.comp
    (G.side.embedding.2.prodMap IsEmbedding.id)))
  rw [P.boundary]
  rintro _ ⟨x,rfl⟩
  exact Or.inr ⟨(G.side.incl x.1,x.2),G.full ▸ mem_range_self x.1,rfl⟩

lemma lifts_disjoint {l : M → P.face} {r : P.N → P.face}
    (hl : P.marking.incl ∘ l = bottom G P) (hr : P.marking.incl ∘ r = topEnd G P) :
    Disjoint (range l) (range r) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have e := congrArg P.marking.incl hy
  change (P.marking.incl ∘ r) y = (P.marking.incl ∘ l) x at e
  rw [hr,hl] at e
  exact disjoint_left.mp (ends_disjoint A) (mem_range_self x)
    ⟨P.level.symm y,P.body.injective e⟩

def asBody (N : Space) : Body N.dim := ⟨N, N.kind, N.presentation⟩

lemma plot_embedding {N W : Space} {u : N → W} (e : IsEmbedding u)
    (h : ∀ x, matchesAt (charts N.presentation) (charts W.presentation) u x) :
    GEO12.Embedding N W u :=
  (Atlas.embeddings N W u).mpr
    (JointTopology.Decomposition.plotEmbedding (X := asBody N) (Y := asBody W) (u := u) e h)

lemma marking_matches (z : P.face) :
    matchesAt (charts P.face.presentation) (charts P.W.presentation) P.marking.incl z := by
  obtain ⟨_,c,rfl⟩ := P.collar
  intro d s f x _
  let t : Ico (0 : ℝ) c.width := ⟨0,le_rfl,c.positive⟩
  let g := fun y => (f y,t)
  have h := (Atlas.collars _ _ P.marking c).2.2.2 _ d s g x rfl
  have e : (fun p : P.face × Ico (0 : ℝ) c.width => c.enter (p.1,p.2.val)) ∘ g =
      P.marking.incl ∘ f := funext fun y => c.zero (f y)
  rw [e] at h
  rw [← h]
  exact ⟨fun hf => ⟨hf,univ,isOpen_univ,trivial,fun _ => 0,contDiff_const.contDiffOn,
    EventuallyEq.rfl⟩,fun hf => hf.1⟩

lemma top_matches (z : P.N) :
    matchesAt (charts P.N.presentation) (charts P.W.presentation) (topEnd G P) z := by
  intro d s f x _
  have h := P.levelAtlas _ d s (P.level.symm ∘ f) x rfl
  rw [show P.level ∘ P.level.symm ∘ f = f from funext fun y => P.level.apply_symm_apply (f y)] at h
  exact h.symm.trans (P.traceAtlas _ d s (outgoingMap A ∘ P.level.symm ∘ f) x rfl)

lemma right_embedding {r : P.N → P.face} (e : IsEmbedding r)
    (hr : P.marking.incl ∘ r = topEnd G P) : GEO12.Embedding P.N P.face r := by
  apply plot_embedding e
  intro z d s f x _
  rw [marking_matches G P _ d s (r ∘ f) x rfl,← Function.comp_assoc,hr]
  exact top_matches G P _ d s f x rfl

variable {d : ℕ} {s : Set (Euclidean d)} {x : s}

open CollarTransfer (chart_congr half_ray_horizontal)

lemma bottom_forward {f : s → M} (h : charts M.presentation s f x) :
    tracePlots A G s (incoming A ∘ f) x := by
  classical
  by_cases hb : f x ∈ M.model.boundary M
  · rw [← G.full] at hb
    obtain ⟨z,hz⟩ := hb
    let c := G.product
    let t : Ico (0 : ℝ) c.width := ⟨0,le_rfl,c.positive⟩
    let j := fun u : G.B × Ico (0 : ℝ) c.width => c.enter (u.1,u.2.val)
    have hj := (Atlas.collars _ _ G.side c).2.2
    have hx : j (z,t) = f x := (c.zero z).trans hz
    let g := fun y : s => if e : f y ∈ range j then e.choose else (z,t)
    have eq : j ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [h.1.eventually (hj.1.isOpen_range.eventually_mem
        (show f x ∈ range j from ⟨_,hx⟩))] with y hy
      change j (g y) = f y
      rw [show g y = hy.choose from dite_eq_left hy]
      exact hy.choose_spec
    have eg : g x = (z,t) := hj.1.injective (eq.eq_of_nhds.trans hx.symm)
    have hg := (hj.2 _ d s g x rfl).mpr (chart_congr h eq.symm)
    let r := fun y => (g y).2.val
    have hr : Atlas.Plot r x := hg.2
    have h0 : r x = 0 := by simp [r,eg,t]
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨false,Prod.fst ∘ g,r,fun _ => 0,hg.1,h0,?_,?_⟩)))
    · apply hr.comp isOpen_univ (mem_univ _) (H := fun a => (a,(0:ℝ)))
        (contDiff_id.prodMk contDiff_const).contDiffOn
      simp [Function.comp_def,ray]
    · filter_upwards [eq,hr.cont.eventually (gt_mem_nhds (show r x < 1 by rw [h0]; norm_num))]
        with y hy h1
      refine ⟨⟨(g y).2.property.1,lt_min (g y).2.property.2 h1⟩,⟨le_rfl,Real.pi_pos.le⟩,
        0,by simp [ray],?_⟩
      change j (g y) = f y at hy
      simp only [Function.comp_apply, incoming,ray,mul_zero,Real.cos_zero,mul_one,← hy]
      rfl
  · exact Or.inl ⟨fun y => (f y,0),fun e => (zero_ne_one e).elim,fun e => (hb e).elim,
      ⟨h,univ,isOpen_univ,trivial,fun _ => 0,contDiff_const.contDiffOn,EventuallyEq.rfl⟩,
      EventuallyEq.rfl⟩

lemma cylinder_meets_block {m : M} {t : unitInterval} {w : D p × D q}
    (e : cylinder A (m,t) = block A w) : m ∈ range A.a ∧ t = 1 := by
  have hi := ((edge_closed p).prodMap (IsClosedEmbedding.id (X := D q))).injective
  obtain ⟨z,hz,_⟩ := (glued_meet (f := fun z => (A.a z,(1 : unitInterval)))
    hi (m,t) w).mp e
  exact ⟨⟨z,(congrArg Prod.fst hz).symm⟩,congrArg Prod.snd hz⟩

lemma cylinder_cases {f : s → M × unitInterval}
    (safe : (f x).2 = 1 → (f x).1 ∉ range A.a)
    (h : tracePlots A G s (cylinder A ∘ f) x) :
    pair (charts M.presentation) (ambient Subtype.val) s f x ∨
    ∃ top, sector (charts G.B.presentation) (1/2) (min G.product.width 1)
      (sideCorner A G top) s (cylinder A ∘ f) x := by
  have hn (w : D p × D q) (e : cylinder A (f x) = block A w) : False :=
    let h := cylinder_meets_block e
    safe h.2 h.1
  rcases h with ⟨g,_,_,⟨hg,ht⟩,he⟩|⟨g,_,_,he⟩|⟨z,u,_,h0,_,he⟩|
      ⟨z,r,t,_,h0,_,he⟩|h
  · have eq : g =ᶠ[𝓝 x] f := he.mono fun y hy => (trace_legs A).1.injective (Eq.symm hy)
    obtain ⟨U,ho,hu,F,hF,ht'⟩ := ht
    refine Or.inl ⟨chart_congr (N := M) hg (eq.fun_comp Prod.fst),U,ho,hu,F,hF,ht'.trans ?_⟩
    filter_upwards [eq] with y hy using congrArg (fun z => z.2.val) hy
  · exact (hn _ he.eq_of_nhds).elim
  · rcases he.self_of_nhds with ⟨t,ht,e⟩|⟨w,_,e⟩
    · have eq := (trace_legs A).1.injective e
      have et : t = 1 := Subtype.ext (by simp [ht,h0])
      exact (safe ((congrArg Prod.snd eq).trans et) ⟨z x,(congrArg Prod.fst eq).symm⟩).elim
    · exact (hn _ e).elim
  · rcases he.self_of_nhds.2.2 with ⟨v,b,hv,hb,e⟩|⟨w,_,_,e⟩
    · have eq := (trace_legs A).1.injective e
      have et : b = 1 := Subtype.ext (by simp [hb,h0,ray])
      refine (safe ((congrArg Prod.snd eq).trans et) ⟨((z x).1,edge (z x).2),?_⟩).elim
      exact (G.agrees (z x,v) (edge (z x).2) (by simp [hv,h0,ray,edge])).symm.trans
        (congrArg Prod.fst eq).symm
    · exact (hn _ e).elim
  · exact Or.inr h

lemma bottom_backward {f : s → M} (h : tracePlots A G s (incoming A ∘ f) x) :
    charts M.presentation s f x := by
  rcases cylinder_cases G (f := fun y => (f y,0)) (fun e => (zero_ne_one e).elim) h with
    h|⟨top,g,r,t,hg,h0,hp,he⟩
  · exact h.1
  have hz := he.self_of_nhds
  obtain ⟨b,hb,eb⟩ := hz.2.2
  have eb0 : (0 : unitInterval) = b := congrArg Prod.snd ((trace_legs A).1.injective eb)
  cases top
  case true => simp [← eb0,ray,h0] at hb
  case false =>
    let c := G.product
    have eq : ∀ᶠ y in 𝓝 x, r y ∈ Ico 0 c.width ∧
        (ray (r y) (t y)).1 = r y ∧ c.enter (g y,r y) = f y := by
      filter_upwards [he] with y hy
      obtain ⟨v,hv,ev⟩ := hy.2.2
      have e := (trace_legs A).1.injective ev
      have ev0 : (0 : unitInterval) = v := congrArg Prod.snd e
      have h2 : (ray (r y) (1/2*t y)).2 = 0 := by simpa [← ev0] using hv.symm
      have h1 := half_ray_horizontal hy.2.1 h2
      refine ⟨⟨hy.1.1,lt_of_lt_of_le hy.1.2 (min_le_left _ _)⟩,h1.2,?_⟩
      rw [← h1.1.trans h1.2]
      exact (congrArg Prod.fst e).symm
    classical
    let v := fun y => if e : r y ∈ Ico 0 c.width then (⟨r y,e⟩ : Ico (0:ℝ) c.width)
      else ⟨0,le_rfl,c.positive⟩
    have hv : ∀ᶠ y in 𝓝 x, (v y).val = r y := by
      filter_upwards [eq] with y hy
      simp only [v,dite_eq_left hy.1]
    have hp' : Atlas.Plot (fun y => (v y).val) x := by
      apply Atlas.Plot.comp (g := fun y => ray (r y) (t y)) hp isOpen_univ (mem_univ _)
        contDiff_fst.contDiffOn
      filter_upwards [eq,hv] with y hy hy' using hy.2.1.trans hy'.symm
    apply chart_congr (( (Atlas.collars _ _ G.side c).2.2.2 _ d s
      (fun y => (g y,v y)) x rfl).mp ⟨hg,hp'⟩)
    filter_upwards [eq,hv] with y hy hy'
    change c.enter (g y,(v y).val) = f y
    rw [hy',hy.2.2]

lemma left_embedding {l : M → P.face} (e : IsEmbedding l)
    (hl : P.marking.incl ∘ l = bottom G P) : GEO12.Embedding M P.face l := by
  apply plot_embedding e
  intro z d s f x _
  rw [marking_matches G P _ d s (l ∘ f) x rfl,← Function.comp_assoc,hl]
  exact (Iff.intro (bottom_forward G) (bottom_backward G)).trans
    (P.traceAtlas _ d s (incoming A ∘ f) x rfl)

lemma side_inclusion (z : G.B) :
    matchesAt (charts G.B.presentation) (charts M.presentation) G.side.incl z := by
  intro d s f x _
  let c := G.product
  let t : Ico (0 : ℝ) c.width := ⟨0,le_rfl,c.positive⟩
  let g := fun y => (f y,t)
  have h := (Atlas.collars _ _ G.side c).2.2.2 _ d s g x rfl
  have e : (fun p : G.B × Ico (0 : ℝ) c.width => c.enter (p.1,p.2.val)) ∘ g =
      G.side.incl ∘ f := funext fun y => c.zero (f y)
  rw [e] at h
  rw [← h]
  exact ⟨fun hf => ⟨hf,univ,isOpen_univ,trivial,fun _ => 0,contDiff_const.contDiffOn,
    EventuallyEq.rfl⟩,fun hf => hf.1⟩

def vertical (z : G.B × unitInterval) := cylinder A (G.side.incl z.1,z.2)

lemma side_safe (z : G.B) : G.side.incl z ∉ range A.a := by
  intro h
  have hb : G.side.incl z ∈ M.model.boundary M := G.full ▸ mem_range_self z
  exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (A.inside h) hb

lemma vertical_forward {f : s → G.B × unitInterval}
    (h : pair (charts G.B.presentation) (ambient Subtype.val) s f x) :
    tracePlots A G s (vertical G ∘ f) x := by
  let u := fun y => (f y).2.val
  have hu : Atlas.Plot u x := h.2
  by_cases he : (f x).2 ≠ 0 ∧ (f x).2 ≠ 1
  · exact Or.inl ⟨fun y => (G.side.incl (f y).1,(f y).2),fun _ => side_safe G _,fun _ => he,
      ⟨(side_inclusion G _ d s (Prod.fst ∘ f) x rfl).mp h.1,h.2⟩,EventuallyEq.rfl⟩
  obtain ⟨top,ht⟩ : ∃ top : Bool, u x = if top then 1 else 0 := by
    by_cases hz : (f x).2 = 0
    · exact ⟨false,by simp [u,hz]⟩
    · have ho : (f x).2 = 1 := by by_contra hn; exact he ⟨hz,hn⟩
      exact ⟨true,by simp [u,ho]⟩
  let r := fun y => if top then 1-u y else u y
  have hr : Atlas.Plot r x := by
    cases top
    · exact hu
    · exact hu.comp isOpen_univ (mem_univ _) (H := fun a => 1-a)
        (contDiff_const.sub contDiff_id).contDiffOn EventuallyEq.rfl
  have h0 : r x = 0 := by cases top <;> simp [r,ht]
  refine Or.inr (Or.inr (Or.inr (Or.inr
    ⟨top,Prod.fst ∘ f,r,fun _ => Real.pi,h.1,h0,?_,?_⟩)))
  · apply hr.comp isOpen_univ (mem_univ _) (H := fun a => (-a,(0:ℝ)))
      (contDiff_id.neg.prodMk contDiff_const).contDiffOn
    simp [Function.comp_def,ray]
  · filter_upwards [hr.cont.eventually (gt_mem_nhds (show r x < min G.product.width 1 by
      rw [h0]; exact lt_min G.product.positive zero_lt_one))] with y hy
    refine ⟨⟨?_,hy⟩,⟨Real.pi_pos.le,le_rfl⟩,(f y).2,?_,?_⟩
    · cases top
      · exact (f y).2.property.1
      · exact sub_nonneg.mpr (f y).2.property.2
    · cases top <;> simp [ray,one_div,inv_mul_eq_div,r,u]
    · simp [vertical,ray,one_div,inv_mul_eq_div,G.product.zero]

lemma half_ray_vertical {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc 0 Real.pi) :
    (ray r (1/2*t)).1 ∈ Icc 0 r ∧
    ((ray r (1/2*t)).1 = 0 → (ray r (1/2*t)).2 = -(ray r t).1) := by
  have h := Real.cos_nonneg_of_mem_Icc (x := 1/2*t)
    ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2]⟩
  refine ⟨⟨mul_nonneg hr h,mul_le_of_le_one_right hr (Real.cos_le_one _)⟩,?_⟩
  intro he
  by_cases hz : r = 0
  · simp [ray,hz]
  have et : t = Real.pi := by
    by_contra hn
    have hc := Real.cos_pos_of_mem_Ioo (x := 1/2*t)
      ⟨by linarith [ht.1,Real.pi_pos],by linarith [lt_of_le_of_ne ht.2 hn]⟩
    exact mul_ne_zero hz hc.ne' he
  simp [ray,et,one_div,inv_mul_eq_div]

lemma vertical_backward {f : s → G.B × unitInterval}
    (h : tracePlots A G s (vertical G ∘ f) x) :
    pair (charts G.B.presentation) (ambient Subtype.val) s f x := by
  rcases cylinder_cases G (f := fun y => (G.side.incl (f y).1,(f y).2))
    (fun _ => side_safe G _) h with h|⟨top,g,r,t,hg,_,hp,he⟩
  · exact ⟨(side_inclusion G _ d s (Prod.fst ∘ f) x rfl).mpr h.1,h.2⟩
  have eq : ∀ᶠ y in 𝓝 x, g y = (f y).1 ∧
      (f y).2.val = (if top then 1 + (ray (r y) (t y)).1 else -(ray (r y) (t y)).1) := by
    filter_upwards [he] with y hy
    obtain ⟨v,hv,ev⟩ := hy.2.2
    have e := (trace_legs A).1.injective ev
    obtain ⟨h1,h2⟩ := half_ray_vertical hy.1.1 hy.2.1
    let a : Ico (0 : ℝ) G.product.width :=
      ⟨_,h1.1,h1.2.trans_lt (hy.1.2.trans_le (min_le_left _ _))⟩
    let b : Ico (0 : ℝ) G.product.width := ⟨0,le_rfl,G.product.positive⟩
    have eq : (g y,a) = ((f y).1,b) :=
      (Atlas.stripOpen G.product).injective
        ((congrArg Prod.fst e).symm.trans (G.product.zero _).symm)
    refine ⟨congrArg Prod.fst eq,?_⟩
    have ez := h2 (congrArg (fun p => p.2.val) eq)
    rw [show (f y).2 = v from congrArg Prod.snd e,hv,ez]
    simp
  refine ⟨chart_congr (N := G.B) hg (eq.mono fun _ hy => hy.1),?_⟩
  have h1 : Atlas.Plot (fun y => (ray (r y) (t y)).1) x :=
    Atlas.Plot.comp (g := fun y => ray (r y) (t y)) hp isOpen_univ (mem_univ _)
      contDiff_fst.contDiffOn EventuallyEq.rfl
  have hu : Atlas.Plot (fun y => (f y).2.val) x := by
    apply h1.comp isOpen_univ (mem_univ _) (H := fun a => if top then 1+a else -a)
    · cases top
      · exact contDiff_id.neg.contDiffOn
      · exact (contDiff_const.add contDiff_id).contDiffOn
    · exact eq.mono fun _ hy => hy.2.symm
  exact hu

lemma side_matches {j : G.B × unitInterval → P.face}
    (hj : P.marking.incl ∘ j = sideMap G P) (z : G.B × unitInterval) :
    matchesAt (pair (charts G.B.presentation) (ambient Subtype.val))
      (charts P.face.presentation) j z := by
  intro d s f x _
  rw [marking_matches G P _ d s (j ∘ f) x rfl,← Function.comp_assoc,hj]
  exact (Iff.intro (vertical_forward G) (vertical_backward G)).trans
    (P.traceAtlas _ d s (vertical G ∘ f) x rfl)

/-- Lift the end parametrizations through any full marking. The old collar
agreement at time zero already determines the second joining equation. -/
theorem ends_of_collar (old : BoundaryMarking G.B P.N)
    (full : range old.incl = P.N.model.boundary P.N) (c : CollarChart old)
    (preserved : ∀ x : G.B, ∀ᶠ z in 𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0),
      topEnd G P (c.enter z) = P.body (cylinder A (G.product.enter z,1)))
    (oriented : ∀ o, Compatible A o →
      ∃ (w : GEO12.Orientation P.W) (n : GEO12.Orientation P.N),
        EndSign M P.W (bottom G P) P.traceDim o w (-1) ∧
        EndSign P.N P.W (topEnd G P) (P.levelDim ▸ P.traceDim) n w 1) :
    Nonempty (Surgery.Rounding.Ends G P) := by
  obtain ⟨l,el,hl⟩ := lift_bottom G P
  obtain ⟨r,er,hr⟩ := lift_top G P
  obtain ⟨j,ej,hj⟩ := lift_side G P
  refine ⟨⟨presentation_compact G P,l,r,j,left_embedding G P el hl,right_embedding G P er hr,
    ej,side_matches G P hj,hl,hr,hj,lifts_disjoint G P hl hr,old,full,?_,c,preserved,oriented⟩⟩
  intro x
  constructor
  · apply P.marking.embedding.2.injective
    exact (congrFun hj (x,0)).trans (congrFun hl (G.side.incl x)).symm
  · apply P.marking.embedding.2.injective
    have h := (preserved x).self_of_nhdsWithin (show (0:ℝ) ≤ 0 from le_rfl)
    rw [c.zero,G.product.zero] at h
    exact (congrFun hj (x,1)).trans (h.symm.trans (congrFun hr (old.incl x)).symm)

def oldPoint (z : G.B) : Outgoing A :=
  keep A ⟨G.side.incl z,fun ⟨y,_,e⟩ => side_safe G z ⟨y,e⟩⟩

lemma old_embedding : GEO12.Embedding G.B P.N (P.level ∘ oldPoint G) := by
  apply plot_embedding
  · apply ((outgoing_closed A).isEmbedding.comp P.level.symm.isEmbedding).of_comp_iff.mp
    rw [Function.comp_assoc,← Function.comp_assoc (⇑P.level.symm),
      Homeomorph.symm_comp_self,Function.id_comp]
    exact (trace_legs A).1.isEmbedding.comp ((slice_closed 1).isEmbedding.comp G.side.embedding.2)
  intro z d s f x _
  rw [top_matches G P _ d s ((P.level ∘ oldPoint G) ∘ f) x rfl]
  let u := fun y => (f y,(1 : unitInterval))
  have eq : topEnd G P ∘ (P.level ∘ oldPoint G) ∘ f = P.body ∘ vertical G ∘ u := by
    funext y
    simp only [topEnd,Function.comp_apply,Homeomorph.symm_apply_apply]
    rfl
  rw [eq,← P.traceAtlas _ d s (vertical G ∘ u) x rfl]
  exact ⟨fun h => vertical_forward G (f := u) ⟨h,univ,isOpen_univ,trivial,fun _ => 1,
      contDiff_const.contDiffOn,EventuallyEq.rfl⟩,
    fun h => (vertical_backward G (f := u) h).1⟩

lemma old_marking (hb : P.N.model.boundary P.N = P.level '' range (oldPoint G)) :
    ∃ old : BoundaryMarking G.B P.N, range old.incl = P.N.model.boundary P.N ∧
      old.incl = P.level ∘ oldPoint G := by
  have hd := G.side.dim
  have hf : range (P.level ∘ oldPoint G) = P.N.model.boundary P.N := by rw [range_comp,hb]
  exact ⟨⟨P.levelDim.trans hd,G.side.noBoundary,_,old_embedding G P,
    ⟨univ,isOpen_univ,by rw [univ_inter,hf]⟩⟩,hf,rfl⟩

end IndexGeometry.TOP08.Rounding

namespace IndexGeometry.TOP08.Rounding
open scoped Manifold
open Geometry Topology Filter
variable {M : Space} {p q : ℕ} {A : Datum M p q} (G : Germs A)

/-- Admissible widths need only be locally bounded away from zero. -/
def safeWidths (x : G.B) : Set ℝ :=
  {a | 0 < a ∧ ∀ t ∈ Ico 0 a, t < G.product.width ∧ G.product.enter (x,t) ∉ range A.a}

lemma safe_local (x : G.B) : ∃ a, ∀ᶠ y in 𝓝 x, a ∈ safeWidths G y := by
  have : CompactSpace (D q) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (q+1)) 1
  have hc := (isCompact_range A.embedding.continuous).isClosed
  let T := (univ : Set G.B) ×ˢ Ici (0:ℝ)
  let W := {p : G.B × ℝ | p.2 ∈ Ico 0 G.product.width}
  have hW : W ∈ 𝓝[T] (x,0) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt (gt_mem_nhds G.product.positive))] with y hy ht
    exact ⟨hy.2,ht⟩
  have h := G.product.smooth.continuousOn (x,0) ⟨le_rfl,G.product.positive⟩
  have h' : ContinuousWithinAt G.product.enter T (x,0) :=
    h.mono_of_mem_nhdsWithin hW
  have hn := h' (hc.isOpen_compl.mem_nhds (show G.product.enter (x,0) ∈ (range A.a)ᶜ by
    rw [G.product.zero]; exact side_safe G x))
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhdsWithin_prod_iff.mp (inter_mem hW hn)
  rw [nhdsWithin_univ] at hU
  obtain ⟨a,ha,hv⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hV
  refine ⟨a,?_⟩
  filter_upwards [hU] with y hy
  exact ⟨ha,fun t ht => ⟨(hs (a := (y,t)) ⟨hy,hv ht⟩).1.2,(hs (a := (y,t)) ⟨hy,hv ht⟩).2⟩⟩

lemma safe_width : ∃ a : G.B → ℝ, ContMDiff G.B.model 𝓘(ℝ, ℝ) ∞ a ∧
    ∀ x, a x ∈ safeWidths G x := by
  have cv (x : G.B) : Convex ℝ (safeWidths G x) := by
    apply convex_iff_ordConnected.mpr
    constructor
    intro a ha b hb t ht
    exact ⟨ha.1.trans_le ht.1,fun u hu => hb.2 u ⟨hu.1,hu.2.trans_le ht.2⟩⟩
  have := G.B.model.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace G.B.dim G.B.kind) G.B
  obtain ⟨a,ha⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := ⊤) G.B.model cv (safe_local G)
  exact ⟨a,a.contMDiff,ha⟩
end IndexGeometry.TOP08.Rounding

open scoped ContDiff Topology
open Set Filter
namespace IndexGeometry.TOP08.Rounding

/-- Stretch the unit interval to the positive ray without changing a neighborhood of zero. -/
def lengthen (t : ℝ) := t + Real.smoothTransition (4*t-1) / (1-t)

lemma lengthen_small {t : ℝ} (ht : t ≤ 1/4) : lengthen t = t := by
  simp [lengthen,Real.smoothTransition.zero_of_nonpos (show 4*t-1 ≤ 0 by linarith)]

lemma lengthen_smooth {t : ℝ} (ht : t < 1) : ContDiffAt ℝ ∞ lengthen t := by
  exact contDiffAt_id.add ((Real.smoothTransition.contDiffAt.comp t
    ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).div
    (contDiffAt_const.sub contDiffAt_id) (sub_pos.mpr ht).ne')

lemma lengthen_pos {t : ℝ} (ht : t < 1) : 0 < deriv lengthen t := by
  let f := fun t : ℝ => Real.smoothTransition (4*t-1)
  have hf : Monotone f := fun a b h => Real.smoothTransition.monotone (by linarith)
  have hd : DifferentiableAt ℝ f t :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _ |>.comp t
      (((differentiableAt_const _).mul differentiableAt_id).sub (differentiableAt_const _))
  have e := (hasDerivAt_id' t).add (hd.hasDerivAt.div
    ((hasDerivAt_id' t).const_sub 1) (sub_pos.mpr ht).ne')
  change HasDerivAt lengthen _ t at e
  rw [e.deriv]
  have h := mul_nonneg (show 0 ≤ deriv f t from hf.deriv_nonneg) (sub_pos.mpr ht).le
  have k : 0 ≤ f t := Real.smoothTransition.nonneg _
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact div_nonneg (by linarith) (sq_nonneg _)

lemma lengthen_strict : StrictMonoOn lengthen (Iio 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio _)
  · exact fun _ h => (lengthen_smooth h).continuousAt.continuousWithinAt
  · exact fun _ h => lengthen_pos (show _ ∈ Iio (1:ℝ) from interior_subset h)

def shorten := Function.invFunOn lengthen (Iio 1)

lemma shorten_lengthen {t : ℝ} (ht : t < 1) : shorten (lengthen t) = t :=
  lengthen_strict.injOn.leftInvOn_invFunOn ht

lemma shorten_spec (u : ℝ) : shorten u < 1 ∧ lengthen (shorten u) = u := by
  refine Function.invFunOn_pos (f := lengthen) (s := Iio 1) (b := u) ?_
  by_cases hu : u ≤ 1/4
  · exact ⟨u,show u < 1 by linarith,lengthen_small hu⟩
  let v := 1 - 1/(u+2)
  have hd : 0 < u+2 := by linarith
  have hv : v < 1 := sub_lt_self _ (one_div_pos.mpr hd)
  have hv' : 1/2 ≤ v := by
    unfold v
    have h : 1/(u+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hle : u ≤ lengthen v := by
    rw [lengthen,Real.smoothTransition.one_of_one_le (by linarith)]
    rw [show 1-v = 1/(u+2) by unfold v; ring,one_div_one_div]
    linarith
  have hc : ContinuousOn lengthen (Icc 0 v) := fun _ h =>
    (lengthen_smooth (h.2.trans_lt hv)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show 0 ≤ v by linarith) hc
    (show u ∈ Icc (lengthen 0) (lengthen v) from
      ⟨by rw [lengthen_small (by norm_num : (0:ℝ) ≤ 1/4)]; linarith,hle⟩)
  exact ⟨t,ht.2.trans_lt hv,e⟩

lemma shorten_smooth : ContDiff ℝ ∞ shorten := by
  rw [contDiff_iff_contDiffAt]
  intro u
  obtain ⟨ht,he⟩ := shorten_spec u
  have h := lengthen_smooth ht
  have hd := (h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv (lengthen_pos ht).ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := h.toOpenPartialHomeomorph lengthen hd hn
  have hu : u ∈ e.target := he ▸ h.image_mem_toOpenPartialHomeomorph_target hd hn
  have hx : e.symm u = shorten u :=
    (congrArg e.symm he.symm).trans (e.left_inv (h.mem_toOpenPartialHomeomorph_source hd hn))
  have hs : ContDiffAt ℝ ∞ e.symm u := by
    rw [← he]
    exact h.to_localInverse hd hn
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hu,hs.continuousAt.eventually
    (gt_mem_nhds (show e.symm u < 1 by rwa [hx]))] with v hv hv'
  exact lengthen_strict.injOn (shorten_spec v).1 hv' ((shorten_spec v).2.trans (e.right_inv hv).symm)

lemma shorten_small {t : ℝ} (ht : t ≤ 1/4) : shorten t = t :=
  (congrArg shorten (lengthen_small ht).symm).trans (shorten_lengthen (by linarith))

lemma shorten_strict : StrictMono shorten := by
  intro u v h
  by_contra! hn
  have e := lengthen_strict.monotoneOn (shorten_spec v).1 (shorten_spec u).1 hn
  rw [(shorten_spec u).2,(shorten_spec v).2] at e
  exact h.not_ge e

def squeeze (a t : ℝ) := a * shorten (t/a)
def unsqueeze (a t : ℝ) := a * lengthen (t/a)

lemma squeeze_small {a t : ℝ} (ha : 0 < a) (ht : t ≤ a/4) : squeeze a t = t := by
  rw [squeeze,shorten_small ((div_le_iff₀ ha).mpr (by linarith)),mul_div_cancel₀ _ ha.ne']

lemma squeeze_strict {a : ℝ} (ha : 0 < a) : StrictMono (squeeze a) :=
  fun _ _ h => mul_lt_mul_of_pos_left (shorten_strict ((div_lt_div_iff_of_pos_right ha).mpr h)) ha

lemma squeeze_lt {a : ℝ} (ha : 0 < a) (t : ℝ) : squeeze a t < a :=
  mul_lt_of_lt_one_right ha (shorten_spec _).1

lemma unsqueeze_squeeze {a : ℝ} (ha : 0 < a) (t : ℝ) : unsqueeze a (squeeze a t) = t := by
  rw [unsqueeze,squeeze,mul_div_cancel_left₀ _ ha.ne',(shorten_spec _).2,mul_div_cancel₀ _ ha.ne']

lemma squeeze_unsqueeze {a t : ℝ} (ha : 0 < a) (ht : t < a) : squeeze a (unsqueeze a t) = t := by
  rw [squeeze,unsqueeze,mul_div_cancel_left₀ _ ha.ne',shorten_lengthen ((div_lt_one ha).mpr ht),
    mul_div_cancel₀ _ ha.ne']

open Geometry Topology TopologicalSpace
open scoped Manifold
variable {M B : Space} {i : BoundaryMarking B M} (c : CollarChart i)
  {a : B → ℝ}

def compress (a : B → ℝ) (z : B × ℝ) : B × ℝ := (z.1,squeeze (a z.1) z.2)
def decompress (a : B → ℝ) (z : B × ℝ) : B × ℝ := (z.1,unsqueeze (a z.1) z.2)

lemma compress_smooth (ha : ContMDiff B.model 𝓘(ℝ,ℝ) ∞ a) (hp : ∀ x, 0 < a x) :
    ContMDiff (B.model.prod 𝓘(ℝ,ℝ)) (B.model.prod 𝓘(ℝ,ℝ)) ∞ (compress a) := by
  have h : ContMDiff (B.model.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun z : B × ℝ => a z.1) :=
    ha.comp contMDiff_fst
  exact contMDiff_fst.prodMk (h.mul (shorten_smooth.contMDiff.comp
    (contMDiff_snd.div₀ h fun z => (hp z.1).ne')))

lemma decompress_smooth (ha : ContMDiff B.model 𝓘(ℝ,ℝ) ∞ a) (hp : ∀ x, 0 < a x)
    (z : B × ℝ) (hz : z.2 < a z.1) :
    ContMDiffAt (B.model.prod 𝓘(ℝ,ℝ)) (B.model.prod 𝓘(ℝ,ℝ)) ∞ (decompress a) z := by
  have h : ContMDiffAt (B.model.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun z : B × ℝ => a z.1) z :=
    (ha.comp contMDiff_fst) z
  exact contMDiffAt_fst.prodMk (h.mul
    ((lengthen_smooth ((div_lt_one (hp z.1)).mpr hz)).contMDiffAt.comp z
      (contMDiffAt_snd.div₀ h (hp z.1).ne')))

lemma squeeze_zero {a : ℝ} (ha : 0 < a) : squeeze a 0 = 0 := squeeze_small ha (by linarith)

lemma narrow_collar (ha : ContMDiff B.model 𝓘(ℝ,ℝ) ∞ a) (hp : ∀ x, 0 < a x)
    (U : Set M) (hu : ∀ x t, t ∈ Ico 0 (a x) → t < c.width ∧ c.enter (x,t) ∈ U) :
    ∃ b : CollarChart i, (↑b.patch : Set M) ⊆ U ∧
      ∀ x : B, b.enter =ᶠ[𝓝 (x,(0:ℝ))] c.enter := by
  let V : Set c.patch := {y | (c.coord y).2 < squeeze (a (c.coord y).1) 1}
  have hs := compress_smooth ha hp
  have hv : IsOpen V := by
    have h := hs.continuous.comp (c.inverseSmooth.continuous.fst.prodMk
      (continuous_const (y := (1:ℝ))))
    exact isOpen_lt c.inverseSmooth.continuous.snd h.snd
  let W : Opens M := ⟨Subtype.val '' V,c.patch.isOpen.isOpenMap_subtype_val _ hv⟩
  have hsub : W ≤ c.patch := image_subset_range _ _ |>.trans (by simp)
  let j : W → c.patch := Set.inclusion hsub
  have hj (y : W) : j y ∈ V := by
    obtain ⟨u,h,e⟩ := y.property
    rwa [show j y = u from Subtype.ext e.symm]
  have ht (y : W) : (c.coord (j y)).2 < a (c.coord (j y)).1 :=
    lt_trans (hj y) (squeeze_lt (hp _) 1)
  have hmem (p : B × ℝ) (h : p.2 ∈ Ico (0:ℝ) 1) :
      (compress a p).2 ∈ Ico (0:ℝ) c.width := by
    have h0 := (squeeze_strict (hp p.1)).monotone h.1
    rw [squeeze_zero (hp p.1)] at h0
    exact ⟨h0,(hu p.1 _ ⟨h0,squeeze_lt (hp _) _⟩).1⟩
  have into (p : B × ℝ) (h : p.2 ∈ Ico (0:ℝ) 1) : c.enter (compress a p) ∈ W := by
    refine ⟨⟨_,c.into _ (hmem p h)⟩,?_,rfl⟩
    simp only [V,mem_ofPred_eq,c.left _ (hmem p h)]
    exact squeeze_strict (hp p.1) h.2
  refine ⟨{width := 1
           positive := zero_lt_one
           enter := c.enter ∘ compress a
           zero := fun x => by simp [compress,squeeze_zero (hp x),c.zero]
           smooth := c.smooth.comp hs.contMDiffOn hmem
           patch := W
           into := into
           inside := ?_
           coord := decompress a ∘ c.coord ∘ j
           inverseSmooth := ?_
           bounds := ?_
           left := ?_
           right := ?_},?_,?_⟩
  · intro p h
    apply c.inside
    refine ⟨?_,(hmem p ⟨h.1.le,h.2⟩).2⟩
    change 0 < squeeze (a p.1) p.2
    simpa only [squeeze_zero (hp p.1)] using squeeze_strict (hp p.1) h.1
  · intro y
    exact (decompress_smooth ha hp _ (ht y)).comp y
      ((c.inverseSmooth.comp (contMDiff_inclusion hsub)) y)
  · intro y
    let z := c.coord (j y)
    have hm := squeeze_strict (hp z.1)
    constructor
    · apply hm.le_iff_le.mp
      rw [squeeze_zero (hp z.1)]
      change 0 ≤ squeeze (a z.1) (unsqueeze (a z.1) z.2)
      rw [squeeze_unsqueeze (hp _) (ht y)]
      exact (c.bounds _).1
    · apply hm.lt_iff_lt.mp
      change squeeze (a z.1) (unsqueeze (a z.1) z.2) < _
      rw [squeeze_unsqueeze (hp _) (ht y)]
      exact hj y
  · intro p h
    change decompress a (c.coord ⟨_,c.into _ (hmem p h)⟩) = p
    rw [c.left _ (hmem p h)]
    exact Prod.ext rfl (unsqueeze_squeeze (hp _) _)
  · intro y
    change c.enter (compress a (decompress a (c.coord (j y)))) = _
    rw [show compress a (decompress a (c.coord (j y))) = c.coord (j y) from
      Prod.ext rfl (squeeze_unsqueeze (hp _) (ht y))]
    exact c.right (j y)
  · intro y hy
    let u : W := ⟨y,hy⟩
    have h := (hu _ _ ⟨(c.bounds (j u)).1,ht u⟩).2
    change c.enter (c.coord (j u)) ∈ U at h
    rwa [c.right] at h
  · intro x
    have ho : IsOpen {p : B × ℝ | p.2 < a p.1 / 4} :=
      isOpen_lt continuous_snd ((ha.continuous.comp continuous_fst).div_const _)
    filter_upwards [ho.mem_nhds (x := (x,0)) (show 0 < a x / 4 by linarith [hp x])] with p h
    exact congrArg c.enter (Prod.ext rfl (squeeze_small (hp p.1) (le_of_lt h)))

open JointTopology.HandleData SmoothManifolds.ModelData
lemma smooth_of_testing {N : Space} {f : M → N} (x : M)
    (h : ∀ (d : ℕ) (s : Set (Euclidean d)) (g : s → M) (z : s), g z = x →
      charts M.presentation s g z → charts N.presentation s (f ∘ g) z) :
    ContMDiffAt M.model N.model ∞ f x := by
  let e := extChartAt M.model x
  let s := range M.model
  let z : s := ⟨e x,mem_range_self _⟩
  let g : s → M := e.symm ∘ Subtype.val
  have hx : g z = x := e.left_inv (mem_extChartAt_source _)
  have hc : ContinuousAt g z :=
    (continuousAt_extChartAt_symm (I := M.model) x).comp (x := z) continuous_subtype_val.continuousAt
  have hg : charts M.presentation s g z := by
    apply Atlas.chartPlot hc
    rw [hx]
    refine ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,?_⟩
    have ht : ∀ᶠ y in 𝓝 z, y.val ∈ e.target :=
      (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun y : s => y.property⟩ : Tendsto Subtype.val (𝓝 z) (𝓝[s] z.val))
        (extChartAt_target_mem_nhdsWithin x)
    filter_upwards [ht] with y hy using (e.right_inv hy).symm
  have hf := h _ s g z hx hg
  have he := Atlas.plotChart (M := N) hf
  rw [Function.comp_apply,hx] at he
  rw [contMDiffAt_iff]
  constructor
  · have hh : ContinuousAt (fun y => (⟨e y,mem_range_self _⟩ : s)) x :=
      IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_extChartAt x)
    apply (hf.1.comp hh).congr
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy using
      congrArg f (e.left_inv hy)
  · obtain ⟨U,ho,hu,F,hF,eq⟩ := he
    apply (hF.contDiffAt (ho.mem_nhds hu)).contDiffWithinAt.congr_of_eventuallyEq
    · rw [nhds_subtype] at eq
      obtain ⟨V,hV,hsub⟩ := eq
      filter_upwards [mem_nhdsWithin_of_mem_nhds hV,self_mem_nhdsWithin] with y hy hys
      exact (hsub (a := (⟨y,hys⟩ : s)) hy).symm
    · exact eq.eq_of_nhds.symm

lemma smooth_into_open {N : Space} {W : Opens N} {V : Opens M} (f : V → W)
    (h : ContMDiff M.model N.model ∞ (Subtype.val ∘ f)) :
    ContMDiff M.model N.model ∞ f := by
  intro x
  rw [contMDiffAt_iff_target]
  have hx := contMDiffAt_iff_target.mp (h x)
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr hx.1,hx.2⟩
end IndexGeometry.TOP08.Rounding

namespace IndexGeometry.TOP08.Rounding
open Geometry Filter Topology Surgery.Rounding

variable {M : Space} {p q : ℕ} (A : Datum M p q)

/-- Restrict the smooth local inverses across the entire attaching disk,
including its boundary. -/
lemma attaching_plots (z : Foot p q) :
    matchesAt (ambient (fun w : Foot p q => (w.1.val,w.2.val)))
      (charts M.presentation) A.a z := by
  obtain ⟨u,U,_,hs,he,_,hu⟩ := injective_extension A
  intro d s f x _
  let g : s → domain p q := fun y => ((f y).1,(f y).2.val)
  have hg (y) : g y ∈ cut p q := (f y).2.property
  have eq : u ∘ g = A.a ∘ f := funext fun y =>
    (he (hg y)).trans (attachment_val A (g y) (hg y))
  have hb := hu _ (hs (hg x))
  constructor
  · intro h
    rw [← eq]
    exact smooth_plot (g := g) hb.1 h
  · intro h
    have hc : ContinuousAt f x := A.embedding.isInducing.continuousAt_iff.mpr h.1
    have hd : ContinuousAt g x :=
      hc.fst.prodMk (continuous_subtype_val.continuousAt.comp hc.snd)
    have hi : M.model.IsInteriorPoint (u (g x)) := by
      rw [he (hg x)]
      exact attachment_interior A _ (hg x)
    rw [← eq] at h
    exact inverse_plot (g := g) hb hi hd h

lemma leg_intersection (x : M × unitInterval) (y : D p × D q) :
    cylinder A x = block A y ↔ ∃ z : Foot p q, x = (A.a z,1) ∧ y = (edge z.1,z.2) :=
  glued_meet (f := fun z => (A.a z,(1 : unitInterval)))
    ((edge_closed p).prodMap (IsClosedEmbedding.id (X := D q))).injective x y

variable {A} (G : Germs A)

/-- The graph and sector descriptions of the coordinate square agree. -/
lemma open_sector (hf : OutwardFree G) (r : ℝ) (_ : 0 < r) (hr : r < G.width) :
    ∃ j : RingFace p q × LevelCharts.Region r → Trace A, IsOpenEmbedding j ∧
      ∀ x, corner A G x.1 x.2.val (j x) := by
  have e : LevelCharts.Region r = sectorBox r := by
    ext u
    simp only [LevelCharts.Region,sectorBox,mem_ofPred_eq,side_of_graph]
  rw [e]
  obtain ⟨j,hj,_,hj'⟩ := rim_chart G hf hr
  exact ⟨j,hj,hj'⟩

lemma trace_models (hf : OutwardFree G) (hi : ∀ z, G.radial z ∈ M.model.interior M) :
    LocalModels M.dim (tracePlots A G) (traceBoundary A) := by
  have hbox (u : Plane) (h : |u.1| < G.width ∧ |u.2| < G.width) : box G u :=
    ⟨abs_lt.mp h.1,abs_lt.mp h.2⟩
  exact TraceCharts.cover A G hf hi (trace_legs A).1 (trace_legs A).2 (outgoing_closed A)
    (leg_intersection A) (exterior_closed A) (open_sector G hf)
    (fun _ _ _ _ => corner_unique G)
    (fun _ _ u v _ hu hv => corner_injective G (hbox u hu) (hbox v hv))
    (fun z u b hu => corner_outgoing G hf z u (hbox u hu) b)
    (attaching_plots A) (fun _ _ _ => cylinder_cases G)

lemma level_models (hf : OutwardFree G) (hi : ∀ z, G.radial z ∈ M.model.interior M) :
    LocalModels (p+q) (outgoingPlots A G) (range (oldPoint G)) := by
  have he : range (oldPoint G) =
      {b | ∃ y : G.B, outgoingMap A b = cylinder A (G.side.incl y,1)} := by
    ext b
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(outgoing_closed A).injective hy.symm⟩
  rw [he]
  exact LevelCharts.cover G hf hi (trace_legs A).1 (trace_legs A).2 (outgoing_closed A)
    (leg_intersection A) (exterior_closed A) (by intro d s x f; exact cylinder_cases G)
    (open_sector G hf) (fun h k => corner_unique G h k) (corner_outgoing G hf)

lemma incoming_embedding (P : Presentation A G) : GEO12.Embedding M P.W (bottom G P) := by
  apply plot_embedding (P.body.isEmbedding.comp (incoming_closed A).isEmbedding)
  intro z d s f x _
  exact (Iff.intro (bottom_forward G) (bottom_backward G)).trans
    (P.traceAtlas _ d s (incoming A ∘ f) x rfl)

lemma outgoing_embedding (P : Presentation A G) : GEO12.Embedding P.N P.W (topEnd G P) :=
  plot_embedding (P.body.isEmbedding.comp
    ((outgoing_closed A).isEmbedding.comp P.level.symm.isEmbedding)) (top_matches G P)

/-- Shrink the old collar away from the attaching region and transfer it
to the new level. Shrinking is the identity as a germ at every base point. -/
lemma preserved_collar (P : Presentation A G) (old : BoundaryMarking G.B P.N)
    (hfull : range old.incl = P.N.model.boundary P.N)
    (hold : old.incl = P.level ∘ oldPoint G) :
    ∃ b : CollarChart old, ∀ x : G.B, ∀ᶠ z in 𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0),
      topEnd G P (b.enter z) = P.body (cylinder A (G.product.enter z,1)) := by
  obtain ⟨a,ha,hs⟩ := safe_width G
  obtain ⟨c,hc,he⟩ := narrow_collar G.product ha (fun x => (hs x).1)
    (range A.a)ᶜ (fun x => (hs x).2)
  have htop (x : G.B) : topEnd G P (old.incl x) = P.body (cylinder A (G.side.incl x,1)) := by
    simp only [hold,topEnd,Function.comp_apply,Homeomorph.symm_apply_apply]
    rfl
  have ht : CollarTransfer.Testing := by
    intro M N f x
    exact smooth_of_testing (f := f) x
  have ho : CollarTransfer.IntoOpen := by
    intro M N W V f
    exact smooth_into_open f
  have hcs : CollarTransfer.CylinderCases G := by
    intro d s x f
    exact cylinder_cases G
  obtain ⟨b,_,hb⟩ := CollarTransfer.transfer ht ho G (trace_legs A).1 hcs (outgoing_closed A)
    P old hfull htop c hc
  refine ⟨b,fun x => ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt (gt_mem_nhds b.positive)),
    (he x).filter_mono nhdsWithin_le_nhds] with z hz hlt eq
  rw [hb z ⟨hz,hlt⟩,eq]

/-- The rounded trace with both marked end embeddings, the old product side
and the outward-first orientation signs. -/
theorem realization : Surgery.Rounding.realization := by
  apply realization_of_presentations
  intro M p q A G hf hi
  obtain ⟨P,hb⟩ := presentation_of_local_models G (range (oldPoint G))
    (level_models G hf hi) (trace_models G hf hi)
  obtain ⟨old,hfull,hold⟩ := old_marking G P hb
  obtain ⟨b,he⟩ := preserved_collar G P old hfull hold
  refine ⟨P,ends_of_collar G P old hfull b he ?_⟩
  exact Surgery.Rounding.orientation A G hf hi P (trace_legs A).1 (trace_legs A).2
    (outgoing_closed A) (fun z => (leg_intersection A _ _).mpr ⟨z,rfl,rfl⟩)
    (incoming_embedding G P) (outgoing_embedding G P)

end IndexGeometry.TOP08.Rounding
