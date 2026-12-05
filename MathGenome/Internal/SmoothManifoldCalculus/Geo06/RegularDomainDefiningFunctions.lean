import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.RegularDomainDefiningFunctions
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularDomains
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothCutoffs
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothProperExhaustion
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Batteries.Tactic.OpenPrivate

namespace Geo06.RegularDomainDefiningFunctions

open _root_.SmoothManifolds (ModelKind ScalarContDiffAt ScalarContDiff
  scalarContDiffAt_iff scalarContDiff_finsum)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.RegularDomainData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.SliceData
open Specs.Geo06.EmbeddedSubmanifoldSlices (asMixed CompatibleChartValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.ManifoldMapClasses
  (IsContDiffEmbeddedInclusionValue IsRegularValueValue IsSubmersionAtValue)
open Specs.Geo06.RegularDomainDefiningFunctions
open _root_.SmoothManifolds.RegularDomains
  (realChart_isContDiffAtlas mem_iff_slice full_sliceProjection)
open _root_.SmoothManifolds.SliceStructures (coordinateSlice_full)
open Set Filter
open scoped Topology ContDiff

open private atlas_mono from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
open private half_slice_face_not_interior from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularDomains

universe u v

variable {n : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
variable {r : ℕ∞} {B : Set (ModelChart n b M)}

private theorem scalar_mono {s : ℕ∞} (hrs : r ≤ s) {f : M → ℝ} {p : M}
    (hf : ScalarContDiffAt s B f p) : ScalarContDiffAt r B f p :=
  ⟨hf.1, fun e he hp => by
    obtain ⟨U, hU, hpU, F, hF, hrep⟩ := hf.2 e he hp
    exact ⟨U, hU, hpU, F, hF.of_le (by exact_mod_cast hrs), hrep⟩⟩

private theorem scalar_map {f : M → ℝ} {p : M} (hf : ScalarContDiffAt r B f p) :
    ManifoldContDiffAt r B {realChart} f p :=
  ⟨((scalarContDiffAt_iff r B f p).mp hf).1, fun e he d hd hp _ => by
    rcases mem_singleton_iff.mp hd with rfl
    exact hf.2 e he hp⟩

/-- Scalar representatives detect surjectivity in the global real chart. -/
private theorem submersion_iff_scalar_derivative
    (hB : IsContDiffAtlas 1 B) {f : M → ℝ} {p : M}
    (hf : ScalarContDiffAt 1 B f p)
    (e : ModelChart n b M) (he : e ∈ B) (hp : p ∈ e.source)
    {F : Euclidean n → ℝ} {L : Euclidean n →L[ℝ] ℝ}
    (hL : HasFDerivAt F L (e p).val) (hrep : (fun x => F (e x).val) =ᶠ[𝓝 p] f) :
    IsSubmersionAtValue B {realChart} f p ↔ L ≠ 0 := by
  let P : Euclidean n →L[ℝ] Euclidean 1 := ContinuousLinearMap.pi (fun _ => L)
  have hP : HasFDerivAt (fun z (_ : Fin 1) => F z) P (e p).val :=
    hasFDerivAt_pi.mpr (fun _ => hL)
  have hchart : chartDerivative e realChart f p = P :=
    _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ p hp P
      ⟨_, hP, hrep.fun_comp (fun t (_ : Fin 1) => t)⟩
  have hi := (Geo06.ManifoldMapClasses.chart_invariants hB
    (atlas_mono realChart_isContDiffAtlas le_top) f p (scalar_map hf)
    e realChart he (mem_singleton _) hp (mem_univ _)).2.2
  rw [hi, hchart]
  constructor
  · intro hs hz
    obtain ⟨x, hx⟩ := hs (fun _ => 1)
    have hx₀ : L x = 1 := congrFun hx 0
    simp [hz] at hx₀
  · intro h
    obtain ⟨x, hx⟩ : ∃ x, L x ≠ 0 := by
      by_contra! hzero
      exact h (ContinuousLinearMap.ext hzero)
    intro y
    refine ⟨(y 0 / L x) • x, funext (fun i => ?_)⟩
    change L ((y 0 / L x) • x) = y i
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx, Fin.eq_zero i]

private theorem submersion_congr (hr : 1 ≤ r) (hB : IsContDiffAtlas 1 B)
    {f g : M → ℝ} {p : M} (hf : ScalarContDiffAt r B f p) (hg : ScalarContDiffAt r B g p)
    (hfg : f =ᶠ[𝓝 p] g) (h : IsSubmersionAtValue B {realChart} f p) :
    IsSubmersionAtValue B {realChart} g p := by
  obtain ⟨e, he, hp⟩ := hB.1 p
  obtain ⟨U, hU, hpU, F, hF, hrep⟩ := ((scalarContDiffAt_iff r B f p).mp hf).2 e he hp
  have hr₀ : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hL := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt hr₀).hasFDerivAt
  exact (submersion_iff_scalar_derivative hB (scalar_mono hr hg) e he hp hL
    (hrep.trans hfg)).mpr
    ((submersion_iff_scalar_derivative hB (scalar_mono hr hf) e he hp hL hrep).mp h)

/-- Local equations in a full-dimensional half-slice. -/
private structure BoundaryChart (r : ℕ∞) (B : Set (ModelChart n b M)) (D : Set M) where
  chart : ModelChart n .euclidean M
  normal : Fin n
  compatible : CompatibleChartValue r B chart
  membership : ∀ p ∈ chart.source, p ∈ D ↔ 0 ≤ (chart p).val normal
  interior_membership : ∀ p ∈ chart.source, p ∈ interior D ↔ 0 < (chart p).val normal

private theorem boundary_chart (hr : 1 ≤ r) {a : ModelKind} {D : Set M}
    {A : Set (ModelChart n a D)} (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B)
    (hbd : mixedIntrinsicBoundaryValue (asMixed B) = ∅)
    (hinc : IsContDiffEmbeddedInclusionValue A B r)
    (p : D) (hp : p ∈ mixedIntrinsicBoundaryValue (asMixed A)) :
    ∃ c : BoundaryChart r B D, p.val ∈ c.chart.source := by
  obtain ⟨c, hc, hpc, hs, hface⟩ :=
    Geo06.EmbeddedSubmanifoldSlices.boundary_slice r hr hA hB hbd Subtype.val hinc p hp
  rw [Subtype.range_coe] at hs
  cases n with
  | zero =>
    obtain ⟨_, hx⟩ := hface
    exact hx.elim
  | succ k =>
    have hm (x : M) (hx : x ∈ c.source) : x ∈ D ↔ 0 ≤ (c x).val (Fin.last k) := by
      rw [mem_iff_slice hs hx, coordinateSlice_full]
      rfl
    refine ⟨⟨c, Fin.last k, hc, hm, ?_⟩, hpc⟩
    intro x hx
    constructor
    · intro hi
      apply lt_of_le_of_ne ((hm x hx).mp (interior_subset hi))
      intro hz
      apply half_slice_face_not_interior hs hx _ hi
      refine ⟨le_rfl, ?_⟩
      rw [full_sliceProjection _root_.SmoothManifolds.SliceStructures.sliceProjection_embedding]
      exact hz.symm
    · intro hz
      have hccont : ContinuousAt (fun y => (c y).val (Fin.last k)) x :=
        (continuous_apply (Fin.last k)).continuousAt.comp
          (continuous_subtype_val.continuousAt.comp
            (c.continuousOn.continuousAt (c.open_source.mem_nhds hx)))
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [c.open_source.mem_nhds hx,
        hccont (Ioi_mem_nhds hz)] with y hy hpos
      exact (hm y hy).mpr (le_of_lt hpos)

private theorem coordinate_scalar {D : Set M} (C : BoundaryChart r B D) (p : M)
    (hp : p ∈ C.chart.source) :
    ScalarContDiffAt r B (fun x => -(C.chart x).val C.normal) p := by
  apply (scalarContDiffAt_iff r B _ p).mpr
  refine ⟨((continuous_apply C.normal).continuousAt.comp
    (continuous_subtype_val.continuousAt.comp
      (C.chart.continuousOn.continuousAt (C.chart.open_source.mem_nhds hp)))).neg, ?_⟩
  intro e he hpe
  obtain ⟨U, hU, hpU, F, hF, hrep⟩ := (C.compatible e he p hp hpe).2
  exact ⟨U, hU, hpU, fun z => -F z C.normal, ((contDiffOn_pi.mp hF) C.normal).neg,
    hrep.fun_comp (fun z : Euclidean n => -z C.normal)⟩

private theorem mem_of_support {f : M → ℝ} {U : Set M}
    (hs : sectionSupport f ⊆ U) {x : M} (hx : f x ≠ 0) : x ∈ U :=
  hs (subset_closure hx)

private theorem weighted_scalar {ι : Type v} (U : ι → Set M) (w f : ι → M → ℝ)
    (hw : ∀ i, ScalarContDiff r B (w i))
    (hlf : LocallyFinite (fun i => sectionSupport (w i)))
    (hsub : ∀ i, sectionSupport (w i) ⊆ U i)
    (hf : ∀ i x, x ∈ U i → ScalarContDiffAt r B (f i) x) :
    ScalarContDiff r B (fun x => ∑ᶠ i, w i x * f i x) := by
  apply scalarContDiff_finsum (f := fun i x => w i x * f i x) _ (hlf.subset ?_)
  · intro i x
    by_cases hx : x ∈ U i
    · exact ScalarContDiffAt.mul (hw i x) (hf i x hx)
    · have hnot : x ∉ sectionSupport (w i) := fun h => hx (hsub i h)
      apply (ScalarContDiffAt.const r B 0 x).congr
      filter_upwards [isClosed_closure.compl_mem_nhds hnot] with y hy
      have hy₀ : w i y = 0 := by
        by_contra h
        exact hy (subset_closure h)
      simp [hy₀]
  · intro i
    exact closure_mono (fun x hx => left_ne_zero_of_mul hx)

/-- Pointwise estimates for a signed partition sum. The last inequality
keeps the contribution of any selected local equation on the domain. -/
private theorem weighted_signs {ι : Type v} {D : Set M}
    (U : ι → Set M) (w f : ι → M → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (hlf : LocallyFinite (fun i => sectionSupport (w i)))
    (hsub : ∀ i, sectionSupport (w i) ⊆ U i)
    (hsum : ∀ x, ∑ᶠ i, w i x = 1)
    (hf : ∀ i x, x ∈ U i →
      (x ∈ interior D → f i x < 0) ∧ (x ∈ frontier D → f i x = 0) ∧
      (x ∉ D → 0 < f i x)) (x : M) :
    let g := ∑ᶠ i, w i x * f i x
    (∃ i, 0 < w i x) ∧
    (x ∈ interior D → g < 0) ∧ (x ∈ frontier D → g = 0) ∧
    (x ∉ D → 0 < g) ∧
    (x ∈ D → ∀ i, g ≤ w i x * f i x) := by
  classical
  let s := (hlf.point_finite x).toFinset
  have hs (i : ι) (hi : w i x ≠ 0) : i ∈ s :=
    (hlf.point_finite x).mem_toFinset.mpr (subset_closure hi)
  have hinactive (i : ι) (hi : x ∉ U i) : w i x = 0 := by
    by_contra hn
    exact hi (mem_of_support (hsub i) hn)
  have hw₁ : ∑ i ∈ s, w i x = 1 :=
    (finsum_eq_sum_of_support_subset (f := fun i => w i x) (fun i hi => hs i hi)).symm.trans
      (hsum x)
  have hg₁ : ∑ᶠ i, w i x * f i x = ∑ i ∈ s, w i x * f i x :=
    finsum_eq_sum_of_support_subset (fun i => w i x * f i x)
      (fun i hi => hs i (left_ne_zero_of_mul hi))
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ s, 0 < w i x := by
    by_contra hn
    have hz : ∀ i ∈ s, w i x = 0 := fun j hj =>
      le_antisymm (le_of_not_gt (fun hj' => hn ⟨j, hj, hj'⟩)) (hw j x)
    exact zero_ne_one ((Finset.sum_eq_zero hz).symm.trans hw₁)
  have hxi : x ∈ U i := mem_of_support (hsub i) (ne_of_gt hwi)
  have hnonpos (hx : x ∈ D) (j : ι) : w j x * f j x ≤ 0 := by
    by_cases hj : x ∈ U j
    · apply mul_nonpos_of_nonneg_of_nonpos (hw j x)
      by_cases hxi : x ∈ interior D
      · exact ((hf j x hj).1 hxi).le
      · exact le_of_eq ((hf j x hj).2.1 ⟨subset_closure hx, hxi⟩)
    · simp [hinactive j hj]
  dsimp only
  rw [hg₁]
  refine ⟨⟨i, hwi⟩, ?_, ?_, ?_, ?_⟩
  · intro hx
    exact Finset.sum_neg' (fun j _ => hnonpos (interior_subset hx) j)
      ⟨i, hi, mul_neg_of_pos_of_neg hwi ((hf i x hxi).1 hx)⟩
  · intro hx
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : x ∈ U j
    · rw [(hf j x hj).2.1 hx, mul_zero]
    · rw [hinactive j hj, zero_mul]
  · intro hx
    apply Finset.sum_pos' _ ⟨i, hi, mul_pos hwi ((hf i x hxi).2.2 hx)⟩
    intro j _
    by_cases hj : x ∈ U j
    · exact mul_nonneg (hw j x) ((hf j x hj).2.2 hx).le
    · simp [hinactive j hj]
  · intro hx j
    by_cases hj : j ∈ s
    · rw [← Finset.sum_erase_add s (fun i => w i x * f i x) hj]
      exact add_le_of_nonpos_left (Finset.sum_nonpos (fun k _ => hnonpos hx k))
    · have hz : w j x = 0 := by
        by_contra hn
        exact hj (hs j hn)
      rw [hz, zero_mul]
      exact Finset.sum_nonpos (fun k _ => hnonpos hx k)

private theorem chart_normal_zero {D : Set M} (hD : IsClosed D)
    (C : BoundaryChart r B D) {p : M} (hp : p ∈ C.chart.source)
    (hpb : p ∈ frontier D) : (C.chart p).val C.normal = 0 := by
  have hpd : p ∈ D := hD.closure_eq ▸ hpb.1
  exact le_antisymm (le_of_not_gt (fun h => hpb.2 ((C.interior_membership p hp).mpr h)))
    ((C.membership p hp).mp hpd)

/-- An inward ray of one positively weighted chart detects regularity.
On the domain the other contributions are nonpositive, so they
cannot cancel the selected term's first-order decrease. -/
private theorem submersion_of_boundary_bound (hr : 1 ≤ r)
    (hB : IsContDiffAtlas 1 B) {D : Set M} (hD : IsClosed D)
    (C : BoundaryChart r B D) {f w : M → ℝ} {p : M}
    (hp : p ∈ C.chart.source) (hpb : p ∈ frontier D)
    (hf : ScalarContDiffAt r B f p) (hw : ScalarContDiffAt r B w p)
    (hf₀ : f p = 0) (hwpos : 0 < w p)
    (hbound : ∀ x ∈ D, f x ≤ w x * -(C.chart x).val C.normal) :
    IsSubmersionAtValue B {realChart} f p := by
  obtain ⟨e, he, hpe⟩ := hB.1 p
  obtain ⟨U, hU, hpU, F, hF, hFrep⟩ := ((scalarContDiffAt_iff r B f p).mp hf).2 e he hpe
  obtain ⟨V, hV, hpV, W, hW, hWrep⟩ := ((scalarContDiffAt_iff r B w p).mp hw).2 e he hpe
  obtain ⟨Z, hZ, hpZ, E, hE, hErep⟩ := (C.compatible e he p hp hpe).1
  let c := _root_.SmoothManifolds.InteriorInverse.ambientChart C.chart
  have hpc : p ∈ c.source := ⟨hp, by
    change (C.chart p).val ∈ interior (modelSet n .euclidean)
    simp [modelSet]⟩
  let z := c p
  have hzt : z ∈ c.target := c.map_source hpc
  have hzinv : c.symm z = p := c.left_inv hpc
  have hE₀ : E z = (e p).val := hErep.eq_of_nhds
  have hF₀ : F (E z) = 0 := by rw [hE₀, hFrep.eq_of_nhds, hf₀]
  have hW₀ : W (E z) = w p := by rw [hE₀, hWrep.eq_of_nhds]
  have hz₀ : z C.normal = 0 := chart_normal_zero hD C hp hpb
  have hr₀ : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hLF := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt hr₀).hasFDerivAt
  apply (submersion_iff_scalar_derivative hB (scalar_mono hr hf) e he hpe hLF hFrep).mpr
  intro hzero
  have hLE := ((hE.contDiffAt (hZ.mem_nhds hpZ)).differentiableAt hr₀).hasFDerivAt
  have hLW := ((hW.contDiffAt (hV.mem_nhds hpV)).differentiableAt hr₀).hasFDerivAt
  rw [hzero] at hLF
  rw [← hE₀] at hLF hLW
  have hFcomp := hLF.comp z hLE
  have hWcomp := hLW.comp z hLE
  let P : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj C.normal
  let H : Euclidean n → ℝ := fun y => F (E y) + W (E y) * P y
  have hH : HasFDerivAt H (w p • P) z := by
    have hd := hFcomp.add (hWcomp.mul P.hasFDerivAt)
    change HasFDerivAt H _ z at hd
    simpa [hW₀, show P z = 0 from hz₀] using hd
  let S : Set (Euclidean n) := {y | 0 ≤ P y}
  have hcont : ContinuousAt c.symm z :=
    c.symm.continuousOn.continuousAt (c.open_target.mem_nhds hzt)
  have hnear : Tendsto c.symm (𝓝 z) (𝓝 p) := hzinv ▸ hcont
  have hmax : IsLocalMaxOn H S z := by
    have hloc : ∀ᶠ y in 𝓝 z, y ∈ S → H y ≤ H z := by
      filter_upwards [c.open_target.mem_nhds hzt, hnear.eventually hErep,
        hnear.eventually hFrep, hnear.eventually hWrep] with y hy hEy hFy hWy hyS
      have hcy : c (c.symm y) = y := c.right_inv hy
      change E (c (c.symm y)) = (e (c.symm y)).val at hEy
      rw [hcy] at hEy
      have hyD : c.symm y ∈ D :=
        (C.membership _ (c.map_target hy).1).mpr (by
          change 0 ≤ c (c.symm y) C.normal
          rw [hcy]
          exact hyS)
      have hb := hbound (c.symm y) hyD
      change f (c.symm y) ≤ w (c.symm y) * -(c (c.symm y)) C.normal at hb
      rw [hcy] at hb
      change F (E y) + W (E y) * y C.normal ≤ F (E z) + W (E z) * z C.normal
      rw [hEy, hFy, hWy, hF₀, hz₀, mul_zero, add_zero]
      linarith
    exact ((mem_nhdsWithin_iff_eventually).mpr hloc)
  let v : Euclidean n := fun _ => 1
  have hv : v ∈ posTangentConeAt S z := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    change 0 ≤ z C.normal + t * 1
    rw [hz₀, zero_add, mul_one]
    exact le_of_lt ht
  have hle := hmax.hasFDerivWithinAt_nonpos hH.hasFDerivWithinAt hv
  change w p * 1 ≤ 0 at hle
  rw [mul_one] at hle
  exact (not_le_of_gt hwpos) hle

private structure SignedDefiningFunction (r : ℕ∞) (B : Set (ModelChart n b M))
    (D : Set M) (f : M → ℝ) : Prop where
  contDiff : ScalarContDiff r B f
  negative : ∀ p ∈ interior D, f p < 0
  zero : ∀ p ∈ frontier D, f p = 0
  positive : ∀ p ∉ D, 0 < f p
  regular : IsRegularValueValue B {realChart} f 0

private theorem patch_boundary_charts (T : SmoothManifold n b M) (D : Set M)
    (hr : 1 ≤ r) (hD : IsClosed D)
    (hcover : ∀ p ∈ frontier D,
      ∃ C : BoundaryChart r T.smoothStructure.val D, p ∈ C.chart.source) :
    ∃ f, SignedDefiningFunction r T.smoothStructure.val D f := by
  let ι := BoundaryChart r T.smoothStructure.val D ⊕ Bool
  let U : ι → Set M
    | .inl C => C.chart.source
    | .inr false => interior D
    | .inr true => Dᶜ
  let h : ι → M → ℝ
    | .inl C => fun x => -(C.chart x).val C.normal
    | .inr false => fun _ => -1
    | .inr true => fun _ => 1
  have hU : ∀ i, IsOpen (U i) := by
    rintro (C | (_ | _))
    · exact C.chart.open_source
    · exact isOpen_interior
    · exact hD.isOpen_compl
  have hUc (p : M) : ∃ i, p ∈ U i := by
    by_cases hpi : p ∈ interior D
    · exact ⟨.inr false, hpi⟩
    by_cases hpd : p ∈ D
    · obtain ⟨C, hC⟩ := hcover p ⟨subset_closure hpd, hpi⟩
      exact ⟨.inl C, hC⟩
    · exact ⟨.inr true, hpd⟩
  have hlocal (i : ι) (p : M) (hp : p ∈ U i) :
      ScalarContDiffAt r T.smoothStructure.val (h i) p := by
    rcases i with C | (_ | _)
    · exact coordinate_scalar C p hp
    · exact ScalarContDiffAt.const _ _ _ _
    · exact ScalarContDiffAt.const _ _ _ _
  have hsign (i : ι) (p : M) (hp : p ∈ U i) :
      (p ∈ interior D → h i p < 0) ∧ (p ∈ frontier D → h i p = 0) ∧
      (p ∉ D → 0 < h i p) := by
    rcases i with C | (_ | _)
    · exact ⟨fun hi => neg_neg_of_pos ((C.interior_membership p hp).mp hi),
        fun hb => neg_eq_zero.mpr (chart_normal_zero hD C hp hb),
        fun ho => neg_pos.mpr (lt_of_not_ge fun hn => ho ((C.membership p hp).mpr hn))⟩
    · exact ⟨fun _ => neg_one_lt_zero, fun hb => (hb.2 hp).elim,
        fun ho => (ho (interior_subset hp)).elim⟩
    · exact ⟨fun hi => (hp (interior_subset hi)).elim,
        fun hb => (hp (hD.closure_eq ▸ hb.1)).elim, fun _ => zero_lt_one⟩
  obtain ⟨w, hw, hsub⟩ := Geo06.SmoothPartitions.exists_smooth_partition T U hU hUc
  have hw₀ : ∀ i, ScalarContDiff r T.smoothStructure.val (w i) :=
    fun i p => scalar_mono le_top (hw.1 i p)
  let f : M → ℝ := fun p => ∑ᶠ i, w i p * h i p
  have hf : ScalarContDiff r T.smoothStructure.val f :=
    weighted_scalar U w h hw₀ hw.2.2.1 hsub hlocal
  have hall (p : M) := weighted_signs U w h hw.2.1 hw.2.2.1 hsub hw.2.2.2 hsign p
  refine ⟨f, hf, fun p => (hall p).2.1, fun p => (hall p).2.2.1,
    fun p => (hall p).2.2.2.1, ?_⟩
  intro p hp
  have hpb : p ∈ frontier D := by
    by_contra hn
    by_cases hpd : p ∈ D
    · have hpi : p ∈ interior D := by
        by_contra hi
        exact hn ⟨subset_closure hpd, hi⟩
      exact (ne_of_lt ((hall p).2.1 hpi)) hp
    · exact (ne_of_gt ((hall p).2.2.2.1 hpd)) hp
  obtain ⟨i, hi⟩ := (hall p).1
  have hpi : p ∈ U i := mem_of_support (hsub i) (ne_of_gt hi)
  rcases i with C | (_ | _)
  · exact submersion_of_boundary_bound hr (atlas_mono T.smoothStructure.property.1 le_top)
      hD C hpi hpb (hf p) (hw₀ _ p) hp hi (fun x hx => (hall x).2.2.2.2 hx (.inl C))
  · exact (hpb.2 hpi).elim
  · exact (hpi (hD.closure_eq ▸ hpb.1)).elim

private theorem compactify (T : SmoothManifold n b M) {D : Set M} {f : M → ℝ}
    (hr : 1 ≤ r) (hD : IsClosed D) (hK : IsCompact D)
    (hf : SignedDefiningFunction r T.smoothStructure.val D f) :
    ∃ g, SignedDefiningFunction r T.smoothStructure.val D g ∧
      ∀ c : ℝ, IsCompact {x | g x ≤ c} := by
  obtain ⟨ρ, hρ, hρ₀, hρK, _⟩ := Geo06.SmoothProperExhaustion.exists_smooth_exhaustion T
  obtain ⟨χ, ⟨hχ, hχrange, ⟨V, hV, hDV, hχV⟩, _⟩, hχK⟩ :=
    Geo06.SmoothCutoffs.exists_compactly_supported_smooth_cutoff
      T D univ hK isOpen_univ (subset_univ _)
  let g : M → ℝ := fun x => χ x * f x + (1 - χ x) * (ρ x + 1)
  have hgs : ScalarContDiff r T.smoothStructure.val g := by
    intro p
    have hc := scalar_mono (r := r) le_top (hχ p)
    have hρp := scalar_mono (r := r) le_top (hρ p)
    have hone := ScalarContDiffAt.const r T.smoothStructure.val 1 p
    exact ScalarContDiffAt.add (ScalarContDiffAt.mul hc (hf.contDiff p))
      (ScalarContDiffAt.mul (ScalarContDiffAt.add hone (ScalarContDiffAt.neg hc))
        (ScalarContDiffAt.add hρp hone))
  have hgf (p : M) (hp : p ∈ D) : g =ᶠ[𝓝 p] f := by
    filter_upwards [hV.mem_nhds (hDV hp)] with x hx
    have hχx : χ x = 1 := hχV hx
    simp [g, hχx]
  have hgb (p : M) (hp : p ∈ frontier D) : g p = 0 :=
    (hgf p (hD.closure_eq ▸ hp.1)).eq_of_nhds.trans (hf.zero p hp)
  have hgpos (p : M) (hp : p ∉ D) : 0 < g p := by
    by_cases heq : χ p = 1
    · simpa [g, heq] using hf.positive p hp
    · have hlt := lt_of_le_of_ne (hχrange p).2 heq
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (hχrange p).1 (hf.positive p hp).le)
        (mul_pos (sub_pos.mpr hlt) (by linarith [hρ₀ p]))
  refine ⟨g, ⟨hgs, ?_, hgb, hgpos, ?_⟩, ?_⟩
  · intro p hp
    rw [(hgf p (interior_subset hp)).eq_of_nhds]
    exact hf.negative p hp
  · intro p hp
    have hpd : p ∈ D := by
      by_contra hn
      exact (ne_of_gt (hgpos p hn)) hp
    have he := (hgf p hpd).symm
    exact submersion_congr hr (atlas_mono T.smoothStructure.property.1 le_top)
      (hf.contDiff p) (hgs p) he (hf.regular p (he.eq_of_nhds.trans hp))
  · intro c
    have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun p =>
      ((scalarContDiffAt_iff r _ g p).mp (hgs p)).1
    apply (hχK.union (hρK (c - 1))).of_isClosed_subset (isClosed_le hgcont continuous_const)
    intro p hp
    by_cases hps : p ∈ sectionSupport χ
    · exact Or.inl hps
    · right
      have hz : χ p = 0 := by
        by_contra hn
        exact hps (subset_closure hn)
      change ρ p ≤ c - 1
      have h : ρ p + 1 ≤ c := by simpa [g, hz] using hp
      linarith

theorem exists_defining_function : exists_defining_functionType.{u} := by
  intro n a b M _ T D r A hr hA hbd hD hinc
  classical
  let : T2Space M := T.topologicalManifold.hausdorff
  let : SecondCountableTopology M := T.topologicalManifold.secondCountable
  have hB := atlas_mono T.smoothStructure.property.1 (show r ≤ ⊤ from le_top)
  obtain ⟨hinterior, hfrontier⟩ := Geo06.RegularDomains.regular_domain_topology D
    (atlas_mono hA hr) (atlas_mono hB hr) hbd ⟨hD, hinc.1⟩
  obtain ⟨f, hf⟩ := patch_boundary_charts T D hr hD (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hfrontier.symm ▸ hp
    exact boundary_chart hr hA hB hbd hinc q hq)
  have hfinal : ∃ g, SignedDefiningFunction r T.smoothStructure.val D g ∧
      (IsCompact D → ∀ c : ℝ, IsCompact {x | g x ≤ c}) := by
    by_cases hK : IsCompact D
    · obtain ⟨g, hg, hgc⟩ := compactify T hr hD hK hf
      exact ⟨g, hg, fun _ => hgc⟩
    · exact ⟨f, hf, fun hc => (hK hc).elim⟩
  obtain ⟨g, hg, hgc⟩ := hfinal
  have hparts (x : M) (hx : x ∈ D) : x ∈ interior D ∨ x ∈ frontier D := by
    by_cases hi : x ∈ interior D
    · exact Or.inl hi
    · exact Or.inr ⟨subset_closure hx, hi⟩
  have hsub : D = sublevel g := by
    ext x
    change x ∈ D ↔ g x ≤ 0
    refine ⟨fun hx => ?_, fun hx => by_contradiction fun hn => (hg.positive x hn).not_ge hx⟩
    rcases hparts x hx with hi | hb
    · exact (hg.negative x hi).le
    · exact (hg.zero x hb).le
  have hz : frontier D = g ⁻¹' {0} := by
    ext x
    change x ∈ frontier D ↔ g x = 0
    refine ⟨hg.zero x, fun hx => ?_⟩
    have hxD : x ∈ D := hsub.symm ▸ (show x ∈ sublevel g from hx.le)
    rcases hparts x hxD with hi | hb
    · exact ((ne_of_lt (hg.negative x hi)) hx).elim
    · exact hb
  have hi : interior D = {x | g x < 0} := by
    ext x
    change x ∈ interior D ↔ g x < 0
    refine ⟨hg.negative x, fun hx => ?_⟩
    have hxD : x ∈ D := hsub.symm ▸ (show x ∈ sublevel g from hx.le)
    rcases hparts x hxD with hxi | hb
    · exact hxi
    · exact ((ne_of_lt hx) (hg.zero x hb)).elim
  exact ⟨g, fun p => scalar_map (hg.contDiff p), hsub, hz, hg.regular,
    hinterior.trans hi, hfrontier.trans hz, hi, hg.positive, hgc⟩

open _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.DomainDefiningData

private theorem mixed_boundary_eq (S : SmoothManifold n b M) :
    mixedIntrinsicBoundaryValue (asMixed S.smoothStructure.val) = intrinsicBoundary S := by
  ext p
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hp, hf⟩
    exact ⟨e, he, hp, hf⟩
  · rintro ⟨e, he, hp, hf⟩
    exact ⟨⟨b, e⟩, mem_image_of_mem _ he, hp, hf⟩

private theorem mixed_interior_eq (S : SmoothManifold n b M) :
    mixedManifoldInteriorValue (asMixed S.smoothStructure.val) = manifoldInterior S := by
  ext p
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hp, hf⟩
    exact ⟨e, he, hp, hf⟩
  · rintro ⟨e, he, hp, hf⟩
    exact ⟨⟨b, e⟩, mem_image_of_mem _ he, hp, hf⟩

theorem exists_smooth_defining_function : exists_smooth_defining_functionType.{u} := by
  intro n a b M _ T R D S hT hR hD
  have hinc := (Geo06.ManifoldMapClasses.smoothEmbedding_iff_pinned S T
    (Subtype.val : D → M)).mpr hD.2
  obtain ⟨f, hf, hsub, hzero, hreg, hI, hB, hi, ho, hc⟩ :=
    exists_defining_function T D ⊤ le_top S.smoothStructure.property.1
      ((mixed_boundary_eq T).trans hT) hD.1 hinc
  have hfR : IsSmoothMap T R f := by
    intro p
    obtain ⟨e, he, hp⟩ := T.smoothStructure.property.1.1 p
    exact (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart ⊤ _ _
      T.smoothStructure.property.1 R.smoothStructure.property.1 f p).mpr
      ⟨(hf p).1, e, he, realChart, hR, hp, mem_univ _,
        (hf p).2 e he realChart (mem_singleton _) hp (mem_univ _)⟩
  refine ⟨f, ⟨hfR, hsub, hzero, ?_⟩, ?_, ?_, hi, ho, hc⟩
  · intro p hp
    obtain ⟨e, he, hpe⟩ := T.smoothStructure.property.1.1 p
    have hf₁ := _root_.SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ f le_top hfR
    apply (_root_.SmoothManifolds.MapClasses.chart_invariants
      T R f hf₁ p e realChart he hR hpe (mem_univ _)).2.2.mpr
    exact (Geo06.ManifoldMapClasses.chart_invariants
      (atlas_mono T.smoothStructure.property.1 le_top)
      (atlas_mono realChart_isContDiffAtlas le_top) f p (hreg p hp).1
      e realChart he (mem_singleton _) hpe (mem_univ _)).2.2.mp (hreg p hp)
  · rwa [mixed_interior_eq] at hI
  · rwa [mixed_boundary_eq] at hB

end Geo06.RegularDomainDefiningFunctions
