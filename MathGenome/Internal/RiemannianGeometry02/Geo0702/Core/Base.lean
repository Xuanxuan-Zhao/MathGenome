import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PathIntegration
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PiecewiseCurves

set_option autoImplicit false

namespace Geo0702

open Set Filter
open scoped Topology
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.PathIntegration
open scoped unitInterval

universe u

variable {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold n kind M}

private def singleSubdivision {a b : ℝ} (hab : a < b) :
    SmoothManifolds.PathIntegrationData.Subdivision a b where
  count := 1
  point i := if i = 0 then a else b
  first := by simp
  last := by simp
  increasing := by
    intro i hi j hj hij
    have hj1le : j ≤ 1 := hj.2
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    simpa [hi0, hj1] using hab

theorem constant_piecewiseSmooth : Specs.Geo0702.Core.Base.ConstantPiecewiseSmooth := by
  intro n kind M _ S p a b hab
  rcases hab.eq_or_lt with rfl | h
  · exact ⟨le_rfl, continuous_const.continuousOn,
      ⟨0, fun _ => a, rfl, rfl, by
        intro i hi j hj hij
        have hi' := hi.2
        have hj' := hj.2
        omega⟩, by simp⟩
  · apply piecewiseSmoothOn_of_smoothPieces S _ (singleSubdivision h)
    intro i hi
    have hi0 : i = 0 := by
      change i < 1 at hi
      omega
    simpa [singleSubdivision, hi0] using smoothOnInterval_const S p hab

theorem piecewiseSmoothOn_congr {γ η : ℝ → M} {a b : ℝ}
    (hγ : PiecewiseSmoothOn S γ a b) (h : EqOn η γ (Icc a b)) :
    PiecewiseSmoothOn S η a b := by
  obtain ⟨s, hs⟩ := hγ.2.2
  apply piecewiseSmoothOn_of_smoothPieces S η s
  intro i hi
  exact smoothOnInterval_congr S γ η (hs i hi)
    (h.mono (Icc_subset_Icc (Subdivision.point_mem s hi.le).1 (Subdivision.point_mem s hi).2))

private theorem piecewiseSmoothOn_comp_monotone {γ : ℝ → M} {φ : ℝ → ℝ}
    {a b c d : ℝ} (hγ : PiecewiseSmoothOn S γ a b) (hφ : IsReparametrization φ c d a b) :
    PiecewiseSmoothOn S (γ ∘ φ) c d := by
  rcases hγ.1.eq_or_lt with rfl | hab
  · apply piecewiseSmoothOn_congr (constant_piecewiseSmooth S (γ a) hφ.2.1.1)
    intro t ht
    have hv : φ t ∈ Icc a a := hφ.2.2.2 ▸ mem_image_of_mem φ ht
    simp only [Function.comp_apply, le_antisymm hv.2 hv.1]
  · obtain ⟨s, hs⟩ := reparametrization_pieces S γ φ hγ hφ hab
    apply piecewiseSmoothOn_of_smoothPieces S _ s
    intro i hi
    obtain ⟨x, y, hxy, hreg, hmaps⟩ := hs i hi
    exact smoothOnInterval_comp S γ φ hxy hreg hmaps

private theorem piecewiseSmoothOn_comp_affine {γ : ℝ → M} {m k c d : ℝ}
    (hm : 0 ≤ m) (hcd : c < d)
    (hγ : PiecewiseSmoothOn S γ (k + m * c) (k + m * d)) :
    PiecewiseSmoothOn S (fun t => γ (k + m * t)) c d := by
  let φ : ℝ → ℝ := fun t => k + m * t
  have hmono : Monotone φ := fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h hm) k
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  apply piecewiseSmoothOn_comp_monotone hγ (φ := φ)
  refine ⟨hγ.1, ⟨hcd.le, hdiff.continuous.continuousOn, singleSubdivision hcd, ?_⟩,
    hmono.monotoneOn _, ?_⟩
  · intro i hi
    have hle := Subdivision.start_lt_end (singleSubdivision hcd) hi
    exact ⟨hle.le, fun t _ => ⟨univ, isOpen_univ, mem_univ t, φ, hdiff.contDiffOn, fun _ _ => rfl⟩⟩
  · exact Subset.antisymm
      (image_subset_iff.mpr fun _ h => ⟨hmono h.1, hmono h.2⟩)
      (intermediate_value_Icc hcd.le hdiff.continuous.continuousOn)

private theorem coordinateC1On_of_smoothOnInterval {γ : ℝ → M} {a b : ℝ}
    (h : SmoothOnInterval S γ a b) (hab : a < b) :
    P202.CurveData.CoordinateC1On S γ (Icc a b) := by
  intro t ht
  obtain ⟨e, he, hpt⟩ := S.smoothStructure.property.1.1 (γ t)
  obtain ⟨U, hU, h0, F, hF, heq⟩ := (h.2.2 t ht hab).2.2 e he hpt
  have hsub : ContDiff ℝ 1 (fun s : ℝ => s - t) := contDiff_id.sub contDiff_const
  have hshift : Tendsto (fun s : ℝ => s - t) (𝓝[Icc a b] t)
      (𝓝[SmoothManifolds.TangentData.curveParameterSet (sideAt a b t)] 0) := by
    have hc := hsub.continuous.continuousWithinAt (s := Icc a b) (x := t)
    rw [ContinuousWithinAt, sub_self] at hc
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_mapsTo_side ht hs
  have heq' := heq.comp_tendsto hshift
  simp only [Function.comp_def, add_sub_cancel] at heq'
  have hreg : ContDiffAt ℝ 1 F 0 := (hF.contDiffAt (hU.mem_nhds h0)).of_le (by simp)
  refine ⟨e, he, hpt, fun s => F (s - t), ?_, (heq'.eq_of_nhdsWithin ht).symm, heq'⟩
  have hreg' : ContDiffAt ℝ 1 F ((fun s : ℝ => s - t) t) := by simpa using hreg
  exact ContDiffAt.comp (f := fun s : ℝ => s - t) t hreg' hsub.contDiffAt

/-- The same interval map in P202's piecewise C¹ interface for length and energy. -/
noncomputable def PiecewiseSmoothPath.toPiecewiseC1Curve {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) : P202.CurveData.PiecewiseC1Curve S a b := by
  let partition := γ.piecewiseSmooth.2.2.choose
  have hpiece := γ.piecewiseSmooth.2.2.choose_spec
  exact {
    ordered := γ.ordered
    toFun := IccExtend γ.ordered γ.toFun
    continuousOn := γ.piecewiseSmooth.2.1
    pieces := partition.count
    node := fun i => partition.point i.val
    monotone_node := fun i j hij =>
      Subdivision.point_le_point partition (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt) hij
    first_node := partition.first
    last_node := partition.last
    regular := fun i => coordinateC1On_of_smoothOnInterval
      (hpiece i.val i.isLt) (Subdivision.start_lt_end partition i.isLt) }

@[simp] theorem PiecewiseSmoothPath.toPiecewiseC1Curve_apply {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (t : Icc a b) : γ.toPiecewiseC1Curve t.val = γ t :=
  IccExtend_val γ.ordered γ.toFun t

namespace BasedPath

variable {a b c d : ℝ} {p q r : M}

theorem toPath_piecewiseSmooth (γ : BasedPath S a b p q) :
    PiecewiseSmoothOn S γ.toPath.extend 0 1 := by
  have hs := piecewiseSmoothOn_comp_affine (S := S)
    (γ := IccExtend γ.val.ordered γ.val.toFun)
    (k := a) (m := b - a) (c := 0) (d := 1)
    (sub_nonneg.mpr γ.val.ordered) zero_lt_one (by simpa using γ.val.piecewiseSmooth)
  apply piecewiseSmoothOn_congr hs
  intro t ht
  rw [Path.extend_apply _ ht]
  exact (IccExtend_val γ.val.ordered γ.val.toFun (unitParameter γ.val.ordered ⟨t, ht⟩)).symm

theorem concat_piecewiseSmooth : Specs.Geo0702.Core.Base.ConcatPiecewiseSmooth := by
  intro n kind M _ S a b c d p q r γ η
  have hγ := piecewiseSmoothOn_comp_affine (S := S) (k := 0) (m := 2)
    (c := 0) (d := 1 / 2) (by norm_num) (by norm_num)
    (γ := γ.toPath.extend) (by norm_num; exact toPath_piecewiseSmooth γ)
  have hη := piecewiseSmoothOn_comp_affine (S := S) (k := -1) (m := 2)
    (c := 1 / 2) (d := 1) (by norm_num) (by norm_num)
    (γ := η.toPath.extend) (by norm_num; exact toPath_piecewiseSmooth η)
  have hj : γ.toPath.extend (0 + 2 * (1 / 2)) = η.toPath.extend (-1 + 2 * (1 / 2)) := by
    norm_num [Path.extend_one, Path.extend_zero]
  apply piecewiseSmoothOn_congr
    (concatenate_piecewiseSmoothOn S _ _ hγ hη hj)
  intro t ht
  rw [Path.extend_apply _ ht]
  change (if t ≤ 1 / 2 then γ.toPath.extend (2 * t) else η.toPath.extend (2 * t - 1)) = _
  unfold SmoothManifolds.PathIntegrationData.concatenate
  split_ifs
  · simp
  · congr 1
    ring

/-- View a smooth Mathlib path as a based interval path with its smoothness proof. -/
def ofPath (γ : Path p q) (hγ : PiecewiseSmoothOn S γ.extend 0 1) :
    BasedPath S 0 1 p q :=
  ⟨⟨zero_le_one, γ, hγ⟩, γ.source, γ.target⟩

@[simp] theorem toPath_ofPath (γ : Path p q) (hγ : PiecewiseSmoothOn S γ.extend 0 1) :
    (ofPath γ hγ).toPath = γ := by
  ext t
  change γ (unitParameter zero_le_one t) = γ t
  congr 1
  apply Subtype.ext
  simp [unitParameter]

/-- The source convention η * γ traverses γ first. -/
noncomputable def concat (γ : BasedPath S a b p q) (η : BasedPath S c d q r) :
    BasedPath S 0 1 p r :=
  ofPath (γ.toPath.trans η.toPath) (concat_piecewiseSmooth γ η)

@[simp] theorem toPath_concat (γ : BasedPath S a b p q) (η : BasedPath S c d q r) :
    (γ.concat η).toPath = γ.toPath.trans η.toPath := toPath_ofPath _ _

/-- Constant loops are available on every nonempty compact interval, even a singleton. -/
def constant (S : SmoothManifold n kind M) (p : M) {a b : ℝ} (h : a ≤ b) :
    BasedLoop S a b p :=
  ⟨⟨h, fun _ => p, constant_piecewiseSmooth S p h⟩, rfl, rfl⟩

@[simp] theorem toPath_constant (S : SmoothManifold n kind M) (p : M) (h : a ≤ b) :
    (constant S p h).toPath = Path.refl p := by
  ext
  rfl

private noncomputable def intervalParameter (hab : a < b) (t : Icc a b) : I :=
  ⟨((t : ℝ) - a) / (b - a), div_nonneg (sub_nonneg.mpr t.2.1) (sub_nonneg.mpr hab.le),
    (div_le_iff₀ (sub_pos.mpr hab)).2 (by linarith [t.2.2])⟩

private theorem continuous_intervalParameter (hab : a < b) :
    Continuous (intervalParameter hab) :=
  (Continuous.div_const (continuous_subtype_val.sub continuous_const) _).subtype_mk _

private theorem unitParameter_intervalParameter (hab : a < b) (t : Icc a b) :
    unitParameter hab.le (intervalParameter hab t) = t := by
  apply Subtype.ext
  change a + (b - a) * (((t : ℝ) - a) / (b - a)) = t
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring

/-- Affine normalization gives exactly continuous homotopy on the original
interval relative to its two endpoints, also when the interval is a singleton. -/
theorem homotopic_iff_interval (γ η : BasedPath S a b p q) :
    γ.Homotopic η ↔
      ∃ H : C(I × Icc a b, M),
        (∀ t, H (0, t) = γ.val t) ∧ (∀ t, H (1, t) = η.val t) ∧
        (∀ s, H (s, ⟨a, left_mem_Icc.mpr γ.val.ordered⟩) = p) ∧
        (∀ s, H (s, ⟨b, right_mem_Icc.mpr γ.val.ordered⟩) = q) := by
  let l : Icc a b := ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
  let r : Icc a b := ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
  have hzero : unitParameter γ.val.ordered 0 = l := by
    apply Subtype.ext
    simp [unitParameter, l]
  have hone : unitParameter γ.val.ordered 1 = r := by
    apply Subtype.ext
    change a + (b - a) * (1 : ℝ) = b
    ring
  constructor
  · rintro ⟨F⟩
    rcases γ.val.ordered.eq_or_lt with rfl | hab
    · have he (t : Icc a a) : t = l := Subtype.ext (le_antisymm t.2.2 t.2.1)
      have hpq : p = q := γ.property.1.symm.trans γ.property.2
      refine ⟨⟨fun _ => p, continuous_const⟩, ?_, ?_, fun _ => rfl, fun _ => hpq⟩
      · intro t
        rw [he t]
        exact γ.property.1.symm
      · intro t
        rw [he t]
        exact η.property.1.symm
    · have hl : intervalParameter hab l = 0 := by
        apply Subtype.ext
        change ((a - a) / (b - a) : ℝ) = 0
        simp
      have hr : intervalParameter hab r = 1 := by
        apply Subtype.ext
        change ((b - a) / (b - a) : ℝ) = 1
        exact div_self (ne_of_gt (sub_pos.mpr hab))
      refine ⟨⟨fun st => F (st.1, intervalParameter hab st.2),
          F.continuous.comp (continuous_fst.prodMk
            ((continuous_intervalParameter hab).comp continuous_snd))⟩, ?_, ?_, ?_, ?_⟩
      · intro t
        change F (0, intervalParameter hab t) = γ.val t
        rw [ContinuousMap.HomotopyLike.map_zero_left]
        change γ.val (unitParameter hab.le (intervalParameter hab t)) = γ.val t
        rw [unitParameter_intervalParameter]
      · intro t
        change F (1, intervalParameter hab t) = η.val t
        rw [ContinuousMap.HomotopyLike.map_one_left]
        change η.val (unitParameter hab.le (intervalParameter hab t)) = η.val t
        rw [unitParameter_intervalParameter]
      · exact fun s => by change F (s, intervalParameter hab l) = p; rw [hl, F.source]
      · exact fun s => by change F (s, intervalParameter hab r) = q; rw [hr, F.target]
  · rintro ⟨H, h0, h1, hl, hr⟩
    let K : ContinuousMap.Homotopy γ.toPath.toContinuousMap η.toPath.toContinuousMap :=
      { toFun := fun st => H (st.1, unitParameter γ.val.ordered st.2)
        continuous_toFun := H.continuous.comp (continuous_fst.prodMk
          ((continuous_unitParameter _).comp continuous_snd))
        map_zero_left := fun t => h0 (unitParameter γ.val.ordered t)
        map_one_left := fun t => h1 (unitParameter γ.val.ordered t) }
    refine ⟨⟨K, ?_⟩⟩
    intro s t ht
    rcases ht with ht | ht
    · have ht0 : t = 0 := ht
      subst t
      change H (s, unitParameter γ.val.ordered 0) = γ.toPath 0
      rw [hzero, hl, Path.source]
    · have ht1 : t = 1 := ht
      subst t
      change H (s, unitParameter γ.val.ordered 1) = γ.toPath 1
      rw [hone, hr, Path.target]

end BasedPath

end Geo0702

namespace Geo0702.Core.Base

/-- The public definitions use the canonical objects shared with independent Specs. -/
abbrev IsClosedManifold := @_root_.Geo0702.IsClosedManifold
abbrev PiecewiseSmoothPath := @_root_.Geo0702.PiecewiseSmoothPath
abbrev BasedPath := @_root_.Geo0702.BasedPath
abbrev BasedLoop := @_root_.Geo0702.BasedLoop

namespace BasedPath

noncomputable abbrev toPath := @_root_.Geo0702.BasedPath.toPath
abbrev Homotopic := @_root_.Geo0702.BasedPath.Homotopic
abbrev NullHomotopic := @_root_.Geo0702.BasedPath.NullHomotopic

end BasedPath

end Geo0702.Core.Base
