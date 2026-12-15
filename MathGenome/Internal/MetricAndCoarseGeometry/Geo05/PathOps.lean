import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.LengthLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.PathOps

/-! Operations on compact interval paths, with lengths in `ℝ≥0∞`. -/

open Set unitInterval
open scoped ENNReal

namespace Geo05

universe u v

section Normalization

variable {X : Type u} [TopologicalSpace X]

/-- Restrict a continuous curve to `[a,b]` and linearly parametrize it on `[0,1]`. -/
noncomputable def normalizePath (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) : Path (γ a) (γ b) :=
  Specs.Geo05.PathOps.normalizeValue γ hab hγ

@[simp] theorem normalizePath_apply (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (t : I) :
    normalizePath γ hab hγ t = γ ((1 - (t : ℝ)) * a + (t : ℝ) * b) :=
  rfl

private theorem monotone_normalization {a b : ℝ} (hab : a ≤ b) :
    Monotone (fun t : ℝ => (1 - t) * a + t * b) := by
  intro s t hst
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hab)]

private theorem image_normalization {a b : ℝ} (hab : a ≤ b) :
    (fun t : ℝ => (1 - t) * a + t * b) '' Icc 0 1 = Icc a b := by
  have h : Continuous (fun t : ℝ => (1 - t) * a + t * b) := by fun_prop
  simpa using h.continuousOn.image_Icc_of_monotoneOn zero_le_one
    ((monotone_normalization hab).monotoneOn (Icc 0 1))

theorem normalizePath_range (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) :
    range (normalizePath γ hab hγ) = γ '' Icc a b := by
  rw [← image_normalization hab, image_image]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.property, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

@[simp] theorem normalizePath_self (γ : ℝ → X) (a : ℝ)
    (hγ : ContinuousOn γ (Icc a a)) :
    normalizePath γ le_rfl hγ = Path.refl (γ a) := by
  ext t
  change γ ((1 - (t : ℝ)) * a + (t : ℝ) * a) = γ a
  congr 1
  ring

end Normalization

section Length

variable {X : Type u} [MetricSpace X] {x y z : X}

/-- The extended length of a path on the unit interval. -/
noncomputable def pathLength (p : Path x y) : ℝ≥0∞ :=
  curveLength p.extend 0 1

theorem pathLength_normalizePath (γ : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) :
    pathLength (normalizePath γ hab hγ) = curveLength γ a b := by
  unfold pathLength
  calc
    curveLength (normalizePath γ hab hγ).extend 0 1 =
        curveLength (γ ∘ fun t : ℝ => (1 - t) * a + t * b) 0 1 := by
      apply curveLength_congr
      intro t ht
      rw [Path.extend_apply _ ht, normalizePath_apply]
      rfl
    _ = curveLength γ a b :=
      curveLength_comp_of_monotoneOn γ _ ((monotone_normalization hab).monotoneOn _)
        (image_normalization hab)

@[simp] theorem pathLength_symm (p : Path x y) : pathLength p.symm = pathLength p := by
  simpa only [pathLength, Path.extend_symm, zero_add] using
    curveLength_reverse p.extend 0 1

private theorem pathLength_subpath_of_le (p : Path x y) (s t : I) (hst : s ≤ t) :
    pathLength (p.subpath s t) = curveLength p.extend s t := by
  let q := normalizePath p.extend hst p.continuous_extend.continuousOn
  have heq : p.subpath s t =
      q.cast (p.extend_extends' s).symm (p.extend_extends' t).symm := by
    ext r
    change p (Icc.convexComb s t r) = p.extend ((1 - (r : ℝ)) * s + (r : ℝ) * t)
    exact (p.extend_extends' (Icc.convexComb s t r)).symm
  rw [heq, pathLength, Path.extend_cast]
  exact pathLength_normalizePath p.extend hst p.continuous_extend.continuousOn

theorem pathLength_subpath (p : Path x y) (s t : I) :
    pathLength (p.subpath s t) =
      curveLength p.extend (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) := by
  rcases le_total s t with h | h
  · have hst : (s : ℝ) ≤ (t : ℝ) := h
    rw [min_eq_left hst, max_eq_right hst]
    exact pathLength_subpath_of_le p s t h
  · rw [← pathLength_symm (p.subpath s t), Path.symm_subpath]
    have hts : (t : ℝ) ≤ (s : ℝ) := h
    rw [min_eq_right hts, max_eq_left hts]
    exact pathLength_subpath_of_le p t s h

@[simp] theorem pathLength_trans (p : Path x y) (q : Path y z) :
    pathLength (p.trans q) = pathLength p + pathLength q := by
  have hp : Continuous (fun t : ℝ => 2 * t) := by fun_prop
  have hq : Continuous (fun t : ℝ => 2 * t - 1) := by fun_prop
  have hmono : Monotone (fun t : ℝ => 2 * t) := fun _ _ h => by linarith
  have hmono' : Monotone (fun t : ℝ => 2 * t - 1) := fun _ _ h => by linarith
  have hpImage : (fun t : ℝ => 2 * t) '' Icc 0 (1 / 2) = Icc 0 1 := by
    convert hp.continuousOn.image_Icc_of_monotoneOn
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (hmono.monotoneOn _) using 1; norm_num
  have hqImage : (fun t : ℝ => 2 * t - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
    convert hq.continuousOn.image_Icc_of_monotoneOn
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) (hmono'.monotoneOn _) using 1; norm_num
  have hleft : curveLength (p.trans q).extend 0 (1 / 2) = pathLength p :=
    (curveLength_congr (fun _ ht => p.extend_trans_of_le_half q ht.2)).trans
      (curveLength_comp_of_monotoneOn p.extend _ (hmono.monotoneOn _) hpImage)
  have hright : curveLength (p.trans q).extend (1 / 2) 1 = pathLength q :=
    (curveLength_congr (fun _ ht => p.extend_trans_of_half_le q ht.1)).trans
      (curveLength_comp_of_monotoneOn q.extend _ (hmono'.monotoneOn _) hqImage)
  rw [pathLength, curveLength_add _ (b := 1 / 2) (by norm_num) (by norm_num), hleft, hright]

end Length

section Projection

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [MetricSpace Y]

theorem pathLength_map {x y : X} (p : Path x y) {f : X → Y} (hf : Continuous f) :
    pathLength (p.map hf) = curveLength (f ∘ p.extend) 0 1 :=
  rfl

theorem pathLength_map_normalizePath (γ : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) {f : X → Y} (hf : Continuous f) :
    pathLength ((normalizePath γ hab hγ).map hf) = curveLength (f ∘ γ) a b := by
  have heq : (normalizePath γ hab hγ).map hf =
      normalizePath (f ∘ γ) hab (hf.comp_continuousOn hγ) := by
    ext t
    rfl
  rw [heq, pathLength_normalizePath]

end Projection

end Geo05
