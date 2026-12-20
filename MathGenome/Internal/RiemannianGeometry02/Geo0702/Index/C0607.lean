import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.C0607
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.MorseJumps
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.IndexRadical
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.Index.C0607

open Set Filter
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.ShortJacobi Specs.Geo0702.Index.MorseJumps

universe u

private theorem index_zero_of_positive {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : ∀ x ≠ 0, 0 < B x x) :
    Specs.Geo0702.Index.FormIndex.index B = 0 := by
  apply le_antisymm ?_ zero_le
  apply iSup_le
  intro W
  have hW : W.val = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    exact (Submodule.mem_bot (R := ℝ)).2 (not_not.mp fun hn =>
      (hB x hn).not_gt (W.property.2 x hx hn))
  change (Module.finrank ℝ W.val : ℕ∞) ≤ 0
  rw [hW, finrank_bot, Nat.cast_zero]

private theorem rank_zero_of_no_nonzero {V : Type u} [AddCommMonoid V] [Module ℝ V]
    (h : ¬ ∃ x : V, x ≠ 0) : Module.rank ℝ V = 0 := by
  have : Subsingleton V := (subsingleton_iff_forall_eq 0).mpr fun x =>
    not_not.mp fun hx => h ⟨x, hx⟩
  exact rank_subsingleton' ℝ V

private noncomputable def accumulated (points : Finset ℝ) (weight : ℝ → ℕ∞) (t : ℝ) : ℕ∞ :=
  ∑ x ∈ points.filter (· < t), weight x

/-- The finite sum of jumps has the prescribed left value and right increment. -/
private theorem accumulated_jumps {b : ℝ} (points : Finset ℝ) (weight : ℝ → ℕ∞)
    (hweight : ∀ x ∉ points, weight x = 0) (r : Ioc (0 : ℝ) b) :
    ∀ᶠ t : Ioc (0 : ℝ) b in 𝓝 r, accumulated points weight t =
      accumulated points weight r + (if (r : ℝ) < t then weight r else 0) := by
  classical
  have hval : Tendsto (fun t : Ioc (0 : ℝ) b => (t : ℝ)) (𝓝 r) (𝓝 (r : ℝ)) :=
    continuous_subtype_val.continuousAt
  have hstay : ∀ᶠ t : Ioc (0 : ℝ) b in 𝓝 r, ∀ x ∈ points.erase (r : ℝ), x < (t : ℝ) ↔ x < (r : ℝ) := by
    apply (eventually_all_finset _).2
    intro x hx
    rcases (Finset.mem_erase.mp hx).1.lt_or_gt with h | h
    · filter_upwards [hval.eventually (Ioi_mem_nhds h)] with t ht
      exact iff_of_true ht h
    · filter_upwards [hval.eventually (Iio_mem_nhds h)] with t ht
      exact iff_of_false (not_lt_of_ge (le_of_lt ht)) (not_lt_of_ge h.le)
  filter_upwards [hstay] with t ht
  rw [accumulated, accumulated, Finset.sum_filter, Finset.sum_filter]
  have hterm (x : ℝ) (hx : x ∈ points.erase (r : ℝ)) :
      (if x < (t : ℝ) then weight x else 0) = (if x < (r : ℝ) then weight x else 0) := by
    simp only [ht x hx]
  by_cases hr : (r : ℝ) ∈ points
  · rw [← Finset.sum_erase_add _ _ hr, ← Finset.sum_erase_add _ _ hr]
    rw [Finset.sum_congr rfl hterm]
    simp
  · rw [hweight _ hr]
    simp only [ite_self, add_zero]
    exact Finset.sum_congr rfl fun x hx =>
      hterm x (Finset.mem_erase.mpr ⟨fun he => hr (he ▸ hx), hx⟩)

/-- The equality with the cumulative sum propagates across an instant, because
both sides have the same left value and add the same finite weight on the right. -/
private theorem sum_local_jumps {b : ℝ} (f : Ioc (0 : ℝ) b → ℕ∞)
    (points : Finset ℝ) (weight : ℝ → ℕ∞)
    (hweight : ∀ x ∉ points, weight x = 0) (hfinite : ∀ r : Ioc (0 : ℝ) b, weight r ≠ ⊤)
    (hjumps : ∀ r : Ioc (0 : ℝ) b, ∀ᶠ t in 𝓝 r,
      f t = f r + (if (r : ℝ) < t then weight r else 0))
    (s : Ioc (0 : ℝ) b) (hs : f s = accumulated points weight s)
    (z : Ioc (0 : ℝ) b) : f z = accumulated points weight z := by
  have hlocal : IsLocallyConstant (fun t => f t = accumulated points weight t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro r
    filter_upwards [hjumps r, accumulated_jumps points weight hweight r] with t h₁ h₂
    rw [h₁, h₂]
    apply propext
    by_cases h : (r : ℝ) < t
    · simp only [ite_eq_left h]
      exact ⟨fun he => ENat.add_left_injective_of_ne_top (hfinite r) he,
        fun he => congrArg (· + weight r) he⟩
    · simp [h]
  have : PreconnectedSpace (Ioc (0 : ℝ) b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have he := hlocal.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ z) (mem_univ s)
  exact he.symm ▸ hs

theorem morseIndexTheorem : Specs.Geo0702.Index.C0607.MorseIndexTheorem.{u} := by
  classical
  intro n M _ S g C hC R hR b γ
  let D := Ioc (0 : ℝ) b
  let T := {t : ℝ | ∃ ht : t ∈ D, conjugate (initialSegment γ ht) R}
  let weight (t : ℝ) : ℕ∞ :=
    if ht : t ∈ D then ((multiplicity (initialSegment γ ht) R).toNat : ℕ∞) else 0
  let f (t : D) := fixedIndex g R (initialSegment γ t.property) ⊤ le_top
  have hT : T.Finite := Geo0702.Index.MorseJumps.finiteConjugateInstants g C hC R hR γ
  have hlocal (t : D) := Geo0702.Index.MorseJumps.localJumps g C hC R hR γ t.property
  refine ⟨fun t ht => (hlocal ⟨t, ht⟩).1, ⟨hT, ?_⟩,
    Geo0702.Index.IndexRadical.nullityMultiplicity g C hC R hR γ⟩
  have hw (x : ℝ) (hx : x ∉ hT.toFinset) : weight x = 0 := by
    by_cases h : x ∈ D
    · have hn : ¬ conjugate (initialSegment γ h) R :=
        fun hc => hx (hT.mem_toFinset.mpr ⟨h, hc⟩)
      have hz : multiplicity (initialSegment γ h) R = 0 := by
        unfold Specs.Geo0702.Index.IndexData.multiplicity
        refine @rank_zero_of_no_nonzero _ ?_ ?_ ?_
        exact hn
      simp [weight, h, hz]
    · simp [weight, h]
  have hfinite (r : D) : weight r ≠ ⊤ := by simp [weight, r.property]
  have hj (r : D) : ∀ᶠ t : D in 𝓝 r,
      f t = f r + (if (r : ℝ) < t then weight r else 0) := by
    have hp : Tendsto (fun t : D => (t : ℝ)) (𝓝 r) (𝓝[D] (r : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt, Eventually.of_forall Subtype.property⟩
    filter_upwards [hp.eventually (hlocal r).2] with t ht
    rcases lt_trichotomy (t : ℝ) (r : ℝ) with hlt | heq | hgt
    · simpa only [ite_eq_right hlt.not_gt, add_zero] using (ht t.property).2.1 hlt
    · have htr : t = r := Subtype.ext heq
      subst t
      simp
    · simpa only [ite_eq_left hgt, weight, dite_eq_left r.property] using (ht t.property).2.2 hgt
  obtain ⟨h, hh, hshort⟩ := Geo0702.Index.ShortJacobi.uniformPositivity g C hC R hR γ
  let s : D := ⟨min b h, lt_min γ.ordered hh, min_le_left _ _⟩
  have hpos (t : D) (ht : (t : ℝ) ≤ h) :
      PositiveFixedIndex g R (initialSegment γ t.property) := by
    apply hshort t.property.1 (Icc_subset_Icc le_rfl t.property.2)
    simpa using ht
  have hs₁ : f s = 0 :=
    index_zero_of_positive _ (hpos s (min_le_right _ _))
  have hs₂ : accumulated hT.toFinset weight s = 0 := by
    have hempty : hT.toFinset.filter (· < (s : ℝ)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨htT, hts⟩ := Finset.mem_filter.mp ht
      obtain ⟨htb, J, hJ⟩ := hT.mem_toFinset.mp htT
      have hth : t ≤ h := hts.le.trans (min_le_right _ _)
      exact hJ ((Geo0702.Index.ShortJacobi.endpointInterpolation g C hC R hR _
        (hpos ⟨t, htb⟩ hth)).1 J)
    simp [accumulated, hempty]
  let z : D := ⟨b, γ.ordered, le_rfl⟩
  have hz := sum_local_jumps f hT.toFinset weight hw hfinite hj s (hs₁.trans hs₂.symm) z
  have hγ : initialSegment γ z.property = γ := by cases γ; rfl
  change fixedIndex g R (initialSegment γ z.property) ⊤ le_top = _ at hz
  rw [hγ] at hz
  exact hz

end Geo0702.Index.C0607
