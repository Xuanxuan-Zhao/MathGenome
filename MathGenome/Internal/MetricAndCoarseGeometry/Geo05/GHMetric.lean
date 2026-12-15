import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GH
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GHMetric

open Set Metric GromovHausdorff
open scoped ENNReal Topology

universe u v w

namespace Geo05

theorem hausdorffDist_eq_max_sSup_infDist {Z : Type w} [MetricSpace Z] {A B : Set Z}
    (hA : IsCompact A) (hB : IsCompact B) (hneA : A.Nonempty) (hneB : B.Nonempty) :
    hausdorffDist A B =
      max (sSup ((fun a => infDist a B) '' A)) (sSup ((fun b => infDist b A) '' B)) := by
  let directed (S T : Set Z) := (fun x => infDist x T) '' S
  have upper (S T : Set Z) (hS : IsCompact S) (hT : IsCompact T)
      (hs : S.Nonempty) (ht : T.Nonempty) :
      ∀ r ∈ directed S T, r ≤ hausdorffDist S T := by
    rintro _ ⟨x, hx, rfl⟩
    exact infDist_le_hausdorffDist_of_mem hx
      (hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht hS.isBounded hT.isBounded)
  have upperAB := upper A B hA hB hneA hneB
  have upperBA := upper B A hB hA hneB hneA
  have distAB_le (a : Z) (ha : a ∈ A) : infDist a B ≤ sSup (directed A B) :=
    le_csSup ⟨_, upperAB⟩ (mem_image_of_mem _ ha)
  have distBA_le (b : Z) (hb : b ∈ B) : infDist b A ≤ sSup (directed B A) :=
    le_csSup ⟨_, upperBA⟩ (mem_image_of_mem _ hb)
  change hausdorffDist A B = max (sSup (directed A B)) (sSup (directed B A))
  apply le_antisymm
  · obtain ⟨a, ha⟩ := hneA
    exact hausdorffDist_le_of_infDist
      (infDist_nonneg.trans ((distAB_le a ha).trans (le_max_left _ _)))
      (fun x hx => (distAB_le x hx).trans (le_max_left _ _))
      (fun x hx => (distBA_le x hx).trans (le_max_right _ _))
  · apply max_le
    · exact csSup_le (hneA.image _) upperAB
    · rw [hausdorffDist_comm]
      exact csSup_le (hneB.image _) upperBA

section Realizations

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

theorem ghDist_le_realization {Z : Type w} [MetricSpace Z] {f : X → Z} {g : Y → Z}
    (hf : Isometry f) (hg : Isometry g) :
    ghDist X Y ≤ hausdorffDist (range f) (range g) :=
  ghDist_le_hausdorffDist hf hg

theorem ghDist_optimal_realization :
    ∃ (f : X → lp (fun _ : ℕ => ℝ) ∞) (g : Y → lp (fun _ : ℕ => ℝ) ∞),
      Isometry f ∧ Isometry g ∧ ghDist X Y = hausdorffDist (range f) (range g) :=
  ghDist_eq_hausdorffDist X Y

theorem ghDist_eq_sInf_realizations :
    ghDist X Y = sInf {r : ℝ | ∃ (Z : Type w) (_ : MetricSpace Z)
      (f : X → Z) (g : Y → Z), Isometry f ∧ Isometry g ∧ r = hausdorffDist (range f) (range g)} := by
  symm
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨f, g, hf, hg, hdist⟩ := ghDist_optimal_realization (X := X) (Y := Y)
    let lift : lp (fun _ : ℕ => ℝ) ∞ → ULift.{w} (lp (fun _ : ℕ => ℝ) ∞) := ULift.up
    have hlift : Isometry lift := fun _ _ => rfl
    refine ⟨_, inferInstance, lift ∘ f, lift ∘ g, hlift.comp hf, hlift.comp hg, ?_⟩
    rw [range_comp, range_comp, hausdorffDist_image hlift, hdist]
  · rintro r ⟨Z, mZ, f, g, hf, hg, rfl⟩
    exact ghDist_le_realization hf hg

end Realizations

section Classes

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

theorem ghClass_dist : dist (toGHSpace X) (toGHSpace Y) = ghDist X Y :=
  rfl

theorem ghClass_eq_iff_isometryEquiv : toGHSpace X = toGHSpace Y ↔ Nonempty (X ≃ᵢ Y) :=
  toGHSpace_eq_toGHSpace_iff_isometryEquiv

theorem ghDist_zero_iff_isometryEquiv : ghDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) :=
  dist_eq_zero.trans ghClass_eq_iff_isometryEquiv

end Classes

theorem ghDist_triangle (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (Z : Type w) [MetricSpace Z] [CompactSpace Z] [Nonempty Z] :
    ghDist X Z ≤ ghDist X Y + ghDist Y Z :=
  dist_triangle (toGHSpace X) (toGHSpace Y) (toGHSpace Z)

theorem ghClass_representative (p : GHSpace) : toGHSpace p.Rep = p :=
  p.toGHSpace_rep

theorem ghClass_complete : CompleteSpace GHSpace :=
  inferInstance

theorem compactGHCauchy_tendsto (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    (h : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ghDist (X m) (X n) < ε) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y),
      CompactGHConverges X Y := by
  have hCauchy : CauchySeq (fun n => toGHSpace (X n)) := Metric.cauchySeq_iff.mpr h
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨p.Rep, inferInstance, inferInstance, inferInstance, ?_⟩
  unfold CompactGHConverges Specs.Geo05.CompactGHConverges ghDist
  simpa only [p.toGHSpace_rep] using tendsto_iff_dist_tendsto_zero.mp hp

end Geo05
