import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_LoopTelescope
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-! Compact-probe and stable homotopy comparisons for the reduced loop telescope. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology TopologicalSpace
open scoped unitInterval
open JointGeometry.Spectra.Specs

universe u v

namespace JointGeometry.CWReplacement

open JointGeometry.CWReplacement.Specs

set_option allowUnsafeReducibility true in
attribute [local reducible] towerStages

open LoopTelescopeModel

open private continuous_to_kification continuous_from_kification_id
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-! Public names for the point-set values shared with the independent Specs. -/

abbrev rawTelescopeStrip := @LoopTelescopeModel.rawTelescopeStrip
abbrev rawTelescopeStage := @LoopTelescopeModel.rawTelescopeStage
abbrev telescopeRepresentative := @LoopTelescopeModel.telescopeRepresentative
abbrev fromRepresentative := @LoopTelescopeModel.fromRepresentative
abbrev rawTelescopeTailInclusion := @LoopTelescopeModel.rawTelescopeTailInclusion
abbrev rawTelescopeTailRetraction := @LoopTelescopeModel.rawTelescopeTailRetraction
abbrev rawTelescopeTailDeformation := @LoopTelescopeModel.rawTelescopeTailDeformation
abbrev omegaRawStage := @LoopTelescopeModel.omegaRawStage
abbrev loopMap := @LoopTelescopeModel.loopMap
abbrev loopTelescopeAssembly := @LoopTelescopeModel.loopTelescopeAssembly
abbrev towerAdvance := @LoopTelescopeModel.towerAdvance
abbrev telescopeToRaw := @LoopTelescopeModel.telescopeToRaw
abbrev telescopeSpectrum := @LoopTelescopeModel.telescopeSpectrum
abbrev telescopeSpectrumMap := @LoopTelescopeModel.telescopeSpectrumMap
abbrev telescopeSpectrumFunctor := @LoopTelescopeModel.telescopeSpectrumFunctor
abbrev telescopeUnit := @LoopTelescopeModel.telescopeUnit

export LoopTelescopeModel
  (rawTelescopeStrip_seam rawTelescopeStrip_basepoint rawTelescopeDesc rawTelescopeDesc_strip
    rawTelescopeMap rawTelescopeMap_strip rawTelescopeInterval rawTelescopeInterval_strip
    rawTelescopeTailRetraction_inclusion tailStages tailStep telescopeMap telescopeMap_mk
    loopShiftMap loopShiftUnit_naturality loopTowerMap loopTowerMap_step
    loopTowerMap_id loopTowerMap_comp)

section CompactSubsets

variable {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))}

private theorem from_nonbaseRepresentative (k : ℕ) (s : I) (x : Z k) :
    fromRepresentative a (nonbaseRepresentative k s x) = rawTelescopeStrip a k (s, x) := by
  simp only [nonbaseRepresentative]
  split
  · subst x
    exact (rawTelescopeStrip_basepoint k s).symm
  · rfl

theorem from_telescopeRepresentative (z : rawTelescope Z a) :
    fromRepresentative a (telescopeRepresentative z) = z := by
  refine Quot.inductionOn z ?_
  rintro ⟨k, s, x⟩
  change fromRepresentative a (stripRepresentative a ⟨k, s, x⟩) = rawTelescopeStrip a k (s, x)
  by_cases hs : s = 1
  · subst s
    simp [stripRepresentative, from_nonbaseRepresentative]
  · simp [stripRepresentative, hs, from_nonbaseRepresentative]

/-- Every point has a unique reduced representative. A nonbasepoint is
represented below the top of one cylinder. -/
theorem telescopeRepresentative_cases (z : rawTelescope Z a) :
    telescopeRepresentative z = none ∨
      ∃ (k : ℕ) (s : I) (x : Z k), s ≠ 1 ∧ x ≠ (Z k).point ∧
        telescopeRepresentative z = some ⟨k, s, x⟩ := by
  refine Quot.inductionOn z ?_
  rintro ⟨k, s, x⟩
  change stripRepresentative a ⟨k, s, x⟩ = none ∨ _
  by_cases hs : s = 1
  · by_cases hx : a k x = (Z (k + 1)).point
    · left
      simp [stripRepresentative, hs, nonbaseRepresentative, hx]
    · right
      exact ⟨k + 1, 0, a k x, zero_ne_one, hx, by
        change stripRepresentative a ⟨k, s, x⟩ = _
        simp [stripRepresentative, hs, nonbaseRepresentative, hx]⟩
  · by_cases hx : x = (Z k).point
    · left
      simp [stripRepresentative, hs, nonbaseRepresentative, hx]
    · right
      exact ⟨k, s, x, hs, hx, by
        change stripRepresentative a ⟨k, s, x⟩ = _
        simp [stripRepresentative, hs, nonbaseRepresentative, hx]⟩

theorem rawTelescope_isClosed_of_preimage (S : Set (rawTelescope Z a))
    (h : ∀ k, IsClosed (rawTelescopeStrip a k ⁻¹' S)) : IsClosed S := by
  apply (isQuotientMap_quot_mk (r := TelescopeRel Z a)).isClosed_preimage.mp
  exact isClosed_sigma_iff.mpr h

theorem rawTelescopeStrip_preimage_basepoint (k : ℕ) :
    rawTelescopeStrip a k ⁻¹' {(rawTelescope Z a).point} =
      (univ ×ˢ {(Z k).point}) ∪ ({1} ×ˢ (a k ⁻¹' {(Z (k + 1)).point})) := by
  ext p
  rcases p with ⟨s, x⟩
  have hp : telescopeRepresentative (rawTelescope Z a).point = none := by
    change stripRepresentative a ⟨0, 0, (Z 0).point⟩ = none
    simp [stripRepresentative, nonbaseRepresentative, zero_ne_one]
  have hinj : Function.Injective (@telescopeRepresentative _ a) :=
    Function.LeftInverse.injective from_telescopeRepresentative
  simp only [mem_preimage, mem_singleton_iff, mem_union, mem_prod, mem_univ, true_and]
  change rawTelescopeStrip a k (s, x) = (rawTelescope Z a).point ↔
    x = (Z k).point ∨ (s = 1 ∧ a k x = (Z (k + 1)).point)
  rw [← hinj.eq_iff, hp]
  change stripRepresentative a ⟨k, s, x⟩ = none ↔ _
  by_cases hs : s = 1
  · have hx : x = (Z k).point → a k x = (Z (k + 1)).point := by
      intro hx
      rw [hx, BasedMap.point_eq]
    by_cases ha : a k x = (Z (k + 1)).point
    · simp [stripRepresentative, nonbaseRepresentative, hs, ha]
    · simp [stripRepresentative, nonbaseRepresentative, hs, ha, mt hx ha]
  · by_cases hx : x = (Z k).point <;>
      simp [stripRepresentative, nonbaseRepresentative, hs, hx]

theorem rawTelescopeStrip_preimage_nonbase {j : ℕ} {t : I} {y : Z j}
    (ht : t ≠ 1) (hy : y ≠ (Z j).point) (k : ℕ) :
    rawTelescopeStrip a k ⁻¹' {rawTelescopeStrip a j (t, y)} =
      (if h : k = j then {(t, h.symm ▸ y)} else ∅) ∪
      (if h : k + 1 = j ∧ t = 0 then {1} ×ˢ (a k ⁻¹' {h.1.symm ▸ y}) else ∅) := by
  have hinj : Function.Injective (@telescopeRepresentative _ a) :=
    Function.LeftInverse.injective from_telescopeRepresentative
  have hr : telescopeRepresentative (rawTelescopeStrip a j (t, y)) = some ⟨j, t, y⟩ := by
    change stripRepresentative a ⟨j, t, y⟩ = _
    simp [stripRepresentative, nonbaseRepresentative, ht, hy]
  ext p
  rcases p with ⟨s, x⟩
  change rawTelescopeStrip a k (s, x) = rawTelescopeStrip a j (t, y) ↔ _
  rw [← hinj.eq_iff, hr]
  change stripRepresentative a ⟨k, s, x⟩ = some ⟨j, t, y⟩ ↔ _
  by_cases hs : s = 1
  · subst s
    by_cases hj : k + 1 = j
    · subst j
      by_cases hz : t = 0
      · subst t
        by_cases hx : a k x = (Z (k + 1)).point
        · simp [stripRepresentative, nonbaseRepresentative, hx, Ne.symm hy]
        · simp [stripRepresentative, nonbaseRepresentative, hx]
      · by_cases hx : a k x = (Z (k + 1)).point <;>
          simp [stripRepresentative, nonbaseRepresentative, hx, hz, Ne.symm hz]
    · by_cases hx : a k x = (Z (k + 1)).point <;>
        by_cases hk : k = j <;>
        simp [stripRepresentative, nonbaseRepresentative, hj, hx, hk, Ne.symm ht]
  · by_cases hk : k = j
    · subst j
      by_cases hx : x = (Z k).point
      · simp [stripRepresentative, nonbaseRepresentative, hs, hx, Ne.symm hy]
      · simp [stripRepresentative, nonbaseRepresentative, hs, hx]
    · by_cases hx : x = (Z k).point <;>
        by_cases hj : k + 1 = j ∧ t = 0 <;>
        simp [stripRepresentative, nonbaseRepresentative, hs, hk, hj, hx]

theorem rawTelescope_t1 [∀ k, T1Space (Z k)] : T1Space (rawTelescope Z a) := by
  constructor
  intro z
  apply rawTelescope_isClosed_of_preimage
  intro k
  rcases telescopeRepresentative_cases z with h | ⟨j, t, y, ht, hy, h⟩
  · have hz : z = (rawTelescope Z a).point := by
      rw [← from_telescopeRepresentative z, h]
      rfl
    rw [hz, rawTelescopeStrip_preimage_basepoint]
    exact (isClosed_univ.prod isClosed_singleton).union
      (isClosed_singleton.prod (isClosed_singleton.preimage (a k).hom.continuous))
  · have hz : z = rawTelescopeStrip a j (t, y) := by
      rw [← from_telescopeRepresentative z, h]
      rfl
    rw [hz, rawTelescopeStrip_preimage_nonbase ht hy]
    apply IsClosed.union
    · split
      · exact isClosed_singleton
      · exact isClosed_empty
    · split
      · exact isClosed_singleton.prod (isClosed_singleton.preimage (a k).hom.continuous)
      · exact isClosed_empty

private def telescopeIndex (z : rawTelescope Z a) : Option ℕ :=
  (telescopeRepresentative z).map Sigma.fst

private theorem telescopeIndex_strip (k : ℕ) (s : I) (x : Z k) :
    telescopeIndex (rawTelescopeStrip a k (s, x)) ∈ ({none, some k, some (k + 1)} : Set (Option ℕ)) := by
  classical
  change (stripRepresentative a ⟨k, s, x⟩).map Sigma.fst ∈ _
  unfold stripRepresentative nonbaseRepresentative
  split <;> split <;> simp

/-- Compact subsets of the reduced telescope lie in finitely many strips.
The basepoint ray has already been collapsed. -/
theorem rawTelescope_compact_bounded [∀ k, T1Space (Z k)]
    {K : Set (rawTelescope Z a)} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ ⋃ k ≤ N, range (rawTelescopeStrip a k) := by
  classical
  let : T1Space (rawTelescope Z a) := rawTelescope_t1
  let S := {k : ℕ | ∃ z ∈ K, telescopeIndex z = some k}
  have choosePoint (k : S) : ∃ z ∈ K, telescopeIndex z = some k.val := k.property
  choose d hdK hdIdx using choosePoint
  let D := range d
  have d_inj : Function.Injective d := by
    intro k j eq
    apply Subtype.ext
    exact Option.some.inj ((hdIdx k).symm.trans ((congrArg telescopeIndex eq).trans (hdIdx j)))
  have closed_subsets (U : Set (rawTelescope Z a)) (hU : U ⊆ D) : IsClosed U := by
    apply rawTelescope_isClosed_of_preimage
    intro k
    let V : Set (rawTelescope Z a) := U ∩ range (rawTelescopeStrip a k)
    have hV : V ⊆ d '' ((↑) ⁻¹' ({k, k + 1} : Set ℕ) : Set S) := by
      rintro z ⟨hzU, ⟨⟨s, x⟩, rfl⟩⟩
      obtain ⟨j, hj⟩ := hU hzU
      have h := telescopeIndex_strip (a := a) k s x
      rw [← hj, hdIdx j] at h
      exact ⟨j, by simpa using h, hj⟩
    have hfin : V.Finite := (((finite_singleton (k + 1)).insert k).preimage Subtype.val_injective.injOn).image d
      |>.subset hV
    have heq : rawTelescopeStrip a k ⁻¹' U = rawTelescopeStrip a k ⁻¹' V := by
      ext p
      exact ⟨fun hp => ⟨hp, mem_range_self p⟩, fun hp => hp.1⟩
    rw [heq]
    exact hfin.isClosed.preimage (rawTelescopeStrip a k).continuous
  have hdisc : IsDiscrete D := by
    apply isDiscrete_iff_forall_subset_exists_isOpen.mpr
    intro U hU
    refine ⟨(D \ U)ᶜ, (closed_subsets _ sdiff_subset).isOpen_compl, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
    tauto
  have hfin : D.Finite :=
    (hK.of_isClosed_subset (closed_subsets D subset_rfl)
      (range_subset_iff.mpr hdK)).finite hdisc
  have hS : S.Finite := Set.finite_coe_iff.mp ((finite_range_iff d_inj).mp hfin)
  obtain ⟨N, hN⟩ := Finite.bddAbove hS
  refine ⟨N, fun z hz => ?_⟩
  rcases telescopeRepresentative_cases z with h | ⟨k, s, x, _, _, h⟩
  · have heq : z = rawTelescopeStrip a 0 (0, (Z 0).point) := by
      rw [← from_telescopeRepresentative z, h]
      rfl
    exact mem_iUnion₂.mpr ⟨0, Nat.zero_le N, ⟨_, heq.symm⟩⟩
  · have hk : k ∈ S := ⟨z, hz, by simp [telescopeIndex, h]⟩
    have heq : z = rawTelescopeStrip a k (s, x) := by
      rw [← from_telescopeRepresentative z, h]
      rfl
    exact mem_iUnion₂.mpr ⟨k, hN hk, ⟨_, heq.symm⟩⟩

theorem telescope_compact_bounded [∀ k, T1Space (Z k)]
    {K : Set (telescope Z a)} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ ⋃ k ≤ N, range (fun p : I × Z k => telescopeMk a k p.1 p.2) := by
  have rawCompact : @IsCompact (rawTelescope Z a) _ K := by
    rw [← image_id K]
    exact hK.image (@continuous_from_kification_id (rawTelescope Z a) _)
  exact rawTelescope_compact_bounded rawCompact

/-- The bottom of the first strip carries its original subspace topology
inside the reduced telescope. -/
theorem rawTelescopeFirstStage_closedEmbedding [∀ k, T1Space (Z k)] :
    IsClosedEmbedding (fun x : Z 0 => rawTelescopeStrip a 0 (0, x)) := by
  let j : Z 0 → rawTelescope Z a := fun x => rawTelescopeStrip a 0 (0, x)
  have j_inj : Function.Injective j := by
    intro x y h
    by_cases hy : y = (Z 0).point
    · subst y
      have hz : (0, x) ∈ rawTelescopeStrip a 0 ⁻¹' {(rawTelescope Z a).point} :=
        h.trans (rawTelescopeStrip_basepoint 0 0)
      simpa [rawTelescopeStrip_preimage_basepoint] using hz
    · have hz : (0, x) ∈ rawTelescopeStrip a 0 ⁻¹' {rawTelescopeStrip a 0 (0, y)} := h
      simpa [rawTelescopeStrip_preimage_nonbase (a := a) zero_ne_one hy] using hz
  apply IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  refine ⟨(rawTelescopeStrip a 0).continuous.comp (continuous_const.prodMk continuous_id),
    j_inj, ?_⟩
  intro S hS
  apply rawTelescope_isClosed_of_preimage
  intro k
  classical
  let B : Set (I × Z k) :=
    if (Z 0).point ∈ S then rawTelescopeStrip a k ⁻¹' {(rawTelescope Z a).point} else ∅
  let : T1Space (rawTelescope Z a) := rawTelescope_t1
  have hB : IsClosed B := by
    unfold B
    split
    · exact isClosed_singleton.preimage (rawTelescopeStrip a k).continuous
    · exact isClosed_empty
  cases k with
  | zero =>
    change IsClosed (rawTelescopeStrip a 0 ⁻¹' (j '' S))
    have eq : rawTelescopeStrip a 0 ⁻¹' (j '' S) = ({0} ×ˢ S) ∪ B := by
      ext p
      rcases p with ⟨s, x⟩
      constructor
      · rintro ⟨y, hy, he⟩
        by_cases h : y = (Z 0).point
        · subst y
          right
          simpa only [B, ite_eq_left hy, mem_preimage, mem_singleton_iff] using
            he.symm.trans (rawTelescopeStrip_basepoint (a := a) 0 0)
        · left
          have hp : (s, x) ∈ rawTelescopeStrip a 0 ⁻¹' {rawTelescopeStrip a 0 (0, y)} := he.symm
          have hxy : s = 0 ∧ x = y := by
            simpa [rawTelescopeStrip_preimage_nonbase (a := a) zero_ne_one h] using hp
          exact ⟨hxy.1, hxy.2.symm ▸ hy⟩
      · rintro (⟨hs, hx⟩ | hp)
        · change s = 0 at hs
          subst s
          exact ⟨x, hx, rfl⟩
        · by_cases h : (Z 0).point ∈ S
          · have hp' : rawTelescopeStrip a 0 (s, x) = (rawTelescope Z a).point := by
              simpa only [B, ite_eq_left h, mem_preimage, mem_singleton_iff] using hp
            exact ⟨_, h, (rawTelescopeStrip_basepoint 0 0).trans hp'.symm⟩
          · simp only [B, ite_eq_right h, mem_empty_iff_false] at hp
    exact eq ▸ (isClosed_singleton.prod hS).union hB
  | succ k =>
    change IsClosed (rawTelescopeStrip a (k + 1) ⁻¹' (j '' S))
    have eq : rawTelescopeStrip a (k + 1) ⁻¹' (j '' S) = B := by
      ext p
      constructor
      · rintro ⟨y, hy, he⟩
        by_cases h : y = (Z 0).point
        · subst y
          simpa only [B, ite_eq_left hy, mem_preimage, mem_singleton_iff] using
            he.symm.trans (rawTelescopeStrip_basepoint (a := a) 0 0)
        · have hp : p ∈ rawTelescopeStrip a (k + 1) ⁻¹' {rawTelescopeStrip a 0 (0, y)} := he.symm
          simp [rawTelescopeStrip_preimage_nonbase (a := a) zero_ne_one h] at hp
      · intro hp
        by_cases h : (Z 0).point ∈ S
        · have hp' : rawTelescopeStrip a (k + 1) p = (rawTelescope Z a).point := by
            simpa only [B, ite_eq_left h, mem_preimage, mem_singleton_iff] using hp
          exact ⟨_, h, (rawTelescopeStrip_basepoint 0 0).trans hp'.symm⟩
        · simp only [B, ite_eq_right h, mem_empty_iff_false] at hp
    exact eq ▸ hB

end CompactSubsets

section CompactMaps

private theorem rawTelescope_compress_bounded {D : Type v} [TopologicalSpace D] (S : Set D)
    (N : ℕ) {Z : ℕ → BasedSpace.{u}} [∀ k, T1Space (Z k)]
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (g : C(D, rawTelescope Z a))
    (hS : ∀ x ∈ S, g x = (rawTelescope Z a).point)
    (hb : range g ⊆ ⋃ k ≤ N, range (rawTelescopeStrip a k)) :
    ∃ (k : ℕ) (f : C(D, Z k)),
      g.HomotopicRel ((rawTelescopeStage a k).comp f) S ∧
        ∀ x ∈ S, f x = (Z k).point := by
  induction N generalizing Z with
  | zero =>
    let r := rawTelescopeTailRetraction a
    let j := rawTelescopeTailInclusion a
    let g' := r.hom.comp g
    let i := rawTelescopeStage (tailStep a) 0
    have hi : IsClosedEmbedding i := rawTelescopeFirstStage_closedEmbedding
    have hr (x : D) : g' x ∈ range i := by
      obtain ⟨k, hk, ⟨⟨s, y⟩, hy⟩⟩ := mem_iUnion₂.mp (hb (mem_range_self x))
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      exact ⟨a 0 y, congrArg r hy⟩
    let f : C(D, Z 1) :=
      ⟨fun x => (hr x).choose, hi.isEmbedding.continuous_iff.mpr
        (g'.continuous.congr (fun x => (hr x).choose_spec.symm))⟩
    have hf : (rawTelescopeStage a 1).comp f = j.hom.comp g' :=
      ContinuousMap.ext fun x => congrArg j (hr x).choose_spec
    refine ⟨1, f, ?_, fun x hx => ?_⟩
    · rw [hf]
      refine ⟨{
        toHomotopy := (rawTelescopeTailDeformation a).toHomotopy.compContinuousMap g
        prop' := fun t x hx => (rawTelescopeTailDeformation a).prop t (g x) (hS x hx) }⟩
    · apply hi.injective
      exact (hr x).choose_spec.trans (by
        change r (g x) = rawTelescopeStrip (tailStep a) 0 (0, (Z 1).point)
        rw [hS x hx, r.point_eq]
        exact (rawTelescopeStrip_basepoint 0 0).symm)
  | succ N ih =>
    let r := rawTelescopeTailRetraction a
    let j := rawTelescopeTailInclusion a
    let g' := r.hom.comp g
    have hS' (x : D) (hx : x ∈ S) : g' x = (rawTelescope (tailStages Z) (tailStep a)).point :=
      (congrArg r (hS x hx)).trans r.point_eq
    have hb' : range g' ⊆ ⋃ k ≤ N, range (rawTelescopeStrip (tailStep a) k) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk, ⟨⟨s, y⟩, hy⟩⟩ := mem_iUnion₂.mp (hb (mem_range_self x))
      cases k with
      | zero =>
        exact mem_iUnion₂.mpr ⟨0, Nat.zero_le _, ⟨(0, a 0 y), congrArg r hy⟩⟩
      | succ k =>
        exact mem_iUnion₂.mpr ⟨k, Nat.le_of_succ_le_succ hk, ⟨(s, y), congrArg r hy⟩⟩
    obtain ⟨k, f, H, hf⟩ := ih (tailStep a) g' hS' hb'
    let H₀ : g.HomotopicRel (j.hom.comp g') S :=
      ⟨{
        toHomotopy := (rawTelescopeTailDeformation a).toHomotopy.compContinuousMap g
        prop' := fun t x hx => (rawTelescopeTailDeformation a).prop t (g x) (hS x hx) }⟩
    exact ⟨k + 1, f, H₀.trans (H.comp_continuousMap j.hom), hf⟩

/-- Compact-domain maps into the reduced telescope can be moved into one
stage while fixing any subset sent to the common basepoint. -/
theorem rawTelescope_compress_compact {D : Type v} [TopologicalSpace D] [CompactSpace D]
    {Z : ℕ → BasedSpace.{u}} [∀ k, T1Space (Z k)]
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (g : C(D, rawTelescope Z a)) (S : Set D)
    (hS : ∀ x ∈ S, g x = (rawTelescope Z a).point) :
    ∃ (k : ℕ) (f : C(D, Z k)),
      g.HomotopicRel ((rawTelescopeStage a k).comp f) S ∧
        ∀ x ∈ S, f x = (Z k).point := by
  obtain ⟨N, hN⟩ := rawTelescope_compact_bounded (isCompact_range g.continuous)
  exact rawTelescope_compress_bounded S N a g hS hN

end CompactMaps

section Spectrification

/-- Evaluation on a cylinder gives the point-set formula for the structure map. -/
@[simp] theorem telescopeSpectrum_structureMap_mk (E : Spectrum.{u}) (n k : ℕ)
    (s t : I) (x : towerStages E n k) :
    (telescopeSpectrum E).structureMap n
        (suspMk _ t (telescopeMk (towerStep E n) k s x)) =
      telescopeMk (towerStep E (n + 1)) k s
        ((loopTower E k).structureMap n (suspMk _ t x)) := rfl

theorem telescopeUnit_naturality {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    telescopeUnit E ≫ telescopeSpectrumMap f.hom = f.hom ≫ telescopeUnit F :=
  SpectrumMap.ext fun _ _ => rfl

/-- Levelwise isomorphisms on the homotopy groups in the stable diagrams induce
isomorphisms on the specified stable colimits. -/
theorem stableEquivalence_of_piMap_bijective {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n k, Function.Bijective (piMap (f.level n) k)) :
    stableEquivalence f := by
  intro j
  have (n : ℕ) : IsIso ((stablePiNatTrans f j).app n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact hf (tailStart j + n) (excessDegree j + n)
  have : IsIso (stablePiNatTrans f j) := NatIso.isIso_of_isIso_app _
  exact Functor.map_isIso colim (stablePiNatTrans f j)

@[simp] theorem telescopeUnit_level_apply (E : ConvenientSpectrum.{u}) (n : ℕ)
    (x : E.obj.stage n) :
    (telescopeUnit E).level n x = telescopeMk (towerStep E.obj n) 0 0 x := rfl

end Spectrification

/-- After forgetting the refinement of the telescope topology, the adjoint
structure map is evaluation after advancing one step in the loop tower. -/
theorem telescopeSpectrum_adjoint_assembly (E : Spectrum.{u}) (n : ℕ) :
    (loopMap (telescopeToRaw E (n + 1))).comp (adjoint ((telescopeSpectrum E).structureMap n)) =
      ((loopTelescopeAssembly (towerStep E (n + 1))).comp (towerAdvance E n)).comp
        (telescopeToRaw E n) := by
  apply BasedMap.ext
  intro x
  refine Quot.inductionOn x ?_
  rintro ⟨k, s, x⟩
  exact loop_ext fun _ => rfl

section LoopAdjunction

open scoped Topology.Homotopy

/-- A cubical representative in a loop space is a representative in the
original space with one additional, last coordinate. -/
def uncurryCubicalLoop {X : BasedSpace.{u}} {n : ℕ} (p : CubicalLoop n (loops X)) :
    CubicalLoop (n + 1) X :=
  ⟨⟨fun v => asPath (p (Fin.init v)) (v (Fin.last n)), by
      have hEval : Continuous (fun q : Path X.point X.point × I => q.1 q.2) := continuous_eval
      exact hEval.comp ((p.val.continuous.comp (continuous_init n)).prodMk (continuous_apply _))⟩,
    by
      rintro v ⟨i, hi⟩
      change asPath (p (Fin.init v)) (v (Fin.last n)) = _
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have hj : p (Fin.init v) = (loops X).point := GenLoop.boundary p _ ⟨j, hi⟩
        rw [hj]
        rfl
      · rcases hi with h | h
        · rw [h]
          exact (asPath (p (Fin.init v))).source
        · rw [h]
          exact (asPath (p (Fin.init v))).target⟩

def curryCubicalLoop {X : BasedSpace.{u}} {n : ℕ} (p : CubicalLoop (n + 1) X) :
    CubicalLoop n (loops X) :=
  let A : C((Fin n → I) × I, X) :=
    ⟨fun v => p (Fin.snoc v.1 v.2), p.val.continuous.comp <| continuous_pi fun i => by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact (continuous_apply j).comp continuous_fst
      · simpa only [Fin.snoc_last] using (continuous_snd :
          Continuous (Prod.snd : (Fin n → I) × I → I))⟩
  ⟨⟨fun v => ⟨A.curry v,
      GenLoop.boundary p _ ⟨Fin.last n, Or.inl (Fin.snoc_last _ _)⟩,
      GenLoop.boundary p _ ⟨Fin.last n, Or.inr (Fin.snoc_last _ _)⟩⟩,
    continuous_induced_rng.mpr A.curry.continuous⟩,
    by
      rintro v ⟨i, hi⟩
      apply loop_ext
      intro t
      exact GenLoop.boundary p _ ⟨i.castSucc, by simpa only [Fin.snoc_castSucc] using hi⟩⟩

@[simp] theorem curry_uncurryCubicalLoop {X : BasedSpace.{u}} {n : ℕ}
    (p : CubicalLoop n (loops X)) : curryCubicalLoop (uncurryCubicalLoop p) = p := by
  apply GenLoop.ext
  intro v
  apply loop_ext
  intro t
  change asPath (p (Fin.init (Fin.snoc (α := fun _ : Fin (n + 1) => I) v t)))
    (Fin.snoc (α := fun _ : Fin (n + 1) => I) v t (Fin.last n)) = asPath (p v) t
  rw [Fin.init_snoc, Fin.snoc_last]

@[simp] theorem uncurry_curryCubicalLoop {X : BasedSpace.{u}} {n : ℕ}
    (p : CubicalLoop (n + 1) X) : uncurryCubicalLoop (curryCubicalLoop p) = p := by
  apply GenLoop.ext
  intro v
  change p (Fin.snoc (Fin.init v) (v (Fin.last n))) = p v
  rw [Fin.snoc_init_self]

theorem uncurryCubicalLoop_homotopic {X : BasedSpace.{u}} {n : ℕ}
    {p q : CubicalLoop n (loops X)} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (uncurryCubicalLoop p) (uncurryCubicalLoop q) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun u => asPath (H (u.1, Fin.init u.2)) (u.2 (Fin.last n))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · have hEval : Continuous (fun q : Path X.point X.point × I => q.1 q.2) := continuous_eval
    exact hEval.comp ((H.continuous.comp
      (continuous_fst.prodMk ((continuous_init n).comp continuous_snd))).prodMk
        ((continuous_apply (Fin.last n)).comp continuous_snd))
  · intro v
    exact congrArg (fun x : loops X => asPath x (v (Fin.last n))) (H.map_zero_left _)
  · intro v
    exact congrArg (fun x : loops X => asPath x (v (Fin.last n))) (H.map_one_left _)
  · rintro t v ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact congrArg (fun x : loops X => asPath x (v (Fin.last n))) (H.eq_fst t ⟨j, hi⟩)
    · change asPath (H (t, Fin.init v)) (v (Fin.last n)) = asPath (p (Fin.init v)) (v (Fin.last n))
      rcases hi with h | h
      · rw [h, Path.source, Path.source]
      · rw [h, Path.target, Path.target]

theorem curryCubicalLoop_homotopic {X : BasedSpace.{u}} {n : ℕ}
    {p q : CubicalLoop (n + 1) X} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (curryCubicalLoop p) (curryCubicalLoop q) := by
  obtain ⟨H⟩ := h
  let A : C((I × (Fin n → I)) × I, X) :=
    ⟨fun u => H (u.1.1, Fin.snoc u.1.2 u.2), H.continuous.comp <|
      (continuous_fst.comp continuous_fst).prodMk <| continuous_pi fun i => by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc]
          exact (continuous_apply j).comp (continuous_snd.comp continuous_fst)
        · simpa only [Fin.snoc_last] using (continuous_snd :
            Continuous (Prod.snd : (I × (Fin n → I)) × I → I))⟩
  refine ⟨{
    toFun := fun u => ⟨A.curry u,
      (H.eq_fst u.1 ⟨Fin.last n, Or.inl (Fin.snoc_last _ _)⟩).trans
        (GenLoop.boundary p _ ⟨Fin.last n, Or.inl (Fin.snoc_last _ _)⟩),
      (H.eq_fst u.1 ⟨Fin.last n, Or.inr (Fin.snoc_last _ _)⟩).trans
        (GenLoop.boundary p _ ⟨Fin.last n, Or.inr (Fin.snoc_last _ _)⟩)⟩
    continuous_toFun := continuous_induced_rng.mpr A.curry.continuous
    map_zero_left := fun v => loop_ext fun t => H.map_zero_left (Fin.snoc v t)
    map_one_left := fun v => loop_ext fun t => H.map_one_left (Fin.snoc v t)
    prop' := ?_ }⟩
  rintro t v ⟨i, hi⟩
  exact loop_ext fun s => H.eq_fst t ⟨i.castSucc, by simpa only [Fin.snoc_castSucc] using hi⟩

/-- The loop adjunction on cubical homotopy classes, with the coordinate
order used by the stable homotopy diagrams. -/
def loopPiEquiv (X : BasedSpace.{u}) (n : ℕ) :
    HomotopyGroup.Pi n (loops X) (loops X).point ≃ HomotopyGroup.Pi (n + 1) X X.point where
  toFun := Quotient.map uncurryCubicalLoop (fun _ _ => uncurryCubicalLoop_homotopic)
  invFun := Quotient.map curryCubicalLoop (fun _ _ => curryCubicalLoop_homotopic)
  left_inv p := Quotient.inductionOn p fun q => congrArg Quotient.mk' (curry_uncurryCubicalLoop q)
  right_inv p := Quotient.inductionOn p fun q => congrArg Quotient.mk' (uncurry_curryCubicalLoop q)

/-- Every based sphere class in the loop space of the telescope comes from
a sphere class in one of its loop-space stages. -/
theorem loopTelescopeAssembly_piMap_surjective {Z : ℕ → BasedSpace.{u}}
    [∀ k, T1Space (Z k)] (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (n : ℕ) :
    Function.Surjective (piMap (loopTelescopeAssembly a) n) := by
  let E := loopPiEquiv (rawTelescope Z a) (n + 2)
  intro b
  obtain ⟨p, hp⟩ := Quotient.mk_surjective (E b)
  obtain ⟨k, f, H, hf⟩ :=
    rawTelescope_compress_compact a (p : CubicalLoop ((n + 2) + 1) (rawTelescope Z a)).val
      (Cube.boundary (Fin ((n + 2) + 1))) (GenLoop.boundary p)
  let q : CubicalLoop ((n + 2) + 1) (Z k) := ⟨f, hf⟩
  let j : BasedMap (loops (Z k))
      (rawTelescope (fun k => loops (Z k)) (fun k => loopMap (a k))) :=
    ⟨rawTelescopeStage (fun k => loopMap (a k)) k, rawTelescopeStrip_basepoint k 0⟩
  refine ⟨⟦mapLoop j (curryCubicalLoop q)⟧, E.injective ?_⟩
  rw [← hp]
  have eq :
      uncurryCubicalLoop (mapLoop (loopTelescopeAssembly a) (mapLoop j (curryCubicalLoop q))) =
        mapLoop ⟨rawTelescopeStage a k, rawTelescopeStrip_basepoint k 0⟩ q := by
    apply GenLoop.ext
    intro v
    change rawTelescopeStrip a k
      (0, asPath (curryCubicalLoop q (Fin.init v)) (v (Fin.last _))) =
      rawTelescopeStrip a k (0, q v)
    exact congrArg (fun x => rawTelescopeStrip a k (0, x))
      (congrArg (fun x : CubicalLoop _ (Z k) => x v) (uncurry_curryCubicalLoop q))
  change (⟦uncurryCubicalLoop
    (mapLoop (loopTelescopeAssembly a) (mapLoop j (curryCubicalLoop q)))⟧ :
      HomotopyGroup.Pi ((n + 2) + 1) (rawTelescope Z a) (rawTelescope Z a).point) = ⟦p⟧
  rw [eq]
  exact Quotient.sound H.symm

private def telescopeStageBasedMap {Z : ℕ → BasedSpace.{u}}
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (k : ℕ) : BasedMap (Z k) (rawTelescope Z a) :=
  ⟨rawTelescopeStage a k, rawTelescopeStrip_basepoint k 0⟩

private theorem telescopeStage_step_homotopic {Z : ℕ → BasedSpace.{u}}
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) {n k : ℕ} (p : CubicalLoop n (Z k)) :
    GenLoop.Homotopic (mapLoop (telescopeStageBasedMap a k) p)
      (mapLoop (telescopeStageBasedMap a (k + 1)) (mapLoop (a k) p)) :=
  ⟨{
    toFun := fun v => rawTelescopeStrip a k (v.1, p v.2)
    continuous_toFun := (rawTelescopeStrip a k).continuous.comp
      (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
    map_zero_left := fun _ => rfl
    map_one_left := fun v => rawTelescopeStrip_seam k (p v)
    prop' := fun t v hv => by
      change rawTelescopeStrip a k (t, p v) = rawTelescopeStrip a k (0, p v)
      rw [GenLoop.boundary p _ hv, rawTelescopeStrip_basepoint, rawTelescopeStrip_basepoint] }⟩

private theorem mapLoop_const {X Y : BasedSpace.{u}} (f : BasedMap X Y) (n : ℕ) :
    mapLoop (n := n) f GenLoop.const = GenLoop.const :=
  GenLoop.ext _ _ fun _ => f.point_eq

private theorem curryCubicalLoop_mapLoop {X Y : BasedSpace.{u}} (f : BasedMap X Y) {n : ℕ}
    (p : CubicalLoop (n + 1) X) :
    curryCubicalLoop (mapLoop f p) = mapLoop (loopMap f) (curryCubicalLoop p) :=
  GenLoop.ext _ _ fun _ => loop_ext fun _ => rfl

private theorem stageLoop_null_of_bounded {n : ℕ} (N : ℕ) {Z : ℕ → BasedSpace.{u}}
    [∀ k, T1Space (Z k)] (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (j : ℕ) (hj : j ≤ N)
    (p : CubicalLoop (n + 1) (Z j))
    (H : (mapLoop (telescopeStageBasedMap a j) p).val.HomotopyRel
      (GenLoop.const : CubicalLoop (n + 1) (rawTelescope Z a)).val (Cube.boundary (Fin (n + 1))))
    (hb : range H ⊆ ⋃ k ≤ N, range (rawTelescopeStrip a k)) :
    GenLoop.Homotopic
      (mapLoop (telescopeStageBasedMap (fun k => loopMap (a k)) j) (curryCubicalLoop p))
      GenLoop.const := by
  induction N generalizing Z j with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    let r := rawTelescopeTailRetraction a
    let i := rawTelescopeStage (tailStep a) 0
    have hi : IsClosedEmbedding i := rawTelescopeFirstStage_closedEmbedding
    let h : C(I × (Fin (n + 1) → I), rawTelescope (tailStages Z) (tailStep a)) :=
      r.hom.comp H.toHomotopy.toContinuousMap
    have hRange (v : I × (Fin (n + 1) → I)) : h v ∈ range i := by
      obtain ⟨k, hk, ⟨⟨s, y⟩, hy⟩⟩ := mem_iUnion₂.mp (hb (mem_range_self v))
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      exact ⟨a 0 y, congrArg r hy⟩
    let g : C(I × (Fin (n + 1) → I), Z 1) :=
      ⟨fun x => (hRange x).choose, hi.isEmbedding.continuous_iff.mpr
        (h.continuous.congr (fun x => (hRange x).choose_spec.symm))⟩
    have h' : GenLoop.Homotopic (mapLoop (a 0) p) GenLoop.const := by
      refine ⟨{
        toFun := g
        continuous_toFun := g.continuous
        map_zero_left := fun v => hi.injective ((hRange (0, v)).choose_spec.trans ?_)
        map_one_left := fun v => hi.injective ((hRange (1, v)).choose_spec.trans ?_)
        prop' := ?_ }⟩
      · exact congrArg r (H.map_zero_left v)
      · exact (congrArg r (H.map_one_left v)).trans
          (r.point_eq.trans (rawTelescopeStrip_basepoint 0 0).symm)
      · intro t v hv
        apply hi.injective
        refine (hRange (t, v)).choose_spec.trans ?_
        exact congrArg r (H.eq_fst t hv)
    have hc := mapLoop_homotopic
      (telescopeStageBasedMap (fun k => loopMap (a k)) 1) (curryCubicalLoop_homotopic h')
    have hcst : curryCubicalLoop (GenLoop.const : CubicalLoop (n + 1) (Z 1)) =
        GenLoop.const := GenLoop.ext _ _ fun _ => loop_ext fun _ => rfl
    rw [curryCubicalLoop_mapLoop, hcst, mapLoop_const] at hc
    exact (telescopeStage_step_homotopic (fun k => loopMap (a k)) (curryCubicalLoop p)).trans hc
  | succ N ih =>
    let r := rawTelescopeTailRetraction a
    have hb' :
        range (H.compContinuousMap r.hom) ⊆ ⋃ k ≤ N, range (rawTelescopeStrip (tailStep a) k) := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨k, hk, ⟨⟨s, y⟩, hy⟩⟩ := mem_iUnion₂.mp (hb (mem_range_self v))
      cases k with
      | zero =>
        exact mem_iUnion₂.mpr ⟨0, Nat.zero_le _, ⟨(0, a 0 y), congrArg r hy⟩⟩
      | succ k =>
        exact mem_iUnion₂.mpr ⟨k, Nat.le_of_succ_le_succ hk, ⟨(s, y), congrArg r hy⟩⟩
    let l := rawTelescopeTailInclusion (fun k => loopMap (a k))
    have hconst : r.hom.comp (GenLoop.const (x := (rawTelescope Z a).point)
        (N := Fin (n + 1))).val = GenLoop.const.val := ContinuousMap.ext fun _ => r.point_eq
    cases j with
    | zero =>
      let h' := (H.compContinuousMap r.hom).cast
        (show r.hom.comp _ = (mapLoop (telescopeStageBasedMap (tailStep a) 0)
          (mapLoop (a 0) p)).val from rfl) hconst
      have hh := ih (tailStep a) 0 (Nat.zero_le N) (mapLoop (a 0) p) h' (by
        rintro _ ⟨v, rfl⟩
        exact hb' ⟨v, rfl⟩)
      have hc := mapLoop_homotopic l hh
      rw [mapLoop_const] at hc
      rw [curryCubicalLoop_mapLoop] at hc
      exact (telescopeStage_step_homotopic (fun k => loopMap (a k)) (curryCubicalLoop p)).trans hc
    | succ k =>
      let h' := (H.compContinuousMap r.hom).cast
        (show r.hom.comp _ = (mapLoop (telescopeStageBasedMap (tailStep a) k) p).val from rfl)
        hconst
      have hh := ih (tailStep a) k (Nat.le_of_succ_le_succ hj) p h' (by
        rintro _ ⟨v, rfl⟩
        exact hb' ⟨v, rfl⟩)
      have hc := mapLoop_homotopic l hh
      rw [mapLoop_const] at hc
      exact hc

private theorem loopSpaces_t1 {X : BasedSpace.{u}} [T1Space X] : T1Space (loops X) :=
  (show IsEmbedding (Path.toContinuousMap : Path X.point X.point → C(I, X)) from
    ⟨⟨rfl⟩, fun _ _ hp => Path.ext (congrArg (fun f : C(I, X) => (f : I → X)) hp)⟩).t1Space

private theorem t1_of_isCGWH {X : BasedSpace.{u}} (h : IsCGWH X) : T1Space X := by
  let : UCompactlyGeneratedSpace.{u} X := h.1
  constructor
  intro x
  apply UCompactlyGeneratedSpace.isClosed
  intro K g
  exact h.2 K g (ContinuousMap.const K x)

theorem towerStages_t1 (E : ConvenientSpectrum.{u}) (n k : ℕ) :
    T1Space (towerStages E.obj n k) := by
  induction k generalizing n with
  | zero => exact t1_of_isCGWH (E.property n)
  | succ k ih =>
    let : T1Space (towerStages E.obj (n + 1) k) := ih (n + 1)
    exact loopSpaces_t1


/-- On based homotopy groups in the stable diagram's range, the telescope
assembly has trivial kernel. -/
theorem loopTelescopeAssembly_piMap_trivialKernel {Z : ℕ → BasedSpace.{u}}
    [∀ k, T1Space (Z k)] (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (n : ℕ)
    (w : HomotopyGroup.Pi (n + 2) (rawTelescope (fun k => loops (Z k)) (fun k => loopMap (a k)))
      (rawTelescope (fun k => loops (Z k)) (fun k => loopMap (a k))).point)
    (hw : piMap (loopTelescopeAssembly a) n w = 1) : w = 1 := by
  let W := fun k => loops (Z k)
  let b := fun k => loopMap (a k)
  let A := loopTelescopeAssembly a
  let _ (k : ℕ) : T1Space (W k) := loopSpaces_t1
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective w
  obtain ⟨j, f, H, hf⟩ :=
    rawTelescope_compress_compact b p.val _ (GenLoop.boundary p)
  let q : CubicalLoop (n + 2) (W j) := ⟨f, hf⟩
  have hrep : (⟦p⟧ : HomotopyGroup.Pi (n + 2) (rawTelescope W b) (rawTelescope W b).point) =
      ⟦mapLoop (telescopeStageBasedMap b j) q⟧ := Quotient.sound H
  have heq : uncurryCubicalLoop (mapLoop A (mapLoop (telescopeStageBasedMap b j) q)) =
      mapLoop (telescopeStageBasedMap a j) (uncurryCubicalLoop q) :=
    GenLoop.ext _ _ fun _ => rfl
  rw [hrep]
  rw [hrep] at hw
  have hA : GenLoop.Homotopic (mapLoop A (mapLoop (telescopeStageBasedMap b j) q)) GenLoop.const := by
    exact @Quotient.exact _ (GenLoop.Homotopic.setoid (Fin (n + 2))
      (loops (rawTelescope Z a)).point) _ _ (hw.trans HomotopyGroup.one_def)

  have hu := uncurryCubicalLoop_homotopic hA
  have hc : uncurryCubicalLoop (X := rawTelescope Z a) (n := n + 2) GenLoop.const = GenLoop.const :=
    GenLoop.ext _ _ fun _ => rfl
  rw [heq, hc] at hu
  obtain ⟨K⟩ := hu
  obtain ⟨N, hN⟩ := rawTelescope_compact_bounded (isCompact_range K.continuous)
  have hN' : range K ⊆ ⋃ k ≤ max j N, range (rawTelescopeStrip a k) := by
    intro z hz
    obtain ⟨k, hk, hkz⟩ := mem_iUnion₂.mp (hN hz)
    exact mem_iUnion₂.mpr ⟨k, hk.trans (le_max_right _ _), hkz⟩
  have hm := stageLoop_null_of_bounded (max j N) a j (le_max_left _ _) (uncurryCubicalLoop q) K hN'
  rw [curry_uncurryCubicalLoop] at hm
  exact (Quotient.sound hm).trans HomotopyGroup.one_def.symm

theorem loopTelescopeAssembly_piMap_bijective {Z : ℕ → BasedSpace.{u}}
    [∀ k, T1Space (Z k)] (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (n : ℕ) :
    Function.Bijective (piMap (loopTelescopeAssembly a) n) :=
  ⟨(injective_iff_map_eq_one _).mpr (loopTelescopeAssembly_piMap_trivialKernel a n),
    loopTelescopeAssembly_piMap_surjective a n⟩

end LoopAdjunction

section LoopShiftStable

private theorem uncurryCubicalLoop_apply {X : BasedSpace.{u}} {n : ℕ}
    (p : CubicalLoop n (loops X)) (v : Fin (n + 1) → I) :
    uncurryCubicalLoop p v = asPath (p (Fin.init v)) (v (Fin.last n)) := rfl

private theorem uncurryCubicalLoop_transAt {X : BasedSpace.{u}} {n : ℕ}
    (i : Fin n) (p q : CubicalLoop n (loops X)) :
    uncurryCubicalLoop (GenLoop.transAt i p q) =
      GenLoop.transAt i.castSucc (uncurryCubicalLoop p) (uncurryCubicalLoop q) := by
  apply GenLoop.ext
  intro v
  by_cases h : (v i.castSucc : ℝ) ≤ (2 : ℝ)⁻¹ <;>
    simp [uncurryCubicalLoop_apply, GenLoop.transAt, GenLoop.copy, Fin.init_update_castSucc,
      Fin.init, h, Ne.symm (Fin.castSucc_ne_last i)]

private def loopPiMulEquiv (X : BasedSpace.{u}) (n : ℕ) :
    HomotopyGroup.Pi (n + 2) (loops X) (loops X).point ≃*
      HomotopyGroup.Pi ((n + 1) + 2) X X.point where
  toEquiv := loopPiEquiv X (n + 2)
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y fun p q => ?_
    let A := HomotopyGroup.Pi (n + 2) (loops X) (loops X).point
    let B := HomotopyGroup.Pi ((n + 1) + 2) X X.point
    let eq : A ≃ B := loopPiEquiv X (n + 2)
    let i : Fin (n + 2) := 0
    let a : A := ⟦p⟧
    let b : A := ⟦q⟧
    have h₁ : a * b = ⟦GenLoop.transAt i q p⟧ := HomotopyGroup.mul_spec
    have h₂ : eq ⟦GenLoop.transAt i q p⟧ =
        (⟦GenLoop.transAt i.castSucc (uncurryCubicalLoop q) (uncurryCubicalLoop p)⟧ : B) :=
      congrArg Quotient.mk' (uncurryCubicalLoop_transAt i q p)
    have h₃ : eq a * eq b =
        (⟦GenLoop.transAt i.castSucc (uncurryCubicalLoop q) (uncurryCubicalLoop p)⟧ : B) :=
      HomotopyGroup.mul_spec (p := uncurryCubicalLoop p) (q := uncurryCubicalLoop q)
    exact (congrArg eq h₁).trans (h₂.trans h₃.symm)

private abbrev successorIndex : ℕ ⥤ ℕ := (show Monotone Nat.succ from fun _ _ => Nat.succ_le_succ).functor

private instance : successorIndex.Final :=
  (Monotone.final_functor_iff (show Monotone Nat.succ from fun _ _ => Nat.succ_le_succ)).2
    (fun n => ⟨n, Nat.le_succ n⟩)

private def loopShiftDiagramComparison (E : Spectrum.{u}) (j : ℤ) :
    stablePiDiagram (loopShift E) j ⟶ successorIndex ⋙ stablePiDiagram E j :=
  NatTrans.ofSequence
    (fun n => AddCommGrpCat.ofHom
      (loopPiMulEquiv (E.stage (tailStart j + n + 1)) (excessDegree j + n)).toMonoidHom.toAdditive)
    (by
      intro n
      simp only [Functor.comp_map]
      change (stablePiDiagram (loopShift E) j).map (homOfLE (Nat.le_succ n)) ≫ _ =
        _ ≫ (stablePiDiagram E j).map (homOfLE (Nat.le_succ (n + 1)))
      simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨p⟩
      apply congrArg Quotient.mk'
      exact GenLoop.ext _ _ (fun _ => rfl))

private instance (E : Spectrum.{u}) (j : ℤ) : IsIso (loopShiftDiagramComparison E j) := by
  have (n : ℕ) : IsIso ((loopShiftDiagramComparison E j).app n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact (loopPiMulEquiv (E.stage (tailStart j + n + 1)) (excessDegree j + n)).bijective
  exact NatIso.isIso_of_isIso_app _

/-- The adjoint structure map to the first loop shift induces tail
reindexing on the actual stable homotopy diagrams. -/
theorem loopShiftUnit_stableEquivalence (E : Spectrum.{u}) :
    stableEquivalence (loopShiftUnit E) := by
  intro j
  let d := loopShiftDiagramComparison E j
  let η := stablePiNatTrans (loopShiftUnit E) j
  let e := colimit.pre (stablePiDiagram E j) successorIndex
  change IsIso (colimMap η)
  have hstep (n : ℕ) : η.app n ≫ d.app n =
      (stablePiDiagram E j).map (homOfLE (Nat.le_succ n)) := by
    simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨p⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => rfl)
  have h : colimMap η ≫ colimMap d ≫ e = 𝟙 (colimit (stablePiDiagram E j)) := by
    apply colimit.hom_ext
    intro n
    dsimp only [e]
    rw [ι_colimMap_assoc, ι_colimMap_assoc, colimit.ι_pre, Category.comp_id]
    change η.app n ≫ d.app n ≫ colimit.ι (stablePiDiagram E j) (n + 1) = _
    rw [← Category.assoc, hstep, colimit.w]
  have : IsIso (colimMap η ≫ colimMap d ≫ e) := h.symm ▸ inferInstanceAs (IsIso (𝟙 _))
  have : IsIso d := inferInstanceAs (IsIso (loopShiftDiagramComparison E j))
  have : IsIso (colimMap d) := Functor.map_isIso colim d
  have : IsIso e := inferInstanceAs (IsIso (colimit.pre (stablePiDiagram E j) successorIndex))
  exact IsIso.of_isIso_comp_right (colimMap η) (colimMap d ≫ e)

end LoopShiftStable

section StableTelescope

open scoped Topology.Homotopy

set_option allowUnsafeReducibility true in
attribute [local reducible] stablePiDiagram stablePiMap stablePi stablePiFunctor loopTower ConvenientSpectrum

private noncomputable local instance :
    PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u, u} (forget AddCommGrpCat.{u})

private theorem continuous_small_compact_to_kification {D : Type} [TopologicalSpace D]
    [CompactSpace D] [T2Space D] {X : Type u} [tX : TopologicalSpace X] (f : C(D, X)) :
    Continuous[inferInstance, compactlyGenerated.{u} X] f := by
  let e : D ≃ₜ ULift.{u} D := Homeomorph.ulift.symm
  let g : C(CompHaus.of (ULift.{u} D), X) := f.comp e.symm
  exact @Continuous.comp D (ULift.{u} D) X _ _ (compactlyGenerated.{u} X) _ _
    (@continuous_to_kification X tX (CompHaus.of (ULift.{u} D)) g) e.continuous

/-- Compact Hausdorff parameters see the same cubical maps and homotopies
before and after kification. -/
private theorem kification_piMap_bijective (X : BasedSpace.{u}) (n : ℕ) :
    let X' := @based X (compactlyGenerated.{u} X) X.point
    let q : BasedMap X' X := ⟨⟨id, @continuous_from_kification_id X _⟩, rfl⟩
    Function.Bijective (piMap q n) := by
  intro X' q
  let lift (p : CubicalLoop (n + 2) X) : CubicalLoop (n + 2) X' :=
    ⟨⟨p, continuous_small_compact_to_kification p.val⟩, p.property⟩
  constructor
  · rintro ⟨a⟩ ⟨b⟩ hab
    have h : GenLoop.Homotopic (mapLoop q a) (mapLoop q b) := Quotient.exact hab
    obtain ⟨H⟩ := h
    apply Quotient.sound
    refine ⟨{
      toFun := H
      continuous_toFun :=
        continuous_small_compact_to_kification H.toContinuousMap
      map_zero_left := H.map_zero_left
      map_one_left := H.map_one_left
      prop' := H.prop' }⟩
  · rintro ⟨p⟩
    exact ⟨⟦lift p⟧, congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)⟩

private def rawTelescopeSpectrum (E : Spectrum.{u}) : Spectrum.{u} where
  stage := omegaRawStage E
  structureMap n := suspDesc (omegaRawInterval E n) (by
    rintro ⟨t, p⟩ h
    rcases h with ht | ht | hp
    · change t = 0 at ht
      subst t
      refine Quot.inductionOn p ?_
      rintro ⟨k, s, x⟩
      change rawTelescopeStrip (towerStep E (n + 1)) k (s, (loopTower E k).structureMap n (suspMk _ 0 x)) = _
      rw [suspMk_eq_point (Or.inl rfl), BasedMap.point_eq]
      exact rawTelescopeStrip_basepoint k s
    · change t = 1 at ht
      subst t
      refine Quot.inductionOn p ?_
      rintro ⟨k, s, x⟩
      change rawTelescopeStrip (towerStep E (n + 1)) k (s, (loopTower E k).structureMap n (suspMk _ 1 x)) = _
      rw [suspMk_eq_point (Or.inr (Or.inl rfl)), BasedMap.point_eq]
      exact rawTelescopeStrip_basepoint k s
    · change p = (omegaRawStage E n).point at hp
      subst p
      change rawTelescopeStrip (towerStep E (n + 1)) 0 (0, E.structureMap n (suspMk _ t (E.stage n).point)) = _
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
      exact rawTelescopeStrip_basepoint 0 0)

private def forgetTelescopeKification (E : Spectrum.{u}) :
    telescopeSpectrum E ⟶ rawTelescopeSpectrum E where
  level := telescopeToRaw E
  commute _ _ _ := rfl

private def towerInclusion (E : Spectrum.{u}) (k : ℕ) :
    loopTower E k ⟶ rawTelescopeSpectrum E where
  level n := telescopeStageBasedMap (towerStep E n) k
  commute _ _ _ := rfl

private lemma towerInclusion_step_piMap (E : Spectrum.{u}) (k n d : ℕ) :
    (piMap ((towerInclusion E (k + 1)).level n) d).comp
      (piMap (towerStep E n k) d) = piMap ((towerInclusion E k).level n) d := by
  ext p
  refine Quotient.inductionOn p ?_
  intro a
  exact (Quotient.sound (telescopeStage_step_homotopic (towerStep E n) a)).symm

private theorem towerInclusion_step_stablePi (E : Spectrum.{u}) (k : ℕ) (j : ℤ) :
    stablePiMap (loopShiftUnit (loopTower E k)) j ≫ stablePiMap (towerInclusion E (k + 1)) j =
      stablePiMap (towerInclusion E k) j := by
  change colim.map _ ≫ colim.map _ = colim.map _
  rw [← Functor.map_comp]
  congr 1
  ext n : 2
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact DFunLike.congr_fun (towerInclusion_step_piMap E k (tailStart j + n) (excessDegree j + n)) x

private def intoLoopTower (E : Spectrum.{u}) :
    (k : ℕ) → E ⟶ loopTower E k
  | 0 => 𝟙 E
  | k + 1 => intoLoopTower E k ≫ loopShiftUnit (loopTower E k)

private theorem intoLoopTower_stablePi (E : Spectrum.{u}) (j : ℤ) (k : ℕ) :
    IsIso (stablePiMap (intoLoopTower E k) j) := by
  induction k with
  | zero =>
    change IsIso ((stablePiFunctor j).map (𝟙 E))
    rw [(stablePiFunctor j).map_id]
    infer_instance
  | succ k ih =>
    have := loopShiftUnit_stableEquivalence (loopTower E k) j
    change IsIso ((stablePiFunctor j).map (intoLoopTower E k ≫ loopShiftUnit (loopTower E k)))
    rw [Functor.map_comp]
    infer_instance

private theorem towerInclusion_stablePi (E : Spectrum.{u}) (j : ℤ) (k : ℕ) :
    stablePiMap (intoLoopTower E k) j ≫ stablePiMap (towerInclusion E k) j =
      stablePiMap (towerInclusion E 0) j := by
  induction k with
  | zero =>
    change (stablePiFunctor j).map (𝟙 E) ≫ _ = _
    rw [(stablePiFunctor j).map_id, Category.id_comp]
  | succ k ih =>
    change (stablePiFunctor j).map (intoLoopTower E k ≫ loopShiftUnit (loopTower E k)) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, towerInclusion_step_stablePi E k j, ih]

/-- A nullhomotopy in finitely many strips detects every invariant that
vanishes on null representatives and is reflected by the bonding maps. -/
private theorem telescope_initial_detects_null {d : ℕ} (N : ℕ) {Z : ℕ → BasedSpace.{u}}
    [∀ k, T1Space (Z k)] (a : ∀ k, BasedMap (Z k) (Z (k + 1)))
    (P : ∀ k, CubicalLoop d (Z k) → Prop)
    (hnull : ∀ k p, GenLoop.Homotopic p GenLoop.const → P k p)
    (hback : ∀ k p, P (k + 1) (mapLoop (a k) p) → P k p)
    (p : CubicalLoop d (Z 0))
    (H : (mapLoop (telescopeStageBasedMap a 0) p).val.HomotopyRel
      (GenLoop.const : CubicalLoop d (rawTelescope Z a)).val (Cube.boundary (Fin d)))
    (hb : range H ⊆ ⋃ k ≤ N, range (rawTelescopeStrip a k)) : P 0 p := by
  let r := rawTelescopeTailRetraction a
  induction N generalizing Z with
  | zero =>
    let i := rawTelescopeStage (tailStep a) 0
    have hi : IsClosedEmbedding i := rawTelescopeFirstStage_closedEmbedding
    let h : C(I × (Fin d → I), rawTelescope (tailStages Z) (tailStep a)) :=
      r.hom.comp H.toHomotopy.toContinuousMap
    have hRange (v : I × (Fin d → I)) : h v ∈ range i := by
      obtain ⟨k, hk, ⟨⟨s, y⟩, hy⟩⟩ := mem_iUnion₂.mp (hb (mem_range_self v))
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      exact ⟨a 0 y, congrArg r hy⟩
    let g : C(I × (Fin d → I), Z 1) :=
      ⟨fun x => (hRange x).choose, hi.isEmbedding.continuous_iff.mpr
        (h.continuous.congr (fun x => (hRange x).choose_spec.symm))⟩
    apply hback 0 p
    apply hnull
    refine ⟨{
      toFun := g
      continuous_toFun := g.continuous
      map_zero_left := fun v => hi.injective ((hRange (0, v)).choose_spec.trans ?_)
      map_one_left := fun v => hi.injective ((hRange (1, v)).choose_spec.trans ?_)
      prop' := ?_ }⟩
    · exact congrArg r (H.map_zero_left v)
    · exact (congrArg r (H.map_one_left v)).trans
        (r.point_eq.trans (rawTelescopeStrip_basepoint 0 0).symm)
    · intro t v hv
      exact hi.injective ((hRange (t, v)).choose_spec.trans (congrArg r (H.eq_fst t hv)))
  | succ N ih =>
    have hconst : r.hom.comp (GenLoop.const : CubicalLoop d (rawTelescope Z a)).val =
        GenLoop.const.val := ContinuousMap.ext fun _ => r.point_eq
    let h' := (H.compContinuousMap r.hom).cast
      (show r.hom.comp _ = (mapLoop (telescopeStageBasedMap (tailStep a) 0)
        (mapLoop (a 0) p)).val from rfl) hconst
    apply hback 0 p
    refine ih (tailStep a) (fun k => P (k + 1)) (fun k => hnull (k + 1))
      (fun k => hback (k + 1)) (mapLoop (a 0) p) h' ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨k, hk, ⟨⟨s, y⟩, hy⟩⟩ := mem_iUnion₂.mp (hb (mem_range_self v))
    cases k with
    | zero =>
      exact mem_iUnion₂.mpr ⟨0, Nat.zero_le _, ⟨(0, a 0 y), congrArg r hy⟩⟩
    | succ k =>
      exact mem_iUnion₂.mpr ⟨k, Nat.le_of_succ_le_succ hk, ⟨(s, y), congrArg r hy⟩⟩

private theorem rawTelescopeInclusion_stablePi_bijective (E : ConvenientSpectrum.{u}) (j : ℤ) :
    Function.Bijective (stablePiMap (towerInclusion E.obj 0) j) := by
  let F := stablePiDiagram E.obj j
  let G := stablePiDiagram (rawTelescopeSpectrum E.obj) j
  let η := stablePiNatTrans (towerInclusion E.obj 0) j
  let kι (k : ℕ) := stablePiMap (towerInclusion E.obj k) j
  let tower (k : ℕ) := stablePiDiagram (loopTower E.obj k) j
  let _ (n k : ℕ) : T1Space (towerStages E.obj n k) := towerStages_t1 E n k
  change Function.Bijective (colimMap η)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep F x
    have eq : colimit.ι G n (η.app n y) = colimit.ι G n 0 := by
      rw [map_zero]
      exact (ConcreteCategory.congr_hom (ι_colimMap η n) y).symm.trans hx
    obtain ⟨m, s, t, h⟩ := Concrete.colimit_exists_of_rep_eq G (η.app n y) 0 eq
    have hm : η.app m (F.map s y) = 0 := by
      rw [← ConcreteCategory.comp_apply, η.naturality, ConcreteCategory.comp_apply, h, map_zero]
    suffices hn : colimit.ι F m (F.map s y) = 0 by
      exact (ConcreteCategory.congr_hom (colimit.w F s) y).symm.trans hn
    let l := tailStart j + m
    let d := excessDegree j + m
    let P (k : ℕ) (p : CubicalLoop (d + 2) (towerStages E.obj l k)) : Prop :=
      colimit.ι (tower k) m (Additive.ofMul (⟦p⟧ :
        HomotopyGroup.Pi (d + 2) (towerStages E.obj l k) (towerStages E.obj l k).point)) = 0
    generalize F.map s y = y' at hm ⊢
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective (Additive.toMul y')
    change P 0 p
    have hn' : (⟦mapLoop (telescopeStageBasedMap (towerStep E.obj l) 0) p⟧ :
        HomotopyGroup.Pi (d + 2) (omegaRawStage E.obj l) _) = ⟦GenLoop.const⟧ :=
      (congrArg Additive.toMul hm).trans HomotopyGroup.one_def
    obtain ⟨H⟩ := Quotient.exact hn' 
    obtain ⟨N, hN⟩ := rawTelescope_compact_bounded (isCompact_range H.continuous)
    refine telescope_initial_detects_null N (towerStep E.obj l) P ?_ ?_ p H hN
    · intro k q hq
      change colimit.ι (tower k) m (Additive.ofMul ⟦q⟧) = 0
      exact (congrArg (fun p : HomotopyGroup.Pi (d + 2) (towerStages E.obj l k) _ =>
        colimit.ι (tower k) m (Additive.ofMul p)) (Quotient.sound hq)).trans (map_zero _)
    · intro k q hq
      let f := loopShiftUnit (loopTower E.obj k)
      let a := stablePiNatTrans f j
      have : IsIso (colimMap a) := loopShiftUnit_stableEquivalence (loopTower E.obj k) j
      have hi := (ConcreteCategory.isIso_iff_bijective (colimMap a)).mp inferInstance
      apply hi.1
      rw [map_zero]
      exact (ConcreteCategory.congr_hom (ι_colimMap a m)
        (Additive.ofMul (⟦q⟧ : HomotopyGroup.Pi (d + 2) (towerStages E.obj l k) _))).trans hq
  · intro x
    obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep G x
    let l := tailStart j + n
    let d := excessDegree j + n
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective (Additive.toMul y)
    obtain ⟨k, q, H, hq⟩ :=
      rawTelescope_compress_compact (towerStep E.obj l) p.val _ (GenLoop.boundary p)
    let z : CubicalLoop (d + 2) (towerStages E.obj l k) := ⟨q, hq⟩
    let h := stablePiMap (intoLoopTower E.obj k) j
    have : IsIso h := intoLoopTower_stablePi E.obj j k
    let v : (tower k).obj n := Additive.ofMul (⟦z⟧ :
      HomotopyGroup.Pi (d + 2) (towerStages E.obj l k) _)
    let w := colimit.ι (tower k) n v
    refine ⟨inv h w, ?_⟩
    change stablePiMap (towerInclusion E.obj 0) j (inv h w) = _
    rw [← towerInclusion_stablePi E.obj j k, ConcreteCategory.comp_apply]
    have hinv : h (inv h w) = w := ConcreteCategory.congr_hom (IsIso.inv_hom_id h) w
    change kι k (h (inv h w)) = _
    rw [hinv]
    change (colimMap (stablePiNatTrans (towerInclusion E.obj k) j)) (colimit.ι (tower k) n v) = _
    rw [← ConcreteCategory.comp_apply, ι_colimMap]
    apply congrArg (colimit.ι G n)
    exact (Quotient.sound H).symm

/-- The comparison from a spectrum to its full loop telescope induces all
the specified stable homotopy isomorphisms. -/
theorem telescopeUnit_stableEquivalence (E : ConvenientSpectrum.{u}) :
    stableEquivalence (telescopeUnit E) := by
  intro j
  let q := forgetTelescopeKification E.obj
  have hq : stableEquivalence q := by
    apply stableEquivalence_of_piMap_bijective
    intro n k
    exact kification_piMap_bijective (omegaRawStage E.obj n) k
  let S := stablePiFunctor j
  have : IsIso (S.map q) := hq j
  have h : telescopeUnit E ≫ q = towerInclusion E.obj 0 := SpectrumMap.ext fun _ _ => rfl
  have : IsIso (S.map (telescopeUnit E) ≫ S.map q) := by
    rw [← Functor.map_comp, h]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (rawTelescopeInclusion_stablePi_bijective E j)
  exact IsIso.of_isIso_comp_right (S.map (telescopeUnit E)) (S.map q)

end StableTelescope

end JointGeometry.CWReplacement
