import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.StarPush

noncomputable section
namespace IndexGeometry.TOP08.StarPush
open Classical Structures FlagComparison
variable {V : Type} {K : Structures.Complex V}

/-- Comparable probability vectors coincide, even with different carriers. -/
private lemma eq_of_coord_le (a b : ↥(realization K)) (le : ∀ i, a.val i ≤ b.val i) :
    a = b := by
  obtain ⟨s,_,hs⟩ := Set.mem_iUnion₂.mp a.property
  obtain ⟨t,_,ht⟩ := Set.mem_iUnion₂.mp b.property
  have A := carrier_face a (s ∪ t) (fun i hi => hs.2.1 i fun h => hi (Finset.mem_union_left _ h))
  have B := carrier_face b (s ∪ t) (fun i hi => ht.2.1 i fun h => hi (Finset.mem_union_right _ h))
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ s ∪ t
  · exact (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp
      (A.2.2.trans B.2.2.symm) i hi
  · exact (A.2.1 i hi).trans (B.2.1 i hi).symm

theorem localize : statement := by
  intro X _ _ V K h F hF hK x hx N hN hxn
  let a := fun y => (h.symm y).val
  let b := bary F
  have b0 : ∀ i, 0 ≤ b i := (bary_mem hF).1
  have a0 (y : X) : ∀ i, 0 ≤ a y i := by
    obtain ⟨s,_,hs⟩ := Set.mem_iUnion₂.mp (h.symm y).property
    exact hs.1
  have ca (i : V) : Continuous (fun y => a y i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp h.symm.continuous)
  let m (y : X) := F.inf' hF (fun i => a y i / b i)
  have cm : Continuous m :=
    Continuous.finset_inf'_apply (f := fun i y => a y i / b i) hF
      (fun i _ => (ca i).div_const _)
  have m0 (y) : 0 ≤ m y :=
    Finset.le_inf' hF _ fun i _ => div_nonneg (a0 y i) (b0 i)
  have mb (y i) : m y * b i ≤ a y i := by
    by_cases hi : i ∈ F
    · exact (le_div_iff₀ (show 0 < b i from bary_pos hi)).mp
        (Finset.inf'_le (fun j => a y j / b j) hi)
    · simpa [b,bary,hi] using a0 y i
  have small (y) (hy : y ∉ N) : m y < 1 := by
    by_contra! H
    apply hy
    have e : x = y := by
      apply h.symm.injective
      apply eq_of_coord_le
      intro i
      rw [hx]
      exact (le_mul_of_one_le_left (b0 i) H).trans (mb y i)
    exact e ▸ hxn
  obtain ⟨c,hc0,hc1,hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ y ∉ N, m y ≤ c := by
    by_cases he : (Nᶜ : Set X).Nonempty
    · obtain ⟨z,hz,hm⟩ := hN.isClosed_compl.isCompact.exists_isMaxOn he cm.continuousOn
      exact ⟨m z,m0 z,small z hz,fun _ hy => hm hy⟩
    · exact ⟨0,le_rfl,zero_lt_one,fun y hy => (he ⟨y,hy⟩).elim⟩
  let d (p : unitInterval × X) := min (m p.2) (p.1.val * c)
  have cd : Continuous d :=
    (cm.comp continuous_snd).min ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have d0 (p) : 0 ≤ d p := le_min (m0 _) (mul_nonneg p.1.property.1 hc0)
  have den (p) : 0 < 1 - d p :=
    sub_pos.mpr ((min_le_right _ _).trans_lt
      ((mul_le_of_le_one_left hc0 p.1.property.2).trans_lt hc1))
  have db (p i) : d p * b i ≤ a p.2 i :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (b0 i)).trans (mb _ _)
  let f (p : unitInterval × X) (i : V) := (a p.2 i - d p * b i) / (1 - d p)
  have keep (p : unitInterval × X) (i : V) (hi : a p.2 i = 0) : f p i = 0 := by
    have e := le_antisymm ((db p i).trans_eq hi) (mul_nonneg (d0 p) (b0 i))
    simp [f,hi,e]
  have mem (p) : f p ∈ realization K := by
    obtain ⟨s,hs,ha⟩ := Set.mem_iUnion₂.mp (h.symm p.2).property
    let u := s ∪ F
    have A : a p.2 ∈ faceSet u := carrier_face (h.symm p.2) u
      (fun i hi => ha.2.1 i fun h => hi (Finset.mem_union_left _ h))
    have B : b ∈ faceSet u := by
      change bary F ∈ faceSet u
      rw [← hx]
      apply carrier_face
      rw [hx]
      exact fun i hi => (bary_mem hF).2.1 i fun h => hi (Finset.mem_union_right _ h)
    refine Set.mem_iUnion₂.mpr ⟨s,hs,fun i => div_nonneg (sub_nonneg.mpr (db p i)) (den p).le,
      fun i hi => keep p i (ha.2.1 i hi),?_⟩
    rw [Finset.sum_subset (show s ⊆ u from Finset.subset_union_left)
      (fun i _ hi => keep p i (ha.2.1 i hi))]
    unfold f
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, A.2.2, B.2.2,
      mul_one, div_self (den p).ne']
  let H : C(unitInterval × X, X) :=
    ⟨fun p => h ⟨f p,mem p⟩, h.continuous.comp (Continuous.subtype_mk
      (continuous_pi fun i => ((ca i |>.comp continuous_snd).sub
        (cd.mul continuous_const)).div (continuous_const.sub cd) (fun p => (den p).ne')) mem)⟩
  have coords (p) : (h.symm (H p)).val = f p :=
    congrArg Subtype.val (h.symm_apply_apply ⟨f p,mem p⟩)
  refine ⟨H,?_,?_,?_⟩
  · intro y
    apply h.symm.injective
    apply Subtype.ext
    rw [coords]
    funext i
    have e : d (0,y) = 0 := by simp [d,min_eq_right (m0 y)]
    simp [f,e,a]
  · intro t y i hi
    rw [coords]
    exact keep (t,y) i hi
  · intro y hy
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hF (fun j => a y j / b j)
    have e : d (1,y) = a y i / b i := by
      simp [d,min_eq_left (hc y hy)]
      exact he
    refine ⟨i,hi,?_⟩
    rw [coords]
    simp [f,e,div_mul_cancel₀ _ (show b i ≠ 0 from (bary_pos hi).ne')]

end IndexGeometry.TOP08.StarPush
