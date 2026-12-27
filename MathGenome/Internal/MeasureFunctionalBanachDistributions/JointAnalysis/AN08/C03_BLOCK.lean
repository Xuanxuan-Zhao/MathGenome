import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PROJECTIONS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_BLOCK

open Filter Topology ExpandedFA.P1 Finset
open EquivalentBases.Spec (spanVector closedSpan)
namespace JointAnalysis.AN08.Bases
noncomputable section
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {e u : ℕ → E} {m : ℕ → ℕ}

private theorem selection_tendsto (h0 : m 0 = 0) (hm : StrictMono m) :
    Tendsto (fun s : Finset ℕ => s.biUnion fun j => Ico (m j) (m (j+1))) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro s t h i hi
    obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨j,h hj,hi⟩
  intro i
  have H : ∃ n, i < m n := ⟨i+1, lt_of_lt_of_le (Nat.lt_succ_self i) (hm.id_le _)⟩
  have hi := Nat.find_spec H
  cases hn : Nat.find H with
  | zero => simp [hn,h0] at hi
  | succ j =>
    rw [hn] at hi
    refine ⟨{j}, mem_biUnion.mpr ⟨j,mem_singleton_self _,mem_Ico.mpr ⟨?_,hi⟩⟩⟩
    exact le_of_not_gt (Nat.find_min H (by rw [hn]; exact Nat.lt_succ_self j))

private theorem selection_disjoint (hm : StrictMono m) (s : Finset ℕ) :
    (↑s : Set ℕ).PairwiseDisjoint (fun j => Ico (m j) (m (j+1))) := by
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro k hi hj
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  obtain ⟨c,d⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne h with l|l
  · exact b.not_ge ((hm.monotone (Nat.succ_le_of_lt l)).trans c)
  · exact d.not_ge ((hm.monotone (Nat.succ_le_of_lt l)).trans a)

omit [CompleteSpace E] in
private theorem blockPrefix (h : IsSchauderBasis (𝕜 := 𝕜) e)
    (T : ℕ → E →L[𝕜] E) (ht : ∀ n x, T n x = initialSum h n x)
    (hm : StrictMono m)
    (hs : ∀ j, ∃ a : ℕ → 𝕜, u j = ∑ i ∈ Ico (m j) (m (j+1)), a i • e i)
    (a : ℕ → 𝕜) (k N : ℕ) (hk : k ≤ N) :
    T (m k) (∑ j ∈ range N, a j • u j) = ∑ j ∈ range k, a j • u j := by
  have he (i : ℕ) : T (m k) (e i) = if i < m k then e i else 0 := by
    rw [ht]
    change (∑ l ∈ range (m k), C15Basis.rawCoordinates h (e i) l • e l) = _
    simp [C15CoordinateContinuity.rawCoordinates_basis, Pi.single_apply]
  have hu (j : ℕ) : T (m k) (u j) = if j < k then u j else 0 := by
    obtain ⟨b,hb⟩ := hs j
    rw [hb,map_sum]
    split
    next hj =>
      apply sum_congr rfl
      intro i hi
      rw [map_smul,he,ite_eq_left (lt_of_lt_of_le (mem_Ico.mp hi).2
        (hm.monotone (Nat.succ_le_of_lt hj)))]
    next hj =>
      apply sum_eq_zero
      intro i hi
      rw [map_smul,he,ite_eq_right (not_lt.mpr ((hm.monotone (le_of_not_gt hj)).trans
        (mem_Ico.mp hi).1)), smul_zero]
  rw [map_sum]
  have hf : (range N).filter (fun j => j < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [map_smul,hu,smul_ite,smul_zero,← sum_filter,hf]

universe v w
theorem blockBasicity : Spec.blockBasicityType.{v,w} := by
  intro 𝕜 E _ _ _ _ e h K hK m h0 hm u hu hs
  obtain ⟨T, ht, _⟩ := projectionBounds h
  have hp := blockPrefix h T ht.agrees hm hs
  have hb : ∀ (a : ℕ → 𝕜) (k N : ℕ), k ≤ N →
      ‖C15Basis.orderedPartialSum u a k‖ ≤ K * ‖C15Basis.orderedPartialSum u a N‖ := by
    intro a k N hk
    change ‖∑ j ∈ range k, a j • u j‖ ≤ K * ‖∑ j ∈ range N, a j • u j‖
    rw [← hp a k N hk, ht.agrees]
    exact hK _ _
  obtain ⟨b, bound⟩ := basicOfPrefixBound u hu K hb
  refine ⟨⟨b,bound⟩, ?_⟩
  rintro ⟨_, hall⟩
  refine ⟨b, ?_⟩
  intro x
  let a := C15Basis.rawCoordinates b x
  have hx : Tendsto (fun N => ∑ j ∈ range N, a j • u j) atTop (𝓝 (x : E)) := by
    have hl := tendsto_subtype_rng.mp (C15Basis.rawPartialSum_tendsto b x)
    change Tendsto (fun N => (↑(∑ j ∈ range N, a j • spanVector (𝕜 := 𝕜) u j) : E))
      atTop (𝓝 (x : E)) at hl
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hl
    exact hl
  have cut (k : ℕ) : T (m k) x = ∑ j ∈ range k, a j • u j := by
    apply tendsto_nhds_unique (((T (m k)).continuous.tendsto _).comp hx)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    exact (hp a k N hN).symm
  let f := fun i => C15Basis.rawCoordinates h x i • e i
  have one (j : ℕ) : ∑ i ∈ Ico (m j) (m (j+1)), f i = a j • u j := by
    rw [sum_Ico_eq_sub f (hm.monotone (Nat.le_succ j))]
    change C15Basis.Spec.rawPartialSum h (m (j+1)) x -
      C15Basis.Spec.rawPartialSum h (m j) x = _
    rw [← ht.agrees, ← ht.agrees, cut, cut, sum_range_succ, add_sub_cancel_left]
  have net : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i) atTop (𝓝 (x : E)) := hall x
  change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, a j • spanVector (𝕜 := 𝕜) u j)
    atTop (𝓝 x)
  apply tendsto_subtype_rng.mpr
  apply (net.comp (selection_tendsto h0 hm)).congr
  intro s
  simp only [Function.comp_apply, sum_biUnion (selection_disjoint hm s), one,
    Submodule.coe_sum, Submodule.coe_smul]
  rfl

theorem subsequenceBasicity : Spec.subsequenceBasicityType.{v,w} := by
  intro 𝕜 E _ _ _ _ e h K hK s hs
  let m : ℕ → ℕ := fun n => Nat.casesOn (motive := fun _ => ℕ) n 0 (fun j => s j + 1)
  have hm : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro i
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (hs (Nat.lt_succ_self i))
  refine blockBasicity h K hK m rfl hm (e ∘ s) (fun j => h.1 (s j)) ?_
  intro j
  have hl : m j ≤ s j := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ i => exact hs (Nat.lt_succ_self i)
  have hj : s j ∈ Ico (m j) (m (j+1)) := mem_Ico.mpr ⟨hl,Nat.lt_succ_self _⟩
  refine ⟨Pi.single (s j) 1, ?_⟩
  simp [Pi.single_apply,hj]

end
end JointAnalysis.AN08.Bases
