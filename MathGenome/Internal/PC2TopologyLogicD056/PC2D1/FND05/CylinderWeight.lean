import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CylinderWeight
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees
import Mathlib.Probability.ProductMeasure

namespace PC2D1.FND05.CylinderWeight
open BinaryTrees WordWeight MeasureTheory
open SequenceTrees (Cantor initial length_initial)
open scoped ENNReal

namespace Impl
abbrev refineWords := CylinderWeight.refineWords
abbrev dyadic := CylinderWeight.dyadic
abbrev depth := CylinderWeight.depth
end Impl
noncomputable section

private def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

private instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two]

private lemma atom (b : Bool) : coin {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [coin]

private def μ : Measure Cantor := Measure.infinitePi fun _ : ℕ => coin

private lemma box (u : BitWord) :
    cylinder u = Set.pi (↑(Finset.range u.length) : Set ℕ)
      (fun i => {u[i]?.getD false}) := by
  ext x
  change initial x u.length = u ↔ ∀ i ∈ (↑(Finset.range u.length) : Set ℕ), x i = _
  simp only [Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h i hi
    have e := congrArg (fun l : BitWord => l[i]?) h
    simpa [initial, hi] using e
  · intro h
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simpa [initial, hi] using h i hi

private lemma mass (u : BitWord) : μ (cylinder u) = wordWeight u := by
  rw [box, μ, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [atom, wordWeight, lengthWeight]

private lemma opened (u : BitWord) : IsOpen (cylinder u) :=
  cylinder_basis.isOpen ⟨u, rfl⟩

private lemma closed (u : BitWord) : IsClosed (cylinder u) := by
  rw [box]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

private lemma total (F : Finset BitWord)
    (hd : (F : Set BitWord).PairwiseDisjoint cylinder) :
    μ (⋃ u ∈ F, cylinder u) = ∑ u ∈ F, wordWeight u := by
  rw [measure_biUnion_finset hd (fun u _ => (opened u).measurableSet)]
  simp only [mass]

private lemma upper (V : Set Cantor) : openWeight V ≤ μ V := by
  refine iSup_le fun F => iSup_le fun hd => iSup_le fun hs => ?_
  rw [← total F hd]
  exact measure_mono (Set.iUnion₂_subset hs)

theorem openWeight_le_one (V : Set Cantor) : openWeight V ≤ 1 := by
  refine (upper V).trans ((measure_mono (Set.subset_univ V)).trans ?_)
  unfold μ
  exact measure_univ.le

theorem openWeight_mono : Monotone openWeight := by
  intro V W h
  exact iSup_le fun G => iSup_le fun hd => iSup_le fun hs =>
    le_iSup_of_le G (le_iSup_of_le hd (le_iSup_of_le
      (show ∀ u ∈ G, cylinder u ⊆ W from fun u hu => (hs u hu).trans h) le_rfl))

private lemma take_initial (x : Cantor) {m n : ℕ} (h : m ≤ n) :
    (initial x n).take m = initial x m := by
  apply List.ext_getElem
  · simp [h]
  · intro i a b
    simp [initial]

private lemma level_nodup (n : ℕ) : (level n).Nodup := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    rw [level, List.nodup_append]
    refine ⟨ih.map (by intro a b e; simpa using e), ih.map (by intro a b e; simpa using e), ?_⟩
    simp

private lemma refine_union (L : List BitWord) (n : ℕ) (h : ∀ u ∈ L, u.length ≤ n) :
    (⋃ u ∈ L, cylinder u) = ⋃ v ∈ (refineWords L n).toFinset, cylinder v := by
  ext x
  simp only [Set.mem_iUnion, List.mem_toFinset, refineWords, List.mem_filter, mem_level,
    decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨initial x n, ⟨length_initial _ _, u, hu, (take_initial x (h u hu)).trans hx⟩,
      by change initial x _ = _; rw [length_initial]⟩
  · rintro ⟨v, ⟨hv, u, hu, ht⟩, hx⟩
    change initial x v.length = v at hx
    rw [hv] at hx
    exact ⟨u, hu, by change initial x u.length = u; rw [← take_initial x (h u hu), hx, ht]⟩

private lemma separated (L : List BitWord) (n : ℕ) :
    (↑(refineWords L n).toFinset : Set BitWord).PairwiseDisjoint cylinder := by
  intro u hu v hv hne
  simp only [Finset.mem_coe, List.mem_toFinset, refineWords, List.mem_filter, mem_level] at hu hv
  apply Set.disjoint_left.mpr
  intro x hx hy
  change initial x u.length = u at hx
  change initial x v.length = v at hy
  rw [hu.1] at hx
  rw [hv.1] at hy
  exact hne (hx.symm.trans hy)

private lemma depth_bound (L : List BitWord) : ∀ u ∈ L, u.length ≤ depth L := by
  suffices ∀ k : ℕ, k ≤ L.foldl (fun n u => n + u.length) k ∧
      ∀ u ∈ L, u.length ≤ L.foldl (fun n u => n + u.length) k from (this 0).2
  induction L with
  | nil => simp
  | cons a L ih =>
    intro k
    obtain ⟨hb, hs⟩ := ih (k + a.length)
    rw [List.foldl_cons]
    refine ⟨(Nat.le_add_right _ _).trans hb, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (Nat.le_add_left _ _).trans hb
    · exact hs u hu

private lemma finite_lower (L : List BitWord) :
    μ (⋃ u ∈ L, cylinder u) ≤ openWeight (⋃ u ∈ L, cylinder u) := by
  rw [refine_union L _ (depth_bound L), total _ (separated L _)]
  exact le_iSup_of_le _ (le_iSup_of_le (separated L _)
    (le_iSup_of_le (fun u hu => Set.subset_iUnion₂ (s := fun u _ => cylinder u) u hu) le_rfl))

private lemma agreement (V : Set Cantor) (ho : IsOpen V) : openWeight V = μ V := by
  classical
  refine le_antisymm (upper _) ?_
  let A := {u : BitWord // cylinder u ⊆ V}
  let U (F : Finset A) := ⋃ u ∈ F, cylinder u.val
  have sub (F : Finset A) : U F ⊆ V := Set.iUnion₂_subset fun u _ => u.property
  have mono : Monotone U := fun _ _ h => Set.iUnion₂_subset fun u hu =>
    Set.subset_iUnion₂ (s := fun u _ => cylinder u.val) u (h hu)
  have eq : (⋃ F, U F) = V := by
    refine Set.Subset.antisymm (Set.iUnion_subset sub) fun x hx => ?_
    obtain ⟨_, ⟨u, rfl⟩, hxu, hu⟩ := cylinder_basis.mem_nhds_iff.mp (ho.mem_nhds hx)
    exact Set.mem_iUnion.mpr ⟨{⟨u, hu⟩}, Set.mem_iUnion₂.mpr ⟨⟨u, hu⟩, by simp, hxu⟩⟩
  calc
    μ V = μ (⋃ F, U F) := congrArg μ eq.symm
    _ = ⨆ F, μ (U F) := mono.directed_le.measure_iUnion
    _ ≤ _ := by
      refine iSup_le fun F => ?_
      have e : U F = ⋃ u ∈ (F.toList.map Subtype.val), cylinder u := by
        ext x
        simp [U]
        constructor
        · rintro ⟨i, hi, hx⟩
          exact ⟨i.val, ⟨i.property, hi⟩, hx⟩
        · rintro ⟨i, ⟨hi, hm⟩, hx⟩
          exact ⟨⟨i, hi⟩, hm, hx⟩
      rw [e]
      refine (finite_lower _).trans ?_
      rw [← e]
      exact openWeight_mono (sub F)

theorem single (u : BitWord) : openWeight (cylinder u) = wordWeight u :=
  (agreement _ (opened u)).trans (mass u)

theorem refinement (L : List BitWord) (n : ℕ) (h : ∀ u ∈ L, u.length ≤ n) :
    openWeight (⋃ u ∈ L, cylinder u) = (refineWords L n).length * lengthWeight n := by
  rw [agreement _ (isOpen_iUnion fun u => isOpen_iUnion fun _ => opened u),
    refine_union L n h, total _ (separated L n)]
  have nd : (refineWords L n).Nodup := (level_nodup n).filter _
  rw [Finset.sum_congr (s₂ := (refineWords L n).toFinset) (g := fun _ => lengthWeight n)
    rfl (by
      intro u hu
      simp only [List.mem_toFinset, refineWords, List.mem_filter, mem_level] at hu
      rw [wordWeight, hu.1]), Finset.sum_const, List.toFinset_card_of_nodup nd, nsmul_eq_mul]

theorem presentation (ι : Type) (w : ι → BitWord) :
    openWeight (⋃ i, cylinder (w i)) =
      ⨆ F : Finset ι, openWeight (⋃ i ∈ F, cylinder (w i)) := by
  apply le_antisymm
  · refine iSup_le fun F => iSup_le fun hd => iSup_le fun hs => ?_
    have hc : IsClosed (⋃ u ∈ F, cylinder u) := isClosed_biUnion_finset fun u _ => closed u
    obtain ⟨G, hG⟩ := hc.isCompact.elim_finite_subcover (fun i => cylinder (w i))
      (fun i => opened _) (Set.iUnion₂_subset hs)
    refine le_iSup_of_le G ?_
    rw [agreement _ (isOpen_iUnion fun i => isOpen_iUnion fun _ => opened _), ← total F hd]
    exact measure_mono hG
  · rw [agreement _ (isOpen_iUnion fun i => opened _)]
    refine iSup_le fun F => (upper _).trans (measure_mono ?_)
    exact Set.iUnion₂_subset fun i _ => Set.subset_iUnion (fun j => cylinder (w j)) i

theorem subadditive (ι : Type) [Countable ι] (V : ι → Set Cantor) (h : ∀ i, IsOpen (V i)) :
    openWeight (⋃ i, V i) ≤ ∑' i, openWeight (V i) := by
  simp_rw [agreement _ (isOpen_iUnion h), fun i => agreement _ (h i)]
  exact measure_iUnion_le _

theorem disjointSum (ι : Type) [Countable ι] (w : ι → BitWord)
    (h : Pairwise (fun i j => Disjoint (cylinder (w i)) (cylinder (w j)))) :
    openWeight (⋃ i, cylinder (w i)) = ∑' i, wordWeight (w i) := by
  rw [agreement _ (isOpen_iUnion fun i => opened _),
    measure_iUnion h (fun i => (opened _).measurableSet)]
  simp only [mass]

open Primrec in
private lemma level_pr : Primrec level := by
  let step (L : List BitWord) := L.map (false :: ·) ++ L.map (true :: ·)
  have hs : Primrec step := list_append.comp
    (list_map Primrec.id (list_cons.comp (.const false) snd))
    (list_map Primrec.id (list_cons.comp (.const true) snd))
  refine (nat_iterate (h := fun _ => step) Primrec.id (Primrec.const [[]])
    (hs.comp snd)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [id_eq] at ih ⊢; rw [Function.iterate_succ_apply', ih]; rfl

open Primrec in
private lemma refine_pr : Primrec₂ refineWords := by
  have hp : PrimrecRel (fun u v : BitWord => v.take u.length = u) :=
    Primrec.eq.comp (list_take.comp (list_length.comp fst) snd) fst
  have he : PrimrecRel (fun (v : BitWord) (L : List BitWord) => ∃ u ∈ L, v.take u.length = u) :=
    hp.exists_mem_list.swap
  exact he.listFilter.comp (level_pr.comp snd) fst

open Primrec in
private lemma depth_pr : Primrec depth :=
  list_foldl (h := fun (_ : List BitWord) (p : ℕ × BitWord) => p.1 + p.2.length)
    Primrec.id (Primrec.const 0) (nat_add.comp (fst.comp snd) (list_length.comp (snd.comp snd)))

theorem effective : Primrec dyadic ∧ Primrec₂ refineWords ∧
    ∀ L : List BitWord, openWeight (⋃ u ∈ L, cylinder u) =
      (dyadic L).1 * lengthWeight (dyadic L).2 :=
  ⟨(Primrec.list_length.comp (refine_pr.comp Primrec.id depth_pr)).pair depth_pr,
    refine_pr, fun L => refinement L _ (depth_bound L)⟩

end
end PC2D1.FND05.CylinderWeight
