import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModelAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPetal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Lie.Prod

open scoped BigOperators

namespace LocalUniformity.InvTagModelAlgebra

open InvTagModelSpec InvRankDataSpec.Filtration InvPetalSpec
open InvTagModelAlgebraSpec hiding generatorCancellationStatement
open LieAlgebrasAndRepresentations.NilpotentBCH (Word)

noncomputable section

universe u v a b

set_option maxHeartbeats 1600000

open private bracketSpace bracket_bracketSpace bracketSpace_le_layer
  layer_trivial oneBracketSpace twoBracketSpace from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

variable {N : NilpotentLieGroup.{u,v}} {t l : ℕ}

/-- Evaluate a word whose leaves are themselves in prescribed bracket spans. -/
private theorem word_mem_bracketSpace (F : FilteredLieGroup N t)
    (n w : Fin l → ℕ) (x : Fin l → N.Algebra) (b : Word (Fin l))
    (h : ∀ j ∈ slots b, x j ∈ bracketSpace F (n j) (w j)) :
    b.eval (k := ℝ) x ∈ bracketSpace F ((slots b |>.map n).sum) ((slots b |>.map w).sum) := by
  induction b with
  | letter j => simpa [slots, Word.eval] using h j (by simp [slots])
  | bracket a b ha hb =>
    simp only [slots, List.map_append, List.sum_append, Word.eval]
    exact bracket_bracketSpace F _ (ha fun j hj => h j (List.mem_append_left _ hj))
      (hb fun j hj => h j (List.mem_append_right _ hj))

private theorem word_mem_bracketSpace_of_perm (F : FilteredLieGroup N t)
    (n w : Fin l → ℕ) (x : Fin l → N.Algebra) (b : Word (Fin l))
    (hb : (slots b).Perm (List.finRange l))
    (h : ∀ j, x j ∈ bracketSpace F (n j) (w j)) :
    b.eval (k := ℝ) x ∈ bracketSpace F (∑ j, n j) (∑ j, w j) := by
  have hs := word_mem_bracketSpace F n w x b (fun j _ => h j)
  rwa [(hb.map n).sum_eq, (hb.map w).sum_eq, ← Fin.sum_univ_def, ← Fin.sum_univ_def] at hs

/-- A word using a slot once defines a linear map in that slot. -/
private def wordSlotLinear (x : Fin l → N.Algebra) (j : Fin l) :
    (b : Word (Fin l)) → (slots b).Nodup → j ∈ slots b → N.Algebra →ₗ[ℝ] N.Algebra
  | .letter _, _, _ => LinearMap.id
  | .bracket a b, hn, hj => by
    classical
    have hp := List.nodup_append.mp hn
    by_cases ha : j ∈ slots a
    · exact (-(LieAlgebra.ad ℝ N.Algebra (b.eval (k := ℝ) x))).comp
        (wordSlotLinear x j a hp.1 ha)
    · exact (LieAlgebra.ad ℝ N.Algebra (a.eval (k := ℝ) x)).comp
        (wordSlotLinear x j b hp.2.1 ((List.mem_append.mp hj).resolve_left ha))

private theorem eval_update_of_notMem (x : Fin l → N.Algebra) (j : Fin l)
    (b : Word (Fin l)) (h : j ∉ slots b) (z : N.Algebra) :
    b.eval (k := ℝ) (Function.update x j z) = b.eval (k := ℝ) x := by
  induction b with
  | letter i =>
    change Function.update x j z i = x i
    exact Function.update_of_ne (by simpa [slots, ne_comm] using h) _ _
  | bracket a b ha hb =>
    simp only [slots, List.mem_append, not_or] at h
    simp only [Word.eval, ha h.1, hb h.2]

private theorem wordSlotLinear_apply (x : Fin l → N.Algebra) (j : Fin l)
    (b : Word (Fin l)) (hn : (slots b).Nodup) (hj : j ∈ slots b) (z : N.Algebra) :
    wordSlotLinear x j b hn hj z = b.eval (k := ℝ) (Function.update x j z) := by
  induction b with
  | letter i =>
    have : j = i := by simpa [slots] using hj
    subst i
    simp [wordSlotLinear, Word.eval]
  | bracket a b ih₁ ih₂ =>
    have hp := List.nodup_append.mp hn
    by_cases ha : j ∈ slots a
    · have hb : j ∉ slots b := fun hb => hp.2.2 j ha j hb rfl
      simp only [wordSlotLinear, dite_eq_left ha, LinearMap.comp_apply, LinearMap.neg_apply,
        LieAlgebra.ad_apply, Word.eval, ih₁,
        eval_update_of_notMem x j b hb]
      exact lie_skew _ _
    · simp only [wordSlotLinear, dite_eq_right ha, LinearMap.comp_apply,
        LieAlgebra.ad_apply, Word.eval, ih₂,
        eval_update_of_notMem x j a ha]

private theorem word_eval_of_kernel (F : FilteredLieGroup N t) (hr : RankAtMost F l)
    (w : Fin l → ℕ) (hw : ∀ j, 0 < w j) (ht : ∑ j, w j = t)
    (b : Word (Fin l)) (hb : (slots b).Perm (List.finRange l))
    (x : ∀ j, lieLayerSpace F (w j)) (j : Fin l)
    (hj : coefficientProjection F (w j) (x j) = 0) :
    b.eval (k := ℝ) (fun i => (x i : N.Algebra)) = 0 := by
  classical
  let X : Fin l → N.Algebra := fun i => x i
  let T := wordSlotLinear X j b (hb.nodup_iff.mpr (List.nodup_finRange l))
    (hb.mem_iff.mpr (List.mem_finRange j))
  have hkill : lieLayerSpace F (w j + 1) ⊔ weightBracketSpace F (w j) ≤ T.ker := by
    apply sup_le
    · intro y hy
      change T y = 0
      rw [show T y = _ from wordSlotLinear_apply X j b _ _ y]
      let w' := Function.update w j (w j + 1)
      have hs : ∑ i, w' i = t + 1 := by
        have hfun : w' = w + (fun i => if i = j then 1 else 0) := by
          funext i
          by_cases h : i = j <;> simp [w', h]
        rw [hfun]
        simp [Finset.sum_add_distrib, ht]
      have h := word_mem_bracketSpace_of_perm F (fun _ => 1) w'
        (Function.update X j y) b hb (fun i => by
          by_cases hi : i = j
          · subst i
            simpa [w'] using oneBracketSpace F (by omega : 0 < w j + 1) hy
          · simpa [w', Function.update_of_ne hi] using oneBracketSpace F (hw i) (x i).property)
      have hh := bracketSpace_le_layer F _ _ h
      rwa [hs, layer_trivial F (by omega : t < t + 1), Submodule.mem_bot] at hh
    · intro y hy
      change T y = 0
      rw [show T y = _ from wordSlotLinear_apply X j b _ _ y]
      let n := Function.update (fun _ : Fin l => (1 : ℕ)) j 2
      have hs : ∑ i, n i = l + 1 := by
        have hfun : n = (fun _ => 1) + (fun i => if i = j then 1 else 0) := by
          funext i
          by_cases h : i = j <;> simp [n, h]
        rw [hfun]
        simp [Finset.sum_add_distrib]
      have h := word_mem_bracketSpace_of_perm F n w
        (Function.update X j y) b hb (fun i => by
          by_cases hi : i = j
          · subst i
            simpa [n] using twoBracketSpace F (w j) hy
          · simpa [n, Function.update_of_ne hi] using oneBracketSpace F (hw i) (x i).property)
      rw [hs, ht] at h
      change bracketSpace F (l + 1) t = ⊥ at hr
      rwa [hr, Submodule.mem_bot] at h
  have hj' : X j ∈ lieLayerSpace F (w j + 1) ⊔ weightBracketSpace F (w j) := by
    change x j ∈ coefficientKernel F (w j)
    rw [← Submodule.ker_mkQ (coefficientKernel F (w j))]
    exact hj
  have hz : T (X j) = 0 := hkill hj'
  rwa [show T (X j) = _ from wordSlotLinear_apply X j b _ _ (X j), Function.update_eq_self] at hz

theorem generatorCancellation : generatorCancellationStatement.{u,v} := by
  classical
  intro N t l F η ηplus W L P hl hr hext hLW hPW hpetal w hw ht b hb x kind hx hm
  by_cases hbad : (∃ j, kind j = .petal ∨ kind j = .kernel) ∨
      (∃ j k, j ≠ k ∧ kind j = .tagged ∧ kind k = .tagged)
  · rw [ite_eq_left hbad]
    by_cases hk : ∃ j, kind j = .kernel
    · obtain ⟨j, hj⟩ := hk
      have hj' : coefficientProjection F (w j) (x j) = 0 := by
        simpa [GeneratorSpace, hj] using hx j
      have hzero := word_eval_of_kernel F hr w hw ht b hb x j hj'
      have hsub : (⟨_, hm⟩ : lastBracketSpace F l) = 0 := Subtype.ext hzero
      rw [hsub, map_zero]
    · apply hpetal w hw ht b hb x
      · intro j
        cases h : kind j with
        | constant => simpa [GeneratorSpace, h] using hx j
        | tagged => exact hLW _ (by simpa [GeneratorSpace, h] using hx j)
        | petal => exact hPW _ (by simpa [GeneratorSpace, h] using hx j)
        | kernel => exact (hk ⟨j, h⟩).elim
      · rcases hbad with ⟨j, hj | hj⟩ | ⟨j, k, hjk, hj, hk'⟩
        · exact Or.inl ⟨j, by simpa [GeneratorSpace, hj] using hx j⟩
        · exact (hk ⟨j, hj⟩).elim
        · exact Or.inr ⟨j, k, hjk, by simpa [GeneratorSpace, hj] using hx j,
            by simpa [GeneratorSpace, hk'] using hx k⟩
  · rw [ite_eq_right hbad]
    exact (hext ⟨_, hm⟩).symm

open private generatorTag_degree from MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModelAlgebra

section Grid
open Classical

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvPolySpec

open private tag_injective project_apply bracket_entry evaluate_apply bracket_support
  mem_supported degree_add tag_degree_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

variable {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
variable (G : GridModel b q (squareZeroSupport : Set _))

/-- A square-zero grid bracket of two homogeneous vectors has the sum tag.
Its evaluation is the original bracket if the sum tag survives. -/
private theorem grid_bracket_homogeneous
    (α β : Fin 2 → ℕ) (x y : G.group.Algebra)
    (hx : gridModelCoordinates G x ∈ supported D {α})
    (hy : gridModelCoordinates G y ∈ supported D {β}) :
    gridModelCoordinates G ⁅x, y⁆ ∈ supported D {α + β} ∧
      evaluate D (gridModelCoordinates G ⁅x, y⁆) =
        if (α + β) ∈ squareZeroSupport then
          ⁅evaluate D (gridModelCoordinates G x), evaluate D (gridModelCoordinates G y)⁆
        else 0 := by
  have hs : bracket D (gridModelCoordinates G x) (gridModelCoordinates G y) ∈
      supported D {α + β} := by
    apply bracket_support hx hy
    intro a b ha hb
    simp only [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, Set.mem_singleton_iff]
  have hb := G.bracket_coordinates (G.coordinates.symm x) (G.coordinates.symm y)
  simp only [LinearEquiv.apply_symm_apply] at hb
  let z := bracket D (gridModelCoordinates G x) (gridModelCoordinates G y)
  change gridModelCoordinates G ⁅x, y⁆ = project D _ z at hb
  have he : evaluate D z =
      ⁅evaluate D (gridModelCoordinates G x), evaluate D (gridModelCoordinates G y)⁆ := by
    exact (Graded.algebra D).choose_spec.2.2.1 _ _
  rw [hb, ← he]
  have hz : ∀ a : Tag (totalDegreeSet 2 t), index a ∉ {α + β} → z a = 0 :=
    mem_supported.mp hs
  constructor
  · exact mem_supported.mpr fun a ha => by simp [project_apply, hz a ha]
  · rw [evaluate_apply, evaluate_apply]
    split_ifs with h
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : index a = α + β
      · simp [project_apply, ha, h]
      · simp [project_apply, hz a ha]
    · apply Finset.sum_eq_zero
      intro a _
      by_cases ha : index a = α + β
      · simp [project_apply, ha, h]
      · simp [project_apply, hz a ha]

private def wordTag {ι : Type*} (tag : ι → Fin 2 → ℕ) : Word ι → Fin 2 → ℕ
  | .letter i => tag i
  | .bracket a b => wordTag tag a + wordTag tag b

private theorem wordTag_eq_sum (tag : Fin l → Fin 2 → ℕ) (w : Word (Fin l)) (j : Fin 2) :
    wordTag tag w j = ((InvPetalSpec.slots w).map (fun i => tag i j)).sum := by
  induction w with
  | letter => simp [wordTag, InvPetalSpec.slots]
  | bracket a b ha hb => simp [wordTag, InvPetalSpec.slots, List.sum_append, ha, hb]

private theorem grid_word_support (tag : Fin l → Fin 2 → ℕ) (x : Fin l → G.group.Algebra)
    (w : Word (Fin l)) (hx : ∀ i, gridModelCoordinates G (x i) ∈ supported D {tag i}) :
    gridModelCoordinates G (w.eval (k := ℝ) x) ∈ supported D {wordTag tag w} := by
  induction w with
  | letter i => exact hx i
  | bracket a b ha hb =>
    exact (grid_bracket_homogeneous G _ _ _ _ ha hb).1

/-- Evaluation of a word in homogeneous tagged vectors. If the total second
index exceeds one, the word is zero after the square-zero projection. -/
theorem evaluate_grid_word (tag : Fin l → Fin 2 → ℕ)
    (x : Fin l → G.group.Algebra) (w : Word (Fin l))
    (hx : ∀ i, gridModelCoordinates G (x i) ∈ supported D {tag i}) :
    evaluate D (gridModelCoordinates G (w.eval (k := ℝ) x)) =
      if wordTag tag w ∈ squareZeroSupport then
        w.eval (k := ℝ) (fun i => evaluate D (gridModelCoordinates G (x i)))
      else 0 := by
  induction w with
  | letter i =>
    change _ = if tag i ∈ squareZeroSupport then _ else _
    split_ifs with h
    · rfl
    · have hzero : gridModelCoordinates G (x i) = 0 := by
        funext a
        by_cases ha : index a = tag i
        · have hout : index a ∉ squareZeroSupport := by simpa only [ha] using h
          exact mem_supported.mp (G.coordinates.symm (x i)).property a hout
        · exact mem_supported.mp (hx i) a ha
      change evaluate D (gridModelCoordinates G (x i)) = 0
      rw [hzero, map_zero]
  | bracket a b ha hb =>
    let α := wordTag tag a
    let β := wordTag tag b
    have h := (grid_bracket_homogeneous G α β _ _
      (grid_word_support G tag x a hx) (grid_word_support G tag x b hx)).2
    change _ = if α + β ∈ squareZeroSupport then _ else _
    rw [Word.eval, h]
    split_ifs with hs
    · rw [ha, hb, ite_eq_left, ite_eq_left]
      · rfl
      · exact squareZeroSupport.lower (fun j => Nat.le_add_left _ _) hs
      · exact squareZeroSupport.lower (fun j => Nat.le_add_right _ _) hs
    · rfl

private theorem tagVector_evaluate {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
    {i : ℕ} (hi : 0 < i) (ht : i ≤ t) (k : GeneratorKind) (x : lieLayerSpace F i) :
    evaluate D (tagVector hD hi k x) = (x : N.Algebra) := by
  let α := generatorTag i k
  have hd : totalDegree α ≤ t := (generatorTag_degree hi k).le.trans ht
  have hn : α ≠ 0 := by
    intro h
    have he := generatorTag_degree hi k
    change totalDegree α = i at he
    rw [h, show totalDegree (0 : Fin 2 → ℕ) = 0 by simp [totalDegree]] at he
    omega
  let a : Tag (totalDegreeSet 2 t) := ⟨⟨α, hd⟩, hd, hn⟩
  rw [evaluate_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · change ((tagVector hD hi k x : Model D) a : N.Algebra) = _
    simp [tagVector, show index a = generatorTag i k from rfl]
  · intro b _ hb
    have he : index b ≠ generatorTag i k := fun h => hb (tag_injective h)
    change ((tagVector hD hi k x : Model D) b : N.Algebra) = 0
    simp [tagVector, he]

private theorem pairedGridGenerator_support {F : FilteredLieGroup N t}
    (hD : UsesOriginalLayers F D) {i : ℕ} (hi : 0 < i) (k : GeneratorKind)
    (x : lieLayerSpace F i) :
    gridModelCoordinates G (pairedGridGenerator G hD hi k x) ∈ supported D {generatorTag i k} := by
  unfold pairedGridGenerator
  split_ifs
  · change (↑(G.coordinates.symm 0) : Model D) ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  · change (↑(G.coordinates.symm (G.coordinates (tagVector hD hi k x))) : Model D) ∈ _
    rw [LinearEquiv.symm_apply_apply]
    exact mem_supported.mpr fun a ha => by
      simp [tagVector, show index a ≠ generatorTag i k from ha]

private theorem pairedGridGenerator_evaluate {F : FilteredLieGroup N t}
    (hD : UsesOriginalLayers F D) {i : ℕ} (hi : 0 < i) (ht : i ≤ t) (k : GeneratorKind)
    (x : lieLayerSpace F i) :
    evaluate D (gridModelCoordinates G (pairedGridGenerator G hD hi k x)) =
      if k = .petal ∨ k = .kernel then 0 else (x : N.Algebra) := by
  unfold pairedGridGenerator
  split_ifs
  · change evaluate D (↑(G.coordinates.symm 0) : Model D) = 0
    rw [map_zero]
    exact map_zero _
  · change evaluate D (G.coordinates.symm (G.coordinates (tagVector hD hi k x))) = _
    rw [LinearEquiv.symm_apply_apply, tagVector_evaluate hD hi ht]

open private word_eval_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPetal

/-- At the top weight and rank, the two actual grid-model frequencies agree
on every word of paired generators. -/
theorem pairedGenerator_frequency {F : FilteredLieGroup N t}
    (hD : UsesOriginalLayers F D) (η : lastBracketSpace F l →ₗ[ℝ] ℝ)
    (ηplus : N.Algebra →ₗ[ℝ] ℝ) (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (hl : 0 < l) (hr : RankAtMost F l)
    (hext : ∀ Z : lastBracketSpace F l, ηplus (Z : N.Algebra) = η Z)
    (hLW : ∀ i, L i ≤ W i) (hPW : ∀ i, P i ≤ W i) (hpetal : PetalCondition F η W L P)
    (w : Fin l → ℕ) (hw : ∀ j, 0 < w j) (ht : ∑ j, w j = t)
    (b : Word (Fin l)) (hb : (slots b).Perm (List.finRange l))
    (x : ∀ j, lieLayerSpace F (w j)) (kind : Fin l → GeneratorKind)
    (hx : ∀ j, coefficientProjection F (w j) (x j) ∈ GeneratorSpace F W L P (w j) (kind j))
    (hm : b.eval (k := ℝ) (fun j => (x j : N.Algebra)) ∈ lastBracketSpace F l) :
    η ⟨_, hm⟩ = ηplus (evaluate D (gridModelCoordinates G
      (b.eval (k := ℝ) (fun j => pairedGridGenerator G hD (hw j) (kind j) (x j))))) := by
  classical
  have hle (j : Fin l) : w j ≤ t :=
    ht ▸ Finset.single_le_sum (fun (i : Fin l) _ => Nat.zero_le (w i)) (Finset.mem_univ j)
  have h := generatorCancellation N t l F η ηplus W L P hl hr hext hLW hPW hpetal
    w hw ht b hb x kind hx hm
  rw [h, evaluate_grid_word G (fun j => generatorTag (w j) (kind j)) _ b
    (fun j => pairedGridGenerator_support G hD (hw j) (kind j) (x j))]
  simp only [pairedGridGenerator_evaluate G hD _ (hle _)]
  let s : Fin l → ℕ := fun j => if kind j = .tagged then 1 else 0
  have hs : wordTag (fun j => generatorTag (w j) (kind j)) b ∈ squareZeroSupport ↔
      (∑ j, s j) ≤ 1 := by
    change wordTag _ b 1 ≤ 1 ↔ _
    rw [wordTag_eq_sum, (hb.map (fun i => generatorTag (w i) (kind i) 1)).sum_eq,
      ← Fin.sum_univ_def]
    have he (j : Fin l) : generatorTag (w j) (kind j) 1 = s j := by
      by_cases h' : kind j = .tagged <;> simp [generatorTag, s, h']
    simp only [he]
  rw [hs]
  by_cases hz : ∃ j, kind j = .petal ∨ kind j = .kernel
  · rw [ite_eq_left (Or.inl hz)]
    obtain ⟨j, hj⟩ := hz
    have hz' := word_eval_zero (G := N)
      (fun j => if kind j = .petal ∨ kind j = .kernel then 0 else (x j : N.Algebra)) b
      (hb.mem_iff.mpr (List.mem_finRange j)) (ite_eq_left hj)
    simp [hz']
  · by_cases htwo : ∃ j k, j ≠ k ∧ kind j = .tagged ∧ kind k = .tagged
    · rw [ite_eq_left (Or.inr htwo)]
      obtain ⟨j, k, hjk, hj, hk⟩ := htwo
      have hs' : 2 ≤ ∑ i, s i := by
        calc
          2 = ∑ i ∈ ({j,k} : Finset (Fin l)), s i := by
            rw [Finset.sum_insert (by simpa using hjk)]
            simp only [Finset.sum_singleton, s, hj, hk, ite_true]
          _ ≤ ∑ i, s i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [ite_eq_right (by omega), map_zero]
    · have hs' : (∑ j, s j) ≤ 1 := by
        by_cases he : ∃ j, kind j = .tagged
        · obtain ⟨j, hj⟩ := he
          rw [Finset.sum_eq_single j]
          · simp [s, hj]
          · intro i _ hi
            simp [s, show kind i ≠ .tagged from fun h' => htwo ⟨i, j, hi, h', hj⟩]
          · simp
        · exact le_trans (Finset.sum_le_sum (g := fun _ => 0) fun i _ => by
            simp [s, show kind i ≠ .tagged from fun h' => he ⟨i, h'⟩]) (by simp)
      rw [ite_eq_right (not_or.mpr ⟨hz, htwo⟩), ite_eq_left hs']
      simp [show ∀ j, ¬ (kind j = .petal ∨ kind j = .kernel) from fun j h' => hz ⟨j, h'⟩]

end Grid

section WeightedGeneration

variable {E : Type*} [LieRing E] [LieAlgebra ℝ E]

theorem generatedBracketSpan_antitone (S : ℕ → Set E)
    {j j' i i' : ℕ} (hj : j ≤ j') (hi : i ≤ i') :
    generatedBracketSpan S j' i' ≤ generatedBracketSpan S j i := by
  apply Submodule.span_le.mpr
  rintro z ⟨w, ha, hlen, hw, rfl⟩
  exact Submodule.subset_span ⟨w, ha, hj.trans hlen, hi.trans hw, rfl⟩

theorem generator_mem_span (S : ℕ → Set E) {i : ℕ} (hi : 0 < i)
    {z : E} (hz : z ∈ Submodule.span ℝ (S i)) : z ∈ generatedBracketSpan S 1 i := by
  have h : Submodule.span ℝ (S i) ≤ generatedBracketSpan S 1 i := by
    apply Submodule.span_le.mpr
    intro y hy
    exact Submodule.subset_span ⟨.letter (i,y), ⟨hi, hy⟩, le_rfl, le_rfl, rfl⟩
  exact h hz

theorem generatedBracketSpan_bracket (S : ℕ → Set E) {j k i h : ℕ}
    {x y : E} (hx : x ∈ generatedBracketSpan S j i) (hy : y ∈ generatedBracketSpan S k h) :
    ⁅x,y⁆ ∈ generatedBracketSpan S (j + k) (i + h) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, hla, hwa, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, hlb, hwb, rfl⟩ := hy
      exact Submodule.subset_span ⟨.bracket a b, ⟨ha,hb⟩, Nat.add_le_add hla hlb,
        Nat.add_le_add hwa hwb, rfl⟩
    | zero => simp
    | add x y hx hy ihx ihy => rw [lie_add]; exact add_mem ihx ihy
    | smul a x hx ih => rw [lie_smul]; exact SMulMemClass.smul_mem _ ih
  | zero => simp
  | add x y hx hy ihx ihy => rw [add_lie]; exact add_mem ihx ihy
  | smul a x hx ih => rw [smul_lie]; exact SMulMemClass.smul_mem _ ih

private theorem eval_mem_generatedBracketSpan (S : ℕ → Set E) (j i : Fin l → ℕ)
    (x : Fin l → E) (b : Word (Fin l)) (h : ∀ k, x k ∈ generatedBracketSpan S (j k) (i k)) :
    b.eval (k := ℝ) x ∈
      generatedBracketSpan S ((slots b |>.map j).sum) ((slots b |>.map i).sum) := by
  induction b with
  | letter k => simpa [slots, Word.eval] using h k
  | bracket a b ha hb =>
    simp only [slots, List.map_append, List.sum_append, Word.eval]
    exact generatedBracketSpan_bracket S ha hb

theorem eval_mem_generatedBracketSpan_of_perm (S : ℕ → Set E) (i : Fin l → ℕ)
    (x : Fin l → E) (b : Word (Fin l)) (hb : (slots b).Perm (List.finRange l))
    (h : ∀ k, x k ∈ generatedBracketSpan S 1 (i k)) :
    b.eval (k := ℝ) x ∈ generatedBracketSpan S l (∑ k, i k) := by
  have hs := eval_mem_generatedBracketSpan S (fun _ => 1) i x b h
  rw [(hb.map (fun _ => 1)).sum_eq, (hb.map i).sum_eq,
    ← Fin.sum_univ_def, ← Fin.sum_univ_def] at hs
  simpa using hs

theorem generatedLayer_antitone (S : ℕ → Set E) : Antitone (generatedLayer S) :=
  fun _ _ hi => generatedBracketSpan_antitone S le_rfl hi

theorem generatedLayer_zero (S : ℕ → Set E) :
    generatedLayer S 0 = generatedLayer S 1 := by
  refine le_antisymm ?_ (generatedLayer_antitone S (by omega))
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, hl, _, rfl⟩
  refine Submodule.subset_span ⟨w, hw, hl, ?_, rfl⟩
  clear hl
  induction w with
  | letter a => exact hw.1
  | bracket a b ha hb =>
    exact Nat.le_trans (ha hw.1 (Nat.zero_le _)) (Nat.le_add_right _ _)

end WeightedGeneration
section RationalSpans

open GridsSpec RationalOpsSpec

open private entryHeight_mono entryHeight_sum_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
open private le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

variable {E : Type*} [LieRing E] [LieAlgebra ℝ E]

private theorem generatorWord_pos {ι : Type*} (w : Word ι) : 0 < w.length := by
  induction w with
  | letter i => exact Nat.one_pos
  | bracket a b ha hb => exact Nat.add_pos_left ha _

omit [LieRing E] [LieAlgebra ℝ E] in
theorem generatorWord_length_le (S : ℕ → Set E) {w : Word (ℕ × E)}
    (h : IsGeneratorWord S w) : w.length ≤ generatorWordWeight w := by
  induction w with
  | letter a => exact h.1
  | bracket a b ha hb => exact Nat.add_le_add (ha h.1) (hb h.2)

private theorem generatedBracketSpan_le_of_span (S T : ℕ → Set E)
    (h : ∀ i, S i ⊆ Submodule.span ℝ (T i)) (j i : ℕ) :
    generatedBracketSpan S j i ≤ generatedBracketSpan T j i := by
  have hword (w : Word (ℕ × E)) (hw : IsGeneratorWord S w) :
      w.eval (k := ℝ) Prod.snd ∈ generatedBracketSpan T w.length (generatorWordWeight w) := by
    induction w with
    | letter a => exact generator_mem_span T hw.1 (h _ hw.2)
    | bracket a b ha hb => exact generatedBracketSpan_bracket T (ha hw.1) (hb hw.2)
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, hj, hi, rfl⟩
  exact generatedBracketSpan_antitone T hj hi (hword w hw)

private theorem bracket_entry_budget {d M k : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (hM : 1 ≤ M)
    (hb : ∀ i j r, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ r) M)
    {x y : E}
    (hx : ∀ r, RationalEntryHeightAtMost (b.repr x r) (budget d M k))
    (hy : ∀ r, RationalEntryHeightAtMost (b.repr y r) (budget d M k)) :
    ∀ r, RationalEntryHeightAtMost (b.repr ⁅x,y⁆ r) (budget d M (k + 2)) := by
  have hstep := (RationalOps.iteratedGrowth d M k d hM le_rfl).1
  have hnext := (RationalOps.iteratedGrowth d M (k + 1) d hM le_rfl).1
  have hMH := le_budget d M k hM
  have hx' (j r : Fin d) : RationalEntryHeightAtMost (b.repr ⁅x,b j⁆ r)
      (budget d M (k + 1)) := by
    have h : ⁅x,b j⁆ = ∑ i : Fin d, b.repr x i • ⁅b i,b j⁆ := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [sum_lie, smul_lie]
    rw [h]
    change RationalEntryHeightAtMost (b.coord r _) _
    simp only [map_sum, map_smul, smul_eq_mul]
    apply entryHeight_mono hstep.2.2.1
    exact entryHeight_sum_mul (hM.trans hMH) _ _ hx
      (fun i => entryHeight_mono hMH (hb i j r))
  intro r
  have h : ⁅x,y⁆ = ∑ j : Fin d, b.repr y j • ⁅x,b j⁆ := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [lie_sum, lie_smul]
  rw [h]
  change RationalEntryHeightAtMost (b.coord r _) _
  simp only [map_sum, map_smul, smul_eq_mul]
  apply entryHeight_mono hnext.2.2.1
  exact entryHeight_sum_mul ((hM.trans hMH).trans hstep.1) _ _
    (fun j => entryHeight_mono hstep.1 (hy j)) (fun j => hx' j r)

private theorem generatorWord_entry_budget {d M : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (hM : 1 ≤ M)
    (hb : ∀ i j r, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ r) M)
    (S : ℕ → Set E)
    (hS : ∀ i x, x ∈ S i → ∀ r, RationalEntryHeightAtMost (b.repr x r) M) :
    ∀ k (w : Word (ℕ × E)), IsGeneratorWord S w → w.length ≤ k →
      ∀ r, RationalEntryHeightAtMost (b.repr (w.eval (k := ℝ) Prod.snd) r) (budget d M (2*k)) := by
  intro k
  induction k with
  | zero =>
    intro w hw hk
    have hp := generatorWord_pos w
    omega
  | succ k ih =>
    intro w hw hk r
    cases w with
    | letter a => exact entryHeight_mono (le_budget d M _ hM) (hS _ _ hw.2 r)
    | bracket a b' =>
      have hp := generatorWord_pos a
      have hq := generatorWord_pos b'
      change a.length + b'.length ≤ k + 1 at hk
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Word.eval]
      exact bracket_entry_budget b hM hb (ih a hw.1 (by omega)) (ih b' hw.2 (by omega)) r

/-- If the generators have bounded rational spanning vectors, the weighted
bracket layers have bases with a fixed-depth rational height bound. -/
theorem generatedBracketSpan_rational_basis {d M t : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (hM : 1 ≤ M)
    (hb : ∀ i j r, RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ r) M)
    (S T : ℕ → Set E)
    (hTS : ∀ i, T i ⊆ S i) (hST : ∀ i, S i ⊆ Submodule.span ℝ (T i))
    (hT : ∀ i x, x ∈ T i → ∀ r, RationalEntryHeightAtMost (b.repr x r) M)
    (hzero : ∀ w, IsGeneratorWord S w → t < generatorWordWeight w → w.eval (k := ℝ) Prod.snd = 0)
    (j i : ℕ) :
    ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (generatedBracketSpan S j i)),
      ∀ k r, RationalEntryHeightAtMost (b.repr (a k : E) r) (budget d M (2*t)) := by
  classical
  let U : Set E := {z | ∃ w : Word (ℕ × E), IsGeneratorWord T w ∧ j ≤ w.length ∧
    i ≤ generatorWordWeight w ∧ generatorWordWeight w ≤ t ∧ z = w.eval (k := ℝ) Prod.snd}
  have hword (w : Word (ℕ × E)) (h : IsGeneratorWord T w) : IsGeneratorWord S w := by
    induction w with
    | letter a => exact ⟨h.1,hTS _ h.2⟩
    | bracket a b ha hb => exact ⟨ha h.1,hb h.2⟩
  have hspan : Submodule.span ℝ U = generatedBracketSpan S j i := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro z ⟨w, hw, hj, hi, _, rfl⟩
      exact Submodule.subset_span ⟨w,hword w hw,hj,hi,rfl⟩
    · refine (generatedBracketSpan_le_of_span S T hST j i).trans ?_
      apply Submodule.span_le.mpr
      rintro z ⟨w, hw, hj, hi, rfl⟩
      by_cases h : generatorWordWeight w ≤ t
      · exact Submodule.subset_span ⟨w,hw,hj,hi,h,rfl⟩
      · rw [hzero w (hword w hw) (by omega)]
        exact Submodule.zero_mem _
  let := Module.Finite.of_basis b
  obtain ⟨f,hf,hU,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ U
  let a := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (hU.trans hspan))
  refine ⟨_,a,?_⟩
  intro k r
  have he : (a k : E) = f k := by simp [a]
  rw [he]
  obtain ⟨w,hw,hlen,hi,hwt,heq⟩ := hf k
  rw [heq]
  exact generatorWord_entry_budget b hM hb T hT t w hw ((generatorWord_length_le T hw).trans hwt) r

end RationalSpans
section KernelBasis

open GridsSpec

open private span_has_basis_height le_budget layer_antitone
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private entryHeight_mono basis_entry_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- The first-coordinate-only kernel directions are rational in the original
integral coordinates, with a bound uniform in their weight. -/
theorem coefficientKernel_ambient_rational (t : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ)
      (X : FilteredNilmanifold N t) (B : AdaptedIntegralBasis X d),
      1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ i,
        let F := X.toFilteredLieGroup
        let S := lieLayerSpace F (i + 1) ⊔ weightBracketSpace F i
        S ≤ lieLayerSpace F i ∧
        S = (coefficientKernel F i).map (lieLayerSpace F i).subtype ∧
        ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ S),
          ∀ j k, RationalEntryHeightAtMost (B.basis.repr (a j : N.Algebra) k) (budget d M C) := by
  obtain ⟨C, hC⟩ := InvRankAlgebra.rationalBracketSpaces.{u,v} t
  refine ⟨C,?_⟩
  intro N d M X B hM hB i
  let F := X.toFilteredLieGroup
  let S := lieLayerSpace F (i + 1) ⊔ weightBracketSpace F i
  have hS : S ≤ lieLayerSpace F i :=
    sup_le (layer_antitone F (by omega))
      ((twoBracketSpace F i).trans (bracketSpace_le_layer F 2 i))
  refine ⟨hS,?_,?_⟩
  · ext x
    constructor
    · intro hx
      refine ⟨⟨x,hS hx⟩,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  obtain ⟨j,_,hj⟩ := B.adapted_tail (i + 1)
  have h₁ : lieLayerSpace F (i + 1) = basisTail (fun k => B.basis k) j :=
    SetLike.coe_injective ((InvRankAlgebra.layer N t F (i + 1)).trans hj)
  obtain ⟨e,a,ha⟩ := (hC N d M X B hM hB).2 i
  let R₁ := B.basis '' {k : Fin d | j ≤ k.val}
  let R₂ := Set.range (fun k => (a k : N.Algebra))
  have h₂ : Submodule.span ℝ R₂ = weightBracketSpace F i := by
    let U := weightBracketSpace F i
    change Submodule.span ℝ (Set.range (U.subtype ∘ a)) = U
    rw [Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_top, U.range_subtype]
  have hspan : Submodule.span ℝ (R₁ ∪ R₂) = S := by
    rw [Submodule.span_union, h₂]
    change basisTail (fun k => B.basis k) j ⊔ weightBracketSpace F i =
      lieLayerSpace F (i + 1) ⊔ weightBracketSpace F i
    rw [h₁]
  have hR (x : N.Algebra) (hx : x ∈ R₁ ∪ R₂) (k : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr x k) (budget d M C) := by
    rcases hx with ⟨j,hj,rfl⟩ | ⟨j,rfl⟩
    · exact entryHeight_mono (hM.trans (le_budget d M C hM)) (basis_entry_height B.basis j k)
    · exact ha j k
  change ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ S),
    ∀ j k, RationalEntryHeightAtMost (B.basis.repr (a j : N.Algebra) k) (budget d M C)
  rw [← hspan]
  exact span_has_basis_height B.basis _ hR

end KernelBasis


section WordSlots

variable {ι κ : Type*}

private def mapWord (f : ι → κ) : Word ι → Word κ
  | .letter i => .letter (f i)
  | .bracket a b => .bracket (mapWord f a) (mapWord f b)

private theorem slots_mapWord {m n : ℕ} (f : Fin m → Fin n) (w : Word (Fin m)) :
    slots (mapWord f w) = (slots w).map f := by
  induction w with
  | letter a => rfl
  | bracket a b ha hb => simp [mapWord, slots, ha, hb]

private theorem eval_mapWord {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    (f : ι → κ) (x : κ → E) (w : Word ι) :
    (mapWord f w).eval (k := ℝ) x = w.eval (k := ℝ) (x ∘ f) := by
  induction w with
  | letter a => rfl
  | bracket a b ha hb => simp [mapWord, Word.eval, ha, hb]

/-- Number each leaf separately, even when the original label occurs repeatedly. -/
private def numberLeaves (w : Word ι) : Word (Fin w.length) :=
  match w with
  | .letter _ => .letter (0 : Fin 1)
  | .bracket a b => .bracket (mapWord (Fin.castAdd b.length) (numberLeaves a))
      (mapWord (Fin.natAdd a.length) (numberLeaves b))

private def leafLabels (w : Word ι) : Fin w.length → ι :=
  match w with
  | .letter a => fun _ => a
  | .bracket a b => Fin.append (leafLabels a) (leafLabels b)

private theorem numberLeaves_slots (w : Word ι) : slots (numberLeaves w) = List.finRange w.length := by
  induction w with
  | letter a => rfl
  | bracket a b ha hb =>
    simp only [numberLeaves, slots, slots_mapWord, ha, hb, Word.length]
    simp only [← List.ofFn_eq_map]
    rw [← List.ofFn_id (a.length + b.length), List.ofFn_add]
    rfl

private theorem eval_numberLeaves {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    (x : ι → E) (w : Word ι) :
    (numberLeaves w).eval (k := ℝ) (x ∘ leafLabels w) = w.eval (k := ℝ) x := by
  induction w with
  | letter a => rfl
  | bracket a b ha hb =>
    let y : Fin (a.length + b.length) → E := x ∘ Fin.append (leafLabels a) (leafLabels b)
    change ⁅(mapWord (Fin.castAdd b.length) (numberLeaves a)).eval (k := ℝ) y,
      (mapWord (Fin.natAdd a.length) (numberLeaves b)).eval (k := ℝ) y⁆ = _
    rw [eval_mapWord, eval_mapWord]
    simp only [y, Function.comp_def, Fin.append_left, Fin.append_right] at *
    rw [ha, hb]
    rfl

private theorem generatorWordWeight_eq_sum {E : Type*}
    (w : Word (ℕ × E)) : generatorWordWeight w = ∑ j, (leafLabels w j).1 := by
  induction w with
  | letter a =>
    change a.1 = ∑ _ : Fin 1, a.1
    simp
  | bracket a b ha hb =>
    change generatorWordWeight a + generatorWordWeight b =
      ∑ j : Fin (a.length + b.length), (Fin.append (leafLabels a) (leafLabels b) j).1
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← ha, ← hb]

private theorem generatorWord_leaf {E : Type*} (S : ℕ → Set E)
    (w : Word (ℕ × E)) (hw : IsGeneratorWord S w) (j : Fin w.length) :
    0 < (leafLabels w j).1 ∧ (leafLabels w j).2 ∈ S (leafLabels w j).1 := by
  induction w with
  | letter a => exact hw
  | bracket a b ha hb =>
    change Fin (a.length + b.length) at j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [leafLabels] using ha hw.1 i
    · intro i
      simpa [leafLabels] using hb hw.2 i

end WordSlots
section PairedWords

open private word_eval_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPetal

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvPolySpec

open private tag_injective evaluate_apply mem_supported degree_add tag_degree_pos
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

variable {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
variable (G : GridModel b q (squareZeroSupport : Set _))

private theorem grid_homogeneous_eq_zero (α : Fin 2 → ℕ) (x : G.group.Algebra)
    (hs : gridModelCoordinates G x ∈ supported D {α})
    (hx : evaluate D (gridModelCoordinates G x) = 0) : x = 0 := by
  classical
  apply G.coordinates.symm.injective
  rw [map_zero]
  apply Subtype.ext
  funext a
  by_cases h : index a = α
  · rw [evaluate_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at hx
    · exact Subtype.ext hx
    · intro c _ hc
      have hne : index c ≠ α := fun he => hc (tag_injective (he.trans h.symm))
      exact congrArg Subtype.val (mem_supported.mp hs c hne)
  · exact mem_supported.mp hs a h

private theorem totalDegree_wordTag (α : Fin l → Fin 2 → ℕ) (b : Word (Fin l)) :
    totalDegree (wordTag α b) = ((slots b).map (fun i => totalDegree (α i))).sum := by
  induction b with
  | letter i => simp [wordTag, slots]
  | bracket a b ha hb => simp [wordTag, degree_add, slots, List.sum_append, ha, hb]

private theorem pairedGridWord_degree (w : Fin l → ℕ) (hw : ∀ j, 0 < w j)
    (B : Word (Fin l)) (hB : (slots B).Perm (List.finRange l))
    (kind : Fin l → GeneratorKind) :
    totalDegree (wordTag (fun j => generatorTag (w j) (kind j)) B) = ∑ j, w j := by
  rw [totalDegree_wordTag, (hB.map _).sum_eq, ← Fin.sum_univ_def]
  exact Finset.sum_congr rfl (fun j _ => generatorTag_degree (hw j) (kind j))

private theorem rank_zero_of_lt {F : FilteredLieGroup N t} (hr : RankAtMost F l)
    {n : ℕ} (hn : l < n) : lastBracketSpace F n = ⊥ := by
  have hle : l + 1 ≤ n := hn
  induction n, hle using Nat.le_induction with
  | base => exact hr
  | succ n hn ih =>
    apply le_bot_iff.mp
    rw [← ih (by omega)]
    exact ((InvRankAlgebra.lastSpaces N t F).2.2 n (by omega)).1

/-- On a word of the paired weighted generators, the tagged projection is zero
if the weight exceeds the filtration bound or the weight is top and the word
is longer than the last rank. -/
theorem pairedGridWord_zero_of_high_weight_or_length {F : FilteredLieGroup N t}
    (hD : UsesOriginalLayers F D) (hr : RankAtMost F l)
    {n : ℕ} (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (hle : ∀ j, w j ≤ t)
    (B : Word (Fin n)) (hB : (slots B).Perm (List.finRange n))
    (x : ∀ j, lieLayerSpace F (w j)) (kind : Fin n → GeneratorKind)
    (ht : t < ∑ j, w j ∨ ((∑ j, w j) = t ∧ l < n)) :
    B.eval (k := ℝ) (fun j => pairedGridGenerator G hD (hw j) (kind j) (x j)) = 0 := by
  classical
  let y j := pairedGridGenerator G hD (hw j) (kind j) (x j)
  let α j := generatorTag (w j) (kind j)
  have hy (j) : gridModelCoordinates G (y j) ∈ supported D {α j} :=
    pairedGridGenerator_support G hD (hw j) (kind j) (x j)
  have hs := grid_word_support G α y B hy
  rcases ht with ht | ⟨ht, hlong⟩
  · have hd : t < totalDegree (wordTag α B) :=
      (pairedGridWord_degree w hw B hB kind).symm ▸ ht
    have hz : gridModelCoordinates G (B.eval (k := ℝ) y) = 0 := by
      funext a
      apply mem_supported.mp hs a
      intro ha
      have ha' : index a = wordTag α B := ha
      have ha'' : totalDegree (index a) ≤ t := (totalDegreeSet 2 t).totalDegree_le _ a.property.1
      rw [ha'] at ha''
      omega
    apply grid_homogeneous_eq_zero G (wordTag α B) _ hs
    rw [hz, map_zero]
  · apply grid_homogeneous_eq_zero G (wordTag α B) _ hs
    rw [evaluate_grid_word G α y B hy]
    split_ifs
    · simp only [y, pairedGridGenerator_evaluate G hD _ (hle _)]
      by_cases hz : ∃ j, kind j = .petal ∨ kind j = .kernel
      · obtain ⟨j, hj⟩ := hz
        exact word_eval_zero (G := N) _ B (hB.mem_iff.mpr (List.mem_finRange j)) (ite_eq_left hj)
      · simp only [show ∀ j, ¬ (kind j = .petal ∨ kind j = .kernel) from fun j hj => hz ⟨j,hj⟩,
          ite_false]
        have h := word_mem_bracketSpace_of_perm F (fun _ => 1) w
          (fun j => (x j : N.Algebra)) B hB (fun j => oneBracketSpace F (hw j) (x j).property)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one, ht] at h
        change B.eval (k := ℝ) (fun j => (x j : N.Algebra)) ∈ lastBracketSpace F n at h
        rwa [rank_zero_of_lt hr hlong, Submodule.mem_bot] at h
    · rfl

end PairedWords
section PairedAlgebra

open private mem_supported tag_degree_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvPolySpec

variable {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
variable (G : GridModel b q (squareZeroSupport : Set _))
variable {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
variable (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
variable (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))

private theorem eval_pair {E₁ E₂ : Type*} [LieRing E₁] [LieAlgebra ℝ E₁]
    [LieRing E₂] [LieAlgebra ℝ E₂] {ι : Type*}
    (x : ι → E₁) (y : ι → E₂) (B : Word ι) :
    B.eval (k := ℝ) (fun i => (x i,y i)) =
      (B.eval (k := ℝ) x, B.eval (k := ℝ) y) := by
  induction B with
  | letter i => rfl
  | bracket a b ha hb => rw [Word.eval, ha, hb]; rfl

private theorem paired_word_data
    (w : Word (ℕ × (N.Algebra × G.group.Algebra)))
    (hw : IsGeneratorWord (pairedGenerators G hD s W L P) w) :
    let i := fun j : Fin w.length => (leafLabels w j).1
    ∃ (hp : ∀ j, 0 < i j) (_hbound : ∀ j, i j ≤ t)
      (kind : Fin w.length → GeneratorKind) (x : ∀ j, lieLayerSpace F (i j)),
      (∀ j, coefficientProjection F (i j) (x j) ∈ GeneratorSpace F W L P (i j) (kind j)) ∧
      w.eval (k := ℝ) Prod.snd =
        ((numberLeaves w).eval (k := ℝ) (fun j => (x j : N.Algebra)),
          (numberLeaves w).eval (k := ℝ) (fun j => pairedGridGenerator G hD (hp j) (kind j) (x j))) := by
  dsimp
  have h (j : Fin w.length) := (generatorWord_leaf _ w hw j).2
  choose hp hbound kind x hx hsec he using h
  refine ⟨hp,hbound,kind,x,hx,?_⟩
  rw [← eval_numberLeaves Prod.snd w, show Prod.snd ∘ leafLabels w =
    (fun j => ((x j : N.Algebra), pairedGridGenerator G hD (hp j) (kind j) (x j))) from funext he]
  exact eval_pair _ _ _

theorem pairedWord_zero
    (hr : RankAtMost F l)
    (w : Word (ℕ × (N.Algebra × G.group.Algebra)))
    (hw : IsGeneratorWord (pairedGenerators G hD s W L P) w)
    (ht : t < generatorWordWeight w ∨ (generatorWordWeight w = t ∧ l < w.length)) :
    w.eval (k := ℝ) Prod.snd = 0 := by
  let i (j : Fin w.length) := (leafLabels w j).1
  let B := numberLeaves w
  have hB : (slots B).Perm (List.finRange w.length) := by simp [B, numberLeaves_slots]
  have hsum : (∑ j, i j) = generatorWordWeight w := (generatorWordWeight_eq_sum w).symm
  obtain ⟨hp,hbound,kind,x,hx,he⟩ := paired_word_data G hD s W L P w hw
  change _ = (B.eval (k := ℝ) (fun j => (x j : N.Algebra)), _) at he
  rw [he]
  have hb := word_mem_bracketSpace_of_perm F (fun _ => 1) i
    (fun j => (x j : N.Algebra)) B hB (fun j => oneBracketSpace F (hp j) (x j).property)
  have hb' : B.eval (k := ℝ) (fun j => (x j : N.Algebra)) ∈
      bracketSpace F w.length (generatorWordWeight w) := by simpa [hsum] using hb
  refine Prod.ext ?_ ?_
  · rcases ht with ht | ⟨ht,hln⟩
    · have h := bracketSpace_le_layer F _ _ hb'
      rwa [layer_trivial F ht, Submodule.mem_bot] at h
    · rw [ht] at hb'
      change B.eval (k := ℝ) (fun j => (x j : N.Algebra)) ∈ lastBracketSpace F w.length at hb'
      rwa [rank_zero_of_lt hr hln, Submodule.mem_bot] at hb'
  · apply pairedGridWord_zero_of_high_weight_or_length G hD hr i hp hbound B hB x kind
    rwa [hsum]

/-- The generated algebra has the required weighted rank bound. -/
theorem pairedSpan_rank (hr : RankAtMost F l) :
    generatedBracketSpan (pairedGenerators G hD s W L P) (l + 1) t = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro z ⟨w, hw, hn, ht, rfl⟩
  change w.eval (k := ℝ) Prod.snd = 0
  exact pairedWord_zero G hD s W L P hr w hw (by omega)

theorem pairedLayer_trivial (hr : RankAtMost F l) {j : ℕ} (hj : t < j) :
    generatedLayer (pairedGenerators G hD s W L P) j = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro z ⟨w, hw, hn, ht, rfl⟩
  change w.eval (k := ℝ) Prod.snd = 0
  exact pairedWord_zero G hD s W L P hr w hw (.inl (hj.trans_le ht))

private theorem paired_word_frequency_of_length
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) (ηplus : N.Algebra →ₗ[ℝ] ℝ)
    (hl : 0 < l) (hr : RankAtMost F l)
    (hext : ∀ z : lastBracketSpace F l, ηplus (z : N.Algebra) = η z)
    (hLW : ∀ i, L i ≤ W i) (hPW : ∀ i, P i ≤ W i)
    (hpetal : PetalCondition F η W L P)
    {n : ℕ} (hn : n = l) (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (ht : ∑ j, w j = t)
    (B : Word (Fin n)) (hB : (slots B).Perm (List.finRange n))
    (x : ∀ j, lieLayerSpace F (w j)) (kind : Fin n → GeneratorKind)
    (hx : ∀ j, coefficientProjection F (w j) (x j) ∈ GeneratorSpace F W L P (w j) (kind j)) :
    ((B.eval (k := ℝ) (fun j => (x j : N.Algebra)),
      B.eval (k := ℝ) (fun j => pairedGridGenerator G hD (hw j) (kind j) (x j))) :
      N.Algebra × G.group.Algebra) ∈ (pairedFrequency G ηplus).ker := by
  subst n
  have hb := word_mem_bracketSpace_of_perm F (fun _ => 1) w
    (fun j => (x j : N.Algebra)) B hB (fun j => oneBracketSpace F (hw j) (x j).property)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, ht] at hb
  change B.eval (k := ℝ) (fun j => (x j : N.Algebra)) ∈ lastBracketSpace F l at hb
  change ηplus (B.eval (k := ℝ) (fun j => (x j : N.Algebra))) -
    ηplus (evaluate D (gridModelCoordinates G (B.eval (k := ℝ)
      (fun j => pairedGridGenerator G hD (hw j) (kind j) (x j))))) = 0
  rw [sub_eq_zero, hext ⟨_,hb⟩]
  exact pairedGenerator_frequency G hD η ηplus W L P hl hr hext hLW hPW hpetal
    w hw ht B hB x kind hx hb

/-- Cancellation holds on the whole top bracket span of the weighted paired
algebra. The span permits all bracketings of every total weight at least t. -/
theorem pairedSpan_frequency
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) (ηplus : N.Algebra →ₗ[ℝ] ℝ)
    (hl : 0 < l) (hr : RankAtMost F l)
    (hext : ∀ z : lastBracketSpace F l, ηplus (z : N.Algebra) = η z)
    (hLW : ∀ i, L i ≤ W i) (hPW : ∀ i, P i ≤ W i)
    (hpetal : PetalCondition F η W L P) :
    generatedBracketSpan (pairedGenerators G hD s W L P) l t ≤ (pairedFrequency G ηplus).ker := by
  classical
  apply Submodule.span_le.mpr
  rintro z ⟨w, hw, hn, ht, rfl⟩
  by_cases htop : generatorWordWeight w = t ∧ w.length = l
  · obtain ⟨hp,hbound,kind,x,hx,he⟩ := paired_word_data G hD s W L P w hw
    obtain ⟨hwt,hlen⟩ := htop
    rw [he]
    let i (j : Fin w.length) := (leafLabels w j).1
    let B := numberLeaves w
    have hB : (slots B).Perm (List.finRange w.length) := by simp [B, numberLeaves_slots]
    have hsum : (∑ j, i j) = t := (generatorWordWeight_eq_sum w).symm.trans hwt
    exact paired_word_frequency_of_length G hD W L P η ηplus hl hr hext hLW hPW hpetal hlen
      i hp hsum B hB x kind hx
  · rw [pairedWord_zero G hD s W L P hr w hw (by omega)]
    exact Submodule.zero_mem _


/-- The original and tagged projections of the top bracket span lie in
the two spaces on which the frequencies were specified. -/
theorem pairedSpan_top_projections (hr : RankAtMost F l) :
    generatedBracketSpan (pairedGenerators G hD s W L P) l t ≤
      (lastBracketSpace F l).prod (lieLayerSpace G.space.toFilteredLieGroup t) := by
  classical
  apply Submodule.span_le.mpr
  rintro z ⟨w, hw, hn, ht, rfl⟩
  by_cases htop : generatorWordWeight w = t ∧ w.length = l
  · obtain ⟨hp,hbound,kind,x,hx,he⟩ := paired_word_data G hD s W L P w hw
    obtain ⟨hwt,hlen⟩ := htop
    rw [he]
    let i (j : Fin w.length) := (leafLabels w j).1
    let B := numberLeaves w
    have hB : (slots B).Perm (List.finRange w.length) := by simp [B, numberLeaves_slots]
    have hsum : (∑ j, i j) = t := (generatorWordWeight_eq_sum w).symm.trans hwt
    constructor
    · have h := word_mem_bracketSpace_of_perm F (fun _ => 1) i
        (fun j => (x j : N.Algebra)) B hB (fun j => oneBracketSpace F (hp j) (x j).property)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, hsum, hlen] at h
      exact h
    · let y j := pairedGridGenerator G hD (hp j) (kind j) (x j)
      let z := B.eval (k := ℝ) y
      let z' := G.coordinates.symm z
      have he : G.coordinates z' = z := G.coordinates.apply_symm_apply _
      change z ∈ lieLayerSpace G.space.toFilteredLieGroup t
      rw [← SetLike.mem_coe, InvRankAlgebra.layer, ← he]
      apply (G.ordinary_coordinates t z').mpr
      let α j := generatorTag (i j) (kind j)
      have hs := grid_word_support G α y B
        (fun j => pairedGridGenerator_support G hD (hp j) (kind j) (x j))
      apply mem_supported.mpr
      intro a ha
      apply mem_supported.mp hs a
      intro heq
      apply ha
      change max 1 t ≤ totalDegree (index a)
      rw [show index a = wordTag α B from heq, pairedGridWord_degree i hp B hB kind, hsum]
      have hh := tag_degree_pos a
      change 1 ≤ totalDegree (index a) at hh
      rw [show index a = wordTag α B from heq, pairedGridWord_degree i hp B hB kind, hsum] at hh
      exact max_le hh le_rfl
  · rw [pairedWord_zero G hD s W L P hr w hw (by omega)]
    exact Submodule.zero_mem _

end PairedAlgebra
section RealizedAlgebra

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvRankAlgebraSpec

private theorem map_lastBracketSpace_le_generated {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    {J : NilpotentLieGroup.{a,b}} (Y : FilteredLieGroup J t) (φ : J.Algebra →ₗ⁅ℝ⁆ E)
    (S : ℕ → Set E)
    (hφ : ∀ i, 0 < i → ∀ z ∈ lieLayerSpace Y i, φ z ∈ generatedBracketSpan S 1 i) :
    (lastBracketSpace Y l).map φ.toLinearMap ≤ generatedBracketSpan S l t := by
  have hword (w : WeightedWord J) (hw : w.Admissible Y) :
      φ (w.eval (k := ℝ) Prod.snd) ∈ generatedBracketSpan S w.length w.weight := by
    induction w with
    | letter a => exact hφ a.1 hw.1 a.2 hw.2
    | bracket a b ha hb =>
      rw [Word.eval, LieHom.map_lie]
      exact generatedBracketSpan_bracket S (ha hw.1) (hb hw.2)
  rw [Submodule.map_le_iff_le_comap, ← InvRankAlgebra.allBracketings J t Y l]
  apply Submodule.span_le.mpr
  rintro z ⟨w,hw,hlen,hwt,rfl⟩
  change φ (w.eval (k := ℝ) Prod.snd) ∈ generatedBracketSpan S l t
  simpa only [hlen,hwt] using hword w hw

variable {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
variable (G : GridModel b q (squareZeroSupport : Set _))
variable {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)
variable (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
variable (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))

/-- Any faithful realization of the generated weighted filtration has the
same rank bound and inherits annihilation by the signed frequency. -/
theorem realized_rank_and_frequency
    {J : NilpotentLieGroup.{a,b}} (Y : FilteredLieGroup J t)
    (φ : J.Algebra →ₗ⁅ℝ⁆ (N.Algebra × G.group.Algebra))
    (hι : Function.Injective φ)
    (hφ : ∀ i, 0 < i → ∀ z ∈ lieLayerSpace Y i,
      φ z ∈ generatedBracketSpan (pairedGenerators G hD s W L P) 1 i)
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) (ηplus : N.Algebra →ₗ[ℝ] ℝ)
    (hl : 0 < l) (hr : RankAtMost F l)
    (hext : ∀ z : lastBracketSpace F l, ηplus (z : N.Algebra) = η z)
    (hLW : ∀ i, L i ≤ W i) (hPW : ∀ i, P i ≤ W i) (hpetal : PetalCondition F η W L P) :
    RankAtMost Y l ∧ ∀ z ∈ lastBracketSpace Y l, pairedFrequency G ηplus (φ z) = 0 := by
  constructor
  · apply le_bot_iff.mp
    intro z hz
    have h := map_lastBracketSpace_le_generated Y φ _ hφ
      (Submodule.mem_map_of_mem hz : φ z ∈ (lastBracketSpace Y (l + 1)).map φ.toLinearMap)
    rw [pairedSpan_rank G hD s W L P hr, Submodule.mem_bot] at h
    rw [Submodule.mem_bot]
    exact hι (h.trans φ.map_zero.symm)
  · intro z hz
    exact pairedSpan_frequency G hD s W L P η ηplus hl hr hext hLW hPW hpetal
      (map_lastBracketSpace_le_generated Y φ _ hφ
        (Submodule.mem_map_of_mem hz : φ z ∈ (lastBracketSpace Y l).map φ.toLinearMap))

end RealizedAlgebra

/-- The spaces extracted from the signed four-copy identity satisfy the
vanishing hypothesis of the tagged model. -/
theorem petalCondition_of_signedNull {N : NilpotentLieGroup.{u,v}} {t l : ℕ}
    (F : FilteredLieGroup N t) (η : lastBracketSpace F l →ₗ[ℝ] ℝ)
    (J : ∀ i, Submodule ℝ (Fin 4 → CoefficientSpace F i))
    (L : ∀ i, Submodule ℝ (CoefficientSpace F i))
    (hl : 0 < l) (hr : RankAtMost F l) (hη : SignedNull F J η)
    (hL : ∀ i, L i ≤ doubleSpace (J i)) :
    PetalCondition F η (fun i => firstImage (J i)) L (fun i => petalSpace (J i)) := by
  intro w hw ht B hB x hx hpetal hm
  obtain ⟨_, hev⟩ := InvPetal.vanishing N t l F hl hr J η hη w hw ht B hB x hx
    (hpetal.imp id fun ⟨j,k,hjk,hj,hk⟩ => ⟨j,k,hjk,hL _ hj,hL _ hk⟩)
  exact hev



section ModelCoefficients

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvPolySpec

open private mem_supported tag_degree_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

variable {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
variable (G : GridModel b q (squareZeroSupport : Set _))
variable {F : FilteredLieGroup N t} (hD : UsesOriginalLayers F D)

private theorem pairedGridGenerator_mem_layer {i : ℕ} (hi : 0 < i)
    (kind : GeneratorKind) (x : lieLayerSpace F i) :
    pairedGridGenerator G hD hi kind x ∈ lieLayerSpace G.space.toFilteredLieGroup i := by
  rw [← SetLike.mem_coe, InvRankAlgebra.layer]
  let z := G.coordinates.symm (pairedGridGenerator G hD hi kind x)
  have he : G.coordinates z = pairedGridGenerator G hD hi kind x :=
    G.coordinates.apply_symm_apply _
  rw [← he]
  apply (G.ordinary_coordinates i z).mpr
  have hz := pairedGridGenerator_support G hD hi kind x
  apply mem_supported.mpr
  intro a ha
  apply mem_supported.mp hz a
  intro he
  apply ha
  change max 1 i ≤ totalDegree (index a)
  rw [show index a = generatorTag i kind from he, generatorTag_degree hi]
  exact max_le (by omega) le_rfl

private theorem tag_eq_generatorTag (a : Tag (totalDegreeSet 2 t))
    (ha : index a ∈ squareZeroSupport) :
    index a = generatorTag (tagDegree a) (if index a 1 = 0 then .constant else .tagged) := by
  have hle : index a 1 ≤ 1 := ha
  have hval : (tagDegree a).val = index a 0 + index a 1 := by
    change totalDegree (index a) = _
    rw [totalDegree, Fin.sum_univ_two]
  by_cases hz : index a 1 = 0
  · ext j
    fin_cases j <;> simp [generatorTag, hz, hval]
  · have ho : index a 1 = 1 := by omega
    ext j
    fin_cases j <;> simp [generatorTag, ho, hval]

private theorem gridCoordinates_sumGenerators
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (c d : ∀ i : Fin (t + 1), CoefficientSpace F i)
    (n : ℝ) (a : Tag (totalDegreeSet 2 t)) (ha : index a ∈ squareZeroSupport) :
    let v (i : Fin (t + 1)) := if hi : 0 < i.val then
      pairedGridGenerator G hD hi .constant (s i (c i)) +
        pairedGridGenerator G hD hi .tagged (s i (d i)) else 0
    ((gridModelCoordinates G (∑ i : Fin (t + 1), n ^ i.val • v i)) a : N.Algebra) =
      n ^ (tagDegree a).val •
        (if index a 1 = 0 then (s (tagDegree a) (c (tagDegree a)) : N.Algebra)
         else (s (tagDegree a) (d (tagDegree a)) : N.Algebra)) := by
  classical
  dsimp only
  let pr : Model D →ₗ[ℝ] D.layer (index a) := LinearMap.proj a
  let eval : G.group.Algebra →ₗ[ℝ] N.Algebra :=
    (D.layer (index a)).subtype.comp (pr.comp (gridCoordinateMap G))
  change eval (∑ i, _) = _
  simp only [map_sum, map_smul]
  have eval_zero (i : Fin (t + 1)) (hi : 0 < i.val) (k : GeneratorKind)
      (hk : index a ≠ generatorTag i k) (z : lieLayerSpace F i) :
      eval (pairedGridGenerator G hD hi k z) = 0 :=
    congrArg Subtype.val (mem_supported.mp (pairedGridGenerator_support G hD hi k z) a hk)
  have eval_eq (i : Fin (t + 1)) (hi : 0 < i.val) (k : GeneratorKind)
      (hk : index a = generatorTag i k) (hk' : ¬ (k = .petal ∨ k = .kernel)) (z : lieLayerSpace F i) :
      eval (pairedGridGenerator G hD hi k z) = (z : N.Algebra) := by
    unfold pairedGridGenerator
    rw [ite_eq_right hk']
    change (((G.coordinates.symm (G.coordinates (tagVector hD hi k z)) :
      Model D) a) : N.Algebra) = _
    rw [LinearEquiv.symm_apply_apply]
    simp [tagVector,hk]
  rw [Finset.sum_eq_single (tagDegree a)]
  · have hp : 0 < (tagDegree a).val := tag_degree_pos a
    simp only [dite_eq_left hp, map_add]
    by_cases hz : index a 1 = 0
    · have he := tag_eq_generatorTag a ha
      rw [ite_eq_left hz] at he
      have hne : index a ≠ generatorTag (tagDegree a) .tagged := by
        intro h
        have h' := congrFun h 1
        simp [generatorTag,hz] at h'
      rw [ite_eq_left hz, eval_eq _ hp .constant he (by decide),
        eval_zero _ hp .tagged hne, add_zero]
    · have he := tag_eq_generatorTag a ha
      rw [ite_eq_right hz] at he
      have hne : index a ≠ generatorTag (tagDegree a) .constant := by
        intro h
        exact hz (by simpa [generatorTag] using congrFun h 1)
      rw [ite_eq_right hz, eval_eq _ hp .tagged he (by decide),
        eval_zero _ hp .constant hne, zero_add]
  · intro i _ hi
    split_ifs with hp
    · have hne (k : GeneratorKind) : index a ≠ generatorTag i k := by
        intro h
        apply hi
        apply Fin.ext
        exact (generatorTag_degree hp k).symm.trans (congrArg totalDegree h).symm
      rw [map_add, eval_zero _ hp .constant (hne _), eval_zero _ hp .tagged (hne _), add_zero, smul_zero]
    · rw [map_zero, smul_zero]
  · simp

/-- The actual adapted model in (S.1) has the coefficients obtained by
adding the untagged and tagged lifts. -/
theorem grid_model_coefficients
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (c d : ∀ i : Fin (t + 1), CoefficientSpace F i)
    (v : G.space.AdaptedPolynomial)
    (h : ∀ (n : ℝ) (a : Tag (totalDegreeSet 2 t)), index a ∈ squareZeroSupport →
      ((gridModelCoordinates G (∑ i : Fin (t + 1), n ^ i.val • v.coefficient i)) a : N.Algebra) =
        n ^ (tagDegree a).val •
          (if index a 1 = 0 then (s (tagDegree a) (c (tagDegree a)) : N.Algebra)
           else (s (tagDegree a) (d (tagDegree a)) : N.Algebra))) :
    ∀ (i : Fin (t + 1)) (hi : 0 < i.val),
      v.coefficient i = pairedGridGenerator G hD hi .constant (s i (c i)) +
        pairedGridGenerator G hD hi .tagged (s i (d i)) := by
  classical
  let coeff (i : Fin (t + 1)) := if hi : 0 < i.val then
    pairedGridGenerator G hD hi .constant (s i (c i)) +
      pairedGridGenerator G hD hi .tagged (s i (d i)) else 0
  let w : G.space.AdaptedPolynomial := ⟨coeff, fun i => by
    rw [← InvRankAlgebra.layer]
    dsimp only [coeff]
    split_ifs with hi
    · exact Submodule.add_mem _ (pairedGridGenerator_mem_layer G hD hi _ _)
        (pairedGridGenerator_mem_layer G hD hi _ _)
    · exact Submodule.zero_mem _⟩
  have hw : w = v := by
    apply InvRankAlgebra.adaptedPolynomial_eval_injective G.space.toFilteredLieGroup
    funext n
    change G.group.exp (∑ i : Fin (t + 1), (n : ℝ) ^ i.val • coeff i) =
      G.group.exp (∑ i : Fin (t + 1), n ^ i.val • v.coefficient i)
    congr 1
    apply G.coordinates.symm.injective
    apply Subtype.ext
    funext a
    apply Subtype.ext
    by_cases ha : index a ∈ squareZeroSupport
    · exact (gridCoordinates_sumGenerators G hD s c d n a ha).trans (h n a ha).symm
    · rw [mem_supported.mp (G.coordinates.symm _).property a ha,
        mem_supported.mp (G.coordinates.symm _).property a ha]
  intro i hi
  have he := congrArg (fun p : G.space.AdaptedPolynomial => p.coefficient i) hw.symm
  change v.coefficient i = coeff i at he
  simpa only [coeff, dite_eq_left hi] using he


/-- Exact coefficient matching places the paired trajectory in the weighted
generator filtration. The residual first-coordinate input lies in ker π. -/
theorem paired_coeff_mem {i : Fin (t + 1)} (hi : 0 < i.val)
    (s : ∀ j : Fin (t + 1), CoefficientSpace F j →ₗ[ℝ] lieLayerSpace F j)
    (hs : ∀ j, Function.RightInverse (s j) (coefficientProjection F j))
    (W L P : ∀ j, Submodule ℝ (CoefficientSpace F j))
    (c d p : CoefficientSpace F i) (hc : c ∈ W i) (hd : d ∈ L i) (hp : p ∈ P i)
    (x : lieLayerSpace F i) (hx : coefficientProjection F i x = c + d + p) :
    ((x : N.Algebra),
      pairedGridGenerator G hD hi .constant (s i c) +
        pairedGridGenerator G hD hi .tagged (s i d)) ∈
      generatedBracketSpan (pairedGenerators G hD s W L P) 1 i := by
  let a := s i c
  let b := s i d
  let z := s i p
  let k := x - (a + b + z)
  have ha : coefficientProjection F i a = c := hs i c
  have hb : coefficientProjection F i b = d := hs i d
  have hz : coefficientProjection F i z = p := hs i p
  have hk : coefficientProjection F i k = 0 := by
    simp only [k, map_sub, map_add, ha, hb, hz, hx, sub_self]
  let S := pairedGenerators G hD s W L P
  have mem (kind : GeneratorKind) (y : lieLayerSpace F i)
      (hy : coefficientProjection F i y ∈ GeneratorSpace F W L P i kind)
      (hsy : kind = .kernel ∨ y = s i (coefficientProjection F i y)) :
      ((y : N.Algebra), pairedGridGenerator G hD hi kind y) ∈ generatedBracketSpan S 1 i := by
    apply generator_mem_span S hi
    apply Submodule.subset_span
    have hle : i.val ≤ t := Nat.le_of_lt_succ i.isLt
    have hi' : (⟨i.val,Nat.lt_succ_of_le hle⟩ : Fin (t + 1)) = i := rfl
    refine ⟨hi, hle, kind, y, hy, ?_, rfl⟩
    simpa only [hi'] using hsy
  have h₁ := mem .constant a (by simpa only [GeneratorSpace, ha] using hc)
    (Or.inr (by rw [ha]))
  have h₂ := mem .tagged b (by simpa only [GeneratorSpace, hb] using hd)
    (Or.inr (by rw [hb]))
  have h₃ := mem .petal z (by simpa only [GeneratorSpace, hz] using hp)
    (Or.inr (by rw [hz]))
  have h₄ := mem .kernel k (by simp [GeneratorSpace, hk]) (Or.inl rfl)
  convert Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h₁ h₂) h₃) h₄ using 1
  apply Prod.ext
  · change (x : N.Algebra) = (a : N.Algebra) + b + z + k
    simp only [k, Submodule.coe_sub, Submodule.coe_add]
    abel
  · change _ = _ + pairedGridGenerator G hD hi .petal z +
      pairedGridGenerator G hD hi .kernel k
    simp only [pairedGridGenerator, or_true, true_or, ite_true, add_zero]
    rfl


/-- The fractional-part trajectory in the fixed grid and the original
trajectory have paired coefficients in the generated weight layers. -/
theorem paired_model_coefficients_mem
    (s : ∀ i : Fin (t + 1), CoefficientSpace F i →ₗ[ℝ] lieLayerSpace F i)
    (hs : ∀ i, Function.RightInverse (s i) (coefficientProjection F i))
    (W L P : ∀ i, Submodule ℝ (CoefficientSpace F i))
    {m : ℕ} (β : Fin m → ℝ) (h : ℤ)
    (c p : ∀ i : Fin (t + 1), CoefficientSpace F i)
    (a : ∀ i : Fin (t + 1), Fin m → CoefficientSpace F i)
    (hc : ∀ i : Fin (t + 1), c i ∈ W i)
    (ha : ∀ (i : Fin (t + 1)) j, a i j ∈ L i)
    (hp : ∀ i : Fin (t + 1), p i ∈ P i)
    (u : F.AdaptedPolynomial) (v : G.space.AdaptedPolynomial)
    (hu : ∀ i : Fin (t + 1), 0 < i.val → projectedCoefficient u i =
      c i + (∑ j, Int.fract (β j * (h : ℝ)) • a i j) + p i)
    (hv : ∀ (n : ℝ) (z : Tag (totalDegreeSet 2 t)), index z ∈ squareZeroSupport →
      ((gridModelCoordinates G (∑ i : Fin (t + 1), n ^ i.val • v.coefficient i)) z : N.Algebra) =
        n ^ (tagDegree z).val •
          (if index z 1 = 0 then (s (tagDegree z) (c (tagDegree z)) : N.Algebra)
           else ∑ j, Int.fract (β j * (h : ℝ)) •
             (s (tagDegree z) (a (tagDegree z) j) : N.Algebra))) :
    ∀ i : Fin (t + 1), 0 < i.val →
      (u.coefficient i, v.coefficient i) ∈ generatedBracketSpan (pairedGenerators G hD s W L P) 1 i := by
  let d (i : Fin (t + 1)) := ∑ j, Int.fract (β j * (h : ℝ)) • a i j
  have hv' := grid_model_coefficients G hD s c d v (by
    intro n z hz
    simpa only [d, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul] using hv n z hz)
  intro i hi
  rw [hv' i hi]
  exact paired_coeff_mem G hD hi s hs W L P (c i) (d i) (p i)
    (hc i) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ha i j)) (hp i)
    ⟨u.coefficient i, Submodule.subset_span (u.mem_layer i)⟩ (hu i hi)

end ModelCoefficients


section CoordinateHeights

open GridsSpec RationalOpsSpec

open private entryHeight_mono entryHeight_sum_mul inverseBound_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
open private le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Applying a linear map with rational entries to a vector with rational
coordinates uses one sum-product bound. -/
theorem image_coordinate_height {d e M : ℕ}
    (a : Module.Basis (Fin d) ℝ E) (b : Module.Basis (Fin e) ℝ F)
    (f : E →ₗ[ℝ] F) (hM : 1 ≤ M)
    (hf : ∀ j k, RationalEntryHeightAtMost (b.repr (f (a j)) k) M)
    (x : E) (hx : ∀ j, RationalEntryHeightAtMost (a.repr x j) M) (k : Fin e) :
    RationalEntryHeightAtMost (b.repr (f x) k) (sumBound d (M * M) : ℕ) := by
  change RationalEntryHeightAtMost ((b.coord k) (f x)) _
  rw [← a.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact entryHeight_sum_mul hM _ _ hx (fun j => hf j k)

/-- The rational matrix section recovers coordinates in a linearly
independent component basis from ambient coordinates. -/
theorem preimage_coordinate_height {d e M : ℕ}
    (a : Module.Basis (Fin e) ℝ E) (b : Module.Basis (Fin d) ℝ F)
    (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (hM : 1 ≤ M)
    (h : ∀ j k, RationalEntryHeightAtMost (b.repr (f (a j)) k) M)
    (x : E) (hx : ∀ k, RationalEntryHeightAtMost (b.repr (f x) k) M) :
    ∀ j, RationalEntryHeightAtMost (a.repr x j) (budget (d + e) M 2 : ℕ) := by
  classical
  choose q hq hqh using h
  let A : Matrix (Fin d) (Fin e) ℚ := fun k j => q j k
  have hA : MatrixBounded M A := fun k j => by exact_mod_cast hqh j k
  obtain ⟨S,hS,hAS,_⟩ := RationalOps.section A M hM hA
  let RA := A.map (Rat.castHom ℝ)
  let RS := S.map (Rat.castHom ℝ)
  have hRAS : RA * RS * RA = RA := by
    simpa only [Matrix.map_mul] using congrArg (fun T : Matrix (Fin d) (Fin e) ℚ =>
      T.map (Rat.castHom ℝ)) hAS
  have he : RA = LinearMap.toMatrix a b f := by
    ext k j
    rw [LinearMap.toMatrix_apply]
    exact hq j k
  let p := Matrix.toLin b a RS
  have hp : p (f x) = x := by
    apply hf
    have he' : f.comp (p.comp f) = f := by
      apply (LinearMap.toMatrix a b).injective
      rw [LinearMap.toMatrix_comp a a b, LinearMap.toMatrix_comp a b a, ← he]
      change RA * (LinearMap.toMatrix b a (Matrix.toLin b a RS) * RA) = RA
      rw [LinearMap.toMatrix_toLin, ← Matrix.mul_assoc, hRAS]
    exact LinearMap.congr_fun he' x
  let H := budget (d + e) M 1
  have hMH : M ≤ H := le_budget _ _ _ hM
  have hSH : inverseBound e M ≤ H := by
    have hbound := (RationalOps.iteratedGrowth (d + e) M 0 e hM (by omega)).1.2.2.2.2.1
    exact (inverseBound_mono (n := e) (le_budget (d + e) M 0 hM)).trans hbound
  have hpHeight (k : Fin d) (j : Fin e) :
      RationalEntryHeightAtMost (a.repr (p (b k)) j) H := by
    refine ⟨S j k, ?_, ?_⟩
    · have hh := congrArg (fun T : Matrix (Fin e) (Fin d) ℝ => T j k)
        (LinearMap.toMatrix_toLin b a RS)
      rw [LinearMap.toMatrix_apply] at hh
      exact hh.symm
    · have hs := hS j k
      rw [Fintype.card_fin] at hs
      exact_mod_cast hs.trans hSH
  intro j
  rw [← hp]
  apply entryHeight_mono ((RationalOps.iteratedGrowth (d + e) M 1 d hM (by omega)).1.2.2.1)
  exact image_coordinate_height b a p (hM.trans hMH) hpHeight _ 
    (fun k => entryHeight_mono hMH (hx k)) j

end CoordinateHeights

section GeneratorHeights

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvPolySpec InvSizeSpec GridsSpec

open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
open private mem_supported tag_injective from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private entryHeight_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
open private le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

variable {X : FilteredNilmanifold N t} {d : ℕ}
variable (B : AdaptedIntegralBasis X d)
variable {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
variable (G : GridModel b q (squareZeroSupport : Set _))

open Classical in
private def componentInsert (a : Tag (totalDegreeSet 2 t)) (ha : index a ∈ squareZeroSupport) :
    D.layer (index a) →ₗ[ℝ] supported D (squareZeroSupport : Set _) :=
  (LinearMap.single ℝ (fun a => D.layer (index a)) a).codRestrict _ fun x =>
    mem_supported.mpr fun j hj => by
      have hne : j ≠ a := fun h => hj (h.symm ▸ ha)
      simp [LinearMap.single_apply, Pi.single_eq_of_ne hne]

/-- The companion of a generator with bounded height in the original
coordinates has bounded height in the tagged model's integral basis. -/
theorem pairedGridGenerator_coordinate_height {A : ℝ} {c M i : ℕ}
    (hM : 1 ≤ M) (hQ : Q A c ≤ M)
    (hD : UsesOriginalLayers X.toFilteredLieGroup D)
    (hB : IsControlledBasis b B A c)
    (hG : HasControlledComponentCoordinates G A c)
    (hi : 0 < i) (ht : i ≤ t) (k : GeneratorKind)
    (x : lieLayerSpace X.toFilteredLieGroup i)
    (hx : ∀ j, RationalEntryHeightAtMost (B.basis.repr (x : N.Algebra) j) M) :
    ∀ j, RationalEntryHeightAtMost (G.basis.basis.repr (pairedGridGenerator G hD hi k x) j)
      (budget (d + ∑ a, b.dim a) M 3 : ℕ) := by
  classical
  intro j
  let dim := d + ∑ a, b.dim a
  let H := budget dim M 2
  unfold pairedGridGenerator
  split_ifs
  · simpa only [map_zero, Finsupp.zero_apply] using
      (entryHeight_mono (hM.trans (le_budget dim M 3 hM))
        (show RationalEntryHeightAtMost 0 ((1 : ℕ) : ℝ) from ⟨0, by norm_num, by norm_num [LocalUniformity.rationalHeight]⟩))
  let α := generatorTag i k
  have hd : totalDegree α ≤ t := (generatorTag_degree hi k).le.trans ht
  have hn : α ≠ 0 := by
    intro h
    have he : totalDegree α = i := generatorTag_degree hi k
    rw [h, show totalDegree (0 : Fin 2 → ℕ) = 0 by simp [totalDegree]] at he
    omega
  let a : Tag (totalDegreeSet 2 t) := ⟨⟨α, hd⟩, hd, hn⟩
  have ha : index a ∈ squareZeroSupport := by
    change α 1 ≤ 1
    by_cases hk : k = .tagged <;> simp [α,generatorTag,hk]
  have hidx : index a = generatorTag i k := rfl
  let z : D.layer (index a) := (tagVector hD hi k x : Model D) a
  have hz : (z : N.Algebra) = x := by
    change (((tagVector hD hi k x : Model D) a) : N.Algebra) = _
    simp [tagVector,hidx]
  have htag : tagVector hD hi k x = componentInsert (D := D) a ha z := by
    apply Subtype.ext
    funext y
    by_cases he : y = a
    · subst y
      simp [componentInsert,LinearMap.single_apply,z]
    · have hne : index y ≠ generatorTag i k := fun h => he (tag_injective (h.trans hidx.symm))
      simp [tagVector,componentInsert,LinearMap.single_apply,hne,Pi.single_eq_of_ne he]
  rw [htag]
  let f := G.coordinates.toLinearMap.comp (componentInsert (D := D) a ha)
  change RationalEntryHeightAtMost (G.basis.basis.repr (f z) j) _
  have hd' : b.dim a ≤ ∑ a, b.dim a :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hzHeight := preimage_coordinate_height (b.basis a) B.basis (D.layer (index a)).subtype
    Subtype.val_injective hM
    (fun r k => height_mono (hB.2.1 a r k) hQ)
    z (fun k => by simpa only [Submodule.subtype_apply,hz] using hx k)
  have hMH : M ≤ H := le_budget _ _ _ hM
  have hfHeight r k : RationalEntryHeightAtMost (G.basis.basis.repr (f (b.basis a r)) k) H :=
    height_mono (hG a ha r k) (hQ.trans (Nat.cast_le.mpr hMH))
  apply entryHeight_mono ((RationalOps.iteratedGrowth dim M 2 (b.dim a) hM (by omega)).1.2.2.1)
  exact image_coordinate_height (b.basis a) G.basis.basis f (hM.trans hMH) hfHeight z
    (fun r => entryHeight_mono (budget_mono (by omega) le_rfl le_rfl hM) (hzHeight r)) j

end GeneratorHeights

section GeneratorSpans

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvPolySpec InvSizeSpec GridsSpec

open private entryHeight_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
open private le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient

variable {X : FilteredNilmanifold N t} {d : ℕ}
variable (B : AdaptedIntegralBasis X d)
variable {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
variable (G : GridModel b q (squareZeroSupport : Set _))
variable (hD : UsesOriginalLayers X.toFilteredLieGroup D)

open Classical in
private def pairedGeneratorLinear {i : ℕ} (hi : 0 < i) (k : GeneratorKind) :
    lieLayerSpace X.toFilteredLieGroup i →ₗ[ℝ] (N.Algebra × G.group.Algebra) := by
  let tag : lieLayerSpace X.toFilteredLieGroup i →ₗ[ℝ] supported D (squareZeroSupport : Set _) := {
    toFun := tagVector hD hi k
    map_add' := fun x y => by
      apply Subtype.ext
      funext a
      apply Subtype.ext
      change (((tagVector hD hi k (x+y) : Model D) a) : N.Algebra) =
        (((tagVector hD hi k x : Model D) a) : N.Algebra) +
          (((tagVector hD hi k y : Model D) a) : N.Algebra)
      by_cases ha : index a = generatorTag i k <;> simp [tagVector,ha]
    map_smul' := fun c x => by
      apply Subtype.ext
      funext a
      apply Subtype.ext
      change (((tagVector hD hi k (c • x) : Model D) a) : N.Algebra) =
        c • (((tagVector hD hi k x : Model D) a) : N.Algebra)
      by_cases ha : index a = generatorTag i k <;> simp [tagVector,ha] }
  exact (lieLayerSpace X.toFilteredLieGroup i).subtype.prod
    (if k = .petal ∨ k = .kernel then 0 else G.coordinates.toLinearMap.comp tag)

private theorem pairedGeneratorLinear_apply {i : ℕ} (hi : 0 < i) (k : GeneratorKind)
    (x : lieLayerSpace X.toFilteredLieGroup i) :
    pairedGeneratorLinear G hD hi k x = ((x : N.Algebra), pairedGridGenerator G hD hi k x) := by
  classical
  by_cases hk : k = .petal ∨ k = .kernel <;> simp [pairedGeneratorLinear, pairedGridGenerator,hk]

private theorem liftedSpace_span {A : ℝ} {c : ℕ} (s : CoefficientLifts B A c)
    (i : Fin (t + 1)) (V : Submodule ℝ (CoefficientSpace X.toFilteredLieGroup i))
    (hV : ControlledLiftedSpace s i V) (x : CoefficientSpace X.toFilteredLieGroup i)
    (hx : x ∈ V) :
    x ∈ Submodule.span ℝ {y | y ∈ V ∧ ∀ j,
      RationalEntryHeightAtMost (B.basis.repr (s.lift i y : N.Algebra) j) (Q A c)} := by
  classical
  let F := X.toFilteredLieGroup
  let f := B.basis.equivFun.toLinearMap.comp ((lieLayerSpace F i).subtype.comp (s.lift i))
  have hf : Function.Injective f :=
    B.basis.equivFun.injective.comp (Subtype.val_injective.comp (s.rightInverse i).injective)
  obtain ⟨e,Qm,_,_,hH,_,hspan⟩ := hV
  let R : Set (CoefficientSpace F i) := {y | y ∈ V ∧ ∀ j,
    RationalEntryHeightAtMost (B.basis.repr (s.lift i y : N.Algebra) j) (Q A c)}
  suffices h : V ≤ Submodule.span ℝ R from h hx
  apply (Submodule.map_le_map_iff_of_injective hf _ _).mp
  rw [← Submodule.span_image, ← show Submodule.span ℝ
    (Set.range fun j : Fin e => fun k : Fin d => (Qm k j : ℝ)) = V.map f from hspan]
  apply Submodule.span_mono
  rintro z ⟨j,rfl⟩
  have hz : (fun k : Fin d => (Qm k j : ℝ)) ∈ V.map f :=
    hspan ▸ Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨y,hy,he⟩ := hz
  refine ⟨y,⟨hy,fun k => ⟨Qm k j, ?_, hH k j⟩⟩,he⟩
  exact (congrFun he k).symm

/-- The exact generating families of the paired algebra have bounded rational
spanning vectors in the two original integral coordinate systems. -/
theorem pairedGenerator_rational_span (t : ℕ) :
    ∃ C : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ}
      {X : FilteredNilmanifold N t} (B : AdaptedIntegralBasis X d)
      {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
      (G : GridModel b q (squareZeroSupport : Set _))
      (hD : UsesOriginalLayers X.toFilteredLieGroup D)
      {A : ℝ} {c M : ℕ} (s : CoefficientLifts B A c)
      (W L P : ∀ i, Submodule ℝ (CoefficientSpace X.toFilteredLieGroup i)),
      1 ≤ M → Q A c ≤ M → ChartSpec.RationalBasis B.basis M →
      IsControlledBasis b B A c → HasControlledComponentCoordinates G A c →
      (∀ i : Fin (t + 1), 0 < i.val →
        ControlledLiftedSpace s i (W i) ∧ ControlledLiftedSpace s i (L i) ∧
          ControlledLiftedSpace s i (P i)) →
      ∀ i : ℕ,
        let H := budget (d + ∑ a, b.dim a) M C
        let S := pairedGenerators G hD s.lift W L P i
        let T := {z ∈ S | (∀ j, RationalEntryHeightAtMost (B.basis.repr z.1 j) H) ∧
          ∀ j, RationalEntryHeightAtMost (G.basis.basis.repr z.2 j) H}
        S ⊆ Submodule.span ℝ T := by
  classical
  obtain ⟨K,hK⟩ := coefficientKernel_ambient_rational.{u,v} t
  let C := max K 3
  refine ⟨C,?_⟩
  intro N d X B D b q G hD A c M s W L P hM hQ hB hb hG hspaces i
  let dim := d + ∑ a, b.dim a
  let H := budget dim M C
  let S := pairedGenerators G hD s.lift W L P i
  let T := {z ∈ S | (∀ j, RationalEntryHeightAtMost (B.basis.repr z.1 j) H) ∧
    ∀ j, RationalEntryHeightAtMost (G.basis.basis.repr z.2 j) H}
  change S ⊆ Submodule.span ℝ T
  rintro z ⟨hi,ht,k,x,hx,hsec,rfl⟩
  let F := X.toFilteredLieGroup
  let i' : Fin (t + 1) := ⟨i,Nat.lt_succ_of_le ht⟩
  let f := pairedGeneratorLinear G hD hi k
  rw [← pairedGeneratorLinear_apply]
  by_cases hk : k = .kernel
  · subst k
    obtain ⟨hS,hmap,e,a,ha⟩ := hK N d M X B hM hB i
    let U := lieLayerSpace F (i + 1) ⊔ weightBracketSpace F i
    let a' (j : Fin e) : lieLayerSpace F i := ⟨a j,hS (a j).property⟩
    have hker : x ∈ coefficientKernel F i := by
      have hzero : coefficientProjection F i x = 0 := by simpa [GeneratorSpace] using hx
      exact (Submodule.Quotient.mk_eq_zero _).mp hzero
    have hxU : (x : N.Algebra) ∈ U := hker
    let x' : U := ⟨x,hxU⟩
    have hrep : (∑ j, a.repr x' j • a' j) = x := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (fun z : U => z.val) (a.sum_repr x')
    rw [← hrep, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    rw [pairedGeneratorLinear_apply]
    have hker' : a' j ∈ coefficientKernel F i := (a j).property
    have hzero : coefficientProjection F i (a' j) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hker'
    refine ⟨⟨hi,ht,.kernel,a' j,by
      change coefficientProjection F i (a' j) ∈ (⊥ : Submodule ℝ (CoefficientSpace F i))
      rw [Submodule.mem_bot]
      exact hzero,Or.inl rfl,rfl⟩,?_,?_⟩
    · exact fun r => entryHeight_mono (budget_mono (Nat.le_add_right _ _) le_rfl (le_max_left K 3) hM) (ha j r)
    · intro r
      have h : RationalEntryHeightAtMost 0 ((1 : ℕ) : ℝ) :=
        ⟨0, by norm_num, by norm_num [LocalUniformity.rationalHeight]⟩
      simpa [pairedGridGenerator] using entryHeight_mono (hM.trans (le_budget dim M C hM)) h
  · let V := GeneratorSpace F W L P i k
    have hV : ControlledLiftedSpace s i' V := by
      rcases hspaces i' hi with ⟨hW,hL,hP⟩
      cases k with
      | constant => exact hW
      | tagged => exact hL
      | petal => exact hP
      | kernel => exact (hk rfl).elim
    let R : Set (CoefficientSpace F i) := {y | y ∈ V ∧ ∀ j,
      RationalEntryHeightAtMost (B.basis.repr (s.lift i' y : N.Algebra) j) (Q A c)}
    let g := f.comp (s.lift i')
    have hxR : coefficientProjection F i x ∈ Submodule.span ℝ R :=
      liftedSpace_span B s i' V hV _ hx
    have hx' : x = s.lift i' (coefficientProjection F i x) := hsec.resolve_left hk
    rw [hx']
    change g (coefficientProjection F i x) ∈ Submodule.span ℝ T
    have hR : g '' R ⊆ T := by
      rintro z ⟨y,⟨hy,hyH⟩,rfl⟩
      have he : coefficientProjection F i (s.lift i' y) = y := s.rightInverse i' y
      change f (s.lift i' y) ∈ T
      rw [pairedGeneratorLinear_apply]
      refine ⟨⟨hi,ht,k,s.lift i' y,by
          change coefficientProjection F i (s.lift i' y) ∈ V
          exact he.symm ▸ hy,
        Or.inr (by rw [he]),rfl⟩,?_,?_⟩
      · exact fun r => height_mono (hyH r) (hQ.trans (Nat.cast_le.mpr (le_budget dim M C hM)))
      · intro r
        apply entryHeight_mono (M := budget dim M 3)
        · exact budget_mono le_rfl le_rfl (le_max_right K 3) hM
        · exact pairedGridGenerator_coordinate_height B G hM hQ hD hb hG hi ht k
            (s.lift i' y) (fun j => height_mono (hyH j) hQ) r
    exact Submodule.span_mono hR (Submodule.apply_mem_span_image_of_mem_span g hxR)

end GeneratorSpans

abbrev generatorWordWeight := @InvTagModelAlgebraSpec.generatorWordWeight

abbrev IsGeneratorWord := @InvTagModelAlgebraSpec.IsGeneratorWord

abbrev generatedBracketSpan := @InvTagModelAlgebraSpec.generatedBracketSpan

abbrev generatedLayer := @InvTagModelAlgebraSpec.generatedLayer

abbrev gridModelCoordinates := @InvTagModelAlgebraSpec.gridModelCoordinates

abbrev pairedGridGenerator := @InvTagModelAlgebraSpec.pairedGridGenerator

abbrev pairedGenerators := @InvTagModelAlgebraSpec.pairedGenerators

abbrev pairedFrequency := @InvTagModelAlgebraSpec.pairedFrequency

end

end LocalUniformity.InvTagModelAlgebra
