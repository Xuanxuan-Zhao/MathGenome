import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TermData
import Mathlib.Data.Set.Card
import Mathlib.Order.Prod.Lex.Basic
namespace JointExpansions.AN13
open Finset

variable {ι 𝕂 H : Type*} [RCLike 𝕂] [NormedAddCommGroup H] [InnerProductSpace 𝕂 H]

theorem exists_coeffRearrangement [Countable ι] (b : HilbertBasis ι 𝕂 H) (f : H) :
    ∃ c, IsCoeffRearrangement b f c := by
  classical
  let a := coeffModulus b f
  have hs : Summable (fun i => a i ^ 2) := by
    simpa [a, coeffModulus, Specs.JointExpansions.AN13.coeffModulus] using
      (lp.memℓp (b.repr f)).summable (by norm_num)
  let P := {i // 0 < a i}
  obtain ⟨d, hd⟩ := Countable.exists_injective_nat ι
  let key : P → Lex (ℝ × ℕ) := fun i => toLex (-a i.val, d i.val)
  let : LinearOrder P := LinearOrder.lift' key (by
    intro i j h
    exact Subtype.ext (hd (congrArg (fun x => (ofLex x).2) h)))
  have dec : Antitone (fun i : P => a i.val) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Prod.Lex.monotone_fst (key i) (key j) hij)
  have fin (i : P) : (Set.Iic i).Finite := by
    have ht : {j | ¬ a j ^ 2 < a i.val ^ 2}.Finite :=
      hs.tendsto_cofinite_zero.eventually_lt_const (pow_pos i.property 2)
    apply Set.Finite.of_injOn (f := fun j : P => j.val) _ Subtype.val_injective.injOn ht
    intro j hj
    exact not_lt.mpr (pow_le_pow_left₀ i.property.le (dec hj) _)
  let r : P → ℕ := fun i => (Set.Iic i).ncard
  have mono : StrictMono r := fun _ j h => Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr h) (fin j)
  have pos (i : P) : 1 ≤ r i := (Set.ncard_pos (fin i)).mpr ⟨i, Set.mem_Iic.mpr (le_refl i)⟩
  -- Every initial segment fills exactly the ranks up to its endpoint.
  have full (i : P) : r '' Set.Iic i = ↑(Icc 1 (r i)) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (finite_toSet _)
    · rintro _ ⟨j, hj, rfl⟩
      exact mem_Icc.mpr ⟨pos j, mono.monotone hj⟩
    · rw [Set.ncard_coe_finset, Nat.card_Icc, Set.ncard_image_of_injective _ mono.injective]
      exact le_of_eq (Nat.add_sub_cancel _ _)
  let e := Equiv.ofInjective r mono.injective
  let c : ℕ → ℝ := fun m => if h : m ∈ Set.range r then a (e.symm ⟨m,h⟩).val else 0
  have val (i : P) : c (r i) = a i.val := by
    dsimp [c]
    rw [dite_eq_left (Set.mem_range_self i)]
    change a (e.symm (e i)).val = _
    rw [e.symm_apply_apply]
  have iffpos (m : ℕ) : 0 < c m ↔ m ∈ Set.range r := by
    by_cases h : m ∈ Set.range r
    · obtain ⟨i,rfl⟩ := h
      rw [val]
      exact iff_of_true i.property (Set.mem_range_self i)
    · simp only [c, dite_eq_right h, lt_self_iff_false, iff_false, h, not_false_eq_true]
  have nn (m : ℕ) : 0 ≤ c m := by
    by_cases h : m ∈ Set.range r
    · exact ((iffpos m).mpr h).le
    · exact le_of_eq (show c m = 0 from dite_eq_right h).symm
  refine ⟨c, ?_, nn, ?_, ?_⟩
  · have hz : 0 ∉ Set.range r := by
      rintro ⟨i,h⟩
      exact Nat.ne_of_gt (pos i) h
    exact dite_eq_right hz
  · intro m hm k _ hmk
    by_cases hk : k ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hk
      obtain ⟨j,hj,rfl⟩ := show m ∈ r '' Set.Iic i by
        rw [full]
        exact mem_Icc.mpr ⟨hm,hmk⟩
      rw [val,val]
      exact dec hj
    · rw [show c k = 0 from dite_eq_right hk]
      exact nn m
  · let g : P → {m // 0 < c m} := fun i => ⟨r i, by rw [val]; exact i.property⟩
    have hg : Function.Bijective g := by
      refine ⟨fun _ _ h => mono.injective (congrArg Subtype.val h), ?_⟩
      intro m
      obtain ⟨i,hi⟩ := (iffpos m.val).mp m.property
      exact ⟨i, Subtype.ext hi⟩
    let E := Equiv.ofBijective g hg
    refine ⟨E.symm, fun m => ?_⟩
    obtain ⟨i,rfl⟩ := E.surjective m
    change c (E i).val = a (E.symm (E i)).val
    rw [E.symm_apply_apply]
    exact val i

private theorem rank_sum_le {c : ℕ → ℝ} (hn : ∀ m, 0 ≤ c m)
    (hd : AntitoneOn c (Set.Ici 1)) (n : ℕ) (t : Finset ℕ)
    (hp : ∀ m ∈ t, 1 ≤ m) (ht : t.card ≤ n) :
    ∑ m ∈ t, c m ^ 2 ≤ ∑ m ∈ Icc 1 n, c m ^ 2 := by
  induction n generalizing t with
  | zero =>
    have : t = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    simp [this]
  | succ n ih =>
    by_cases h : ∀ m ∈ t, m ≤ n + 1
    · exact sum_le_sum_of_subset_of_nonneg (fun m hm => mem_Icc.mpr ⟨hp m hm,h m hm⟩)
        (fun _ _ _ => sq_nonneg _)
    push Not at h
    obtain ⟨m,hm,hlt⟩ := h
    rw [← add_sum_erase _ _ hm, sum_Icc_succ_top (by omega), add_comm]
    apply add_le_add
    · apply ih _ (fun j hj => hp j (mem_of_mem_erase hj))
      rw [card_erase_of_mem hm]
      omega
    · exact pow_le_pow_left₀ (hn m) (hd (Nat.succ_pos n) (hp m hm) hlt.le) _

theorem sum_coeffModulus_sq_le {b : HilbertBasis ι 𝕂 H} {f : H} {c : ℕ → ℝ}
    (hc : IsCoeffRearrangement b f c) (n : ℕ) (s : Finset ι) (hs : s.card ≤ n) :
    ∑ i ∈ s, coeffModulus b f i ^ 2 ≤ ∑ m ∈ Icc 1 n, c m ^ 2 := by
  classical
  obtain ⟨hz,hn,hd,e,he⟩ := hc
  let a := coeffModulus b f
  let t := s.filter fun i => 0 < a i
  let r : ι → ℕ := fun i => if h : 0 < a i then (e.symm ⟨i,h⟩).val else 0
  have hr (i) (hi : i ∈ t) : 0 < c (r i) ∧ c (r i) = a i := by
    have h := (mem_filter.mp hi).2
    dsimp [r]
    rw [dite_eq_left h]
    refine ⟨(e.symm ⟨i,h⟩).property, ?_⟩
    rw [he, e.apply_symm_apply]
    rfl
  have inj : Set.InjOn r ↑t := by
    intro i hi j hj hij
    dsimp [r] at hij
    rw [dite_eq_left (mem_filter.mp hi).2, dite_eq_left (mem_filter.mp hj).2] at hij
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hij))
  calc
    _ = ∑ i ∈ t, a i ^ 2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi h
      have h0 : a i = 0 := le_antisymm
        (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hi,h'⟩))) (norm_nonneg _)
      change a i ^ 2 = 0
      rw [h0, sq, zero_mul]
    _ = ∑ m ∈ t.image r, c m ^ 2 := by
      rw [sum_image inj]
      exact sum_congr rfl fun i hi => by rw [(hr i hi).2]
    _ ≤ _ := by
      apply rank_sum_le hn hd
      · intro m hm
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
        exact Nat.pos_of_ne_zero (fun h => (hr i hi).1.ne' (by rw [h,hz]))
      · exact card_image_le.trans ((card_filter_le _ _).trans hs)

end JointExpansions.AN13
