import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveComparisonModel
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! The mod-two tensor Koszul model, constructed multidegree by multidegree. -/

noncomputable section

open scoped BigOperators DirectSum TensorProduct

universe u

namespace JointGeometry.TransgressiveComparisonModel.Koszul

open JointGeometry.ComparisonPages (Pages Comparison length)

local notation "F₂" => ZMod 2

variable {ι : Type u} [DecidableEq ι]

/-- Within one fixed multidegree, a squarefree subset records precisely
the indices carrying a fiber factor. -/
abbrev Chains (ι : Type u) := Finset ι →₀ F₂

private def step (f : Finset ι → Finset ι) (enabled : Finset ι → Prop)
    [DecidablePred enabled] : Chains ι →ₗ[F₂] Chains ι :=
  Finsupp.lsum F₂ (fun s =>
    if enabled s then Finsupp.lsingle (f s) else 0)

omit [DecidableEq ι] in
private theorem step_single (f : Finset ι → Finset ι) (enabled : Finset ι → Prop)
    [DecidablePred enabled] (s : Finset ι) (a : F₂) :
    step f enabled (Finsupp.single s a) =
      if enabled s then Finsupp.single (f s) a else 0 := by
  by_cases hs : enabled s <;> simp [step, Finsupp.lsum_single, hs]

/-- Replace the fiber factor at `i` by one base factor. The fixed
multidegree records the combined exponent at every index. -/
def remove (i : ι) : Chains ι →ₗ[F₂] Chains ι :=
  step (fun s => s.erase i) (fun s => i ∈ s)

/-- Reinsert a fiber factor at `i` by reducing the base exponent by one. -/
def insertFactor (i : ι) : Chains ι →ₗ[F₂] Chains ι :=
  step (insert i) (fun s => i ∉ s)

@[simp] theorem remove_single (i : ι) (s : Finset ι) (a : F₂) :
    remove i (Finsupp.single s a) =
      if i ∈ s then Finsupp.single (s.erase i) a else 0 :=
  step_single _ _ _ _

@[simp] theorem insertFactor_single (i : ι) (s : Finset ι) (a : F₂) :
    insertFactor i (Finsupp.single s a) =
      if i ∉ s then Finsupp.single (insert i s) a else 0 :=
  step_single _ _ _ _

private theorem remove_square (i : ι) (x : Chains ι) : remove i (remove i x) = 0 := by
  suffices h : (remove i).comp (remove i) = 0 by exact LinearMap.congr_fun h x
  apply Finsupp.lhom_ext
  intro s a
  by_cases hs : i ∈ s <;> simp [hs]

private theorem remove_comm (i j : ι) (x : Chains ι) :
    remove i (remove j x) = remove j (remove i x) := by
  by_cases h : i = j
  · subst j; rfl
  suffices hmaps : (remove i).comp (remove j) = (remove j).comp (remove i) by
    exact LinearMap.congr_fun hmaps x
  apply Finsupp.lhom_ext
  intro s a
  have he : (s.erase j).erase i = (s.erase i).erase j := by
    ext k
    simp only [Finset.mem_erase]
    tauto
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [hi, hj, h, Ne.symm h, he]

private theorem insert_remove_comm {i j : ι} (h : i ≠ j) (x : Chains ι) :
    insertFactor j (remove i x) = remove i (insertFactor j x) := by
  suffices hmaps : (insertFactor j).comp (remove i) = (remove i).comp (insertFactor j) by
    exact LinearMap.congr_fun hmaps x
  apply Finsupp.lhom_ext
  intro s a
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [hi, hj, h, Ne.symm h, Finset.erase_insert_of_ne]

private theorem insert_remove_identity (i : ι) (x : Chains ι) :
    remove i (insertFactor i x) + insertFactor i (remove i x) = x := by
  suffices h : (remove i).comp (insertFactor i) + (insertFactor i).comp (remove i) =
      LinearMap.id by
    exact LinearMap.congr_fun h x
  apply Finsupp.lhom_ext
  intro s a
  by_cases hs : i ∈ s
  · simp [hs]
  · simp [hs]

/-- A page differential sums the removals whose generators transgress on
that page and occur in the fixed multidegree. -/
def differential (active : Finset ι) : Chains ι →ₗ[F₂] Chains ι :=
  ∑ i ∈ active, remove i

private theorem differential_apply (active : Finset ι) (x : Chains ι) :
    differential active x = ∑ i ∈ active, remove i x := by
  simp [differential, LinearMap.sum_apply]

omit [DecidableEq ι] in
private theorem add_self_zero (x : Chains ι) : x + x = 0 := by
  rw [← two_smul F₂ x, show (2 : F₂) = 0 by decide, zero_smul]

theorem differential_square (active : Finset ι) (x : Chains ι) :
    differential active (differential active x) = 0 := by
  induction active using Finset.induction_on with
  | empty => simp [differential]
  | insert i s hi ih =>
    have hcomm : differential s (remove i x) = remove i (differential s x) := by
      simp only [differential_apply, map_sum]
      exact Finset.sum_congr rfl (fun j _ => remove_comm j i x)
    have hins : differential (insert i s) = remove i + differential s := by
      simp [differential, Finset.sum_insert hi]
    simp only [hins, LinearMap.add_apply, map_add, remove_square, ih, hcomm, zero_add,
      add_zero, add_self_zero]

/-- If the active set contains an index, insertion of that index contracts
the differential in its fixed multidegree. -/
theorem contraction (active : Finset ι) {i : ι} (hi : i ∈ active) (x : Chains ι) :
    differential active (insertFactor i x) + insertFactor i (differential active x) = x := by
  have hins : differential active = remove i + differential (active.erase i) := by
    unfold differential
    rw [← Finset.sum_erase_add _ _ hi, add_comm]
  have hcomm : insertFactor i (differential (active.erase i) x) =
      differential (active.erase i) (insertFactor i x) := by
    simp only [differential_apply, map_sum]
    exact Finset.sum_congr rfl (fun j hj => insert_remove_comm (Finset.ne_of_mem_erase hj) x)
  simp only [hins, LinearMap.add_apply, map_add, hcomm]
  rw [add_add_add_comm, insert_remove_identity, add_self_zero, add_zero]


section Model

variable (d : ι → ℕ)

private abbrev block (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) : Submodule F₂ (Chains ι) :=
  Finsupp.supported F₂ F₂ (allowed d r p q m)

omit [DecidableEq ι] in
private theorem step_mem_supported (f : Finset ι → Finset ι) (enabled : Finset ι → Prop)
    [DecidablePred enabled] {S U : Set (Finset ι)}
    (h : ∀ s ∈ S, enabled s → f s ∈ U)
    {x : Chains ι} (hx : x ∈ Finsupp.supported F₂ F₂ S) :
    step f enabled x ∈ Finsupp.supported F₂ F₂ U := by
  rw [← x.sum_single, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [step_single]
  split_ifs with he
  · exact Finsupp.single_mem_supported F₂ _ (h s ((Finsupp.mem_supported F₂ x).mp hx hs) he)
  · exact Submodule.zero_mem _

private theorem block_out_mem (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) (x : block d r p q m) :
    differential (active d r m) x.val ∈ block d r (p+length r) (q+1-length r) m := by
  rw [differential_apply]
  apply Submodule.sum_mem
  intro i hi
  exact step_mem_supported _ _ (fun _ hS hin => erase_allowed d hS hi hin) x.property

private theorem block_insert_mem (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (i : ι) (hi : i ∈ active d r m) (x : block d r p q m) :
    insertFactor i x.val ∈ block d r (p-length r) (q-1+length r) m := by
  have ⟨hs, he⟩ := (mem_active d r m i).mp hi
  apply step_mem_supported _ _ _ x.property
  intro s hS hin
  obtain ⟨hr, hsub, hq, hp⟩ := hS
  refine ⟨hr, Finset.insert_subset hs hsub, ?_, ?_⟩
  · unfold sumDegree at *
    rw [Finset.sum_insert hin]; omega
  · rw [Finset.card_insert_of_notMem hin]; omega

private def blockOut (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) :
    block d r p q m →ₗ[F₂] block d r (p+length r) (q+1-length r) m :=
  ((differential (active d r m)).comp (block d r p q m).subtype).codRestrict _
    (block_out_mem d r p q m)

private def blockIn (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) :
    block d r (p-length r) (q-1+length r) m →ₗ[F₂] block d r p q m :=
  ((differential (active d r m)).comp (block d r (p-length r) (q-1+length r) m).subtype)
    |>.codRestrict _ (fun x => by
      have h := block_out_mem d r (p-length r) (q-1+length r) m x
      rwa [show p-length r+length r = p by omega,
        show q-1+length r+1-length r = q by omega] at h)

private theorem block_exact (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (h : (active d r m).Nonempty) (x : block d r p q m) (hx : blockOut d r p q m x = 0) :
    ∃ y, blockIn d r p q m y = x := by
  obtain ⟨i, hi⟩ := h
  refine ⟨⟨insertFactor i x.val, block_insert_mem d r p q m i hi x⟩, Subtype.ext ?_⟩
  have hz : differential (active d r m) x.val = 0 :=
    congrArg Subtype.val hx
  change differential (active d r m) (insertFactor i x.val) = x.val
  have hh := contraction (active d r m) hi x.val
  rwa [hz, map_zero, add_zero] at hh

omit [DecidableEq ι] in
private theorem block_eq_zero (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (h : ¬ survives d r m) (x : block d r p q m) : x = 0 := by
  apply Subtype.ext
  ext s
  exact (Finsupp.mem_supported' F₂ x.val).mp x.property s (fun hs => h hs.1)

private def blockProjection (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) :
    block d r p q m →ₗ[F₂] block d (r+1) p q m := by
  classical
  by_cases hs : survives d (r+1) m
  · exact Submodule.inclusion (fun x hx => (Finsupp.mem_supported F₂ x).mpr fun s hm => by
      obtain ⟨_, hsub, hq, hp⟩ := ((Finsupp.mem_supported F₂ x).mp hx) hm
      exact ⟨hs, hsub, hq, hp⟩)
  · exact 0

omit [DecidableEq ι] in
private theorem blockProjection_keep (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (h : survives d (r+1) m) (x : block d r p q m) :
    (blockProjection d r p q m x).val = x.val := by
  classical
  rw [blockProjection, dite_eq_left h]
  rfl

omit [DecidableEq ι] in
private theorem blockProjection_discard (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (h : ¬ survives d (r+1) m) (x : block d r p q m) :
    blockProjection d r p q m x = 0 := by
  classical
  simp [blockProjection, h]

private def blockInclusion (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) :
    block d (r+1) p q m →ₗ[F₂] block d r p q m :=
  Submodule.inclusion (fun x hx => (Finsupp.mem_supported F₂ x).mpr fun s hm => by
    obtain ⟨hs, hsub, hq, hp⟩ := ((Finsupp.mem_supported F₂ x).mp hx) hm
    exact ⟨((survives_succ d r m).mp hs).1, hsub, hq, hp⟩)

omit [DecidableEq ι] in
private theorem blockProjection_inclusion (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (x : block d (r+1) p q m) :
    blockProjection d r p q m (blockInclusion d r p q m x) = x := by
  classical
  by_cases hs : survives d (r+1) m
  · apply Subtype.ext
    rw [blockProjection_keep d r p q m hs]
    rfl
  · rw [block_eq_zero d (r+1) p q m hs x, map_zero, map_zero]

private theorem blockOut_inclusion (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (x : block d (r+1) p q m) :
    blockOut d r p q m (blockInclusion d r p q m x) = 0 := by
  classical
  by_cases hs : survives d (r+1) m
  · apply Subtype.ext
    change differential (active d r m) x.val = 0
    simp [((survives_succ d r m).mp hs).2, differential]
  · rw [block_eq_zero d (r+1) p q m hs x, map_zero, map_zero]

private theorem blockProjection_boundary (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (x : block d r (p-length r) (q-1+length r) m) :
    blockProjection d r p q m (blockIn d r p q m x) = 0 := by
  classical
  by_cases hs : survives d (r+1) m
  · have hz : blockIn d r p q m x = 0 := by
      apply Subtype.ext
      change differential (active d r m) x.val = 0
      simp [((survives_succ d r m).mp hs).2, differential]
    rw [hz, map_zero]
  · exact blockProjection_discard d r p q m hs _

private theorem blockProjection_exact (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (x : block d r p q m) (hx : blockOut d r p q m x = 0)
    (hπ : blockProjection d r p q m x = 0) :
    ∃ y, blockIn d r p q m y = x := by
  classical
  by_cases hr : survives d r m
  · by_cases ha : (active d r m).Nonempty
    · exact block_exact d r p q m ha x hx
    · have hs := (survives_succ d r m).mpr ⟨hr, Finset.not_nonempty_iff_eq_empty.mp ha⟩
      have h0 : x = 0 := by
        apply Subtype.ext
        rw [← blockProjection_keep d r p q m hs, hπ]
        rfl
      exact ⟨0, (map_zero _).trans h0.symm⟩
  · exact ⟨0, (map_zero _).trans (block_eq_zero d r p q m hr x).symm⟩

private def blockD (r : ℕ) (p q a b : ℤ) (m : ι →₀ ℕ) :
    block d r p q m →ₗ[F₂] block d r a b m :=
  if h : a = p+length r ∧ b = q+1-length r then
    ((differential (active d r m)).comp (block d r p q m).subtype).codRestrict _
      (fun x => by rw [h.1, h.2]; exact block_out_mem d r p q m x)
  else 0

private theorem blockD_out (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) :
    blockD d r p q (p+length r) (q+1-length r) m = blockOut d r p q m := by
  simp [blockD, blockOut]

private theorem blockD_in (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) :
    blockD d r (p-length r) (q-1+length r) p q m = blockIn d r p q m := by
  unfold blockD blockIn
  rw [dite_eq_left (show p = p-length r+length r ∧ q = q-1+length r+1-length r by omega)]

private abbrev modelTerm (r : ℕ) (p q : ℤ) := ⨁ m : ι →₀ ℕ, ↥(block d r p q m)

private def modelD (r : ℕ) (p q a b : ℤ) :
    modelTerm d r p q →ₗ[F₂] modelTerm d r a b :=
  DirectSum.lmap (blockD d r p q a b)

private def modelProjection (r : ℕ) (p q : ℤ) :
    modelTerm d r p q →ₗ[F₂] modelTerm d (r+1) p q :=
  DirectSum.lmap (blockProjection d r p q)

private theorem model_boundary_is_cycle (r : ℕ) (p q : ℤ)
    (y : modelTerm d r (p-length r) (q-1+length r)) :
    modelD d r p q (p+length r) (q+1-length r)
      (modelD d r (p-length r) (q-1+length r) p q y) = 0 := by
  apply DFinsupp.ext
  intro m
  simp only [modelD, DirectSum.lmap_apply, DFinsupp.zero_apply, blockD_out, blockD_in]
  apply Subtype.ext
  exact differential_square (active d r m) (y m).val

private theorem modelProjection_surjective (r : ℕ) (p q : ℤ)
    (y : modelTerm d (r+1) p q) :
    ∃ x : LinearMap.ker (modelD d r p q (p+length r) (q+1-length r)),
      modelProjection d r p q x.val = y := by
  let x := DirectSum.lmap (blockInclusion d r p q) y
  have hx : x ∈ LinearMap.ker (modelD d r p q (p+length r) (q+1-length r)) := by
    apply LinearMap.mem_ker.mpr
    apply DFinsupp.ext
    intro m
    simp only [x, modelD, DirectSum.lmap_apply, blockD_out, DFinsupp.zero_apply]
    exact blockOut_inclusion d r p q m (y m)
  refine ⟨⟨x, hx⟩, ?_⟩
  apply DFinsupp.ext
  intro m
  simp only [x, modelProjection, DirectSum.lmap_apply]
  exact blockProjection_inclusion d r p q m (y m)

private theorem modelProjection_eq_zero (r : ℕ) (p q : ℤ)
    (x : LinearMap.ker (modelD d r p q (p+length r) (q+1-length r))) :
    modelProjection d r p q x.val = 0 ↔
      ∃ y, modelD d r (p-length r) (q-1+length r) p q y = x.val := by
  classical
  constructor
  · intro hp
    have hex (m : ι →₀ ℕ) : ∃ y, blockIn d r p q m y = x.val m := by
      have h₁ := congrArg (fun z : modelTerm d r (p+length r) (q+1-length r) => z m)
        (LinearMap.mem_ker.mp x.property)
      have h₂ := congrArg (fun z : modelTerm d (r+1) p q => z m) hp
      exact blockProjection_exact d r p q m (x.val m)
        (by simpa only [modelD, DirectSum.lmap_apply, blockD_out, DFinsupp.zero_apply] using h₁)
        (by simpa only [modelProjection, DirectSum.lmap_apply, DFinsupp.zero_apply] using h₂)
    choose y hy using hex
    refine ⟨DFinsupp.mk x.val.support (fun m => y m.val), ?_⟩
    apply DFinsupp.ext
    intro m
    simp only [modelD, DirectSum.lmap_apply, blockD_in, DFinsupp.mk_apply]
    split_ifs with hm
    · exact hy m
    · rw [map_zero, DFinsupp.notMem_support_iff.mp hm]
  · rintro ⟨y, hy⟩
    rw [← hy]
    apply DFinsupp.ext
    intro m
    simp only [modelD, modelProjection, DirectSum.lmap_apply, blockD_in, DFinsupp.zero_apply]
    exact blockProjection_boundary d r p q m (y m)

omit [DecidableEq ι] in
private theorem allowed_nonneg (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ)
    (s : Finset ι) (h : s ∈ allowed d r p q m) : 0 ≤ p ∧ 0 ≤ q := by
  obtain ⟨_, hs, hq, hp⟩ := h
  have hbound : ∑ i ∈ s, ((d i : ℤ)+1) ≤ weight d m := calc
    _ ≤ ∑ i ∈ m.support, ((d i : ℤ)+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)
    _ ≤ ∑ i ∈ m.support, ((d i : ℤ)+1) * (m i : ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hm : 1 ≤ (m i : ℤ) := by
        have hn := Finsupp.mem_support_iff.mp hi
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm
        (by positivity : 0 ≤ (d i : ℤ)+1)
    _ = _ := rfl
  rw [Finset.sum_add_distrib] at hbound
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hbound
  have hq₀ : 0 ≤ sumDegree d s := Finset.sum_nonneg (fun _ _ => by positivity)
  change sumDegree d s + s.card ≤ weight d m at hbound
  omega

omit [DecidableEq ι] in
private theorem modelTerm_zero_of_forall (r : ℕ) (p q : ℤ)
    (h : ∀ m s, s ∉ allowed d r p q m) (x : modelTerm d r p q) : x = 0 := by
  apply DFinsupp.ext
  intro m
  apply Subtype.ext
  ext s
  exact (Finsupp.mem_supported' F₂ (x m).val).mp (x m).property s (h m s)

omit [DecidableEq ι] in
private theorem modelTerm_outside (r : ℕ) (p q : ℤ) (h : p < 0 ∨ q < 0) :
    Subsingleton (modelTerm d r p q) := by
  have hz (x : modelTerm d r p q) : x = 0 :=
    modelTerm_zero_of_forall d r p q (fun m s hs => by
      obtain ⟨hp, hq⟩ := allowed_nonneg d r p q m s hs
      omega) x
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- The tensor model, written as a direct sum over the combined exponents of
the polynomial and squarefree factors. On each page the projection to the
next one drops precisely the multidegrees with an active factor. -/
abbrev modelPages : Pages.{0,u} F₂ where
  term r p q := by
    letI : ∀ m : ι →₀ ℕ, AddCommGroup ↥(block d r p q m) := fun _ => inferInstance
    exact ModuleCat.of F₂ (⨁ m : ι →₀ ℕ, ↥(block d r p q m))
  zeroOutside := modelTerm_outside d
  d := modelD d
  shape r p q a b h := by
    have hn : ¬ (a = p+length r ∧ b = q+1-length r) := by tauto
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro m
    simp [modelD, blockD, hn]
  next r p q := (modelProjection d r p q).comp (LinearMap.ker _).subtype
  next_surjective r p q y := modelProjection_surjective d r p q y
  boundary_is_cycle := model_boundary_is_cycle d
  next_eq_zero := modelProjection_eq_zero d

omit [DecidableEq ι] in
private theorem allowed_late (hpos : ∀ i, 0 < d i) (r : ℕ) (p q : ℤ)
    (hl : p+2*q < length r) (m : ι →₀ ℕ) (s : Finset ι)
    (h : s ∈ allowed d r p q m) : m = 0 ∧ s = ∅ ∧ p = 0 ∧ q = 0 := by
  obtain ⟨hs, hsub, hq, hp⟩ := h
  have hm : m = 0 := by
    by_contra hm
    have hsum := card_le_sumDegree d hpos s
    have hw := weight_ge_length d r hm hs
    omega
  have he : s = ∅ := by simpa [hm] using hsub
  have hq₀ : q = 0 := by simpa [he] using hq.symm
  have hp₀ : p = 0 := by simpa [hm, he, hq₀] using hp.symm
  exact ⟨hm, he, hp₀, hq₀⟩

/-- Outside the origin the model stabilizes to zero. -/
theorem modelPages_stable_zero (hpos : ∀ i, 0 < d i) (r : ℕ) (p q : ℤ)
    (hl : p+2*q < length r) (hn : p ≠ 0 ∨ q ≠ 0) :
    Subsingleton ((modelPages d).term r p q) := by
  have hz (x : modelTerm d r p q) : x = 0 :=
    modelTerm_zero_of_forall d r p q (fun m s h => by
      obtain ⟨_, _, hp, hq⟩ := allowed_late d hpos r p q hl m s h
      exact hn.elim (fun hn => hn hp) (fun hn => hn hq)) x
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private def unitScalar (r : ℕ) : F₂ →ₗ[F₂] modelTerm d r 0 0 :=
  (DirectSum.lof F₂ (ι →₀ ℕ) (fun m => ↥(block d r 0 0 m)) 0).comp
    ((Finsupp.lsingle ∅).codRestrict (block d r 0 0 0)
      (fun a => Finsupp.single_mem_supported F₂ a (empty_allowed d r)))

private def unitCoefficient (r : ℕ) : modelTerm d r 0 0 →ₗ[F₂] F₂ :=
  (Finsupp.lapply ∅).comp
    ((block d r 0 0 0).subtype.comp
      (DirectSum.component F₂ (ι →₀ ℕ) (fun m => ↥(block d r 0 0 m)) 0))

/-- The empty product gives the unique basis vector that survives at the
origin. This is an identification with the scalar field itself. -/
def modelPages_stable_unit (hpos : ∀ i, 0 < d i) (r : ℕ) :
    F₂ ≃ₗ[F₂] (modelPages d).term r 0 0 := by
  classical
  have hl : (0 : ℤ)+2*0 < length r := by unfold length; omega
  refine LinearEquiv.ofLinearMap (unitScalar d r) (unitCoefficient d r) ?_ ?_
  · apply LinearMap.ext
    intro x
    change modelTerm d r 0 0 at x
    change unitScalar d r (unitCoefficient d r x) = x
    apply DFinsupp.ext
    intro m
    apply Subtype.ext
    ext s
    by_cases hm : m = 0
    · subst m
      by_cases hs : s = ∅
      · subst s
        simp [unitScalar, unitCoefficient, LinearMap.comp_apply, DirectSum.lof_eq_of,
          DirectSum.of_eq_same, DirectSum.component]
        change Finsupp.single (∅ : Finset ι) ((x 0).val ∅) ∅ = (x 0).val ∅
        exact Finsupp.single_eq_same
      · have hxs : (x 0).val s = 0 :=
          (Finsupp.mem_supported' F₂ (x 0).val).mp (x 0).property s (fun h =>
            hs (allowed_late d hpos r 0 0 hl 0 s h).2.1)
        simp [unitScalar, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
          hxs]
        change Finsupp.single (∅ : Finset ι) (unitCoefficient d r x) s = 0
        exact Finsupp.single_eq_of_ne hs
    · have hxs : (x m).val s = 0 :=
        (Finsupp.mem_supported' F₂ (x m).val).mp (x m).property s (fun h =>
          hm (allowed_late d hpos r 0 0 hl m s h).1)
      simp [unitScalar, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne,
        hm, hxs]
  · apply LinearMap.ext
    intro a
    change unitCoefficient d r (unitScalar d r a) = a
    simp [unitScalar, unitCoefficient, LinearMap.comp_apply, DirectSum.component.lof_self]
    exact Finsupp.single_eq_same

private def modelCoordinates (r : ℕ) (p q : ℤ) :
    modelTerm d r p q ≃ₗ[F₂] (ModelIndex d r p q →₀ F₂) :=
  (DFinsupp.mapRange.linearEquiv (fun m =>
    Finsupp.supportedEquivFinsupp (R := F₂) (M := F₂) (allowed d r p q m))).trans
      (sigmaFinsuppLequivDFinsupp F₂).symm

/-- The additive basis of the page, with no multiplication of repeated fiber
indices required. -/
def modelBasis (r : ℕ) (p q : ℤ) :
    Module.Basis (ModelIndex d r p q) F₂ ((modelPages d).term r p q) :=
  Module.Basis.ofRepr (modelCoordinates d r p q)

private def blockVector (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) (s : ↥(allowed d r p q m)) :
    block d r p q m :=
  ⟨Finsupp.single s.val 1, Finsupp.single_mem_supported F₂ 1 s.property⟩

private theorem modelBasis_apply (r : ℕ) (p q : ℤ) (i : ModelIndex d r p q) :
    modelBasis d r p q i =
      DFinsupp.single i.1 (blockVector d r p q i.1 i.2) := by
  classical
  apply Module.Basis.apply_eq_iff.mpr
  change modelCoordinates d r p q (DFinsupp.single i.1 (blockVector d r p q i.1 i.2)) =
    Finsupp.single i 1
  apply (sigmaFinsuppLequivDFinsupp F₂).injective
  refine (LinearEquiv.apply_symm_apply (sigmaFinsuppLequivDFinsupp F₂) _).trans ?_
  change DFinsupp.mapRange
    (fun m (x : ↥(block d r p q m)) =>
      Finsupp.supportedEquivFinsupp (R := F₂) (M := F₂) (allowed d r p q m) x)
    (fun _ => map_zero _) (DFinsupp.single i.1 (blockVector d r p q i.1 i.2)) =
    sigmaFinsuppEquivDFinsupp (Finsupp.single i 1)
  rw [DFinsupp.mapRange_single, sigmaFinsuppEquivDFinsupp_single]
  congr 1
  apply (Finsupp.supportedEquivFinsupp (R := F₂) (M := F₂)
    (allowed d r p q i.1)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  exact (Finsupp.supportedEquivFinsupp_symm_single (R := F₂) _ _ _).symm

/-- The inclusion of the summands retained by the next page is a canonical
section of the projection from cycles. -/
def modelCycleSection (r : ℕ) (p q : ℤ) :
    (modelPages d).term (r+1) p q →ₗ[F₂] (modelPages d).Cycles r p q := by
  change modelTerm d (r+1) p q →ₗ[F₂]
    LinearMap.ker (modelD d r p q (p+length r) (q+1-length r))
  exact (DirectSum.lmap (blockInclusion d r p q)).codRestrict _
    (fun y => by
      apply LinearMap.mem_ker.mpr
      change modelD d r p q (p+length r) (q+1-length r)
        (DirectSum.lmap (blockInclusion d r p q) y) = 0
      apply DFinsupp.ext
      intro m
      simp only [modelD, DirectSum.lmap_apply, blockD_out, DFinsupp.zero_apply]
      exact blockOut_inclusion d r p q m (y m))

@[simp] theorem modelCycleSection_next (r : ℕ) (p q : ℤ)
    (x : (modelPages d).term (r+1) p q) :
    (modelPages d).next r p q (modelCycleSection d r p q x) = x := by
  change modelTerm d (r+1) p q at x
  change modelProjection d r p q (DirectSum.lmap (blockInclusion d r p q) x) = x
  apply DFinsupp.ext
  intro m
  simp only [modelProjection, DirectSum.lmap_apply]
  exact blockProjection_inclusion d r p q m (x m)


open scoped TensorProduct in
/-- The model's initial tensor identification is the basis bijection
between mixed monomials and pairs of pure monomials. -/
def modelInitialTensor (hpos : ∀ i, 0 < d i) (p q : ℤ) :
    ((modelPages d).term 0 p 0 ⊗[F₂] (modelPages d).term 0 0 q) ≃ₗ[F₂]
      (modelPages d).term 0 p q :=
  ((modelBasis d 0 p 0).tensorProduct (modelBasis d 0 0 q)).equiv (modelBasis d 0 p q)
    (((initialBaseIndices d hpos p).prodCongr (initialFiberIndices d hpos q)).trans
      (initialIndices d hpos p q).symm)


/-- On the tensor basis, the initial identification joins the base exponents
to the squarefree fiber subset. -/
theorem modelInitialTensor_basis (hpos : ∀ i, 0 < d i) (p q : ℤ)
    (a : ModelIndex d 0 p 0) (b : ModelIndex d 0 0 q) :
    modelInitialTensor d hpos p q
        (modelBasis d 0 p 0 a ⊗ₜ[F₂] modelBasis d 0 0 q b) =
      modelBasis d 0 p q
        ((initialIndices d hpos p q).symm
          (initialBaseIndices d hpos p a, initialFiberIndices d hpos q b)) := by
  unfold modelInitialTensor
  rw [← Module.Basis.tensorProduct_apply]
  exact Module.Basis.equiv_apply _ _ _ _

theorem modelCycleSection_basis (r : ℕ) (p q : ℤ) (a : ModelIndex d (r+1) p q) :
    (modelCycleSection d r p q (modelBasis d (r+1) p q a)).val =
      modelBasis d r p q (previousIndex d a) := by
  rw [modelBasis_apply, modelBasis_apply]
  change DirectSum.lmap (blockInclusion d r p q)
    (DirectSum.lof F₂ _ _ a.1 (blockVector d (r+1) p q a.1 a.2)) = _
  rw [DirectSum.lmap_lof]
  apply congrArg (DFinsupp.single a.1)
  apply Subtype.ext
  rfl

theorem modelOutgoing_basis (r : ℕ) (p q : ℤ) (a : ModelIndex d r p q) :
    (modelPages d).outgoing r p q (modelBasis d r p q a) =
      ∑ i ∈ (active d r a.1 ∩ a.2.val).attach,
        modelBasis d r (p+length r) (q+1-length r) (replaceFactor d a i) := by
  change DirectSum.lmap (blockD d r p q (p+length r) (q+1-length r))
    (modelBasis d r p q a) = _
  rw [modelBasis_apply]
  have he : (∑ i ∈ (active d r a.1 ∩ a.2.val).attach,
      modelBasis d r (p+length r) (q+1-length r) (replaceFactor d a i)) =
    ∑ i ∈ (active d r a.1 ∩ a.2.val).attach, DirectSum.lof F₂ _ _ a.1
      (blockVector d r (p+length r) (q+1-length r) a.1 (replaceFactor d a i).2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [modelBasis_apply]
    rfl
  rw [he]
  change DirectSum.lmap (blockD d r p q (p+length r) (q+1-length r))
    (DirectSum.lof F₂ _ _ a.1 (blockVector d r p q a.1 a.2)) =
    ∑ i ∈ (active d r a.1 ∩ a.2.val).attach, DirectSum.lof F₂ _ _ a.1
      (blockVector d r (p+length r) (q+1-length r) a.1 (replaceFactor d a i).2)
  simp only [DirectSum.lmap_lof, blockD_out, ← map_sum]
  apply congrArg (DirectSum.lof F₂ _ _ a.1)
  apply Subtype.ext
  change differential (active d r a.1) (Finsupp.single a.2.val 1) = _
  simp only [differential_apply, remove_single, AddSubmonoidClass.coe_finsetSum]
  rw [← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter]
  exact (Finset.sum_attach _ (fun i => Finsupp.single (a.2.val.erase i) (1 : F₂))).symm

/-- The unit is the basis monomial with no factors. -/
theorem modelUnit_basis (hpos : ∀ i, 0 < d i) (r : ℕ) :
    modelPages_stable_unit d hpos r 1 =
      modelBasis d r 0 0 (emptyIndex d r) := by
  rw [modelBasis_apply]
  rfl

/-- The Koszul model and its verified basis formulas. -/
def model : Expected.model_type.{u} :=
  fun {ι} [DecidableEq ι] d =>
    { pages := modelPages d
      basis := modelBasis d
      outgoing_basis := modelOutgoing_basis d
      cycleSection := modelCycleSection d
      cycleSection_next := modelCycleSection_next d
      cycleSection_basis := modelCycleSection_basis d
      initialTensor := modelInitialTensor d
      initialTensor_basis := modelInitialTensor_basis d
      stableUnit := modelPages_stable_unit d
      unit_basis := modelUnit_basis d
      stableZero := modelPages_stable_zero d }

end Model

section Comparison

variable (d : ι → ℕ) (M : ModelData d) (E : Pages.{0,u} F₂)
variable (f : ∀ r p q, (M.pages).term r p q →ₗ[F₂] E.term r p q)
variable (comm : ∀ r p q a b (x : (M.pages).term r p q),
  E.d r p q a b (f r p q x) = f r a b ((M.pages).d r p q a b x))

private def mapCycles (r : ℕ) (p q : ℤ) :
    (M.pages).Cycles r p q →ₗ[F₂] E.Cycles r p q :=
  ((f r p q).comp (LinearMap.ker _).subtype).codRestrict _ (fun x => by
    apply LinearMap.mem_ker.mpr
    change E.d r p q (p+length r) (q+1-length r) (f r p q x.val) = 0
    rw [comm]
    rw [LinearMap.mem_ker.mp x.property, map_zero])

/-- To check a page comparison on cycles, it suffices to check it on the
section spanned by surviving monomials. The difference between an arbitrary
cycle and its chosen lift is a boundary. -/
def comparisonOfSection
    (next_section : ∀ r p q (z : (M.pages).term (r+1) p q),
      E.next r p q (mapCycles d M E f comm r p q (M.cycleSection r p q z)) =
        f (r+1) p q z) :
    JointGeometry.ComparisonPages.Comparison (M.pages) E where
  app := f
  comm := comm
  next_comm r p q x y h := by
    let z := (M.pages).next r p q x
    let t := M.cycleSection r p q z
    have ht : (M.pages).next r p q t = z := M.cycleSection_next r p q z
    have hx : (M.pages).next r p q (x+t) = 0 := by
      rw [map_add, ht]
      let : AddCommGroup ((M.pages).term (r+1) p q) :=
        ((M.pages).term (r+1) p q).isAddCommGroup
      exact ZModModule.add_self z
    obtain ⟨a, ha⟩ := ((M.pages).next_eq_zero r p q (x+t)).mp hx
    let ψ := mapCycles d M E f comm r p q
    have hy : ψ x = y := Subtype.ext h
    have hψ : E.next r p q (ψ (x+t)) = 0 := by
      apply (E.next_eq_zero r p q _).mpr
      exact ⟨f r (p-length r) (q-1+length r) a,
        (comm r (p-length r) (q-1+length r) p q a).trans (congrArg (f r p q) ha)⟩
    rw [map_add, map_add] at hψ
    have heq : E.next r p q (ψ x) = E.next r p q (ψ t) :=
      (eq_neg_iff_add_eq_zero.mpr hψ).trans (ZModModule.neg_eq_self _)
    rw [← hy, heq]
    exact next_section r p q z

/-- Both the differential and the successor compatibility of an additive
comparison can be checked using the monomial bases. -/
def comparisonOfBasis
    (basis_comm : ∀ r p q a b (i : ModelIndex d r p q),
      E.d r p q a b (f r p q (M.basis r p q i)) =
        f r a b ((M.pages).d r p q a b (M.basis r p q i)))
    (basis_next : ∀ r p q (i : ModelIndex d (r+1) p q)
      (y : E.Cycles r p q),
      y.val = f r p q (M.cycleSection r p q (M.basis (r+1) p q i)).val →
      E.next r p q y = f (r+1) p q (M.basis (r+1) p q i)) :
    JointGeometry.ComparisonPages.Comparison (M.pages) E := by
  have hcomm : ∀ r p q a b (x : (M.pages).term r p q),
      E.d r p q a b (f r p q x) = f r a b ((M.pages).d r p q a b x) := by
    intro r p q a b x
    have he : (E.d r p q a b).comp (f r p q) =
        (f r a b).comp ((M.pages).d r p q a b) :=
      (M.basis r p q).ext (basis_comm r p q a b)
    exact LinearMap.congr_fun he x
  apply comparisonOfSection d M E f hcomm
  intro r p q z
  have he : (E.next r p q).comp
      ((mapCycles d M E f hcomm r p q).comp (M.cycleSection r p q)) = f (r+1) p q :=
    (M.basis (r+1) p q).ext
      (fun i => basis_next r p q i
        (mapCycles d M E f hcomm r p q (M.cycleSection r p q (M.basis (r+1) p q i)))
        rfl)
  exact LinearMap.congr_fun he z

end Comparison

theorem basisComparison : Expected.basisComparison := by
  intro ι _ d M E f hcomm hnext
  exact ⟨comparisonOfBasis d M E f hcomm hnext, rfl⟩

section ProductDifferential
variable {A I : Type*} [AddCommMonoid A]
variable (op : A → A → A) [Std.Commutative op] [Std.Associative op]
variable (D : A →+ A)
variable (hleibniz : ∀ a b, D (op a b) = op (D a) b + op a (D b))
variable (hzero : ∀ a, op 0 a = 0)

include hleibniz hzero in
private theorem fold_closed (s : Multiset I) (x : I → A) (e : A)
    (he : D e = 0) (hx : ∀ i ∈ s, D (x i) = 0) :
    D ((s.map x).fold op e) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simpa using he
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.fold_cons_left, hleibniz]
    rw [hx i (by simp), ih (fun j hj => hx j (by simp [hj])),
      hzero, Std.Commutative.comm (op := op) (x i) 0, hzero, add_zero]

omit [AddCommMonoid A] in
private theorem fold_seed_mul (s : Multiset I) (x : I → A) (a e : A) :
    (s.map x).fold op (op a e) = op a ((s.map x).fold op e) := by
  have he := Multiset.fold_cons_left op e a (s.map x)
  rw [Multiset.fold_cons'_left] at he
  exact he

omit [AddCommMonoid A] in
private theorem fold_finset_insert [DecidableEq I] (s : Finset I) (i : I)
    (hi : i ∉ s) (x : I → A) (e : A) :
    ((insert i s).val.map x).fold op e = op (x i) ((s.val.map x).fold op e) := by
  rw [Finset.insert_val_of_notMem hi, Multiset.map_cons, Multiset.fold_cons_left]

include hleibniz hzero in
/-- When the seed is closed, differentiating the squarefree factors gives
one term for each factor, multiplied by the fold of the other factors. -/
theorem fold_finset_derivative [DecidableEq I] (s : Finset I) (x : I → A)
    (e : A) (he : D e = 0)
    (hadd : ∀ a b c, op a (b+c) = op a b + op a c) :
    D ((s.val.map x).fold op e) =
      ∑ i ∈ s, op (D (x i)) (((s.erase i).val.map x).fold op e) := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert i s hi ih =>
    rw [fold_finset_insert op s i hi, hleibniz, ih, Finset.sum_insert hi,
      Finset.erase_insert hi]
    congr 1
    let L : A →+ A :=
      { toFun := op (x i)
        map_zero' := (Std.Commutative.comm _ _).trans (hzero _)
        map_add' := hadd _ }
    change L (∑ j ∈ s, op (D (x j)) (((s.erase j).val.map x).fold op e)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hij, fold_finset_insert op _ _ (fun h => hi (Finset.mem_of_mem_erase h))]
    exact (Std.Associative.assoc (op := op) _ _ _).symm.trans
      ((congrArg (fun t => op t _) (Std.Commutative.comm (op := op) _ _)).trans
        (Std.Associative.assoc (op := op) _ _ _))

end ProductDifferential

section ReplacingFactor
variable {I A : Type*} [DecidableEq I]
variable (op : A → A → A) [Std.Commutative op] [Std.Associative op]

private theorem increase_exponent (m : I →₀ ℕ) (s : Finset I)
    (hs : s ⊆ m.support) (i : I) (hi : i ∈ s) :
    m - fiberIndicator (s.erase i) = (m - fiberIndicator s) + Finsupp.single i 1 := by
  have hm := (fiberIndicator_le s m).mpr hs
  have hm' := (fiberIndicator_le (s.erase i) m).mpr ((Finset.erase_subset i s).trans hs)
  have hh : fiberIndicator (s.erase i) + Finsupp.single i 1 = fiberIndicator s :=
    Finset.sum_erase_add s (fun j => Finsupp.single j 1) hi
  apply add_right_cancel (b := fiberIndicator (s.erase i))
  rw [tsub_add_cancel_of_le hm', add_assoc, add_comm (Finsupp.single i 1), hh,
    tsub_add_cancel_of_le hm]

/-- Move one fiber factor to the corresponding base exponent. -/
theorem foldMonomial_replace (base fiber : I → A) (seed : A)
    (m : I →₀ ℕ) (s : Finset I) (hs : s ⊆ m.support) (i : I) (hi : i ∈ s) :
    foldMonomial op base fiber seed m (s.erase i) =
      op (base i) (((s.erase i).val.map fiber).fold op
        (((m - fiberIndicator s).toMultiset.map base).fold op seed)) := by
  unfold foldMonomial baseFactors
  rw [increase_exponent m s hs i hi, Finsupp.toMultiset_add, Finsupp.toMultiset_single,
    one_nsmul, Multiset.map_add, Multiset.map_singleton, ← Multiset.cons_zero,
    Multiset.add_cons, add_zero, Multiset.fold_cons_left]
  exact fold_seed_mul op (s.erase i).val fiber (base i) _

private theorem foldMonomial_derivative_aux [AddCommMonoid A] (D : A →+ A)
    (hD : ∀ a b, D (op a b) = op (D a) b + op a (D b))
    (hzero : ∀ a, op 0 a = 0)
    (hadd : ∀ a b c, op a (b+c) = op a b + op a c)
    (base fiber : I → A) (seed : A) (hz : D seed = 0)
    (m : I →₀ ℕ) (s active : Finset I) (hs : s ⊆ m.support)
    (hb : ∀ i, D (base i) = 0)
    (hf : ∀ i ∈ s, D (fiber i) = if i ∈ active then base i else 0) :
    D (foldMonomial op base fiber seed m s) =
      ∑ i ∈ active ∩ s, foldMonomial op base fiber seed m (s.erase i) := by
  let e := ((m - fiberIndicator s).toMultiset.map base).fold op seed
  have he : D e = 0 := fold_closed op D hD hzero _ _ _ hz (fun i _ => hb i)
  change D ((s.val.map fiber).fold op e) = _
  rw [fold_finset_derivative op D hD hzero s fiber e he hadd]
  calc
    _ = ∑ i ∈ s, if i ∈ active then foldMonomial op base fiber seed m (s.erase i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hf i hi]
      by_cases h : i ∈ active
      · simp only [h, ite_true]
        exact (foldMonomial_replace op base fiber seed m s hs i hi).symm
      · simp [h, hzero]
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]

end ReplacingFactor

/-- Differentiate the seed and surviving factors by Leibniz. A transgressing
fiber factor is replaced by its paired base factor in each summand. -/
theorem foldMonomial_derivative : Expected.foldMonomialDerivative := by
  intro I A _ _ op _ _ D hD hzero hadd base fiber seed hz m s active hs hb hf
  exact foldMonomial_derivative_aux op D hD hzero hadd base fiber seed hz m s active hs hb hf

omit [DecidableEq ι] in
private theorem sum_baseFactors (d : ι → ℕ) (m : ι →₀ ℕ) (s : Finset ι) :
    ((baseFactors m s).map (fun i => (d i : ℤ) + 1)).sum =
      weight d (m - fiberIndicator s) := by
  let e := m - fiberIndicator s
  let g : ι → ℤ := fun i => (d i : ℤ) + 1
  let L := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom g)
  change L e.toMultiset = weight d e
  rw [Finsupp.toMultiset_apply]
  unfold weight Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul]
  change e i • ({g i} : Multiset ℤ).sum = g i * (e i : ℤ)
  rw [Multiset.sum_singleton, nsmul_eq_mul, mul_comm]

theorem factorDegrees : Expected.factorDegrees := by
  intro ι _ d
  constructor
  · intro r p q a
    obtain ⟨_, hs, hq, hp⟩ := a.2.property
    refine ⟨?_, hq⟩
    rw [sum_baseFactors]
    have hw := weight_add d (a.1 - fiberIndicator a.2.val) (fiberIndicator a.2.val)
    rw [tsub_add_cancel_of_le ((fiberIndicator_le _ _).mpr hs), weight_indicator, hq] at hw
    omega
  · intro r p q a
    have hlen : length (r+1) = length r + 1 := by unfold length; omega
    obtain ⟨hs, hsub, _, _⟩ := a.2.property
    refine ⟨?_, ?_⟩
    · intro i hi
      have hmem : i ∈ (a.1 - fiberIndicator a.2.val).support :=
        (Finsupp.mem_toMultiset _ _).mp hi
      have hge := hs i (Finsupp.support_tsub hmem)
      omega
    · intro i hi
      have hge := hs i (hsub hi)
      omega

end JointGeometry.TransgressiveComparisonModel.Koszul
