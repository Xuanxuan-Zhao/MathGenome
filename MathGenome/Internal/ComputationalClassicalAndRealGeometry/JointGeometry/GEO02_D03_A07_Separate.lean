import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Separate
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Order.Interval.Finset.Nat

namespace JointGeometry.GEO02_D03_A07_Separate

open MvPolynomial JointGeometry.GroebnerCones
private theorem endpoint_attained : Spec.endpointAttained :=
  @JointGeometry.GEO02_D03_A07_Cones.endpoint_attained

private theorem endpoint_eq_start_of_empty : Spec.endpointEmpty :=
  @JointGeometry.GEO02_D03_A07_Cones.endpoint_eq_start_of_empty

universe u v

variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

private theorem degree_at_least_iff [Fintype ι] (s : ℕ) (cones : ι → Cone K n)
    (hs : IsStandard s cones) {i d : ℕ} (hi : 0 < i) :
    (∃ j, i ≤ (cones j).dimension ∧ (cones j).baseDegree = d) ↔
      s ≤ d ∧ d < endpoint s cones i := by
  by_cases h : ∃ j, i ≤ (cones j).dimension
  · obtain ⟨k, hk, hep, hmax⟩ := endpoint_attained s cones i h
    rw [hep]
    have hk' := hs k (hi.trans_le hk)
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(hs j (hi.trans_le hj)).1, Nat.lt_succ_of_le (hmax j hj)⟩
    · rintro ⟨hd, hdk⟩
      obtain ⟨j, hjd, hj⟩ := hk'.2 d hd (Nat.le_of_lt_succ hdk)
      exact ⟨j, hk.trans hj, hjd⟩
  · rw [endpoint_eq_start_of_empty s cones i (fun j => Nat.lt_of_not_ge (fun hj => h ⟨j, hj⟩))]
    exact ⟨fun ⟨j, hj, _⟩ => (h ⟨j, hj⟩).elim, fun ⟨h₁, h₂⟩ => (h₂.not_ge h₁).elim⟩

private theorem start_le_endpoint [Fintype ι] (s : ℕ) (cones : ι → Cone K n)
    (hs : IsStandard s cones) {i : ℕ} (hi : 0 < i) :
    s ≤ endpoint s cones i := by
  by_cases h : ∃ j, i ≤ (cones j).dimension
  · obtain ⟨j, hj, he, _⟩ := endpoint_attained s cones i h
    rw [he]
    exact (hs j (hi.trans_le hj)).1.trans (Nat.le_succ _)
  · rw [endpoint_eq_start_of_empty s cones i (fun j => Nat.lt_of_not_ge (fun hj => h ⟨j, hj⟩))]

theorem endpoint_antitone : SeparateSpec.endpointAntitone := by
  intro K _ n ι _ s cones i j hs hi hij
  by_cases h : ∃ k, j ≤ (cones k).dimension
  · obtain ⟨k, hk, he, _⟩ := endpoint_attained s cones j h
    rw [he]
    exact (degree_at_least_iff s cones hs hi).mp ⟨k, hij.trans hk, rfl⟩ |>.2
  · rw [endpoint_eq_start_of_empty s cones j (fun k => Nat.lt_of_not_ge (fun hk => h ⟨k, hk⟩))]
    exact start_le_endpoint s cones hs hi

theorem dimension_degrees : SeparateSpec.dimensionDegrees := by
  intro K _ n ι _ s cones i d hs he hi
  have hlo := degree_at_least_iff s cones hs hi (d := d)
  have hhi := degree_at_least_iff s cones hs (Nat.succ_pos i) (d := d)
  constructor
  · rintro ⟨k, hk, hkd⟩
    obtain ⟨hsd, hdi⟩ := hlo.mp ⟨k, hk.ge, hkd⟩
    refine ⟨Nat.le_of_not_gt (fun hlt => ?_), hdi⟩
    obtain ⟨l, hl, hld⟩ := hhi.mpr ⟨hsd, hlt⟩
    have hkl := he k l (hk ▸ hi) ((Nat.succ_pos _).trans_le hl) (hkd.trans hld.symm)
    subst l
    omega
  · rintro ⟨hdi', hdi⟩
    have hsd := (start_le_endpoint s cones hs (Nat.succ_pos i)).trans hdi'
    obtain ⟨k, hk, hkd⟩ := hlo.mpr ⟨hsd, hdi⟩
    refine ⟨k, le_antisymm (Nat.le_of_not_gt (fun hlt => ?_)) hk, hkd⟩
    exact (hhi.mp ⟨k, hlt, hkd⟩).2.not_ge hdi'

private def lowerCone (A : Cone K n) (x : Fin n) : Cone K n where
  base := A.base
  freeVars := A.freeVars.erase x
  base_ne_zero := A.base_ne_zero
  base_homogeneous := A.base_homogeneous

private noncomputable def shiftedCone (A : Cone K n) (x : Fin n) : Cone K n where
  base := A.base * X x
  freeVars := A.freeVars
  base_ne_zero := mul_ne_zero A.base_ne_zero (X_ne_zero x)
  base_homogeneous := by
    rw [totalDegree_mul_of_isDomain A.base_ne_zero (X_ne_zero x), totalDegree_X]
    exact A.base_homogeneous.mul (isHomogeneous_X K x)

private theorem mem_cone (A : Cone K n) (p : MvPolynomial (Fin n) K) :
    p ∈ A.submodule ↔ ∃ q ∈ supported K (↑A.freeVars : Set (Fin n)), A.base * q = p := by
  rw [supported_eq_range_rename]
  change (∃ q : MvPolynomial (↥A.freeVars) K, A.base * rename Subtype.val q = p) ↔ _
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩

private theorem split_supported {U : Finset (Fin n)} (x : Fin n)
    (q : MvPolynomial (↥U) K) :
    ∃ l ∈ supported K (↑(U.erase x) : Set (Fin n)),
      ∃ r ∈ supported K (↑U : Set (Fin n)), rename Subtype.val q = l + X x * r := by
  have hrename (p : MvPolynomial (↥U) K) :
      rename Subtype.val p ∈ supported K (↑U : Set (Fin n)) := by
    rw [supported_eq_range_rename]
    exact ⟨p, rfl⟩
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a, (supported K _).algebraMap_mem a, 0, (supported K _).zero_mem, ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨l, hl, r, hr, he⟩ := hp
    obtain ⟨l', hl', r', hr', he'⟩ := hq
    refine ⟨l + l', add_mem hl hl', r + r', add_mem hr hr', ?_⟩
    rw [map_add, he, he', mul_add]
    abel
  | mul_X p y hp =>
    by_cases hy : (y : Fin n) = x
    · refine ⟨0, (supported K _).zero_mem, rename Subtype.val p, hrename p, ?_⟩
      simp [hy, mul_comm]
    · obtain ⟨l, hl, r, hr, he⟩ := hp
      have hyl : (X y.val : MvPolynomial (Fin n) K) ∈
          supported K (↑(U.erase x) : Set (Fin n)) :=
        X_mem_supported.mpr (Finset.mem_erase.mpr ⟨hy, y.property⟩)
      have hyr : (X y.val : MvPolynomial (Fin n) K) ∈ supported K (↑U : Set (Fin n)) :=
        X_mem_supported.mpr y.property
      refine ⟨l * X y.val, mul_mem hl hyl, r * X y.val, mul_mem hr hyr, ?_⟩
      rw [map_mul, rename_X, he, add_mul, mul_assoc]

private theorem split_submodule (A : Cone K n) {x : Fin n} (hx : x ∈ A.freeVars) :
    (lowerCone A x).submodule ⊔ (shiftedCone A x).submodule = A.submodule ∧
      Disjoint (lowerCone A x).submodule (shiftedCone A x).submodule := by
  classical
  constructor
  · apply le_antisymm
    · apply sup_le
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := (mem_cone _ _).mp hp
        exact (mem_cone _ _).mpr ⟨q, supported_mono (Finset.erase_subset _ _) hq, rfl⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := (mem_cone _ _).mp hp
        exact (mem_cone _ _).mpr ⟨X x * q, mul_mem (X_mem_supported.mpr hx) hq,
          (mul_assoc _ _ _).symm⟩
    · intro p hp
      change ∃ q : MvPolynomial (↥A.freeVars) K, A.base * rename Subtype.val q = p at hp
      obtain ⟨q, rfl⟩ := hp
      obtain ⟨l, hl, r, hr, he⟩ := split_supported x q
      rw [he, mul_add, ← mul_assoc]
      exact Submodule.add_mem_sup ((mem_cone _ _).mpr ⟨l, hl, rfl⟩)
        ((mem_cone _ _).mpr ⟨r, hr, rfl⟩)
  · rw [Submodule.disjoint_def]
    intro p hp₁ hp₂
    obtain ⟨l, hl, rfl⟩ := (mem_cone _ _).mp hp₁
    obtain ⟨r, _, he⟩ := (mem_cone _ _).mp hp₂
    change A.base * X x * r = A.base * l at he
    rw [mul_assoc] at he
    have hlr := mul_left_cancel₀ A.base_ne_zero he
    let ev : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      aeval (fun y => if y = x then 0 else X y)
    have hevx : ev (X x) = 0 := by simp [ev]
    have hevl : ev l = l := by
      rw [supported_eq_range_rename] at hl
      obtain ⟨q, rfl⟩ := hl
      change aeval _ (rename Subtype.val q) = _
      rw [aeval_rename, rename_eq_aeval]
      congr 2
      funext y
      have hy : y.val ≠ x := (Finset.mem_erase.mp y.property).1
      simp [hy]
    have hzero : l = 0 := by
      rw [← hevl, ← hlr, map_mul, hevx, zero_mul]
    simp [hzero]


private noncomputable def splitFamily (cones : ι → Cone K n) (a : ι) (x : Fin n) :
    Option ι → Cone K n := by
  classical
  exact fun j => j.elim (lowerCone (cones a) x)
    (fun j => if j = a then shiftedCone (cones a) x else cones j)

@[simp] private theorem split_none (cones : ι → Cone K n) (a : ι) (x : Fin n) :
    splitFamily cones a x none = lowerCone (cones a) x := rfl

@[simp] private theorem split_some_self (cones : ι → Cone K n) (a : ι) (x : Fin n) :
    splitFamily cones a x (some a) = shiftedCone (cones a) x := by
  simp [splitFamily]

@[simp] private theorem split_some_of_ne (cones : ι → Cone K n) {a j : ι} (x : Fin n)
    (h : j ≠ a) : splitFamily cones a x (some j) = cones j := by
  simp [splitFamily, h]

@[simp] private theorem lower_degree (A : Cone K n) (x : Fin n) :
    (lowerCone A x).baseDegree = A.baseDegree := rfl

private theorem lower_dimension_lt (A : Cone K n) {x : Fin n} (hx : x ∈ A.freeVars) :
    (lowerCone A x).dimension < A.dimension :=
  Finset.card_erase_lt_of_mem hx

@[simp] private theorem shifted_degree (A : Cone K n) (x : Fin n) :
    (shiftedCone A x).baseDegree = A.baseDegree + 1 := by
  change (A.base * X x).totalDegree = A.base.totalDegree + 1
  rw [totalDegree_mul_of_isDomain A.base_ne_zero (X_ne_zero x), totalDegree_X]

@[simp] private theorem shifted_dimension (A : Cone K n) (x : Fin n) :
    (shiftedCone A x).dimension = A.dimension := rfl

private theorem split_decomposition [Fintype ι] {cones : ι → Cone K n}
    {W : Submodule K (MvPolynomial (Fin n) K)} (hd : IsConeDecomposition cones W)
    {a : ι} {x : Fin n} (hx : x ∈ (cones a).freeVars) :
    IsConeDecomposition (splitFamily cones a x) W := by
  classical
  let A := (lowerCone (cones a) x).submodule
  let B := (shiftedCone (cones a) x).submodule
  let G (j : ι) := (cones j).submodule
  let H (j : Option ι) := (splitFamily cones a x j).submodule
  let R := ⨆ j, ⨆ (_ : j ≠ a), G j
  obtain ⟨hsup, hdis⟩ := split_submodule (cones a) hx
  change A ⊔ B = G a at hsup
  change Disjoint A B at hdis
  have hnone : H none = A := rfl
  have hsome : H (some a) = B := congrArg Cone.submodule (split_some_self cones a x)
  have hother (j) (hj : j ≠ a) : H (some j) = G j :=
    congrArg Cone.submodule (split_some_of_ne cones x hj)
  have hle (j : Option ι) : H j ≤ G (j.getD a) := by
    cases j with
    | none => exact hnone.le.trans (le_sup_left.trans hsup.le)
    | some j =>
      by_cases hj : j = a
      · subst j
        exact hsome.le.trans (le_sup_right.trans hsup.le)
      · exact (hother j hj).le
  have hR : Disjoint (A ⊔ B) R := hsup ▸ hd.1 a
  have leR (k : ι) (hk : k ≠ a) : G k ≤ R :=
    le_iSup_of_le k (le_iSup (fun _ : k ≠ a => G k) hk)
  have hbound {b : Option ι} {S : Submodule K (MvPolynomial (Fin n) K)}
      (h : ∀ j, j ≠ b → H j ≤ S) : (⨆ j, ⨆ (_ : j ≠ b), H j) ≤ S :=
    iSup_le fun j => iSup_le (h j)
  refine ⟨?_, ?_⟩
  · change iSupIndep H
    intro j
    cases j with
    | none =>
      rw [hnone]
      apply (hdis.disjoint_sup_right_of_disjoint_sup_left hR).mono_right
      apply hbound
      intro k hk
      cases k with
      | none => exact (hk rfl).elim
      | some k =>
        by_cases hka : k = a
        · subst k
          exact hsome.le.trans le_sup_left
        · exact (hother k hka).le.trans ((leR k hka).trans le_sup_right)
    | some j =>
      by_cases hj : j = a
      · subst j
        rw [hsome]
        apply (hdis.symm.disjoint_sup_right_of_disjoint_sup_left
          (sup_comm A B ▸ hR)).mono_right
        apply hbound
        intro k hk
        cases k with
        | none => exact hnone.le.trans le_sup_left
        | some k =>
          have hka : k ≠ a := fun he => hk (congrArg some he)
          exact (hother k hka).le.trans ((leR k hka).trans le_sup_right)
      · rw [hother j hj]
        apply (hd.1 j).mono_right
        apply hbound
        intro k hk
        have hkj : k.getD a ≠ j := by
          cases k with
          | none => exact fun h => hj h.symm
          | some k => exact fun he => hk (congrArg some he)
        exact (hle k).trans (le_iSup_of_le (k.getD a) (le_iSup (fun _ : k.getD a ≠ j => G (k.getD a)) hkj))
  · change (⨆ j, H j) = W
    rw [← hd.2]
    apply le_antisymm
    · exact iSup_le fun j => (hle j).trans (le_iSup G (j.getD a))
    · apply iSup_le
      intro j
      by_cases hj : j = a
      · subst j
        change G a ≤ _
        rw [← hsup]
        exact sup_le (hnone.ge.trans (le_iSup H none)) (hsome.ge.trans (le_iSup H (some a)))
      · exact (hother j hj).ge.trans (le_iSup H (some j))

private theorem split_standard {s : ℕ} {cones : ι → Cone K n}
    (hs : IsStandard s cones) {a b : ι} (hab : a ≠ b)
    (hdegree : (cones a).baseDegree = (cones b).baseDegree)
    (hdim : (cones a).dimension ≤ (cones b).dimension)
    {x : Fin n} (hx : x ∈ (cones a).freeVars) :
    IsStandard s (splitFamily cones a x) := by
  let F := splitFamily cones a x
  have hkeep (j : ι) : ∃ k, (F k).baseDegree = (cones j).baseDegree ∧
      (cones j).dimension ≤ (F k).dimension := by
    by_cases hj : j = a
    · subst j
      exact ⟨some b, by simpa [F, hab.symm] using hdegree.symm, by simpa [F, hab.symm]⟩
    · exact ⟨some j, by simp [F, hj]⟩
  have inheritWitnesses (j : ι) (p : ℕ) (hp : 0 < p) (hpj : p ≤ (cones j).dimension) :
      s ≤ (cones j).baseDegree ∧ ∀ d, s ≤ d → d ≤ (cones j).baseDegree →
        ∃ k, (F k).baseDegree = d ∧ p ≤ (F k).dimension := by
    obtain ⟨hstart, hdegrees⟩ := hs j (hp.trans_le hpj)
    refine ⟨hstart, fun d hd hdj => ?_⟩
    obtain ⟨l, hld, hjl⟩ := hdegrees d hd hdj
    obtain ⟨k, hkl, hlk⟩ := hkeep l
    exact ⟨k, hkl.trans hld, hpj.trans (hjl.trans hlk)⟩
  intro j hj
  cases j with
  | none =>
    simpa [F] using inheritWitnesses a _ hj (lower_dimension_lt (cones a) hx).le
  | some j =>
    by_cases hja : j = a
    · subst j
      have ha : 0 < (cones a).dimension := by simpa using hj
      obtain ⟨hstart, hdegrees⟩ := inheritWitnesses a _ ha le_rfl
      simp only [split_some_self, shifted_degree, shifted_dimension]
      refine ⟨hstart.trans (Nat.le_succ _), fun d hd hda => ?_⟩
      by_cases h : d ≤ (cones a).baseDegree
      · exact hdegrees d hd h
      · have hnext : d = (cones a).baseDegree + 1 := by omega
        exact ⟨some a, by simp [hnext]⟩
    · simp only [split_some_of_ne _ _ hja] at hj ⊢
      exact inheritWitnesses j _ hj le_rfl

private theorem split_dominates (cones : ι → Cone K n) (a : ι) (x : Fin n) (j : ι) :
    (cones j).baseDegree ≤ (splitFamily cones a x (some j)).baseDegree := by
  by_cases h : j = a
  · subst j
    simp
  · simp [h]


/-- Only cones meeting the dimension threshold are compared. -/
private def ExactFrom (p : ℕ) (cones : ι → Cone K n) : Prop :=
  ∀ a b, p ≤ (cones a).dimension → p ≤ (cones b).dimension →
    (cones a).baseDegree = (cones b).baseDegree → a = b

private theorem split_exact_above {cones : ι → Cone K n} {a : ι} {p : ℕ}
    (ha : (cones a).dimension = p) (he : ExactFrom (p + 1) cones)
    {x : Fin n} (hx : x ∈ (cones a).freeVars) :
    ExactFrom (p + 1) (splitFamily cones a x) := by
  have hlow := lower_dimension_lt (cones a) hx
  have unchanged (j : Option ι) (hj : p + 1 ≤ (splitFamily cones a x j).dimension) :
      ∃ k, j = some k ∧ splitFamily cones a x j = cones k := by
    cases j with
    | none =>
      rw [split_none] at hj
      omega
    | some j =>
      by_cases hja : j = a
      · subst j
        simp [ha] at hj
      · exact ⟨j, rfl, split_some_of_ne cones x hja⟩
  intro j k hj hk hjk
  obtain ⟨l, rfl, hl⟩ := unchanged j hj
  obtain ⟨m, rfl, hm⟩ := unchanged k hk
  rw [hl] at hj
  rw [hm] at hk
  rw [hl, hm] at hjk
  exact congrArg some (he l m hj hk hjk)

private def active [Fintype ι] (p : ℕ) (cones : ι → Cone K n) : Finset ι :=
  Finset.univ.filter fun j => p ≤ (cones j).dimension

@[simp] private theorem mem_active [Fintype ι] {p : ℕ} {cones : ι → Cone K n} {j : ι} :
    j ∈ active p cones ↔ p ≤ (cones j).dimension := by
  simp [active]

private theorem active_split [Fintype ι] {p : ℕ} {cones : ι → Cone K n} {a : ι}
    (ha : (cones a).dimension = p) {x : Fin n} (hx : x ∈ (cones a).freeVars) :
    active p (splitFamily cones a x) =
      (active p cones).map ⟨some, Option.some_injective _⟩ := by
  ext j
  cases j with
  | none =>
    have hl : ¬ p ≤ (lowerCone (cones a) x).dimension :=
      Nat.not_le.mpr (ha ▸ lower_dimension_lt (cones a) hx)
    simp [hl]
  | some j =>
    by_cases hja : j = a
    · subst j
      simp
    · simp [hja]

private theorem active_degree_bound [Fintype ι] {p s : ℕ} {cones : ι → Cone K n}
    (hp : 0 < p) (hs : IsStandard s cones) {j : ι} (hj : j ∈ active p cones) :
    (cones j).baseDegree < s + (active p cones).card := by
  have hdim := mem_active.mp hj
  obtain ⟨hsj, hwitness⟩ := hs j (hp.trans_le hdim)
  have hsub : Finset.Icc s (cones j).baseDegree ⊆
      (active p cones).image (fun k => (cones k).baseDegree) := by
    intro d hd
    obtain ⟨k, hkd, hjk⟩ := hwitness d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
    exact Finset.mem_image.mpr ⟨k, mem_active.mpr (hdim.trans hjk), hkd⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc] at hcard
  omega

private def degreeDeficit [Fintype ι] (B p : ℕ) (cones : ι → Cone K n) : ℕ :=
  ∑ j ∈ active p cones, (B - (cones j).baseDegree)

private theorem split_deficit_lt [Fintype ι] {B p : ℕ} {cones : ι → Cone K n} {a : ι}
    (ha : (cones a).dimension = p) (hB : (cones a).baseDegree < B)
    {x : Fin n} (hx : x ∈ (cones a).freeVars) :
    degreeDeficit B p (splitFamily cones a x) < degreeDeficit B p cones := by
  classical
  have ham : a ∈ active p cones := mem_active.mpr ha.ge
  unfold degreeDeficit
  rw [active_split ha hx, Finset.sum_map]
  change (∑ j ∈ active p cones, (B - (splitFamily cones a x (some j)).baseDegree)) < _
  rw [← Finset.sum_erase_add _ _ ham, ← Finset.sum_erase_add _ (fun j => B - (cones j).baseDegree) ham]
  have heq : (∑ j ∈ (active p cones).erase a, (B - (splitFamily cones a x (some j)).baseDegree)) =
      ∑ j ∈ (active p cones).erase a, (B - (cones j).baseDegree) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [split_some_of_ne cones x (Finset.mem_erase.mp hj).1]
  rw [heq, split_some_self, shifted_degree]
  omega

private theorem reindex [Fintype ι] {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    {s p : ℕ} {W : Submodule K (MvPolynomial (Fin n) K)} {cones : ι → Cone K n}
    (hd : IsConeDecomposition cones W) (hs : IsStandard s cones) (he : ExactFrom p cones) :
    IsConeDecomposition (cones ∘ e) W ∧ IsStandard s (cones ∘ e) ∧ ExactFrom p (cones ∘ e) ∧
      (∀ j, ∃ k, (cones j).baseDegree ≤ ((cones ∘ e) k).baseDegree) := by
  refine ⟨⟨hd.1.comp e.injective, ?_⟩, ?_, ?_, ?_⟩
  · exact (e.surjective.iSup_comp (fun j => (cones j).submodule)).trans hd.2
  · intro j hj
    obtain ⟨hj', hdj⟩ := hs (e j) hj
    refine ⟨hj', fun d h₁ h₂ => ?_⟩
    obtain ⟨k, hkd, hjk⟩ := hdj d h₁ h₂
    exact ⟨e.symm k, by simpa, by simpa⟩
  · intro a b ha hb hab
    exact e.injective (he (e a) (e b) ha hb hab)
  · intro j
    exact ⟨e.symm j, by simp⟩

/-- A stage keeps the number of cones of dimension at least `p` fixed. Standardness
bounds their degrees by the starting degree plus that count, so their total
deficit from this bound strictly decreases at every collision split. -/
private theorem separate_dimension (p s : ℕ) (hp : 0 < p)
    (W : Submodule K (MvPolynomial (Fin n) K)) (B t : ℕ) :
    ∀ (ι : Type v) [Fintype ι] (cones : ι → Cone K n),
    IsConeDecomposition cones W → IsStandard s cones → ExactFrom (p + 1) cones →
    s + (active p cones).card ≤ B → degreeDeficit B p cones = t →
    ∃ m, ∃ F : Fin m → Cone K n,
      IsConeDecomposition F W ∧ IsStandard s F ∧ ExactFrom p F ∧
        (∀ j, ∃ k, (cones j).baseDegree ≤ (F k).baseDegree) := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ι _ cones hd hs he hB ht
    by_cases hdone : ExactFrom p cones
    · exact ⟨Fintype.card ι, cones ∘ (Fintype.equivFin ι).symm,
        reindex (Fintype.equivFin ι).symm hd hs hdone⟩
    · have hcollision : ∃ a b, a ≠ b ∧ p ≤ (cones a).dimension ∧
          p ≤ (cones b).dimension ∧ (cones a).baseDegree = (cones b).baseDegree := by
        unfold ExactFrom at hdone
        push Not at hdone
        obtain ⟨a, b, ha, hb, hab, hne⟩ := hdone
        exact ⟨a, b, hne, ha, hb, hab⟩
      have hsplit : ∃ a b, a ≠ b ∧ (cones a).dimension = p ∧
          p ≤ (cones b).dimension ∧ (cones a).baseDegree = (cones b).baseDegree := by
        obtain ⟨a, b, hne, ha, hb, hab⟩ := hcollision
        by_cases hae : (cones a).dimension = p
        · exact ⟨a, b, hne, hae, hb, hab⟩
        · have hbe : (cones b).dimension = p := by
            by_contra h
            exact hne (he a b (by omega) (by omega) hab)
          exact ⟨b, a, hne.symm, hbe, ha, hab.symm⟩
      obtain ⟨a, b, hne, ha, hb, hab⟩ := hsplit
      have ha' : 0 < (cones a).dimension := ha ▸ hp
      obtain ⟨x, hx⟩ := Finset.card_pos.mp ha'
      let F := splitFamily cones a x
      have hFcard : (active p F).card = (active p cones).card := by
        simp [F, active_split ha hx]
      have hlt : degreeDeficit B p F < t := by
        rw [← ht]
        have hdeg := active_degree_bound hp hs (mem_active.mpr ha.ge)
        exact split_deficit_lt ha (hdeg.trans_le hB) hx
      obtain ⟨m, G, hGd, hGs, hGe, hGmax⟩ :=
        ih _ hlt (Option ι) F (split_decomposition hd hx)
          (split_standard hs hne hab (ha ▸ hb) hx) (split_exact_above ha he hx)
          (hFcard.symm ▸ hB) rfl
      refine ⟨m, G, hGd, hGs, hGe, fun j => ?_⟩
      obtain ⟨k, hk⟩ := hGmax (some j)
      exact ⟨k, (split_dominates cones a x j).trans hk⟩

private theorem separate_from (r s : ℕ) (W : Submodule K (MvPolynomial (Fin n) K)) :
    ∀ (m : ℕ) (cones : Fin m → Cone K n),
    IsConeDecomposition cones W → IsStandard s cones → ExactFrom (r + 1) cones →
    ∃ l, ∃ F : Fin l → Cone K n,
      IsConeDecomposition F W ∧ IsStandard s F ∧ IsExact F ∧
        (∀ j, ∃ k, (cones j).baseDegree ≤ (F k).baseDegree) := by
  induction r with
  | zero =>
    intro m cones hd hs he
    exact ⟨m, cones, hd, hs, he, fun j => ⟨j, le_rfl⟩⟩
  | succ r ih =>
    intro m cones hd hs he
    let B := s + (active (r + 1) cones).card
    obtain ⟨l, F, hFd, hFs, hFe, hFmax⟩ :=
      separate_dimension (r + 1) s (Nat.succ_pos _) W B
        (degreeDeficit B (r + 1) cones) (Fin m) cones hd hs he le_rfl rfl
    obtain ⟨k, G, hGd, hGs, hGe, hGmax⟩ := ih l F hFd hFs hFe
    refine ⟨k, G, hGd, hGs, hGe, fun j => ?_⟩
    obtain ⟨q, hq⟩ := hFmax j
    obtain ⟨j', hj'⟩ := hGmax q
    exact ⟨j', hq.trans hj'⟩

theorem exact_standard : SeparateSpec.exactStandard := by
  classical
  intro K _ n ι _ s cones W hd hs
  by_cases h : IsEmpty ι
  · have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr h
    have he : ExactFrom 1 cones := fun j => (h.false j).elim
    obtain ⟨hd', hs', he', hmax⟩ := reindex (Fintype.equivFin ι).symm hd hs he
    exact ⟨_, _, hd', hs', he', hmax, fun _ => hcard⟩
  · have he : ExactFrom (n + 1) cones := by
      intro j _ hj
      have hdim : (cones j).dimension ≤ n := by
        simpa [Cone.dimension] using (cones j).freeVars.card_le_univ
      omega
    obtain ⟨hd', hs', he', hmax⟩ := reindex (Fintype.equivFin ι).symm hd hs he
    obtain ⟨m, F, hFd, hFs, hFe, hFmax⟩ := separate_from n s W _ _ hd' hs' he'
    refine ⟨m, F, hFd, hFs, hFe, ?_, fun h' => (h h').elim⟩
    intro j
    obtain ⟨k, hk⟩ := hmax j
    obtain ⟨l, hl⟩ := hFmax k
    exact ⟨l, hk.trans hl⟩

end JointGeometry.GEO02_D03_A07_Separate
