import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeTags
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.MvPolynomial.Coeff

open scoped BigOperators

namespace LocalUniformity.InvPolarizeTags

open InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec GradedSpec
open Classical InvSizeSpec

noncomputable section

universe u v

private theorem monomial_diagonal {t : ℕ} (α : Fin (t + 1) → ℕ) (x : Fin 2 → ℝ) :
    monomial α (diagonal (t := t) x) = monomial (weight α) x := by
  unfold monomial
  rw [Fin.prod_univ_succ, Fin.prod_univ_two]
  simp only [diagonal, Fin.cons_zero, Fin.cons_succ, weight,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.prod_pow_eq_pow_sum]

theorem diagonal_lift : diagonalStatement.{u,v} := by
  intro N t L p x
  funext a
  simp only [polarizedLog, substituteTags]
  by_cases h : index a ∈ squareFree t
  · simp only [h]
    rw [monomial_diagonal]
    change _ = factorialWeight (index a) •
      (monomial (weight (index a)) x •
        (⟨p.coefficient (weightTag a).val, p.mem_layer (weightTag a).val⟩ :
          L.layer (weight (index a))))
    rw [smul_smul, mul_comm]
    rfl
  · simp [h]


private theorem substituteTags_supported {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} (x : Model L) :
    substituteTags (L := L) x ∈ supported (slotFiltration L) (squareFree t : Set _) := by
  ext i
  by_cases hi : index i ∈ squareFree t
  · have hn : index i ∉ (squareFree t : Set (Fin (t + 1) → ℕ))ᶜ := fun h => h hi
    simp only [project, LinearMap.pi_apply, ite_eq_right hn, LinearMap.zero_apply]
    rfl
  · have hn : index i ∈ (squareFree t : Set (Fin (t + 1) → ℕ))ᶜ := hi
    simp only [project, LinearMap.pi_apply, hn, ite_true, LinearMap.proj_apply]
    simp [substituteTags, hi]

private theorem squareFreeMultinomial {r : ℕ} (d : Fin r →₀ ℕ) (hd : ∀ i, d i ≤ 1) :
    d.multinomial = (d.sum fun _ n => n).factorial := by
  have hprod : (∏ i ∈ d.support, (d i).factorial) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have h := hd i
    interval_cases hdi : d i <;> rfl
  have h := Nat.multinomial_spec d.support (d : Fin r → ℕ)
  rw [hprod, one_mul, ← Finsupp.multinomial_eq] at h
  exact h

/-- The generating polynomial for the substitution of the two input tags. -/
private def tagPolynomial {t : ℕ} (a : Fin 2 → ℕ) :
    MvPolynomial (Fin (t + 1)) ℝ :=
  MvPolynomial.X 0 ^ a 0 *
    (∑ i : Fin (t + 1), (if i = 0 then (0 : ℝ) else 1) • MvPolynomial.X i) ^ a 1

private theorem tagPolynomial_add {t : ℕ} (a b : Fin 2 → ℕ) :
    tagPolynomial (t := t) (a + b) = tagPolynomial a * tagPolynomial b := by
  simp only [tagPolynomial, Pi.add_apply, pow_add]
  ring

private theorem squareFree_tail_coeff {t : ℕ} (d : Fin (t + 1) →₀ ℕ)
    (hd : ∀ i, d i ≤ 1) (n : ℕ) :
    (((∑ i : Fin (t + 1), (if i = 0 then (0 : ℝ) else 1) • MvPolynomial.X i) ^ n).coeff d) =
      if d 0 = 0 ∧ (∑ i : Fin t, d i.succ) = n then (n.factorial : ℝ) else 0 := by
  rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype, squareFreeMultinomial d hd]
  have hsum : d.sum (fun _ m => m) = d 0 + ∑ i : Fin t, d i.succ := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
  rw [hsum, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, one_pow, Finset.prod_const_one, mul_one]
  by_cases h0 : d 0 = 0
  · simp only [h0, pow_zero, zero_add, true_and]
    split_ifs with h <;> simp [h]
  · simp [h0, zero_pow h0]

private theorem tagPolynomial_coeff {t : ℕ} (a : Fin 2 → ℕ) (d : Fin (t + 1) →₀ ℕ)
    (hd : ∀ i, d i ≤ 1) :
    (tagPolynomial a).coeff d =
      if a = weight (fun i => d i) then factorialWeight (fun i => d i) else 0 := by
  rw [tagPolynomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  have hle : Finsupp.single (0 : Fin (t + 1)) (a 0) ≤ d ↔ a 0 ≤ d 0 := by
    constructor
    · intro h
      simpa using h 0
    · intro h i
      by_cases hi : i = 0
      · simpa [hi] using h
      · simp [Finsupp.single_eq_of_ne hi]
  have heq : a = weight (fun i => d i) ↔ a 0 = d 0 ∧ a 1 = ∑ i : Fin t, d i.succ := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · intro ⟨h₀, h₁⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
  simp only [hle, heq]
  by_cases h₀ : a 0 ≤ d 0
  · rw [ite_eq_left h₀, one_mul]
    let e : Fin (t + 1) →₀ ℕ := d - Finsupp.single 0 (a 0)
    have hs : ∀ i : Fin (t + 1), e i ≤ 1 := fun i =>
      (Nat.sub_le _ _).trans (hd i)
    change _ = _
    rw [squareFree_tail_coeff e hs]
    have hhead : e 0 = d 0 - a 0 := by simp [e]
    have htail (i : Fin t) : e i.succ = d i.succ := by
      simp [e, Finsupp.single_eq_of_ne i.succ_ne_zero]
    simp_rw [hhead, htail, Nat.sub_eq_zero_iff_le]
    by_cases h : a 0 = d 0
    · simp only [h, le_refl, true_and]
      by_cases h' : a 1 = ∑ i : Fin t, d i.succ
      · rw [h']
        simp [factorialWeight, weight]
      · simp [h', Ne.symm h']
    · have h' : ¬ d 0 ≤ a 0 := fun h' => h (Nat.le_antisymm h₀ h')
      simp [h, h']
  · have h : a 0 ≠ d 0 := fun h => h₀ h.le
    rw [ite_eq_right h₀, ite_eq_right (fun hc => h hc.1)]


section TagSubstitution

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ}
variable {L : Filtration N (inputDegree t)}

private def splitEntry (x : Model L) (d : Fin (t + 1) →₀ ℕ) : N.Algebra :=
  ∑ a : Tag (inputDegree t), (tagPolynomial (t := t) (index a)).coeff d • (x a : N.Algebra)

private theorem splitEntry_zero (x : Model L) :
    splitEntry x (0 : Fin (t + 1) →₀ ℕ) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [tagPolynomial_coeff _ _ (by simp)]
  have hz : weight (fun _ : Fin (t + 1) => 0) = 0 := by
    funext i
    fin_cases i <;> simp [weight]
  simp only [Finsupp.zero_apply, hz, a.property.2, ite_false, zero_smul]

private def slotExponent (a : Tag (slotDegree t)) : Fin (t + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (index a)

private theorem slotExponent_apply (a : Tag (slotDegree t)) (i : Fin (t + 1)) :
    slotExponent a i = index a i := rfl

private theorem slotExponent_injective : Function.Injective (slotExponent (t := t)) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.symm.injective h

private theorem splitEntry_tag (x : Model L) (a : Tag (slotDegree t))
    (ha : index a ∈ squareFree t) :
    splitEntry x (slotExponent a) =
      (substituteTags (L := L) x a : N.Algebra) := by
  unfold splitEntry
  rw [Finset.sum_eq_single_of_mem (weightTag a) (Finset.mem_univ _)]
  · rw [tagPolynomial_coeff _ _ (fun i => ha i)]
    have hw : index (weightTag a) = weight (fun i => index a i) := rfl
    simp [substituteTags, slotExponent_apply, ha, hw]
  · intro b _ hb
    rw [tagPolynomial_coeff _ _ (fun i => ha i)]
    have hne : index b ≠ weight (index a) := fun he =>
      hb (Subtype.ext (Subtype.ext he))
    simp [slotExponent_apply, hne]

private def splitTag (d : Fin (t + 1) →₀ ℕ) (hd : ∀ i, d i ≤ 1)
    (hn : d ≠ 0) : Tag (slotDegree t) :=
  ⟨⟨d, (slotDegree t).totalDegree_le _ (weight_squareFree hd)⟩,
    weight_squareFree hd, fun h => hn (Finsupp.ext fun i => congrFun h i)⟩

private theorem splitTag_exponent (d : Fin (t + 1) →₀ ℕ) (hd : ∀ i, d i ≤ 1)
    (hn : d ≠ 0) : slotExponent (splitTag d hd hn) = d := by
  ext i
  rfl

private theorem bracket_splitEntry (x y : Model L) (d : Fin (t + 1) →₀ ℕ)
    (hd : ∀ i, d i ≤ 1) :
    splitEntry (bracket L x y) d =
      ∑ z ∈ Finset.antidiagonal d, ⁅splitEntry x z.1, splitEntry y z.2⁆ := by
  classical
  simp only [splitEntry]
  simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, smul_smul]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← MvPolynomial.coeff_mul, ← tagPolynomial_add]
  let F (a b : Tag (inputDegree t)) (c : Tag (inputDegree t)) : N.Algebra :=
    if index a + index b = index c then
      (tagPolynomial (t := t) (index c)).coeff d • ⁅(x a : N.Algebra), (y b : N.Algebra)⁆
    else 0
  have hgate (a b : Tag (inputDegree t)) :
      (tagPolynomial (t := t) (index a + index b)).coeff d •
          ⁅(x a : N.Algebra), (y b : N.Algebra)⁆ = ∑ c : Tag (inputDegree t), F a b c := by
    by_cases h : index a + index b = weight (fun i => d i)
    · have hD := weight_squareFree (t := t) hd
      have hn : index a + index b ≠ 0 := by
        intro hz
        apply a.property.2
        funext i
        have hi := congrFun hz i
        change index a i + index b i = 0 at hi
        exact (Nat.add_eq_zero_iff.mp hi).1
      have hm : index a + index b ∈ (inputDegree t).indices := h ▸ hD
      let c : Tag (inputDegree t) :=
        ⟨⟨index a + index b, (inputDegree t).totalDegree_le _ hm⟩, hm, hn⟩
      have hc : index c = index a + index b := rfl
      rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
      · simp [F, hc]
      · intro c' _ hne
        have hh : index a + index b ≠ index c' := fun he =>
          hne (Subtype.ext (Subtype.ext (he.symm.trans hc.symm)))
        simp [F, hh]
    · rw [tagPolynomial_coeff _ _ hd, ite_eq_right h, zero_smul]
      symm
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : index a + index b = index c
      · have hc' : index c ≠ weight (fun i => d i) := fun he => h (hc.trans he)
        simp [F, hc, tagPolynomial_coeff _ _ hd, hc']
      · simp [F, hc]
  simp_rw [hgate]
  simp only [bracket, Submodule.coe_mk, Finset.smul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : index a + index b = index c <;> simp [F, h]

private theorem substituteTags_bracket (x y : Model L) :
    substituteTags (L := L) (bracket L x y) =
      project (slotFiltration L) (squareFree t : Set _)
        (bracket (slotFiltration L) (substituteTags (L := L) x) (substituteTags (L := L) y)) := by
  classical
  funext c
  apply Subtype.ext
  by_cases hc : index c ∈ squareFree t
  · have hm : index c ∈ (squareFree t : Set (Fin (t + 1) → ℕ)) := hc
    simp only [project, LinearMap.pi_apply, ite_eq_left hm, LinearMap.proj_apply]
    rw [← splitEntry_tag (bracket L x y) c hc, bracket_splitEntry _ _ _ (fun i => hc i)]
    let emb : Tag (slotDegree t) × Tag (slotDegree t) ↪
        (Fin (t + 1) →₀ ℕ) × (Fin (t + 1) →₀ ℕ) :=
      ⟨fun p => (slotExponent p.1, slotExponent p.2), fun _ _ h =>
        Prod.ext (slotExponent_injective (congrArg Prod.fst h))
          (slotExponent_injective (congrArg Prod.snd h))⟩
    let pairs : Finset (Tag (slotDegree t) × Tag (slotDegree t)) :=
      Finset.univ.filter (fun p => index p.1 + index p.2 = index c)
    have hpairs : pairs.map emb ⊆ Finset.antidiagonal (slotExponent c) := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
      have h := (Finset.mem_filter.mp hp).2
      apply Finset.mem_antidiagonal.mpr
      ext i
      exact congrFun h i
    rw [← Finset.sum_subset hpairs]
    · rw [Finset.sum_map]
      change _ = ∑ a : Tag (slotDegree t), ∑ b : Tag (slotDegree t),
        if index a + index b = index c then
          ⁅(substituteTags (L := L) x a : N.Algebra), (substituteTags (L := L) y b : N.Algebra)⁆
        else 0
      have hf (p : Tag (slotDegree t) × Tag (slotDegree t)) (hp : p ∈ pairs) :
          ⁅splitEntry x (emb p).1, splitEntry y (emb p).2⁆ =
            ⁅(substituteTags (L := L) x p.1 : N.Algebra), (substituteTags (L := L) y p.2 : N.Algebra)⁆ := by
        have h := (Finset.mem_filter.mp hp).2
        have h₁ : index p.1 ∈ squareFree t :=
          fun i => (Nat.le_add_right _ _).trans ((congrFun h i).trans_le (hc i))
        have h₂ : index p.2 ∈ squareFree t :=
          fun i => (Nat.le_add_left _ _).trans ((congrFun h i).trans_le (hc i))
        exact congrArg₂ (fun a b : N.Algebra => ⁅a,b⁆)
          (splitEntry_tag x _ h₁) (splitEntry_tag y _ h₂)
      rw [Finset.sum_congr rfl hf]
      unfold pairs
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    · intro z hz hnot
      have h := Finset.mem_antidiagonal.mp hz
      by_cases h₁ : z.1 = 0
      · simp [h₁, splitEntry_zero]
      by_cases h₂ : z.2 = 0
      · simp [h₂, splitEntry_zero]
      exfalso
      apply hnot
      have hd₁ (i) : z.1 i ≤ 1 :=
        (Nat.le_add_right _ _).trans ((congrArg (fun d : Fin (t + 1) →₀ ℕ => d i) h).trans_le (hc i))
      have hd₂ (i) : z.2 i ≤ 1 :=
        (Nat.le_add_left _ _).trans ((congrArg (fun d : Fin (t + 1) →₀ ℕ => d i) h).trans_le (hc i))
      refine Finset.mem_map.mpr ⟨(splitTag z.1 hd₁ h₁, splitTag z.2 hd₂ h₂), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
        exact congrArg (fun d : Fin (t + 1) →₀ ℕ => d i) h
      · exact Prod.ext (splitTag_exponent z.1 hd₁ h₁) (splitTag_exponent z.2 hd₂ h₂)
  · have hn : index c ∉ (squareFree t : Set (Fin (t + 1) → ℕ)) := hc
    simp only [project, LinearMap.pi_apply, ite_eq_right hn, LinearMap.zero_apply]
    simp only [substituteTags, hc]
    rfl

end TagSubstitution

theorem substitution : substitutionStatement.{u,v} := by
  intro N t L
  exact ⟨substituteTags_supported, substituteTags_bracket, diagonal_lift⟩

section Trajectory

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}

private theorem mkTag_slot {a : MultiIndex (t + 1) (t + 1)}
    (ha : a.val ∈ squareFree t) (hn : a.val ≠ 0) :
    a.val ∈ (slotDegree t).indices ∧ a.val ≠ 0 :=
  ⟨weight_squareFree ha, hn⟩

private def slotTrajectory (p : Trajectory L) : Trajectory (slotFiltration L) where
  coefficient a :=
    if h : a.val ∈ squareFree t ∧ a.val ≠ 0 then
      factorialWeight a.val • p.coefficient (weightTag ⟨a, mkTag_slot h.1 h.2⟩).val
    else 0
  mem_layer a := by
    split
    · rename_i h
      exact Submodule.smul_mem _ _ (p.mem_layer (weightTag ⟨a, mkTag_slot h.1 h.2⟩).val)
    · exact Submodule.zero_mem _

private theorem project_slot_lift (p : Trajectory L) (x : Fin (t + 1) → ℝ) :
    project (slotFiltration L) (squareFree t : Set _) (lift (slotTrajectory p) x) =
      polarizedLog p x := by
  funext a
  apply Subtype.ext
  by_cases h : index a ∈ squareFree t
  · have hs : index a ∈ (squareFree t : Set (Fin (t + 1) → ℕ)) := h
    have h' : a.val.val ∈ squareFree t ∧ a.val.val ≠ 0 := ⟨h, a.property.2⟩
    simp only [project, LinearMap.pi_apply, ite_eq_left hs, LinearMap.proj_apply, lift]
    change monomial (index a) x • (slotTrajectory p).coefficient a.val =
      ((polarizedLog p x a : (slotFiltration L).layer (index a)) : N.Algebra)
    have he : (slotTrajectory p).coefficient a.val =
        factorialWeight (index a) • p.coefficient (weightTag a).val := by
      apply dite_eq_left h'
    rw [he, smul_smul]
    simp [polarizedLog, h]
  · have hs : index a ∉ (squareFree t : Set (Fin (t + 1) → ℕ)) := h
    simp only [project, LinearMap.pi_apply, ite_eq_right hs, LinearMap.zero_apply,
      polarizedLog, h]
    rfl

open private projected_layer_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

theorem realized_polarized_trajectory {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (P : GridModel b q (squareFree t : Set _)) (p : Trajectory L) {A : ℝ} {C : ℕ}
    (h : ControlledFiltration P.basis A C P.filtration) :
    ∃ (F : Filtration P.group (subsetDegree t)) (p' : Trajectory F),
      (∀ α, F.layer α = P.filtration.layer α) ∧
      ControlledFiltration P.basis A C F ∧
      ∀ x, (P.coordinates.symm (p'.logPolynomial x)).val = polarizedLog p x := by
  let F : Filtration P.group (subsetDegree t) :=
    { layer := P.filtration.layer
      layer_zero := P.filtration.layer_zero
      decreasing := P.filtration.decreasing
      bracket_mem := P.filtration.bracket_mem
      trivial := fun a ha => projected_layer_zero (squareFree t) P a (fun he => ha he.2) }
  obtain ⟨p', hp'⟩ := Graded.realized_lift_adapted P (slotTrajectory p)
  let p'' : Trajectory F := ⟨p'.coefficient, p'.mem_layer⟩
  refine ⟨F, p'', fun _ => rfl, ⟨h.1, h.2.1, fun α hα => h.2.2 α (weight_squareFree hα)⟩, ?_⟩
  intro x
  change (P.coordinates.symm (p'.logPolynomial x)).val = _
  rw [hp', P.coordinates.symm_apply_apply]
  exact project_slot_lift p x

end Trajectory

section Projection

open private projected_layer_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}

private theorem properInputTags_degree {α : Fin 2 → ℕ}
    (ha : α ∈ (inputDegree t).indices) :
    α ∈ properInputTags t ↔ totalDegree α ≤ t := by
  change α ≤ inputTop t at ha
  have h0 := ha 0
  have h1 := ha 1
  change α 0 ≤ 1 at h0
  change α 1 ≤ t at h1
  change ¬ inputTop t ≤ α ↔ totalDegree α ≤ t
  rw [totalDegree, Fin.sum_univ_two]
  constructor
  · intro h
    by_contra! hs
    apply h
    intro i
    fin_cases i
    · change 1 ≤ α 0
      omega
    · change t ≤ α 1
      omega
  · intro h hn
    have hn0 : 1 ≤ α 0 := hn 0
    have hn1 : t ≤ α 1 := hn 1
    omega

set_option maxHeartbeats 3000000 in
/-- Among the valid indices the top bidegree is the only one of degree t+1. -/
theorem proper_projection_trajectory {b : ComponentBases L} {q : ℕ}
    (R : GridModel b q (properInputTags t : Set _)) (p : Trajectory L)
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (h : ControlledFiltration R.basis A C R.filtration) :
    ∃ (F : Filtration R.group (totalDegreeSet 2 t)) (p' : Trajectory F),
      ControlledFiltration R.basis A C F ∧
      ∀ x, (R.coordinates.symm (p'.logPolynomial x)).val =
        project L (properInputTags t : Set _) (lift p x) := by
  let F : Filtration R.group (totalDegreeSet 2 t) :=
    { layer := R.filtration.layer
      layer_zero := R.filtration.layer_zero
      decreasing := R.filtration.decreasing
      bracket_mem := R.filtration.bracket_mem
      trivial := fun a ha => projected_layer_zero (properInputTags t) R a
        (fun he => ha ((properInputTags_degree he.1).mp he.2)) }
  obtain ⟨P, hP⟩ := Graded.realized_lift_adapted R p
  let ι : MultiIndex 2 t ↪ MultiIndex 2 (t + 1) :=
    ⟨fun a => ⟨a.val, a.property.trans (Nat.le_succ _)⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : MultiIndex 2 (t + 1) => a.val) h)⟩
  let P' : Trajectory F :=
    ⟨fun a => P.coefficient (ι a), fun a => P.mem_layer (ι a)⟩
  refine ⟨F, P', ⟨h.1, h.2.1, ?_⟩, ?_⟩
  · intro a _
    by_cases ha : a ∈ (inputDegree t).indices
    · exact h.2.2 a ha
    · have hz := R.filtration.trivial a ha
      change ControlledSubspace A C ((R.filtration.layer a).map R.basis.basis.equivFun.toLinearMap)
      rw [hz, Submodule.map_bot]
      refine ⟨0, 0, h.1, ?_, ?_, ?_, ?_⟩
      · change ((0 : ℕ) : ℝ) ≤ A ^ C
        simpa only [Nat.cast_zero] using pow_nonneg (show 0 ≤ A by linarith) C
      · intro i j
        exact Fin.elim0 j
      · exact linearIndependent_empty_type
      · simp
  · intro x
    suffices he : P'.logPolynomial x = P.logPolynomial x by
      rw [he, hP, R.coordinates.symm_apply_apply]
      rfl
    change (∑ a : MultiIndex 2 t, monomial a.val x • P.coefficient (ι a)) = _
    let f (a : MultiIndex 2 (t + 1)) := monomial a.val x • P.coefficient a
    change (∑ a : MultiIndex 2 t, f (ι a)) = ∑ a, f a
    rw [← Finset.sum_map]
    refine Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => ?_)
    have hnot : ¬ totalDegree a.val ≤ t := fun ht =>
      ha (Finset.mem_map.mpr ⟨⟨a.val, ht⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    have hz := F.trivial a.val hnot
    have hmem := P.mem_layer a
    change P.coefficient a ∈ F.layer a.val at hmem
    rw [hz, Submodule.mem_bot] at hmem
    simp [f, hmem]

end Projection

section TopLayer

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}

open private mem_supported project_apply evaluate_apply from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

theorem top_evaluation_of_project_zero (x : Model L)
    (hx : project L (properInputTags t : Set _) x = 0) :
    evaluate L x = (x (inputTopTag t) : N.Algebra) := by
  rw [evaluate_apply, Finset.sum_eq_single_of_mem (inputTopTag t) (Finset.mem_univ _)]
  intro a _ ha
  have hm : index a ∈ (properInputTags t : Set (Fin 2 → ℕ)) := by
    intro hn
    have he := le_antisymm a.property.1 hn
    exact ha (Subtype.ext (Subtype.ext he))
  have hval := congrFun hx a
  rw [project_apply, ite_eq_left hm] at hval
  exact congrArg Subtype.val hval

private theorem only_fullTag {a : Tag (slotDegree t)} (ha : index a ∈ squareFree t)
    (hw : weight (index a) = inputTop t) : a = fullTag t := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hdeg : totalDegree (index a) = t + 1 := by
    rw [← weight_degree, hw]
    simp [inputTop, totalDegree, Fin.sum_univ_two, Nat.add_comm]
  by_contra! hn
  have hi : index a i < 1 := lt_of_le_of_ne (ha i) hn
  have hl : (∑ i, index a i) < ∑ _i : Fin (t + 1), 1 :=
    Finset.sum_lt_sum (fun j _ => ha j) ⟨i, Finset.mem_univ _, hi⟩
  change totalDegree (index a) < _ at hl
  simp [hdeg] at hl

theorem substituteTags_top (x : Model L)
    (hx : project L (properInputTags t : Set _) x = 0) :
    substituteTags (L := L) x ∈ ordinaryTail (slotFiltration L) (t + 1) := by
  apply mem_supported.mpr
  intro a hdeg
  by_cases ha : index a ∈ squareFree t
  · have hne : weight (index a) ≠ inputTop t := by
      intro he
      apply hdeg
      obtain rfl := only_fullTag ha he
      change max 1 (t + 1) ≤ totalDegree (index (fullTag t))
      change max 1 (t + 1) ≤ ∑ _i : Fin (t + 1), 1
      simp
    have hp : index (weightTag a) ∈ (properInputTags t : Set (Fin 2 → ℕ)) := by
      intro hh
      exact hne (le_antisymm (weightTag a).property.1 hh)
    have hz := congrFun hx (weightTag a)
    rw [project_apply, ite_eq_left hp] at hz
    change (if index a ∈ squareFree t then factorialWeight (index a) • x (weightTag a)
      else 0) = 0
    simpa only [ite_eq_left ha, Pi.zero_apply, smul_zero] using
      congrArg (fun z => factorialWeight (index a) • z) hz
  · simp only [substituteTags, ha]
    rfl

theorem substituteTags_full (x : Model L) :
    (substituteTags (L := L) x (fullTag t) : N.Algebra) =
      (t.factorial : ℝ) • (x (inputTopTag t) : N.Algebra) := by
  have hw : weightTag (fullTag t) = inputTopTag t :=
    Subtype.ext (Subtype.ext (weight_full t))
  have hf : factorialWeight (index (fullTag t)) = (t.factorial : ℝ) := by
    unfold factorialWeight
    rw [weight_full]
    rfl
  have hs : index (fullTag t) ∈ squareFree t := fun _ => le_rfl
  have he : substituteTags (L := L) x (fullTag t) =
      factorialWeight (index (fullTag t)) •
        (x (weightTag (fullTag t)) : L.layer (weight (index (fullTag t)))) := by
    exact ite_eq_left hs
  rw [he]
  change factorialWeight (index (fullTag t)) • (x (weightTag (fullTag t)) : N.Algebra) = _
  rw [hf]
  have hval : (x (weightTag (fullTag t)) : N.Algebra) = (x (inputTopTag t) : N.Algebra) :=
    congrArg (fun a => (x a : N.Algebra)) hw
  simpa only [Submodule.coe_smul] using congrArg ((t.factorial : ℝ) • ·) hval

end TopLayer

section Maps

open private project_apply from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}

private def substitutionLinear :
    Model L →ₗ[ℝ] supported (slotFiltration L) (squareFree t : Set _) where
  toFun x := ⟨substituteTags (L := L) x, substituteTags_supported x⟩
  map_add' x y := by
    apply Subtype.ext
    funext a
    by_cases h : index a ∈ squareFree t
    · change _ = substituteTags (L := L) x a + substituteTags (L := L) y a
      simp only [substituteTags, h]
      change factorialWeight (index a) • (x (weightTag a) + y (weightTag a)) = _
      exact smul_add _ _ _
    · change _ = substituteTags (L := L) x a + substituteTags (L := L) y a
      simp only [substituteTags, h]
      change (0 : L.layer (weight (index a))) = 0 + 0
      simp
  map_smul' r x := by
    apply Subtype.ext
    funext a
    by_cases h : index a ∈ squareFree t
    · change _ = r • substituteTags (L := L) x a
      simp only [substituteTags, h]
      change factorialWeight (index a) • (r • x (weightTag a)) =
        r • (factorialWeight (index a) • x (weightTag a))
      exact smul_comm _ _ _
    · change _ = r • substituteTags (L := L) x a
      simp only [substituteTags, h]
      change (0 : L.layer (weight (index a))) = r • 0
      simp

set_option maxHeartbeats 3000000 in
/-- Square-free substitution between the realized tagged Lie algebras. -/
private def realized_substitution {bg : ComponentBases L} {qg : ℕ}
    {bs : ComponentBases (slotFiltration L)} {qs : ℕ}
    (G : GridModel bg qg Set.univ) (P : GridModel bs qs (squareFree t : Set _)) :
    G.group.Algebra →ₗ⁅ℝ⁆ P.group.Algebra where
  toLinearMap := P.coordinates.toLinearMap.comp
    ((substitutionLinear (L := L)).comp
      ((supported L Set.univ).subtype.comp G.coordinates.symm.toLinearMap))
  map_lie' := by
    intro g h
    let a := G.coordinates
    let b := P.coordinates
    let σ := substitutionLinear (L := L)
    obtain ⟨x, rfl⟩ := a.surjective g
    obtain ⟨y, rfl⟩ := a.surjective h
    change b (σ (a.symm ⁅a x, a y⁆).val) =
      ⁅b (σ (a.symm (a x)).val), b (σ (a.symm (a y)).val)⁆
    rw [a.symm_apply_apply, a.symm_apply_apply]
    apply b.symm.injective
    rw [b.symm_apply_apply]
    apply Subtype.ext
    change substituteTags (L := L) (G.coordinates.symm ⁅G.coordinates x, G.coordinates y⁆).val =
      (P.coordinates.symm ⁅P.coordinates (σ x.val), P.coordinates (σ y.val)⁆).val
    rw [G.bracket_coordinates, P.bracket_coordinates]
    have hp (z : Model L) : project L Set.univ z = z := by
      funext c
      rw [project_apply, ite_eq_left (Set.mem_univ _)]
    rw [hp]
    exact (substitution L).2.1 x.val y.val

end Maps

section Bases

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}

/-- Reuse the original component basis at every slot tag of its weight. -/
abbrev slotBases (b : ComponentBases L) : ComponentBases (slotFiltration L) :=
  InvPolarizeTagsSpec.slotBases b

theorem slotBases_controlled {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (b : ComponentBases L) {A : ℝ} {C : ℕ}
    (hA : 2 ≤ A) (hb : IsControlledBasis b B A C) :
    IsControlledBasis (slotBases b) B A (C + Fintype.card (Tag (slotDegree t))) := by
  let J := Fintype.card (Tag (slotDegree t))
  have hQ : Q A C ≤ Q A (C + J) := Real.exp_le_exp.mpr
    (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  refine ⟨?_, ?_, ?_⟩
  · have hsum : (∑ a : Tag (slotDegree t), (slotBases b).dim a) ≤ J * ∑ a, b.dim a := by
      calc
        _ ≤ ∑ _ : Tag (slotDegree t), ∑ a, b.dim a :=
          Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := b.dim)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (weightTag a))
        _ = _ := by simp [J]
    have hJ : (J : ℝ) ≤ A ^ J := by
      have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
      exact h2.trans (pow_le_pow_left₀ (by norm_num) hA _)
    calc
      ((∑ a, (slotBases b).dim a : ℕ) : ℝ) ≤ (∑ a, b.dim a : ℕ) * (J : ℝ) := by
        rw [mul_comm]
        exact_mod_cast hsum
      _ ≤ A ^ C * A ^ J := mul_le_mul hb.1 hJ (Nat.cast_nonneg _) (by positivity)
      _ = A ^ (C + J) := (pow_add ..).symm
  · intro a i j
    obtain ⟨x, hx, hh⟩ := hb.2.1 (weightTag a) i j
    exact ⟨x, hx, hh.trans hQ⟩
  · intro a a' c i j l h
    have hw : index (weightTag a) + index (weightTag a') = index (weightTag c) := by
      change weight (index a) + weight (index a') = weight (index c)
      rw [← weight_add, h]
    obtain ⟨x, hx, hh⟩ := hb.2.2 (weightTag a) (weightTag a') (weightTag c) i j l hw
    exact ⟨x, hx, hh.trans hQ⟩

/-- A multiple of the target spacing suffices for substitution since every
entry in the reused component coordinates is an integer factorial or zero. -/
theorem substitution_grid (b : ComponentBases L) {q r : ℕ}
    (hr : r ∣ q) (x : Model L) (hx : x ∈ grid b q) :
    substituteTags (L := L) x ∈ grid (slotBases b) r := by
  obtain ⟨d, rfl⟩ := hr
  intro a i
  by_cases h : index a ∈ squareFree t
  · obtain ⟨z, hz⟩ := hx (weightTag a) i
    refine ⟨(d : ℤ) * ((weight (index a) 1).factorial : ℤ) * z, ?_⟩
    have he : substituteTags (L := L) x a = factorialWeight (index a) • x (weightTag a) :=
      ite_eq_left h
    rw [he]
    change (b.basis (weightTag a)).repr (factorialWeight (index a) • x (weightTag a)) i = _
    rw [map_smul]
    change factorialWeight (index a) * (b.basis (weightTag a)).repr (x (weightTag a)) i = _
    rw [hz]
    simp only [factorialWeight, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    ring
  · have he : substituteTags (L := L) x a = 0 := ite_eq_right h
    rw [he]
    exact ⟨0, by simp⟩

end Bases

section PolarizedMap

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {L : Filtration N (inputDegree t)}
  {bg : ComponentBases L} {qg qs : ℕ}

open private exists_cutoff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

set_option maxHeartbeats 2000000 in
theorem polarized_group_map
    (G : GridModel bg qg Set.univ)
    (P : GridModel (slotBases bg) qs (squareFree t : Set _))
    (hdvd : qs ∣ qg) :
    ∃ iG : G.group.G →* P.group.G,
      (∀ x : supported L Set.univ, ∃ y : supported (slotFiltration L) (squareFree t : Set _),
        y.val = substituteTags (L := L) x.val ∧
          iG (G.group.exp (G.coordinates x)) = P.group.exp (P.coordinates y)) ∧
      ∀ g ∈ G.space.lattice, iG g ∈ P.space.lattice := by
  obtain ⟨nG, hG⟩ := exists_cutoff ExpDerivative.nilpotentAlgebra G.group
  obtain ⟨nP, hP⟩ := exists_cutoff ExpDerivative.nilpotentAlgebra P.group
  let a := realized_substitution G P
  let iG := Graded.exponentialMap nG nP hG hP a
  have he (x : supported L Set.univ) : iG (G.group.exp (G.coordinates x)) =
      P.group.exp (P.coordinates (substitutionLinear (L := L) x.val)) := by
    change Graded.exponentialMap nG nP hG hP a
      (G.group.exp (G.coordinates x)) = _
    rw [Graded.exponentialMap_exp]
    change P.group.exp (P.coordinates (substitutionLinear (L := L)
      (G.coordinates.symm (G.coordinates x)).val)) = _
    rw [G.coordinates.symm_apply_apply]
  refine ⟨iG, fun x => ⟨substitutionLinear x.val, rfl, he x⟩, ?_⟩
  intro g hg
  let x := G.coordinates.symm (G.group.log g)
  have hx : G.group.exp (G.coordinates x) = g := by
    change G.group.exp (G.coordinates (G.coordinates.symm (G.group.log g))) = g
    rw [G.coordinates.apply_symm_apply]
    exact (Bch.diffeomorphism G.group).2.1 g
  have hh : x.val ∈ grid bg qg := (G.lattice_coordinates x).mp (hx.symm ▸ hg)
  rw [← hx, he]
  exact (P.lattice_coordinates (substitutionLinear (L := L) x.val)).mpr (substitution_grid bg hdvd x.val hh)

end PolarizedMap

end

end LocalUniformity.InvPolarizeTags
