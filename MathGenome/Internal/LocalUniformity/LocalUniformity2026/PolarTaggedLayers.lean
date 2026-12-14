import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PolarTaggedLayers
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeGrids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Batteries.Tactic.OpenPrivate

open scoped BigOperators LocalUniformity.PolarSpec

namespace LocalUniformity.PolarTaggedLayers

open PolarSpec InvPolySpec InvMultidegreeDataSpec InvSizeSpec GradedSpec InvPolarizeSpec

noncomputable section

universe u v

theorem symmetricPairing : symmetricPairingStatement := by
  classical
  intro t r n ℓ a P hP hzero
  let e (k : Fin r) : Fin r → ℚ := Pi.single k 1
  have expand (x : Fin (t + 1) → Fin r → ℚ) :
      P x = ∑ k : Fin (t + 1) → Fin r, (∏ i, x i (k i)) • P (fun i => e (k i)) := by
    have hx : (fun i => ∑ j, x i j • e j) = x := by
      funext i j
      simp [e, Pi.single_apply]
    nth_rewrite 1 [← hx]
    rw [P.map_sum]
    exact Finset.sum_congr rfl fun k _ => P.map_smul_univ _ _
  have hsym (x : Fin (t + 1) → Fin r → ℚ) :
      (Fintype.card (Equiv.Perm (Fin t)) : ℚ) • P x =
        ∑ k, symmetrizedTensor x k • P (fun i => e (k i)) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin t), P (permuteTail σ x) := by
        simp [hP, Rat.smul_def, nsmul_eq_mul]
      _ = _ := by
        simp_rw [expand (permuteTail _ x)]
        rw [Finset.sum_comm]
        simp only [symmetrizedTensor, Finset.sum_smul]
  have hzero' (k : Fin (t + 1) → Fin r) : ∑ j, a j * symmetrizedTensor (ℓ j) k = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hzero k
  have hz : (Fintype.card (Equiv.Perm (Fin t)) : ℚ) • (∑ j, a j • P (ℓ j)) = 0 := by
    simp_rw [Finset.smul_sum, smul_comm (_ : ℚ) (a _), hsym, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hzero', zero_smul, Finset.sum_const_zero]
  exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

private def tailPerm {t : ℕ} (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (t + 1)) where
  toFun := Fin.cons 0 (fun i => (σ i).succ)
  invFun := Fin.cons 0 (fun i => (σ.symm i).succ)
  left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
  right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i

@[simp] private theorem tailPerm_zero {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    tailPerm σ 0 = 0 := rfl

@[simp] private theorem tailPerm_succ {t : ℕ} (σ : Equiv.Perm (Fin t)) (i : Fin t) :
    tailPerm σ i.succ = (σ i).succ := rfl

private theorem permuteTail_eq_comp {t : ℕ} {X : Type*} (σ : Equiv.Perm (Fin t))
    (x : Fin (t + 1) → X) : permuteTail σ x = x ∘ tailPerm σ := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private def AssignmentMatches {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (part : Fin (t + 1) → Fin m) (pick : Fin (t + 1) → Fin r) : Prop :=
  ∀ j, (if part 0 = j then 1 else 0) = w j 0 ∧
    (∑ i : Fin t, if part i.succ = j then 1 else 0) = w j 1 ∧
    ∀ v, (∑ i, if part i = j ∧ pick i = v then 1 else 0) = β j v

private theorem assignmentMatches_permute {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (σ : Equiv.Perm (Fin t))
    (part : Fin (t + 1) → Fin m) (pick : Fin (t + 1) → Fin r) :
    AssignmentMatches w β (part ∘ tailPerm σ) (pick ∘ tailPerm σ) ↔
      AssignmentMatches w β part pick := by
  have hhead (j : Fin m) : (if (part ∘ tailPerm σ) 0 = j then (1 : ℕ) else 0) =
      (if part 0 = j then 1 else 0) := rfl
  have htail (j : Fin m) :
      (∑ i : Fin t, if (part ∘ tailPerm σ) i.succ = j then (1 : ℕ) else 0) =
        ∑ i : Fin t, if part i.succ = j then 1 else 0 :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have hall (j : Fin m) (v : Fin r) :
      (∑ i, if (part ∘ tailPerm σ) i = j ∧ (pick ∘ tailPerm σ) i = v then (1 : ℕ) else 0) =
        ∑ i, if part i = j ∧ pick i = v then 1 else 0 :=
    Fintype.sum_equiv (tailPerm σ) _ _ (fun _ => rfl)
  unfold AssignmentMatches
  simp only [hhead, htail, hall]

private noncomputable def assignmentValue {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (z : ℝ) (part : Fin (t + 1) → Fin m) (pick : Fin (t + 1) → Fin r) : ℝ :=
  open Classical in
  if AssignmentMatches w β part pick then z else 0

/-- The coefficient of a top-tag bracket is a sum over ordered partitions.
A choice of one variable in each slot records a term of the product of
the monomial coefficients in the bracket inputs. -/
private def partitionPairing {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (z : ℝ) :
    MultilinearMap ℚ (fun _ : Fin (t + 1) => Fin r → ℚ) ℝ := by
  classical
  exact ∑ (q : (Fin (t + 1) → Fin m) × (Fin (t + 1) → Fin r)),
    (MultilinearMap.mkPiRing ℚ (Fin (t + 1))
      (assignmentValue w β z q.1 q.2)).compLinearMap
      (fun i => LinearMap.proj (q.2 i))

private theorem partitionPairing_apply {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (z : ℝ) (ℓ : Fin (t + 1) → Fin r → ℚ) :
    partitionPairing w β z ℓ =
      ∑ (q : (Fin (t + 1) → Fin m) × (Fin (t + 1) → Fin r)),
        (∏ i, ℓ i (q.2 i)) • assignmentValue w β z q.1 q.2 := by
  classical
  simp [partitionPairing, MultilinearMap.mkPiRing_apply]

private theorem partitionPairing_symmetric {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (z : ℝ) (σ : Equiv.Perm (Fin t))
    (ℓ : Fin (t + 1) → Fin r → ℚ) :
    partitionPairing w β z (permuteTail σ ℓ) = partitionPairing w β z ℓ := by
  classical
  simp only [partitionPairing_apply, permuteTail_eq_comp, Function.comp_apply]
  let e : (Fin (t + 1) → Fin m) × (Fin (t + 1) → Fin r) ≃
      (Fin (t + 1) → Fin m) × (Fin (t + 1) → Fin r) :=
    ((tailPerm σ).arrowCongr (Equiv.refl _)).prodCongr
      ((tailPerm σ).arrowCongr (Equiv.refl _))
  refine Fintype.sum_equiv e _ _ fun q => ?_
  have he₁ : (e q).1 ∘ tailPerm σ = q.1 := by
    funext i
    simp [e, Equiv.arrowCongr]
  have he₂ : (e q).2 ∘ tailPerm σ = q.2 := by
    funext i
    simp [e, Equiv.arrowCongr]
  have ha := assignmentMatches_permute w β σ (e q).1 (e q).2
  rw [he₁, he₂] at ha
  rw [show assignmentValue w β z q.1 q.2 = assignmentValue w β z (e q).1 (e q).2 by
    simp only [assignmentValue, ha]]
  congr 1
  exact Fintype.prod_equiv (tailPerm σ) _ _ (fun i => congrArg (ℓ (tailPerm σ i)) (congrFun he₂ i).symm)

theorem partitionPairing_cancels {t r m n : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (z : ℝ) (F : Fin n → Factor t r)
    (hF : productTensor F = 0) :
    ∑ j, ((F j).sign * (F j).kind.multiplier t) • partitionPairing w β z (F j).slopes = 0 :=
  symmetricPairing t r n (fun j => (F j).slopes)
    (fun j => (F j).sign * (F j).kind.multiplier t)
    (partitionPairing w β z) (partitionPairing_symmetric w β z) hF

private def PartWeightMatches {t m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (part : Fin (t + 1) → Fin m) : Prop :=
  ∀ j, (if part 0 = j then 1 else 0) = w j 0 ∧
    (∑ i : Fin t, if part i.succ = j then 1 else 0) = w j 1

private def fiberCoefficient {t r m : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (β : Fin r → ℕ) (part : Fin (t + 1) → Fin m) (j : Fin m) : ℚ := by
  classical
  exact ∑ k : {i // part i = j} → Fin r,
    if (∀ v, (∑ i : {i // part i = j}, if k i = v then (1 : ℕ) else 0) = β v)
      then ∏ i : {i // part i = j}, ℓ i (k i) else 0

private theorem sum_fiber_indicator {t r m : ℕ} (part : Fin (t + 1) → Fin m)
    (pick : Fin (t + 1) → Fin r) (j : Fin m) (v : Fin r) :
    (∑ i : {i // part i = j}, if pick i = v then (1 : ℕ) else 0) =
      ∑ i, if part i = j ∧ pick i = v then 1 else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => part i = j))
    (by simp) (fun i => if pick i = v then (1 : ℕ) else 0), Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : part i = j <;> simp [h]

/-- For each ordered partition, the product of the monomial coefficients can
be expanded by choosing one variable in each slot of the full tag. -/
private theorem fiberCoefficient_prod {t r m : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (β : Fin m → Fin r → ℕ) (part : Fin (t + 1) → Fin m) :
    (∏ j, fiberCoefficient ℓ (β j) part j) =
      ∑ pick : Fin (t + 1) → Fin r,
        if (∀ j v, (∑ i, if part i = j ∧ pick i = v then (1 : ℕ) else 0) = β j v)
          then ∏ i, ℓ i (pick i) else 0 := by
  classical
  unfold fiberCoefficient
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  let e : (Fin (t + 1) → Fin r) ≃ ((j : Fin m) → {i // part i = j} → Fin r) :=
    Equiv.piCongrFiberwise (f := part) (fun _ => Equiv.refl _)
  symm
  refine Fintype.sum_equiv e _ _ fun pick => ?_
  have hcoeff (j : Fin m) (v : Fin r) :
      (∑ i : {i // part i = j}, if e pick j i = v then (1 : ℕ) else 0) =
        ∑ i, if part i = j ∧ pick i = v then 1 else 0 :=
    sum_fiber_indicator _ _ _ _
  split
  next h =>
    calc
      (∏ i, ℓ i (pick i)) = ∏ j, ∏ i : {i // part i = j}, ℓ i (e pick j i) := by
        calc
          _ = ∏ ji : Σ j, {i // part i = j}, ℓ ji.2 (e pick ji.1 ji.2) :=
            Fintype.prod_equiv (Equiv.sigmaFiberEquiv part).symm _ _ (fun _ => rfl)
          _ = _ := Fintype.prod_sigma (fun ji : Σ j, {i // part i = j} => ℓ ji.2 (e pick ji.1 ji.2))
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        exact (ite_eq_left (fun v => (hcoeff j v).trans (h j v))).symm
  next h =>
    push Not at h
    obtain ⟨j, v, h⟩ := h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    exact ite_eq_right (fun h' => h ((hcoeff j v).symm.trans (h' v)))

private theorem assignmentMatches_iff {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (part : Fin (t + 1) → Fin m) (pick : Fin (t + 1) → Fin r) :
    AssignmentMatches w β part pick ↔ PartWeightMatches w part ∧
      (∀ j v, (∑ i, if part i = j ∧ pick i = v then (1 : ℕ) else 0) = β j v) := by
  constructor
  · exact fun h => ⟨fun j => ⟨(h j).1, (h j).2.1⟩, fun j => (h j).2.2⟩
  · exact fun ⟨h, h'⟩ j => ⟨(h j).1, (h j).2, h' j⟩

private def weightedPartitionValue {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (z : ℝ) (ℓ : Fin (t + 1) → Fin r → ℚ)
    (part : Fin (t + 1) → Fin m) : ℝ :=
  open Classical in
  if PartWeightMatches w part then (∏ j, fiberCoefficient ℓ (β j) part j) • z else 0

private theorem partitionPairing_eq_coefficients {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (z : ℝ) (ℓ : Fin (t + 1) → Fin r → ℚ) :
    partitionPairing w β z ℓ =
      ∑ part : Fin (t + 1) → Fin m, weightedPartitionValue w β z ℓ part := by
  classical
  rw [partitionPairing_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro part _
  simp only [assignmentValue, assignmentMatches_iff, weightedPartitionValue]
  by_cases h : PartWeightMatches w part
  · rw [ite_eq_left h, fiberCoefficient_prod, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro pick _
    by_cases h' : ∀ j v, (∑ i, if part i = j ∧ pick i = v then (1 : ℕ) else 0) = β j v
    · simp [h]
    · simp [h]
  · simp [h]

private theorem fiberCoefficient_eq_coeff {t r m : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (β : Fin r → ℕ) (part : Fin (t + 1) → Fin m) (j : Fin m) :
    fiberCoefficient ℓ β part j =
      (∏ i : {i // part i = j}, ∑ v, MvPolynomial.C (ℓ i v) * MvPolynomial.X v).coeff
        (Finsupp.equivFunOnFinite.symm β) := by
  classical
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  simp only [fiberCoefficient, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro pick _
  have hprod (s : Finset {i // part i = j}) :
      (∏ i ∈ s, MvPolynomial.C (ℓ i (pick i)) * MvPolynomial.X (pick i)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (pick i) 1) (∏ i ∈ s, ℓ i (pick i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty, MvPolynomial.one_def]
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, Finset.prod_insert has,
        MvPolynomial.C_mul_X_eq_monomial, ih, MvPolynomial.monomial_mul_monomial]
  rw [hprod, MvPolynomial.coeff_monomial]
  have he : (∑ i : {i // part i = j}, Finsupp.single (pick i) (1 : ℕ)) =
      Finsupp.equivFunOnFinite.symm β ↔
      ∀ v, (∑ i : {i // part i = j}, if pick i = v then (1 : ℕ) else 0) = β v := by
    rw [Finsupp.ext_iff]
    simp [Finsupp.single_apply, Finsupp.finsetSum_apply]
  exact if_congr he.symm rfl rfl

section TaggedBrackets

open LieAlgebrasAndRepresentations.NilpotentBCH
open private slotExponent slotExponent_injective slotExponent_apply splitTag splitTag_exponent
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeTags
open private mem_supported from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private def wordPolynomial {ι σ : Type*} (f : ι → MvPolynomial σ ℝ) :
    Word ι → MvPolynomial σ ℝ
  | .letter a => f a
  | .bracket a b => wordPolynomial f a * wordPolynomial f b

private theorem wordPolynomial_coeff_zero {ι σ : Type*} (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ a, (f a).coeff 0 = 0) (w : Word ι) :
    (wordPolynomial f w).coeff 0 = 0 := by
  induction w with
  | letter i => exact hf i
  | bracket a b ha hb => rw [wordPolynomial, ← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq, ha, zero_mul]

private theorem slot_coeff_mul {t : ℕ} (p q : MvPolynomial (Fin (t + 1)) ℝ)
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0)
    (c : Tag (slotDegree t)) (hc : index c ∈ squareFree t) :
    (p * q).coeff (slotExponent c) =
      ∑ a : Tag (slotDegree t), ∑ b : Tag (slotDegree t),
        if index a + index b = index c then
          p.coeff (slotExponent a) * q.coeff (slotExponent b) else 0 := by
  classical
  let emb : Tag (slotDegree t) × Tag (slotDegree t) ↪
      (Fin (t + 1) →₀ ℕ) × (Fin (t + 1) →₀ ℕ) :=
    ⟨fun z => (slotExponent z.1, slotExponent z.2), fun _ _ h =>
      Prod.ext (slotExponent_injective (congrArg Prod.fst h))
        (slotExponent_injective (congrArg Prod.snd h))⟩
  let pairs : Finset (Tag (slotDegree t) × Tag (slotDegree t)) :=
    Finset.univ.filter (fun z => index z.1 + index z.2 = index c)
  have hsub : pairs.map emb ⊆ Finset.antidiagonal (slotExponent c) := by
    intro z hz
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_antidiagonal.mpr (Finsupp.ext fun i => congrFun (Finset.mem_filter.mp hab).2 i)
  rw [MvPolynomial.coeff_mul, ← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    change (∑ ab ∈ pairs, p.coeff (slotExponent ab.1) * q.coeff (slotExponent ab.2)) = _
    unfold pairs
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  · intro z hz hm
    have h := Finset.mem_antidiagonal.mp hz
    by_cases h₁ : z.1 = 0
    · simp [h₁, hp]
    by_cases h₂ : z.2 = 0
    · simp [h₂, hq]
    exfalso
    apply hm
    have hsum (i : Fin (t + 1)) : z.1 i + z.2 i = index c i :=
      congrArg (fun d : Fin (t + 1) →₀ ℕ => d i) h
    have hle₁ (i : Fin (t + 1)) : z.1 i ≤ 1 :=
      (Nat.le_add_right _ _).trans ((hsum i).trans_le (hc i))
    have hle₂ (i : Fin (t + 1)) : z.2 i ≤ 1 :=
      (Nat.le_add_left _ _).trans ((hsum i).trans_le (hc i))
    exact Finset.mem_map.mpr ⟨(splitTag z.1 hle₁ h₁, splitTag z.2 hle₂ h₂),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext hsum⟩,
      Prod.ext (splitTag_exponent z.1 hle₁ h₁) (splitTag_exponent z.2 hle₂ h₂)⟩

/-- On square-free tags, the direction of a tagged bracket is the bracket
of its underlying directions. Its scalar coefficient is the corresponding
coefficient of a product in the tag variables. -/
private theorem taggedWord_coefficient {ι : Type*} {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) (g : ι → G.group.Algebra)
    (U : ι → N.Algebra) (f : ι → MvPolynomial (Fin (t + 1)) ℝ)
    (hf : ∀ a, (f a).coeff 0 = 0)
    (hg : ∀ a c, index c ∈ squareFree t →
      ((G.coordinates.symm (g a)).val c : N.Algebra) = (f a).coeff (slotExponent c) • U a)
    (w : Word ι) (c : Tag (slotDegree t)) (hc : index c ∈ squareFree t) :
    ((G.coordinates.symm (w.eval (k := ℝ) g)).val c : N.Algebra) =
      (wordPolynomial f w).coeff (slotExponent c) • w.eval (k := ℝ) U := by
  classical
  induction w generalizing c with
  | letter a => exact hg a c hc
  | bracket a b ha hb =>
    let x := G.coordinates.symm (a.eval (k := ℝ) g)
    let y := G.coordinates.symm (b.eval (k := ℝ) g)
    have hbr := congrArg (fun z : Model (slotFiltration L) => (z c : N.Algebra)) (G.bracket_coordinates x y)
    change ((G.coordinates.symm ⁅G.coordinates x, G.coordinates y⁆).val c : N.Algebra) = _ at hbr
    dsimp only [x, y] at hbr
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hbr
    change ((G.coordinates.symm ⁅a.eval (k := ℝ) g, b.eval (k := ℝ) g⁆).val c : N.Algebra) =
      (wordPolynomial f a * wordPolynomial f b).coeff (slotExponent c) •
        ⁅a.eval (k := ℝ) U, b.eval (k := ℝ) U⁆
    rw [hbr]
    have hc' : index c ∈ (squareFree t : Set _) := hc
    simp only [project, LinearMap.pi_apply, ite_eq_left hc', LinearMap.proj_apply, GradedSpec.bracket,
      Submodule.coe_mk]
    rw [slot_coeff_mul _ _ (wordPolynomial_coeff_zero f hf a)
      (wordPolynomial_coeff_zero f hf b) c hc, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · have hi : index i ∈ squareFree t := fun k =>
        (Nat.le_add_right _ _).trans ((congrFun h k).trans_le (hc k))
      have hj : index j ∈ squareFree t := fun k =>
        (Nat.le_add_left _ _).trans ((congrFun h k).trans_le (hc k))
      rw [ha i hi, hb j hj, smul_lie, lie_smul, smul_smul]
    · simp

/-- The full square-free coefficient of a product of polynomials whose
monomials are indexed by subsets is a sum over ordered partitions. -/
private theorem coeff_product_of_subsets {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    (a : J → Finset S → ℝ) :
    ((∏ j : J, ∑ s : Finset S, MvPolynomial.monomial
        (∑ i ∈ s, Finsupp.single i (1 : ℕ)) (a j s))).coeff
        (∑ i : S, Finsupp.single i 1) =
      ∑ part : S → J, ∏ j, a j (Finset.univ.filter fun i => part i = j) := by
  classical
  let d (s : Finset S) : S →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1
  have hd (s : Finset S) (i : S) : d s i = if i ∈ s then 1 else 0 := by
    simp [d, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]
  change ((∏ j : J, ∑ s : Finset S, MvPolynomial.monomial (d s) (a j s))).coeff
    (d Finset.univ) = _
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  simp only [Fintype.piFinset_univ]
  have hprod (s : Finset J) (f : J → Finset S) :
      (∏ j ∈ s, MvPolynomial.monomial (d (f j)) (a j (f j))) =
        MvPolynomial.monomial (∑ j ∈ s, d (f j)) (∏ j ∈ s, a j (f j)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty, MvPolynomial.one_def]
    | insert j s hj ih =>
      simp only [Finset.prod_insert hj, Finset.sum_insert hj, ih,
        MvPolynomial.monomial_mul_monomial]
  simp_rw [hprod, MvPolynomial.coeff_monomial]
  let good (f : J → Finset S) : Prop := (∑ j, d (f j)) = d Finset.univ
  change (∑ f : J → Finset S, if good f then ∏ j, a j (f j) else 0) = _
  rw [← Finset.sum_filter]
  have hgood (f : J → Finset S) :
      good f ↔ ∀ i : S, ∃! j : J, i ∈ f j := by
    rw [show good f ↔ _ from Finsupp.ext_iff]
    simp only [Finsupp.finsetSum_apply, hd, Finset.mem_univ, ite_true]
    constructor
    · intro h i
      have hi := h i
      rw [← Finset.sum_filter] at hi
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by simpa using hi)
      refine ⟨j, ?_, ?_⟩
      · have hm : j ∈ Finset.univ.filter (fun j => i ∈ f j) := by simp [hj]
        exact (Finset.mem_filter.mp hm).2
      · intro j' hj'
        have hm : j' ∈ Finset.univ.filter (fun j => i ∈ f j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
        simpa [hj] using hm
    · intro h i
      obtain ⟨j, hj, hu⟩ := h i
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [hj]
      · intro k _ hk
        exact ite_eq_right (fun him => hk (hu k him))
  symm
  refine Finset.sum_bij (fun part _ j => Finset.univ.filter fun i => part i = j) ?_ ?_ ?_ ?_
  · intro part _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (hgood _).2 ?_⟩
    intro i
    exact ⟨part i, by simp, fun j hj => by simpa [eq_comm] using hj⟩
  · intro p _ q _ he
    funext i
    have hi : i ∈ (Finset.univ.filter fun k => p k = p i) := by simp
    rw [congrFun he (p i)] at hi
    simpa [eq_comm] using hi
  · intro f hf
    have h := (hgood f).1 (Finset.mem_filter.mp hf).2
    refine ⟨fun i => (h i).choose, Finset.mem_univ _, ?_⟩
    funext j
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => e ▸ (h i).choose_spec.1, fun hm => ((h i).choose_spec.2 j hm).symm⟩
  · intro p _
    rfl

private def subsetExponent {S : Type*} (s : Finset S) : S →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1

private theorem subsetExponent_apply {S : Type*} [DecidableEq S] (s : Finset S) (i : S) :
    subsetExponent s i = if i ∈ s then 1 else 0 := by
  classical
  simp [subsetExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

/-- Encode a generator of eq. i-tags by a polynomial in the formal tag
variables. The generator's direction is supplied separately. -/
private def slotGeneratorPolynomial {t r : ℕ} (w : Fin 2 → ℕ) (β : Fin r → ℕ)
    (ℓ : Fin (t + 1) → Fin r → ℚ) : MvPolynomial (Fin (t + 1)) ℝ :=
  ∑ s : Finset (Fin (t + 1)), MvPolynomial.monomial (subsetExponent s)
    (if weight (fun i => subsetExponent s i) = w then (slotSlopeCoeff ℓ β s : ℝ) else 0)

/-- In a product of affine polynomials, coefficients of the highest possible
degree use only the linear terms. -/
private theorem coeff_affine_product {S σ : Type*} [DecidableEq S] [DecidableEq σ]
    (s : Finset S) (p : S → MvPolynomial σ ℝ) (a : S → ℝ)
    (hp : ∀ i ∈ s, (p i).totalDegree ≤ 1) (β : σ →₀ ℕ)
    (hβ : s.card ≤ ∑ i ∈ β.support, β i) :
    (∏ i ∈ s, (p i + MvPolynomial.C (a i))).coeff β =
      (∏ i ∈ s, p i).coeff β := by
  classical
  rw [Finset.prod_add, MvPolynomial.coeff_sum,
    Finset.sum_eq_single_of_mem s (Finset.mem_powerset.mpr (fun _ h => h))]
  · simp
  · intro u hu hne
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    have hsub := Finset.mem_powerset.mp hu
    have hlt : u.card < s.card := Finset.card_lt_card (ssubset_of_subset_of_ne hsub hne)
    have hp' : (∏ i ∈ u, p i).totalDegree ≤ u.card := by
      apply (MvPolynomial.totalDegree_finsetProd ..).trans
      exact (Finset.sum_le_sum (fun i hi => hp i (hsub hi))).trans_eq (by simp)
    have ha' : (∏ i ∈ s \ u, MvPolynomial.C (a i) : MvPolynomial σ ℝ).totalDegree ≤ 0 :=
      (MvPolynomial.totalDegree_finsetProd ..).trans (by simp)
    exact ((MvPolynomial.totalDegree_mul ..).trans
      (Nat.add_le_add hp' ha')).trans_lt (by omega)

private def slotLinearPolynomial {t r : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ) (i : Fin (t + 1)) :
    MvPolynomial (Fin r) ℚ :=
  ∑ v, MvPolynomial.C (ℓ i v) * MvPolynomial.X v

private def slotAffinePolynomial {t r : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (a : Fin (t + 1) → ℝ) (i : Fin (t + 1)) : MvPolynomial (Fin r) ℝ :=
  MvPolynomial.map (Rat.castHom ℝ) (slotLinearPolynomial ℓ i) + MvPolynomial.C (a i)

private theorem slotAffinePolynomial_degree {t r : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (a : Fin (t + 1) → ℝ) (i : Fin (t + 1)) :
    (slotAffinePolynomial ℓ a i).totalDegree ≤ 1 := by
  have h : (MvPolynomial.map (Rat.castHom ℝ) (slotLinearPolynomial ℓ i)).totalDegree ≤ 1 := by
    simp only [slotLinearPolynomial, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro v _
    exact (MvPolynomial.totalDegree_mul ..).trans (by simp)
  exact (MvPolynomial.totalDegree_add ..).trans (max_le h (by simp))

private theorem slotAffine_coeff_eq_of_card_le {t r : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (a : Fin (t + 1) → ℝ) (β : Fin r → ℕ) (s : Finset (Fin (t + 1)))
    (hβ : s.card ≤ totalDegree β) :
    (∏ i ∈ s, slotAffinePolynomial ℓ a i).coeff (Finsupp.equivFunOnFinite.symm β) =
      (slotSlopeCoeff ℓ β s : ℝ) := by
  let d : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm β
  have hd : ∑ i ∈ d.support, d i = totalDegree β := by
    change d.sum (fun _ m => m) = totalDegree β
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  let f (i : Fin (t + 1)) := MvPolynomial.map (Rat.castHom ℝ) (slotLinearPolynomial ℓ i)
  have hf (i : Fin (t + 1)) : (f i).totalDegree ≤ 1 := by
    simp only [f, slotLinearPolynomial, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro v _
    exact (MvPolynomial.totalDegree_mul ..).trans (by simp)
  change (∏ i ∈ s, (f i + MvPolynomial.C (a i))).coeff d = _
  rw [coeff_affine_product s f a (fun i _ => hf i) d (hd.symm ▸ hβ)]
  change (∏ i ∈ s, MvPolynomial.map (Rat.castHom ℝ) (slotLinearPolynomial ℓ i)).coeff d = _
  rw [← map_prod, MvPolynomial.coeff_map]
  rfl

private theorem slotAffine_coeff_eq_zero_of_card_lt {t r : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (a : Fin (t + 1) → ℝ) (β : Fin r → ℕ) (s : Finset (Fin (t + 1)))
    (hβ : s.card < totalDegree β) :
    (∏ i ∈ s, slotAffinePolynomial ℓ a i).coeff (Finsupp.equivFunOnFinite.symm β) = 0 := by
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  apply (MvPolynomial.totalDegree_finsetProd ..).trans_lt
  have h : (∑ i ∈ s, (slotAffinePolynomial ℓ a i).totalDegree) ≤ s.card :=
    (Finset.sum_le_sum (fun i _ => slotAffinePolynomial_degree ℓ a i)).trans_eq (by simp)
  apply h.trans_lt
  let d : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm β
  change s.card < d.sum (fun _ m => m)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hβ

private theorem slotGenerator_coeff_zero {t r : ℕ} (w : Fin 2 → ℕ) (β : Fin r → ℕ)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (hw : w ≠ 0) :
    (slotGeneratorPolynomial w β ℓ).coeff 0 = 0 := by
  classical
  rw [slotGeneratorPolynomial, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h hh
  · exfalso
    apply hw
    rw [← hh, h]
    ext i
    fin_cases i <;> simp [weight]
  · rfl
  · rfl

private theorem slotGenerator_product_pairing {t r m : ℕ} (w : Fin m → Fin 2 → ℕ)
    (β : Fin m → Fin r → ℕ) (z : ℝ) (ℓ : Fin (t + 1) → Fin r → ℚ) :
    ((∏ j, slotGeneratorPolynomial (w j) (β j) ℓ).coeff
      (subsetExponent Finset.univ)) * z = partitionPairing w β z ℓ := by
  classical
  rw [partitionPairing_eq_coefficients]
  change ((∏ j : Fin m, ∑ s : Finset (Fin (t + 1)), MvPolynomial.monomial (subsetExponent s)
    (if weight (fun i => subsetExponent s i) = w j then (slotSlopeCoeff ℓ (β j) s : ℝ)
      else 0)).coeff (subsetExponent Finset.univ)) * z = _
  unfold subsetExponent
  rw [coeff_product_of_subsets, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro part _
  let s (j : Fin m) := Finset.univ.filter fun i => part i = j
  have hw (j : Fin m) : weight (fun i => subsetExponent (s j) i) = w j ↔
      ((if part 0 = j then 1 else 0) = w j 0 ∧
        (∑ i : Fin t, if part i.succ = j then 1 else 0) = w j 1) := by
    have he (i : Fin (t + 1)) : subsetExponent (s j) i = if part i = j then 1 else 0 := by
      simp [subsetExponent_apply, s]
    simp only [he]
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h₁, h₂⟩
      funext i
      fin_cases i
      · exact h₁
      · exact h₂
  have hcoeff (j : Fin m) : slotSlopeCoeff ℓ (β j) (s j) = fiberCoefficient ℓ (β j) part j := by
    rw [fiberCoefficient_eq_coeff, slotSlopeCoeff]
    exact congrArg (fun p : MvPolynomial (Fin r) ℚ => p.coeff (Finsupp.equivFunOnFinite.symm (β j)))
      (Finset.prod_subtype (s j) (by simp [s]) _)
  change (∏ j, if weight (fun i => subsetExponent (s j) i) = w j then
    (slotSlopeCoeff ℓ (β j) (s j) : ℝ) else 0) * z = weightedPartitionValue w β z ℓ part
  rw [weightedPartitionValue]
  by_cases h : PartWeightMatches w part
  · rw [ite_eq_left h]
    simp only [Rat.smul_def, Rat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [ite_eq_left ((hw j).2 (h j)), hcoeff]
  · rw [ite_eq_right h]
    have hn : ∃ j, weight (fun i => subsetExponent (s j) i) ≠ w j := by
      by_contra! he
      exact h fun j => (hw j).1 (he j)
    obtain ⟨j, hj⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul]

private theorem subsetExponent_injective {S : Type*} :
    Function.Injective (subsetExponent (S := S)) := by
  classical
  intro s t h
  ext i
  have he := congrArg (fun e : S →₀ ℕ => e i) h
  simp only [subsetExponent_apply] at he
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp_all

private def subsetOfTag {t : ℕ} (c : Tag (slotDegree t)) : Finset (Fin (t + 1)) :=
  Finset.univ.filter fun i => index c i = 1

private theorem subsetExponent_subsetOfTag {t : ℕ} (c : Tag (slotDegree t))
    (hc : index c ∈ squareFree t) :
    subsetExponent (subsetOfTag c) = slotExponent c := by
  ext i
  simp only [subsetExponent_apply, subsetOfTag, Finset.mem_filter, Finset.mem_univ,
    true_and, slotExponent_apply]
  have h : index c i ≤ 1 := hc i
  by_cases hi : index c i = 1
  · simp [hi]
  · simp [hi]
    omega

private theorem slotGenerator_coeff {t r : ℕ} (w : Fin 2 → ℕ) (β : Fin r → ℕ)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (c : Tag (slotDegree t)) (hc : index c ∈ squareFree t) :
    (slotGeneratorPolynomial w β ℓ).coeff (slotExponent c) =
      if weight (index c) = w then (slotSlopeCoeff ℓ β (subsetOfTag c) : ℝ) else 0 := by
  classical
  rw [slotGeneratorPolynomial, MvPolynomial.coeff_sum, ← subsetExponent_subsetOfTag c hc]
  rw [Finset.sum_eq_single_of_mem (subsetOfTag c) (Finset.mem_univ _)]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    simp only [subsetExponent_subsetOfTag c hc, slotExponent_apply]
  · intro s _ hs
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (fun h => hs (subsetExponent_injective h))

/-- One synchronized generator of eq. i-tags in one copy of the subset model. -/
private def taggedGenerator {N : NilpotentLieGroup.{u,v}} {t r : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) (w : Fin 2 → ℕ) (β : Fin r → ℕ)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (U : L.layer w) : G.group.Algebra :=
  open Classical in
  G.coordinates ⟨fun c => ⟨if index c ∈ squareFree t then
    (slotGeneratorPolynomial w β ℓ).coeff (slotExponent c) • (U : N.Algebra) else 0, by
      change _ ∈ L.layer (weight (index c))
      split_ifs with hc
      · rw [slotGenerator_coeff _ _ _ _ hc]
        split_ifs with hw
        · rw [hw]
          exact Submodule.smul_mem _ _ U.property
        · rw [zero_smul]
          exact Submodule.zero_mem _
      · exact Submodule.zero_mem _⟩, by
      apply (mem_supported (L := slotFiltration L)).2
      intro c hc
      exact Subtype.ext (ite_eq_right hc)⟩

private theorem taggedGenerator_coefficient {N : NilpotentLieGroup.{u,v}} {t r : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) (w : Fin 2 → ℕ) (β : Fin r → ℕ)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (U : L.layer w) (c : Tag (slotDegree t))
    (hc : index c ∈ squareFree t) :
    ((G.coordinates.symm (taggedGenerator G w β ℓ U)).val c : N.Algebra) =
      (slotGeneratorPolynomial w β ℓ).coeff (slotExponent c) • (U : N.Algebra) := by
  rw [taggedGenerator, LinearEquiv.symm_apply_apply]
  exact ite_eq_left hc

private def wordLetters {ι : Type*} : Word ι → List ι
  | .letter a => [a]
  | .bracket a b => wordLetters a ++ wordLetters b

private theorem wordPolynomial_eq_prod {ι σ : Type*} (f : ι → MvPolynomial σ ℝ)
    (w : Word ι) : wordPolynomial f w = ∏ j : Fin (wordLetters w).length, f ((wordLetters w).get j) := by
  rw [← List.prod_ofFn]
  change wordPolynomial f w = (List.ofFn (fun j : Fin (wordLetters w).length => f (wordLetters w)[j.val])).prod
  rw [List.ofFn_getElem_eq_map]
  induction w with
  | letter i => simp [wordPolynomial, wordLetters]
  | bracket a b ha hb => simp [wordPolynomial, wordLetters, ha, hb]

private def wordMultiweight {ι : Type*} (weight : ι → Fin 2 → ℕ) :
    Word ι → Fin 2 → ℕ
  | .letter a => weight a
  | .bracket a b => wordMultiweight weight a + wordMultiweight weight b

private theorem word_mem_multiLayer {ι : Type*} {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (L : Filtration N (inputDegree t)) (wgt : ι → Fin 2 → ℕ) (U : ι → N.Algebra)
    (hU : ∀ i, U i ∈ L.layer (wgt i)) (w : Word ι) :
    w.eval (k := ℝ) U ∈ L.layer (wordMultiweight wgt w) := by
  induction w with
  | letter a => exact hU a
  | bracket _ _ ha hb => exact L.bracket_mem ha hb

/-- Tensor cancellation kills the signed frequency of a top bracket of the
synchronized generators. The coefficient hypothesis is the componentwise
formula for those generators. -/
private theorem taggedWord_frequency_zero {ι : Type*} {N : NilpotentLieGroup.{u,v}}
    {t k r n : ℕ} {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (F : Fin n → Factor t r) (hF : productTensor F = 0)
    (wgt : ι → Fin 2 → ℕ) (β : ι → Fin r → ℕ) (U : ι → N.Algebra)
    (hwgt : ∀ i, wgt i ≠ 0) (hU : ∀ i, U i ∈ L.layer (wgt i))
    (g : Fin n → ι → P.grid.group.Algebra)
    (hg : ∀ j a c, index c ∈ squareFree t →
      ((P.grid.coordinates.symm (g j a)).val c : N.Algebra) =
        (slotGeneratorPolynomial (wgt a) (β a) (F j).slopes).coeff (slotExponent c) • U a)
    (w : Word ι) (hw : wordMultiweight wgt w = inputTop t)
    (hmem : ∀ j, w.eval (k := ℝ) (g j) ∈ P.top) :
    ∑ j, (F j).sign • factorFrequency P (F j).kind ⟨w.eval (k := ℝ) (g j), hmem j⟩ = 0 := by
  classical
  let u : L.layer (inputTop t) := ⟨w.eval (k := ℝ) U, hw ▸ word_mem_multiLayer L wgt U hU w⟩
  let l := wordLetters w
  let f (j : Fin n) (a : ι) := slotGeneratorPolynomial (wgt a) (β a) (F j).slopes
  let c (j : Fin n) := (wordPolynomial (f j) w).coeff (slotExponent (fullTag t))
  let z := η u / ((t + 1 : ℕ) * t.factorial : ℝ)
  have he : slotExponent (fullTag t) = subsetExponent Finset.univ := by
    ext i
    rw [slotExponent_apply, subsetExponent_apply, ite_eq_left (Finset.mem_univ _)]
    rfl
  have hp (j : Fin n) : c j * z =
      partitionPairing (fun i : Fin l.length => wgt (l.get i))
        (fun i => β (l.get i)) z (F j).slopes := by
    change (wordPolynomial (f j) w).coeff (slotExponent (fullTag t)) * z = _
    rw [he, wordPolynomial_eq_prod]
    exact slotGenerator_product_pairing _ _ _ _
  have hξ (j : Fin n) :
      factorFrequency P (F j).kind ⟨w.eval (k := ℝ) (g j), hmem j⟩ =
        (F j).kind.multiplier t • (c j * z) := by
    have htop : index (fullTag t) ∈ squareFree t := fun _ => le_rfl
    have htag := taggedWord_coefficient P.grid (g j) U (f j)
      (fun a => slotGenerator_coeff_zero _ _ _ (hwgt a)) (hg j) w (fullTag t) htop
    have hval := P.frequency_values ⟨w.eval (k := ℝ) (g j), hmem j⟩ (c j • u) htag.symm
    simp only [map_smul, smul_eq_mul] at hval
    cases (F j).kind
    · simp only [factorFrequency, Kind.multiplier, Rat.smul_def, Rat.cast_add,
        Rat.cast_natCast, Rat.cast_one, hval.1, z, Nat.cast_add, Nat.cast_one]
      have ht : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · simp only [factorFrequency, Kind.multiplier, Rat.smul_def, Rat.cast_add,
        Rat.cast_natCast, Rat.cast_one, hval.1, z, Nat.cast_add, Nat.cast_one]
      have ht : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · simp only [factorFrequency, Kind.multiplier, one_smul, hval.2, z]
      rw [mul_div_assoc]
  simp_rw [hξ, hp, smul_smul]
  exact partitionPairing_cancels _ _ _ F hF

open private ordinary_bracket project_preserves_ordinary from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem gridOrdinaryLayer_bracket {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) {i j : ℕ} {x y : G.group.Algebra}
    (hx : x ∈ gridOrdinaryLayer G i) (hy : y ∈ gridOrdinaryLayer G j) :
    ⁅x, y⁆ ∈ gridOrdinaryLayer G (i + j) := by
  change (G.coordinates.symm ⁅x,y⁆).val ∈ ordinaryTail _ _
  have h := G.bracket_coordinates (G.coordinates.symm x) (G.coordinates.symm y)
  simp only [LinearEquiv.apply_symm_apply] at h
  rw [h]
  exact project_preserves_ordinary _ _ (ordinary_bracket _ _ hx hy)

private theorem gridOrdinaryLayer_trivial {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) {i : ℕ} (hi : t + 1 < i) :
    gridOrdinaryLayer G i = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  apply (Submodule.mem_bot ℝ).mpr
  apply G.coordinates.symm.injective
  apply Subtype.ext
  funext c
  have hc : totalDegree (index c) ≤ t + 1 := c.val.property
  have hz' : (G.coordinates.symm z).val ∈ ordinaryTail (slotFiltration L) i := hz
  have hzero := mem_supported.mp hz' c (show ¬ max 1 i ≤ totalDegree (index c) by omega)
  rw [map_zero]
  exact hzero

private theorem taggedGenerator_mem {N : NilpotentLieGroup.{u,v}} {t r : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) (w : Fin 2 → ℕ) (β : Fin r → ℕ)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (U : L.layer w) (hw : 1 ≤ totalDegree w) :
    taggedGenerator G w β ℓ U ∈ gridOrdinaryLayer G (totalDegree w) := by
  change (G.coordinates.symm (taggedGenerator G w β ℓ U)).val ∈ ordinaryTail _ _
  apply mem_supported.mpr
  intro c hc
  change ¬ max 1 (totalDegree w) ≤ totalDegree (index c) at hc
  have hne : weight (index c) ≠ w := by
    intro h
    apply hc
    rw [← h, weight_degree] at hw
    rw [← h, weight_degree, max_eq_right hw]
  by_cases hs : index c ∈ squareFree t
  · apply Subtype.ext
    rw [taggedGenerator_coefficient _ _ _ _ _ _ hs, slotGenerator_coeff _ _ _ _ hs,
      ite_eq_right hne, zero_smul]
    rfl
  · exact mem_supported.mp (G.coordinates.symm (taggedGenerator G w β ℓ U)).property c hs

private theorem gridOrdinaryLayer_top {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) : gridOrdinaryLayer P.grid (t + 1) = P.top := by
  ext z
  exact ((P.grid.ordinary_coordinates (t + 1) (P.grid.coordinates.symm z)).symm.trans
    (by rw [P.grid.coordinates.apply_symm_apply])).trans (P.top_eq z).symm

private theorem taggedWord_frequency_zero_of_degree {ι : Type*}
    {N : NilpotentLieGroup.{u,v}} {t k r n : ℕ} {L : Filtration N (inputDegree t)}
    {M : FilteredNilmanifold N k} {φ : ScalarTest L M}
    {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (F : Fin n → Factor t r) (hF : productTensor F = 0)
    (wgt : ι → Fin 2 → ℕ) (β : ι → Fin r → ℕ) (U : ∀ a, L.layer (wgt a))
    (hwgt : ∀ i, wgt i ≠ 0)
    (w : Word ι) (hw : totalDegree (wordMultiweight wgt w) = t + 1)
    (hmem : ∀ j, w.eval (k := ℝ)
      (fun a => taggedGenerator P.grid (wgt a) (β a) (F j).slopes (U a)) ∈ P.top) :
    ∑ j, (F j).sign • factorFrequency P (F j).kind
      ⟨w.eval (k := ℝ) (fun a => taggedGenerator P.grid (wgt a) (β a) (F j).slopes (U a)),
        hmem j⟩ = 0 := by
  let g (j : Fin n) (a : ι) := taggedGenerator P.grid (wgt a) (β a) (F j).slopes (U a)
  let f (j : Fin n) (a : ι) := slotGeneratorPolynomial (wgt a) (β a) (F j).slopes
  let u (a : ι) : N.Algebra := U a
  have hg (j : Fin n) (a : ι) (c : Tag (slotDegree t)) (hc : index c ∈ squareFree t) :
      ((P.grid.coordinates.symm (g j a)).val c : N.Algebra) =
        (f j a).coeff (slotExponent c) • u a :=
    taggedGenerator_coefficient _ _ _ _ _ _ hc
  by_cases ht : wordMultiweight wgt w = inputTop t
  · exact taggedWord_frequency_zero P F hF wgt β u hwgt (fun a => (U a).property) g hg w ht hmem
  · have hnot : wordMultiweight wgt w ∉ (inputDegree t).indices := by
      intro h
      change wordMultiweight wgt w ≤ inputTop t at h
      apply ht
      have h0 := h 0
      have h1 := h 1
      rw [totalDegree, Fin.sum_univ_two] at hw
      simp only [inputTop, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      funext i
      fin_cases i <;> simp [inputTop] <;> omega
    have hzero := word_mem_multiLayer L wgt u (fun a => (U a).property) w
    rw [L.trivial _ hnot, Submodule.mem_bot] at hzero
    apply Finset.sum_eq_zero
    intro j _
    have htag := taggedWord_coefficient P.grid (g j) u (f j)
      (fun a => slotGenerator_coeff_zero _ _ _ (hwgt a)) (hg j) w (fullTag t) (fun _ => le_rfl)
    rw [hzero, smul_zero] at htag
    have hz := P.frequency_values ⟨w.eval (k := ℝ) (g j), hmem j⟩ 0 htag.symm
    simp only [map_zero, zero_div] at hz
    change (F j).sign • factorFrequency P (F j).kind _ = 0
    change (F j).sign • factorFrequency P (F j).kind ⟨w.eval (k := ℝ) (g j), hmem j⟩ = 0
    cases (F j).kind <;> simp only [factorFrequency, hz.1, hz.2, smul_zero]

open private tag_injective from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem card_subsetOfTag {t : ℕ} (c : Tag (slotDegree t)) (hc : index c ∈ squareFree t) :
    (subsetOfTag c).card = totalDegree (index c) := by
  unfold subsetOfTag totalDegree
  rw [← Nat.cast_id ((Finset.univ.filter fun i => index c i = 1).card), ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  have h : index c i ≤ 1 := hc i
  interval_cases hci : index c i <;> simp

private def polarizedDirection {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} (p : Trajectory L) (a : Tag (inputDegree t)) :
    L.layer (index a) :=
  ((index a 1).factorial : ℝ) • ⟨p.coefficient a.val, p.mem_layer a.val⟩

private def taggedAffineCoefficient {N : NilpotentLieGroup.{u,v}} {t r : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) (p : Trajectory L)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (a : Fin (t + 1) → ℝ) (β : Fin r → ℕ) :
    G.group.Algebra :=
  open Classical in
  G.coordinates ⟨fun c => if index c ∈ squareFree t then
    (∏ i ∈ subsetOfTag c, slotAffinePolynomial ℓ a i).coeff (Finsupp.equivFunOnFinite.symm β) •
      polarizedDirection p (weightTag c)
    else 0, by
      apply mem_supported.mpr
      intro c hc
      exact ite_eq_right hc⟩

private theorem taggedAffineCoefficient_apply {N : NilpotentLieGroup.{u,v}} {t r : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) (p : Trajectory L)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (a : Fin (t + 1) → ℝ) (β : Fin r → ℕ)
    (c : Tag (slotDegree t)) (hc : index c ∈ squareFree t) :
    ((G.coordinates.symm (taggedAffineCoefficient G p ℓ a β)).val c : N.Algebra) =
      (∏ i ∈ subsetOfTag c, slotAffinePolynomial ℓ a i).coeff (Finsupp.equivFunOnFinite.symm β) •
        (polarizedDirection p (weightTag c) : N.Algebra) := by
  classical
  rw [taggedAffineCoefficient, LinearEquiv.symm_apply_apply]
  let f : L.layer (weight (index c)) :=
    (∏ i ∈ subsetOfTag c, slotAffinePolynomial ℓ a i).coeff (Finsupp.equivFunOnFinite.symm β) •
      polarizedDirection p (weightTag c)
  change ((if index c ∈ squareFree t then f else 0 : L.layer (weight (index c))) : N.Algebra) = _
  rw [ite_eq_left hc]
  rfl

private theorem taggedAffineCoefficient_difference {N : NilpotentLieGroup.{u,v}} {t r : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) (p : Trajectory L)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (a : Fin (t + 1) → ℝ) (β : Fin r → ℕ) :
    taggedAffineCoefficient G p ℓ a β -
      (∑ j : Tag (inputDegree t), if totalDegree (index j) = totalDegree β then
        taggedGenerator G (index j) β ℓ (polarizedDirection p j) else 0) ∈
      gridOrdinaryLayer G (totalDegree β + 1) := by
  classical
  let g (j : Tag (inputDegree t)) :=
    if totalDegree (index j) = totalDegree β then
      taggedGenerator G (index j) β ℓ (polarizedDirection p j) else 0
  let x := taggedAffineCoefficient G p ℓ a β - ∑ j, g j
  change (G.coordinates.symm x).val ∈ ordinaryTail _ _
  apply mem_supported.mpr
  intro c hc
  by_cases hs : index c ∈ squareFree t
  · apply Subtype.ext
    change ((G.coordinates.symm x).val c : N.Algebra) = 0
    have hmap (z : G.group.Algebra) :
        ((G.coordinates.symm z).val c : N.Algebra) =
          (((slotFiltration L).layer (index c)).subtype.comp
            ((LinearMap.proj c).comp ((supported _ _).subtype.comp G.coordinates.symm.toLinearMap))) z := rfl
    let j := weightTag c
    have hcd : (subsetOfTag c).card = totalDegree (index j) := by
      rw [card_subsetOfTag c hs]
      exact (weight_degree (index c)).symm
    have hdeg : (subsetOfTag c).card ≤ totalDegree β := by
      rw [card_subsetOfTag c hs]
      change ¬ max 1 (totalDegree β + 1) ≤ totalDegree (index c) at hc
      omega
    have hz (i : Tag (inputDegree t)) (hi : i ≠ j) :
        ((G.coordinates.symm (g i)).val c : N.Algebra) = 0 := by
      have hne : weight (index c) ≠ index i :=
        fun h => hi (tag_injective h.symm)
      dsimp only [g]
      split_ifs
      · rw [taggedGenerator_coefficient _ _ _ _ _ _ hs, slotGenerator_coeff _ _ _ _ hs,
          ite_eq_right hne, zero_smul]
      · simp
    have hsumeq :
        (∑ i : Tag (inputDegree t), ((G.coordinates.symm (g i)).val c : N.Algebra)) =
          ((G.coordinates.symm (g j)).val c : N.Algebra) :=
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi => hz i hi)
    rw [hmap]
    dsimp only [x]
    rw [map_sub, map_sum]
    simp only [← hmap]
    rw [hsumeq, taggedAffineCoefficient_apply _ _ _ _ _ _ hs, sub_eq_zero]
    by_cases he : totalDegree (index j) = totalDegree β
    · dsimp only [g]
      rw [ite_eq_left he, taggedGenerator_coefficient _ _ _ _ _ _ hs, slotGenerator_coeff _ _ _ _ hs,
        ite_eq_left (show weight (index c) = index j from rfl),
        slotAffine_coeff_eq_of_card_le _ _ _ _ hdeg]
    · have hlt : (subsetOfTag c).card < totalDegree β :=
        lt_of_le_of_ne hdeg (fun h => he (hcd.symm.trans h))
      dsimp only [g]
      rw [ite_eq_right he, slotAffine_coeff_eq_zero_of_card_lt _ _ _ _ hlt, zero_smul]
      simp
  · exact mem_supported.mp (G.coordinates.symm x).property c hs

open private eval_degree_bounded from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarize

private theorem eval_slotAffinePolynomial {t r : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (a : Fin (t + 1) → ℝ) (i : Fin (t + 1)) (x : Fin r → ℝ) :
    MvPolynomial.eval x (slotAffinePolynomial ℓ a i) = a i + ∑ j, (ℓ i j : ℝ) * x j := by
  simp [slotAffinePolynomial, slotLinearPolynomial, add_comm]

/-- The coefficient vectors reconstruct the whole affine-substituted log
trajectory, including its unrestricted constant coefficient. -/
private theorem taggedAffineCoefficient_eval {N : NilpotentLieGroup.{u,v}} {t r : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C)
    (ℓ : Fin (t + 1) → Fin r → ℚ) (a : Fin (t + 1) → ℝ) (x : Fin r → ℝ) :
    (∑ β : MultiIndex r (t + 1), monomial β.val x •
      taggedAffineCoefficient P.grid P.normalized ℓ a β.val) =
      P.trajectory.logPolynomial (fun i => a i + ∑ j, (ℓ i j : ℝ) * x j) := by
  classical
  let y (i : Fin (t + 1)) := a i + ∑ j, (ℓ i j : ℝ) * x j
  change _ = P.trajectory.logPolynomial y
  apply P.grid.coordinates.symm.injective
  apply Subtype.ext
  funext c
  by_cases hc : index c ∈ squareFree t
  · apply Subtype.ext
    let E := ((slotFiltration L).layer (index c)).subtype.comp
      ((LinearMap.proj c).comp ((supported _ _).subtype.comp P.grid.coordinates.symm.toLinearMap))
    change E _ = _
    rw [map_sum]
    simp only [map_smul]
    have he (β : MultiIndex r (t + 1)) :
        E (taggedAffineCoefficient P.grid P.normalized ℓ a β.val) =
          (∏ i ∈ subsetOfTag c, slotAffinePolynomial ℓ a i).coeff
            (Finsupp.equivFunOnFinite.symm β.val) •
            (polarizedDirection P.normalized (weightTag c) : N.Algebra) :=
      taggedAffineCoefficient_apply _ _ _ _ _ _ hc
    simp_rw [he, smul_smul, ← Finset.sum_smul]
    rw [P.tagged_log y]
    have hdeg : (∏ i ∈ subsetOfTag c, slotAffinePolynomial ℓ a i).totalDegree ≤ t + 1 := by
      apply (MvPolynomial.totalDegree_finsetProd ..).trans
      calc
        _ ≤ (subsetOfTag c).card :=
          (Finset.sum_le_sum (fun i _ => slotAffinePolynomial_degree ℓ a i)).trans_eq (by simp)
        _ ≤ t + 1 := (card_subsetOfTag c hc).trans_le c.val.property
    have hmono : monomial (index c) y = ∏ i ∈ subsetOfTag c, y i := by
      rw [monomial, subsetOfTag, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      have h : index c i ≤ 1 := hc i
      interval_cases hi : index c i <;> simp
    have heval := eval_degree_bounded (∏ i ∈ subsetOfTag c, slotAffinePolynomial ℓ a i) hdeg x
    have hscalar :
        (∑ β : MultiIndex r (t + 1), monomial β.val x *
          (∏ i ∈ subsetOfTag c, slotAffinePolynomial ℓ a i).coeff
            (Finsupp.equivFunOnFinite.symm β.val)) = monomial (index c) y := by
      rw [← heval, map_prod, hmono]
      exact Finset.prod_congr rfl fun i _ => eval_slotAffinePolynomial ℓ a i x
    rw [hscalar]
    rw [polarizedLog]
    let v : L.layer (weight (index c)) :=
      ⟨P.normalized.coefficient (weightTag c).val, P.normalized.mem_layer (weightTag c).val⟩
    change monomial (index c) y • (((factorialWeight (index c)) • v : L.layer _) : N.Algebra) =
      ((if index c ∈ squareFree t then (monomial (index c) y * factorialWeight (index c)) • v
        else 0 : L.layer (weight (index c))) : N.Algebra)
    rw [ite_eq_left hc, Submodule.coe_smul, Submodule.coe_smul, smul_smul]
  · exact (mem_supported.mp (P.grid.coordinates.symm _).property c hc).trans
      (mem_supported.mp (P.grid.coordinates.symm _).property c hc).symm


end TaggedBrackets

section WeightedBrackets

open LieAlgebrasAndRepresentations.NilpotentBCH

variable {ι E : Type*} [LieRing E] [LieAlgebra ℝ E]

private theorem wordWeight_mono {weight effective : ι → ℕ}
    (h : weight ≤ effective) (w : Word ι) :
    wordWeight weight w ≤ wordWeight effective w := by
  induction w with
  | letter a => exact h a
  | bracket v w hv hw => exact Nat.add_le_add hv hw

private theorem length_le_wordWeight {weight : ι → ℕ} (h : ∀ i, 1 ≤ weight i) (w : Word ι) :
    w.length ≤ wordWeight weight w := by
  induction w with
  | letter a => exact h a
  | bracket v w hv hw => exact Nat.add_le_add hv hw

private theorem weightedSpan_antitone (g : ι → E) (weight : ι → ℕ) :
    Antitone (weightedSpan g weight) := by
  intro i j hij
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hij.trans hw, rfl⟩

private theorem weightedSpan_bracket {g : ι → E} {weight : ι → ℕ} {i j : ℕ} {x y : E}
    (hx : x ∈ weightedSpan g weight i) (hy : y ∈ weightedSpan g weight j) :
    ⁅x,y⁆ ∈ weightedSpan g weight (i + j) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem _ _ h₁ h₂ =>
    obtain ⟨w, hw, rfl⟩ := h₁
    obtain ⟨v, hv, rfl⟩ := h₂
    exact Submodule.subset_span ⟨.bracket w v, Nat.add_le_add hw hv, rfl⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ =>
    rw [add_lie]
    exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ =>
    rw [lie_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul_left _ _ _ _ _ h =>
    rw [smul_lie]
    exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h =>
    rw [lie_smul]
    exact Submodule.smul_mem _ _ h

private theorem word_mem_layer {g : ι → E} {weight : ι → ℕ} {S : ℕ → Submodule ℝ E}
    (hbr : ∀ i j x y, x ∈ S i → y ∈ S j → ⁅x,y⁆ ∈ S (i+j))
    (hg : ∀ a, g a ∈ S (weight a)) (w : Word ι) :
    w.eval (k := ℝ) g ∈ S (wordWeight weight w) := by
  induction w with
  | letter a => exact hg a
  | bracket v w hv hw => exact hbr _ _ _ _ hv hw

/-- Only words of the exact top weight can contribute. An error generator
has effective weight strictly greater than its assigned weight. -/
private theorem weightedSpan_top {g : ι → E} {weight effective : ι → ℕ}
    {S : ℕ → Submodule ℝ E} {s : ℕ}
    (hbr : ∀ i j x y, x ∈ S i → y ∈ S j → ⁅x,y⁆ ∈ S (i+j))
    (hg : ∀ a, g a ∈ S (effective a)) (hweight : weight ≤ effective)
    (htriv : ∀ d, s < d → S d = ⊥) :
    weightedSpan g weight s =
      Submodule.span ℝ {z | ∃ w : Word ι,
        wordWeight weight w = s ∧ wordWeight effective w = s ∧ w.eval (k := ℝ) g = z} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨w, hw, rfl⟩
    by_cases he : s < wordWeight effective w
    · have hz := word_mem_layer hbr hg w
      rw [htriv _ he, Submodule.mem_bot] at hz
      rw [hz]
      exact Submodule.zero_mem _
    · have hm := wordWeight_mono hweight w
      exact Submodule.subset_span ⟨w, by omega, by omega, rfl⟩
  · apply Submodule.span_mono
    rintro x ⟨w, hw, _, rfl⟩
    exact ⟨w, hw.ge, rfl⟩

end WeightedBrackets

open LieAlgebrasAndRepresentations.NilpotentBCH

section ProductLayer

private theorem word_eval_apply {ι : Type*} {N : NilpotentLieGroup.{0,0}} {n : ℕ}
    (g : ι → Fin n → N.Algebra) (w : Word ι) (j : Fin n) :
    w.eval (k := ℝ) g j = w.eval (k := ℝ) (fun a => g a j) := by
  induction w with
  | letter a => rfl
  | bracket a b ha hb =>
    change ⁅a.eval (k := ℝ) g j,b.eval (k := ℝ) g j⁆ = _
    rw [ha, hb]
    rfl

private theorem totalDegree_wordMultiweight {ι : Type*} (wgt : ι → Fin 2 → ℕ) (w : Word ι) :
    totalDegree (wordMultiweight wgt w) = wordWeight (fun a => totalDegree (wgt a)) w := by
  induction w with
  | letter a => rfl
  | bracket a b ha hb =>
    simp only [wordMultiweight, wordWeight, totalDegree, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [ha, hb]

private theorem positiveWeight_of_ne_zero {w : Fin 2 → ℕ} (hw : w ≠ 0) : 1 ≤ totalDegree w := by
  by_contra! h
  apply hw
  rw [totalDegree, Fin.sum_univ_two] at h
  funext i
  have h₀ : w 0 = 0 := by omega
  have h₁ : w 1 = 0 := by omega
  fin_cases i
  · exact h₀
  · exact h₁

private theorem word_without_errors {ι κ : Type*} {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    (wgt : ι → ℕ) (err : κ → ℕ) (g : ι → E) (b : κ → E) (w : Word (ι ⊕ κ))
    (hw : wordWeight (Sum.elim wgt (fun a => err a + 1)) w =
      wordWeight (Sum.elim wgt err) w) :
    ∃ v : Word ι, wordWeight wgt v = wordWeight (Sum.elim wgt err) w ∧
      v.eval (k := ℝ) g = w.eval (k := ℝ) (Sum.elim g b) := by
  have hle : Sum.elim wgt err ≤ Sum.elim wgt (fun a => err a + 1) := by
    intro a
    cases a with
    | inl a => exact le_rfl
    | inr a => exact Nat.le_succ _
  induction w with
  | letter a =>
    cases a with
    | inl a => exact ⟨.letter a, rfl, rfl⟩
    | inr a =>
      change err a + 1 = err a at hw
      omega
  | bracket a b ha hb =>
    have h₁ := wordWeight_mono hle a
    have h₂ := wordWeight_mono hle b
    simp only [wordWeight] at hw
    obtain ⟨va, hva, hga⟩ := ha (by omega)
    obtain ⟨vb, hvb, hgb⟩ := hb (by omega)
    refine ⟨.bracket va vb, ?_, ?_⟩
    · simp only [wordWeight, hva, hvb]
    · simp only [Word.eval, hga, hgb]

/-- The top generated layer of the product lies in the common kernel for
every coordinate choice. The error generators can be any family in the
ambient layers strictly above their assigned weights. -/
private theorem topLayer_frequency_zero {ι κ : Type*} {N : NilpotentLieGroup.{u,v}}
    {t k r n : ℕ} {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (F : Fin n → Factor t r) (hF : productTensor F = 0)
    (wgt : ι → Fin 2 → ℕ) (β : ι → Fin r → ℕ) (U : ∀ a, L.layer (wgt a))
    (hwgt : ∀ a, wgt a ≠ 0) (err : κ → ℕ) (b : κ → Fin n → P.grid.group.Algebra)
    (hb : ∀ a j, b a j ∈ gridOrdinaryLayer P.grid (err a + 1)) :
    let g (a : ι) (j : Fin n) := taggedGenerator P.grid (wgt a) (β a) (F j).slopes (U a)
    let W := weightedSpan (Sum.elim g b) (Sum.elim (fun a => totalDegree (wgt a)) err) (t + 1)
    ∃ h : W ≤ Submodule.pi Set.univ (fun _ : Fin n => P.top),
      ∀ x : W, productFrequency P F ⟨x.val, h x.property⟩ = 0 := by
  dsimp only
  let g (a : ι) (j : Fin n) := taggedGenerator P.grid (wgt a) (β a) (F j).slopes (U a)
  let gen := Sum.elim g b
  let weight := Sum.elim (fun a => totalDegree (wgt a)) err
  let effective := Sum.elim (fun a => totalDegree (wgt a)) (fun a => err a + 1)
  let S (i : ℕ) := Submodule.pi Set.univ (fun _ : Fin n => gridOrdinaryLayer P.grid i)
  have hS (i j) (x y) (hx : x ∈ S i) (hy : y ∈ S j) : ⁅x,y⁆ ∈ S (i + j) :=
    fun l hl => gridOrdinaryLayer_bracket _ (hx l hl) (hy l hl)
  have hg (a : ι ⊕ κ) : gen a ∈ S (effective a) := by
    cases a with
    | inl a =>
      exact fun j _ => taggedGenerator_mem _ _ _ _ _ (positiveWeight_of_ne_zero (hwgt a))
    | inr a => exact fun j _ => hb a j
  have hw : weight ≤ effective := by
    intro a
    cases a with
    | inl a => exact le_rfl
    | inr a => exact Nat.le_succ _
  have htriv (i : ℕ) (hi : t + 1 < i) : S i = ⊥ := by
    rw [show S i = Submodule.pi Set.univ (fun _ : Fin n => ⊥) from by
      simp only [S, gridOrdinaryLayer_trivial _ hi]]
    simp
  change ∃ h : weightedSpan gen weight (t + 1) ≤ _,
    ∀ x : weightedSpan gen weight (t + 1), productFrequency P F ⟨x.val, h x.property⟩ = 0
  rw [weightedSpan_top hS hg hw htriv]
  let K : Set (Fin n → P.grid.group.Algebra) := {x | ∃ w : Word (ι ⊕ κ),
    wordWeight weight w = t + 1 ∧ wordWeight effective w = t + 1 ∧ w.eval (k := ℝ) gen = x}
  have htop : Submodule.span ℝ K ≤ Submodule.pi Set.univ (fun _ : Fin n => P.top) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, _, he, rfl⟩
    have h := word_mem_layer hS hg w
    rw [he] at h
    intro j hj
    have hj' := h j hj
    rwa [gridOrdinaryLayer_top P] at hj'
  refine ⟨htop, ?_⟩
  rintro ⟨x, hx⟩
  change productFrequency P F ⟨x, htop hx⟩ = 0
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, he, rfl⟩ := hz
    obtain ⟨v, hv, hval⟩ := word_without_errors (fun a => totalDegree (wgt a))
      err g b w (he.trans hw.symm)
    have hd : totalDegree (wordMultiweight wgt v) = t + 1 := by
      rw [totalDegree_wordMultiweight, hv, hw]
    have hmem (j : Fin n) : v.eval (k := ℝ) (fun a => g a j) ∈ P.top := by
      rw [← word_eval_apply, hval]
      exact htop (Submodule.subset_span ⟨w, hw, he, rfl⟩) j (Set.mem_univ _)
    have hf := taggedWord_frequency_zero_of_degree P F hF wgt β U hwgt v hd hmem
    have hcoord (j : Fin n) : v.eval (k := ℝ) (fun a => g a j) = w.eval (k := ℝ) gen j :=
      (word_eval_apply g v j).symm.trans (congrFun hval j)
    change (∑ j, (F j).sign • factorFrequency P (F j).kind
      ⟨w.eval (k := ℝ) gen j, _⟩) = 0
    rw [← hf]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun y : P.top => (F j).sign • factorFrequency P (F j).kind y)
      (Subtype.ext (hcoord j).symm)
  | zero => exact (productFrequency P F).map_zero
  | add z y hz hy ihz ihy =>
    exact ((productFrequency P F).map_add ⟨z, htop hz⟩ ⟨y, htop hy⟩).trans
      (by rw [ihz, ihy, add_zero])
  | smul a z hz ih =>
    exact ((productFrequency P F).map_smul a ⟨z, htop hz⟩).trans (by rw [ih, smul_zero])

open private mem_supported from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private def productAffineCoeff {N : NilpotentLieGroup.{u,v}} {t k r n : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (F : Fin n → Factor t r) (β : Fin r → ℕ) :
    Fin n → P.grid.group.Algebra :=
  fun j => taggedAffineCoefficient P.grid P.normalized (F j).slopes (factorOffsets (F j)) β

private def productGenerator {N : NilpotentLieGroup.{u,v}} {t k r n : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (F : Fin n → Factor t r) (w : Fin 2 → ℕ) (β : Fin r → ℕ) :
    L.layer w →ₗ[ℝ] (Fin n → P.grid.group.Algebra) where
  toFun U j := taggedGenerator P.grid w β (F j).slopes U
  map_add' x y := by
    funext j
    apply P.grid.coordinates.symm.injective
    simp only [Pi.add_apply, map_add]
    apply Subtype.ext
    funext c
    apply Subtype.ext
    by_cases hc : index c ∈ squareFree t
    · change ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes (x + y))).val c :
        N.Algebra) =
        ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes x)).val c :
          N.Algebra) +
        ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes y)).val c :
          N.Algebra)
      simp only [taggedGenerator_coefficient _ _ _ _ _ _ hc, Submodule.coe_add, smul_add]
    · have hz (U : L.layer w) :
          (P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes U)).val c = 0 :=
        mem_supported.mp (P.grid.coordinates.symm _).property c hc
      change ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes (x + y))).val c :
        N.Algebra) =
        (((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes x)).val c +
          (P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes y)).val c :
          (slotFiltration L).layer (index c)) : N.Algebra)
      simp only [hz, add_zero]
  map_smul' a x := by
    funext j
    apply P.grid.coordinates.symm.injective
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
    apply Subtype.ext
    funext c
    apply Subtype.ext
    by_cases hc : index c ∈ squareFree t
    · change ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes (a • x))).val c :
        N.Algebra) = a •
        ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes x)).val c : N.Algebra)
      rw [taggedGenerator_coefficient _ _ _ _ _ _ hc, taggedGenerator_coefficient _ _ _ _ _ _ hc,
        Submodule.coe_smul, smul_comm]
    · have hz (U : L.layer w) :
          (P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes U)).val c = 0 :=
        mem_supported.mp (P.grid.coordinates.symm _).property c hc
      change ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes (a • x))).val c :
        N.Algebra) = a •
        ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes x)).val c : N.Algebra)
      simp only [hz, Submodule.coe_zero, smul_zero]

/-- The common affine log trajectory is adapted in positive degrees to any
layer containing the synchronized basis generators and the indicated
higher-layer errors. -/
private theorem productAffineCoeff_mem {N : NilpotentLieGroup.{u,v}} {t k r n : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (F : Fin n → Factor t r) (β : Fin r → ℕ)
    (b : ComponentBases L) (W : Submodule ℝ (Fin n → P.grid.group.Algebra))
    (hg : ∀ j : Tag (inputDegree t), totalDegree (index j) = totalDegree β →
      ∀ i, productGenerator P F (index j) β (b.basis j i) ∈ W)
    (herror : Submodule.pi Set.univ (fun _ : Fin n =>
      gridOrdinaryLayer P.grid (totalDegree β + 1)) ≤ W) :
    productAffineCoeff P F β ∈ W := by
  classical
  let a (j : Tag (inputDegree t)) := productGenerator P F (index j) β (polarizedDirection P.normalized j)
  let z := ∑ j : Tag (inputDegree t), if totalDegree (index j) = totalDegree β then a j else 0
  have hz : z ∈ W := by
    apply Submodule.sum_mem
    intro j _
    by_cases hj : totalDegree (index j) = totalDegree β
    · rw [ite_eq_left hj]
      dsimp only [a]
      generalize polarizedDirection P.normalized j = U
      rw [← (b.basis j).sum_repr U, map_sum]
      simp only [map_smul]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hg j hj i)
    · rw [ite_eq_right hj]
      exact Submodule.zero_mem _
  have he : productAffineCoeff P F β - z ∈ W := by
    apply herror
    intro i _
    have hpoint :
        z i = ∑ j : Tag (inputDegree t), if totalDegree (index j) = totalDegree β then
          taggedGenerator P.grid (index j) β (F i).slopes (polarizedDirection P.normalized j)
        else 0 := by
      dsimp only [z]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    change taggedAffineCoefficient P.grid P.normalized (F i).slopes (factorOffsets (F i)) β -
      z i ∈ _
    rw [hpoint]
    exact taggedAffineCoefficient_difference _ _ _ _ _
  simpa only [sub_add_cancel] using W.add_mem he hz

end ProductLayer


open private mem_supported from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

section Assembly

variable {N : NilpotentLieGroup.{u,v}} {t k r n C : ℕ}
  {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}

private abbrev ProductLayer (P : PolarizedTests φ η A C) (n d : ℕ) :=
  Submodule.pi Set.univ (fun _ : Fin n => gridOrdinaryLayer P.grid d)

private theorem productLayer_antitone (P : PolarizedTests φ η A C) :
    Antitone (ProductLayer P n) := by
  intro i j hij x hx l hl
  change (P.grid.coordinates.symm (x l)).val ∈ ordinaryTail _ _
  apply mem_supported.mpr
  intro c hc
  exact mem_supported.mp (hx l hl) c (fun h => hc ((max_le_max_left 1 hij).trans h))

private theorem productLayer_one (P : PolarizedTests φ η A C) :
    ProductLayer P n 1 = ⊤ := by
  apply top_unique
  intro x _ j _
  change (P.grid.coordinates.symm (x j)).val ∈ ordinaryTail _ _
  apply mem_supported.mpr
  intro c hc
  have hd : 1 ≤ totalDegree (index c) := by
    by_contra! h
    apply c.property.2
    ext a
    have ha := Finset.single_le_sum (f := index c) (fun i _ => Nat.zero_le _) (Finset.mem_univ a)
    change _ < 1 at h
    unfold totalDegree at h
    simpa using (show index c a = 0 by omega)
  exact (hc (by change max 1 1 ≤ totalDegree (index c); simpa only [max_self] using hd)).elim

private theorem productLayer_bracket (P : PolarizedTests φ η A C) (i j : ℕ)
    (x y : Fin n → P.grid.group.Algebra) (hx : x ∈ ProductLayer P n i)
    (hy : y ∈ ProductLayer P n j) : ⁅x,y⁆ ∈ ProductLayer P n (i+j) :=
  fun l hl => gridOrdinaryLayer_bracket _ (hx l hl) (hy l hl)

private theorem productLayer_trivial (P : PolarizedTests φ η A C) {d : ℕ}
    (hd : t + 1 < d) : ProductLayer P n d = ⊥ := by
  simp only [ProductLayer, gridOrdinaryLayer_trivial _ hd]
  simp

open Classical in
private theorem productGenerator_formula (P : PolarizedTests φ η A C) (F : Fin n → Factor t r)
    {w : Fin 2 → ℕ} (β : Fin r → ℕ) (U : L.layer w) (j : Fin n) (z : Tag (slotDegree t)) :
    ((P.grid.coordinates.symm (productGenerator P F w β U j)).val z : N.Algebra) =
      if index z ∈ squareFree t ∧ weight (index z) = w then
        (slotSlopeCoeff (F j).slopes β (Finset.univ.filter fun i => index z i = 1) : ℝ) •
          (U : N.Algebra) else 0 := by
  by_cases hz : index z ∈ squareFree t
  · change ((P.grid.coordinates.symm (taggedGenerator P.grid w β (F j).slopes U)).val z :
        N.Algebra) = _
    rw [taggedGenerator_coefficient _ _ _ _ _ _ hz, slotGenerator_coeff _ _ _ _ hz]
    by_cases hw : weight (index z) = w
    · simp [hz, hw, subsetOfTag]
    · simp [hz, hw]

  · have hzero := mem_supported.mp (P.grid.coordinates.symm (productGenerator P F w β U j)).property z hz
    simp [hz, hzero]

private abbrev SyncIndex (b : ComponentBases L) (r : ℕ) :=
  Σ a : Tag (inputDegree t), MultiIndex r (t + 1) × Fin (b.dim a)

private def syncGenerator (P : PolarizedTests φ η A C) (F : Fin n → Factor t r)
    (b : ComponentBases L) (a : SyncIndex b r) :=
  productGenerator P F (index a.1) a.2.1.val (b.basis a.1 a.2.2)

private def errorGenerator (P : PolarizedTests φ η A C) (n : ℕ) {m : ℕ → ℕ}
    (e : ∀ d, Module.Basis (Fin (m d)) ℝ (ProductLayer P n (d+1)))
    (a : Σ d, Fin (m d)) : Fin n → P.grid.group.Algebra := e a.1 a.2

private abbrev syncWeight {b : ComponentBases L} (a : SyncIndex b r) := totalDegree (index a.1)

private abbrev generatedLayers (P : PolarizedTests φ η A C) (F : Fin n → Factor t r)
    (b : ComponentBases L) {m : ℕ → ℕ}
    (e : ∀ d, Module.Basis (Fin (m d)) ℝ (ProductLayer P n (d+1))) :=
  weightedSpan (Sum.elim (syncGenerator P F b) (errorGenerator P n e))
    (Sum.elim syncWeight Sigma.fst)

private theorem errorLayer_le (P : PolarizedTests φ η A C) (F : Fin n → Factor t r)
    (b : ComponentBases L) {m : ℕ → ℕ}
    (e : ∀ d, Module.Basis (Fin (m d)) ℝ (ProductLayer P n (d+1))) (d : ℕ) :
    ProductLayer P n (d+1) ≤ generatedLayers P F b e d := by
  intro x hx
  let y : ProductLayer P n (d+1) := ⟨x,hx⟩
  have h : x = ∑ i, (e d).repr y i • errorGenerator P n e ⟨d,i⟩ := by
    have hy := congrArg (ProductLayer P n (d+1)).subtype ((e d).sum_repr y)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, errorGenerator] using hy.symm
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨.letter (.inr ⟨d,i⟩), le_rfl, rfl⟩)

private theorem layerControl (P : PolarizedTests φ η A C) (F : Fin n → Factor t r)
    (b : ComponentBases L) {m : ℕ → ℕ}
    (e : ∀ d, Module.Basis (Fin (m d)) ℝ (ProductLayer P n (d+1))) :
    ∀ d, generatedLayers P F b e d ≤ ProductLayer P n d := by
  intro d
  apply Submodule.span_le.mpr
  rintro x ⟨w, hw, rfl⟩
  refine productLayer_antitone P hw (word_mem_layer (productLayer_bracket P) ?_ w)
  intro a
  cases a with
  | inl a =>
    exact fun j _ => taggedGenerator_mem _ _ _ _ _
      (positiveWeight_of_ne_zero a.1.property.2)
  | inr a =>
    exact productLayer_antitone P (Nat.le_succ _) (e a.1 a.2).property

private theorem adaptedCoefficients (P : PolarizedTests φ η A C) (F : Fin n → Factor t r)
    (b : ComponentBases L) {m : ℕ → ℕ}
    (e : ∀ d, Module.Basis (Fin (m d)) ℝ (ProductLayer P n (d+1))) :
    ∀ β : MultiIndex r (t + 1),
      productAffineCoeff P F β.val ∈ generatedLayers P F b e (totalDegree β.val) := by
  intro β
  apply productAffineCoeff_mem P F β.val b
  · intro j hj i
    exact Submodule.subset_span ⟨.letter (.inl ⟨j, β, i⟩), hj.ge, rfl⟩
  · exact errorLayer_le P F b e _

end Assembly

open private q_le_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem Q_mul_le {A : ℝ} (hA : 2 ≤ A) (a b : ℕ) :
    Q A a * Q A b ≤ Q A (max a b + 1) := by
  have ha := q_le_q hA (le_max_left a b)
  have hb := q_le_q hA (le_max_right a b)
  apply (mul_le_mul ha hb (Real.exp_pos _).le (Real.exp_pos _).le).trans
  unfold Q power
  rw [← Real.exp_add, Real.exp_le_exp, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hA (pow_nonneg (show 0 ≤ A by linarith) (max a b))]

section RationalControl

open RationalOpsSpec
open InvPolarizeGridsSpec
open private sumBound_le_budget ceil_q q_le_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private height_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem ratHeight_zero (H : ℕ) (hH : 1 ≤ H) : height 0 ≤ H := by
  simpa [height] using hH

private theorem boundedCastSum {J : Type} [Fintype J] (x : J → ℝ) (H : ℕ) (hH : 1 ≤ H)
    (hx : ∀ j, RationalEntryHeightAtMost (x j) H) :
    RationalEntryHeightAtMost (∑ j, x j) (sumBound (Fintype.card J) H) := by
  choose a ha hb using hx
  refine ⟨∑ j, a j, by simp only [Rat.cast_sum, ha], ?_⟩
  exact_mod_cast (RationalOps.sumProduct a H hH (fun j => by exact_mod_cast hb j)).1

private theorem boundedCastAtQMul {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} {x y : ℝ}
    (hx : RationalEntryHeightAtMost x (Q A C))
    (hy : RationalEntryHeightAtMost y (Q A D)) :
    RationalEntryHeightAtMost (x * y) (Q A (max C D + 1)) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  refine ⟨a * b, Rat.cast_mul .., ?_⟩
  have h := Nat.cast_le (α := ℝ).2 (RationalOps.arithmetic a b).1
  push_cast at h
  exact h.trans ((mul_le_mul ha hb (Nat.cast_nonneg _) (Real.exp_pos _).le).trans (Q_mul_le hA C D))

private theorem controlledSum (C D : ℕ) : ∃ E : ℕ, ∀ {J : Type} [Fintype J]
    {A : ℝ}, 2 ≤ A → ControlledCount A C (Fintype.card J) → ∀ x : J → ℝ,
    (∀ j, RationalEntryHeightAtMost (x j) (Q A D)) →
    RationalEntryHeightAtMost (∑ j, x j) (Q A E) := by
  obtain ⟨E,hE⟩ := Grids.budget.2.2 1 C (D+1)
  refine ⟨E, ?_⟩
  intro J _ A hA hd x hx
  let M := ⌈Q A D⌉₊
  have hM : 1 ≤ M := (ceil_q hA D).1
  apply height_weaken (boundedCastSum x M hM (fun j => height_weaken (hx j) (Nat.le_ceil _)))
  apply le_trans _ (hE A (Fintype.card J) M hA hM hd (ceil_q hA D).2)
  exact_mod_cast (show sumBound (Fintype.card J) M ≤ iteratedBudget (Fintype.card J) M 1 from
    (by
      have hbudget := sumBound_le_budget (Fintype.card J) (Fintype.card J) M M le_rfl hM
      rw [max_self] at hbudget
      refine le_trans ?_ hbudget
      unfold sumBound
      gcongr
      exact Nat.le_mul_of_pos_right _ hM))

private theorem controlledWord (D C L : ℕ) :
    ∃ H : ℕ, ∀ {J ι : Type} [Fintype J]
    {E : Type} [LieRing E] [LieAlgebra ℝ E] (b : Module.Basis J ℝ E) {A : ℝ}, 2 ≤ A → ControlledCount A D (Fintype.card J) →
    (∀ i j k, RationalEntryHeightAtMost (b.repr ⁅b i,b j⁆ k) (Q A C)) →
    ∀ (g : ι → E), (∀ a k, RationalEntryHeightAtMost (b.repr (g a) k) (Q A C)) →
    ∀ w : Word ι, w.length ≤ L → ∀ k,
      RationalEntryHeightAtMost (b.repr (w.eval (k := ℝ) g) k) (Q A H) := by
  induction L with
  | zero =>
    refine ⟨C, ?_⟩
    intro J ι _ E _ _ b A hA hd hb g hg w hw
    have hpos : 0 < w.length := by induction w <;> simp_all [Word.length]
    omega
  | succ l ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨H,hH⟩ := controlledSum (D+D) (max (K+1) C + 1)
    refine ⟨max C H, ?_⟩
    intro J ι _ E _ _ b A hA hd hb g hg w hw k
    cases w with
    | letter a => exact height_weaken (hg a k) (q_le_q hA (le_max_left _ _))
    | bracket u v =>
      have pos (w : Word ι) : 0 < w.length := by induction w <;> simp_all [Word.length]
      have hu : u.length ≤ l := by simp only [Word.length] at hw; have := pos v; omega
      have hv : v.length ≤ l := by simp only [Word.length] at hw; have := pos u; omega
      let X := u.eval (k := ℝ) g
      let Y := v.eval (k := ℝ) g
      have he : b.repr ⁅X,Y⁆ k =
          ∑ p : J × J, (b.repr X p.1 * b.repr Y p.2) * b.repr ⁅b p.1,b p.2⁆ k := by
        conv_lhs => rw [← b.sum_repr X, ← b.sum_repr Y]
        simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
          Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by ring
      have hcount : ControlledCount A (D+D) (Fintype.card (J × J)) := by
        simp only [ControlledCount, power, Fintype.card_prod, Nat.cast_mul, pow_add]
        exact mul_le_mul (show (Fintype.card J : ℝ) ≤ A^D from hd) hd (by positivity) (by positivity)
      change RationalEntryHeightAtMost (b.repr ⁅X,Y⁆ k) _
      rw [he]
      exact height_weaken (hH hA hcount _ (fun p =>
        boundedCastAtQMul hA
          (by simpa only [max_self] using
            boundedCastAtQMul hA (hK b hA hd hb g hg u hu p.1) (hK b hA hd hb g hg v hv p.2))
          (hb p.1 p.2 k))) (q_le_q hA (le_max_right _ _))

end RationalControl

section ErrorBases

open InvPolarizeGridsSpec

variable {N : NilpotentLieGroup.{u,v}} {t k n C : ℕ}
  {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}

private abbrev PackedIndex (P : PolarizedTests φ η A C) :=
  GridIndex P.bases (squareFree t : Set _)

private abbrev ProductIndex (P : PolarizedTests φ η A C) (n : ℕ) :=
  Fin (n * Fintype.card (PackedIndex P))

private def productIndex (P : PolarizedTests φ η A C) (n : ℕ) :
    (Σ _ : Fin n, PackedIndex P) ≃ ProductIndex P n :=
  (Equiv.sigmaEquivProd _ _).trans
    (((Equiv.refl (Fin n)).prodCongr (Fintype.equivFin (PackedIndex P))).trans finProdFinEquiv)

private theorem productCoordinates_apply (P : PolarizedTests φ η A C)
    (x : Fin n → P.grid.group.Algebra) (j : Fin n) (i : PackedIndex P) :
    productCoordinates P n x (productIndex P n ⟨j,i⟩) =
      (gridBasis P.grid).repr (x j) i := by
  change (gridBasis P.grid).equivFun (x ((productIndex P n).symm
      (productIndex P n ⟨j,i⟩)).1)
    ((productIndex P n).symm (productIndex P n ⟨j,i⟩)).2 = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem productLayer_coordinates (P : PolarizedTests φ η A C) (d : ℕ)
    (x : Fin n → P.grid.group.Algebra) :
    x ∈ ProductLayer P n d ↔
      ∀ (j : Fin n) (l : PackedIndex P), (¬ max 1 d ≤ totalDegree (index l.1.val)) →
        (gridBasis P.grid).repr (x j) l = 0 := by
  change (∀ j (_ : j ∈ (Set.univ : Set (Fin n))),
    (P.grid.coordinates.symm (x j)).val ∈ ordinaryTail _ d) ↔ _
  simp only [Set.mem_univ, forall_const]
  constructor
  · intro h j l hl
    rw [← Module.Basis.equivFun_apply, gridBasis_equivFun_apply, mem_supported.mp (h j) _ hl, map_zero, Pi.zero_apply]
  · intro h j
    apply mem_supported.mpr
    intro a ha
    by_cases hs : index a ∈ squareFree t
    · apply (P.bases.basis a).equivFun.injective
      ext i
      have hh := h j ⟨⟨a,hs⟩,i⟩ ha
      rw [← Module.Basis.equivFun_apply, gridBasis_equivFun_apply] at hh
      simpa only [map_zero, Pi.zero_apply] using hh
    · exact mem_supported.mp (P.grid.coordinates.symm (x j)).property a hs

set_option maxHeartbeats 1000000 in
private theorem rationalErrorBases (P : PolarizedTests φ η A C) (n : ℕ) :
    ∃ (m : ℕ → ℕ) (e : ∀ d, Module.Basis (Fin (m d)) ℝ (ProductLayer P n (d+1))),
      ∀ d a j i, (gridBasis P.grid).repr (errorGenerator P n e ⟨d,a⟩ j) i = 0 ∨
        (gridBasis P.grid).repr (errorGenerator P n e ⟨d,a⟩ j) i = 1 := by
  classical
  let V := Fin n → P.grid.group.Algebra
  let f := productCoordinates P n
  let b := Module.Basis.ofEquivFun f
  let good (d : ℕ) (k : ProductIndex P n) :=
    max 1 (d+1) ≤ totalDegree (index ((productIndex P n).symm k).2.1.val)
  have hs (d : ℕ) : ProductLayer P n (d+1) = Submodule.span ℝ (Set.range
      (fun a : {k // good d k} => b a.val)) := by
    ext x
    rw [show Set.range (fun a : {k // good d k} => b a.val) = b '' {k | good d k} by
      ext y
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩, b.mem_span_image, productLayer_coordinates]
    constructor
    · intro h k hk
      by_contra hn
      let a := (productIndex P n).symm k
      have hz := h a.1 a.2 hn
      apply (Finsupp.mem_support_iff.mp hk)
      change f x k = 0
      rw [← (productIndex P n).apply_symm_apply k, productCoordinates_apply]
      exact hz
    · intro h j l hl
      rw [← productCoordinates_apply P x j l]
      change b.repr x (productIndex P n ⟨j,l⟩) = 0
      by_contra hn
      have := h ((Finsupp.mem_support_iff).mpr hn)
      apply hl
      simpa [good] using this
  let e (d : ℕ) := (Module.Basis.span (v := fun a : {k // good d k} => b a.val)
      (b.linearIndependent.comp Subtype.val Subtype.val_injective)).map
        (LinearEquiv.ofEq _ _ (hs d).symm)
  let m (d : ℕ) := Fintype.card {k // good d k}
  refine ⟨m, fun d => (e d).reindex (Fintype.equivFin _), ?_⟩
  intro d a j i
  let v := (Fintype.equivFin {k // good d k}).symm a
  have he : (errorGenerator P n (fun d => (e d).reindex (Fintype.equivFin _)) ⟨d,a⟩ : V) =
      b v.val := by
    simp [errorGenerator, e, v]
  rw [← productCoordinates_apply, he]
  change b.repr (b v.val) (productIndex P n ⟨j,i⟩) = 0 ∨
    b.repr (b v.val) (productIndex P n ⟨j,i⟩) = 1
  rw [Module.Basis.repr_self_apply]
  split_ifs <;> simp

end ErrorBases

section BasisTransfer

open RationalOpsSpec InvPolarizeGridsSpec
open private card_control height_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private invBound_le_budget sumBound_le_budget ceil_q q_le_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem subspace_representations {V : Type u} [AddCommGroup V] [Module ℝ V]
    {d m : ℕ} (B : Module.Basis (Fin d) ℝ V) (W : Submodule ℝ V)
    (b : Module.Basis (Fin m) ℝ W) (M : ℕ) (hM : 1 ≤ M)
    (hb : ∀ j i, RationalEntryHeightAtMost (B.repr (b j : V) i) M) :
    ∃ p : V →ₗ[ℝ] W, (∀ x : W, p x = x) ∧
      ∀ i j, RationalEntryHeightAtMost (b.repr (p (B i)) j) (inverseBound m M) := by
  classical
  choose a ha hh using hb
  let T : Matrix (Fin d) (Fin m) ℚ := fun i j => a j i
  obtain ⟨S,hS,hTS,_⟩ := RationalOps.section T M hM (fun i j => by exact_mod_cast hh j i)
  let S' := S.map (Rat.castHom ℝ)
  let T' := T.map (Rat.castHom ℝ)
  let p := Matrix.toLin B b S'
  have ht : LinearMap.toMatrix b B W.subtype = T' := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact (ha j i).symm
  refine ⟨p, ?_, ?_⟩
  · have hm : W.subtype.comp (p.comp W.subtype) = W.subtype := by
      apply (LinearMap.toMatrix b B).injective
      rw [LinearMap.toMatrix_comp b b B, LinearMap.toMatrix_comp b B b, ht]
      change T' * (LinearMap.toMatrix B b (Matrix.toLin B b S') * T') = T'
      rw [LinearMap.toMatrix_toLin, ← Matrix.mul_assoc]
      simpa only [Matrix.map_mul] using
        congrArg (fun A : Matrix (Fin d) (Fin m) ℚ => A.map (Rat.castHom ℝ)) hTS
    intro x
    exact Subtype.ext (LinearMap.congr_fun hm x)
  · intro i j
    refine ⟨S j i, ?_, ?_⟩
    · change S' j i = _
      rw [← LinearMap.toMatrix_toLin B b S', LinearMap.toMatrix_apply]
    · exact_mod_cast (by simpa using hS j i : height (S j i) ≤ inverseBound m M)

private def transferDirection {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} {a : Fin 2 → ℕ} (c : Tag (slotDegree t))
    (h : weight (index c) = a) (x : L.layer a) : (slotFiltration L).layer (index c) :=
  ⟨x.val, show _ ∈ L.layer (weight (index c)) from h.symm ▸ x.property⟩

private theorem controlledComponentTransfer (C : ℕ) : ∃ E : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {t k d : ℕ}
      {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) {A : ℝ} (_hA : 2 ≤ A)
      (b : ComponentBases L) (bs : ComponentBases (slotFiltration L)),
      ControlledCount A C d → IsControlledBasis b B A C → IsControlledBasis bs B A C →
      ∀ (a : Tag (inputDegree t)) (c : Tag (slotDegree t))
        (h : weight (index c) = index a) (i : Fin (b.dim a)) (j : Fin (bs.dim c)),
        RationalEntryHeightAtMost ((bs.basis c).repr (transferDirection c h (b.basis a i)) j) (Q A E) := by
  obtain ⟨E₁,hE₁⟩ := Grids.budget.2.2 1 C (C+1)
  obtain ⟨E₂,hE₂⟩ := controlledSum C (max C E₁ + 1)
  refine ⟨E₂, ?_⟩
  intro N t k d L M B A hA b bs hd hb hbs a c h i j
  let M₀ := ⌈Q A C⌉₊
  have hM := (ceil_q hA C).1
  let W := (slotFiltration L).layer (index c)
  let bc : Module.Basis (Fin (bs.dim c)) ℝ W := bs.basis c
  let z : W := transferDirection c h (b.basis a i)
  have hz : (z : N.Algebra) = b.basis a i := rfl
  obtain ⟨p,hp,hpheight⟩ := subspace_representations B.basis W bc M₀ hM
    (fun j l => height_weaken (hbs.2.1 c j l) (Nat.le_ceil _))
  have hc : ControlledCount A C (bs.dim c) :=
    card_control hbs.1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
  have hi : (inverseBound (bs.dim c) M₀ : ℝ) ≤ Q A E₁ :=
    (Nat.cast_le.mpr (invBound_le_budget (bs.dim c) (bs.dim c) M₀ le_rfl hM)).trans
      (hE₁ A (bs.dim c) M₀ hA hM hc (ceil_q hA C).2)
  change RationalEntryHeightAtMost (bc.repr z j) _
  have he : bc.repr z j =
      ∑ l, B.basis.repr (z : N.Algebra) l * bc.repr (p (B.basis l)) j := by
    conv_lhs => rw [← hp z, ← B.basis.sum_repr (z : N.Algebra)]
    simp only [map_sum, map_smul]
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finsupp.smul_apply, smul_eq_mul]
  rw [he]
  apply hE₂ hA (by simpa using hd)
  intro l
  apply boundedCastAtQMul hA
  · simpa [hz] using hb.2.1 a i l
  · exact height_weaken (hpheight l j) hi

end BasisTransfer

section GeneratedControl

open InvPolarizeGridsSpec RationalOpsSpec
open private card_control count_weaken height_weaken rational_zero restrictedRawBracket
  restrictedRawBracket_coe from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private gridBasis_eq_packed from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeGrids
open private ceil_q q_le_q sumBound_le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem constant_count {A : ℝ} (hA : 2 ≤ A) (n : ℕ) : ControlledCount A n n :=
  (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le : (n : ℝ) ≤ 2 ^ n).trans
    (pow_le_pow_left₀ (by norm_num) hA _)

private theorem controlledSlopeCoeff (t r c : ℕ) : ∃ E : ℕ,
    ∀ {A : ℝ}, 2 ≤ A → ∀ (ℓ : Fin (t+1) → Fin r → ℚ),
    (∀ i j, (InvSizeSpec.rationalHeight (ℓ i j) : ℝ) ≤ Q A c) →
    ∀ (β : Fin r → ℕ) (s : Finset (Fin (t+1))),
      (InvSizeSpec.rationalHeight (slotSlopeCoeff ℓ β s) : ℝ) ≤ Q A E := by
  classical
  let D := (r+1)^(t+1)
  obtain ⟨E,hE⟩ := Grids.budget.2.2 1 D (c+t+2)
  refine ⟨E, ?_⟩
  intro A hA ℓ hℓ β s
  let M := ⌈Q A c⌉₊
  have hM := (ceil_q hA c).1
  have hR (i j) : height (ℓ i j) ≤ M :=
    Nat.cast_le.mp ((hℓ i j).trans (Nat.le_ceil _))
  let J := {i // i ∈ s} → Fin r
  let H := M ^ (t+1)
  have hH : 1 ≤ H := Nat.one_le_pow _ _ hM
  have hcount : Fintype.card J ≤ D := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_univ s |>.trans_eq (Fintype.card_fin _)))
  have hHfit : (H : ℝ) ≤ Q A (c+t+2) := by
    have oper (k : ℕ) : (M : ℝ)^k ≤ Q A (c+1+k) := by
      induction k with
      | zero => simp [Q, power]; positivity
      | succ k ih =>
        rw [pow_succ]
        apply ((mul_le_mul ih (ceil_q hA c).2 (by positivity) (Real.exp_pos _).le).trans _)
        have he : max (c+1+k) (c+1) = c+1+k := by omega
        simpa only [he, Nat.add_succ] using Q_mul_le hA (c+1+k) (c+1)
    dsimp only [H]
    push_cast
    exact (oper (t+1)).trans (q_le_q hA (show c+1+(t+1) ≤ c+t+2 by omega))
  have hcoeff : height (slotSlopeCoeff ℓ β s) ≤ sumBound (Fintype.card J) H := by
    unfold slotSlopeCoeff
    rw [Finset.prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl),
      Finset.prod_univ_sum, MvPolynomial.coeff_sum]
    simp only [Fintype.piFinset_univ]
    apply (RationalOps.sumProduct _ H hH ?_).1
    intro pick
    dsimp only
    have hp (u : Finset {i // i ∈ s}) :
        (∏ i ∈ u, MvPolynomial.C (ℓ i (pick i)) * MvPolynomial.X (pick i)) =
          MvPolynomial.monomial (∑ i ∈ u, Finsupp.single (pick i) 1) (∏ i ∈ u, ℓ i (pick i)) := by
      induction u using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty, MvPolynomial.one_def]
      | insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
          MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.monomial_mul_monomial]
    rw [hp, MvPolynomial.coeff_monomial]
    split_ifs
    · refine (RationalOps.sumProduct (fun i : {i // i ∈ s} => ℓ i (pick i)) M hM
        (fun i => hR i _)).2.trans ?_
      apply Nat.pow_le_pow_right hM
      simpa using Finset.card_le_univ s
    · exact ratHeight_zero _ hH
  have hd : ControlledCount A D (Fintype.card J) := card_control (constant_count hA D) hcount
  apply (Nat.cast_le.mpr hcoeff).trans
  refine le_trans ?_ (hE A (Fintype.card J) H hA hH hd hHfit)
  exact_mod_cast (show sumBound (Fintype.card J) H ≤ iteratedBudget (Fintype.card J) H 1 from
    (by
      have hbudget := sumBound_le_budget (Fintype.card J) (Fintype.card J) H H le_rfl hH
      rw [max_self] at hbudget
      refine le_trans ?_ hbudget
      unfold sumBound
      gcongr
      exact Nat.le_mul_of_pos_right _ hH))

private theorem controlledSpan {d : ℕ} {A : ℝ} {E : ℕ} (hd : ControlledCount A E d)
    (S : Set (Fin d → ℝ)) (hS : ∀ x ∈ S, ∀ i, RationalEntryHeightAtMost (x i) (Q A E)) :
    ControlledSubspace A E (Submodule.span ℝ S) := by
  classical
  obtain ⟨f,hf,hspan,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let m := Module.finrank ℝ (Submodule.span ℝ S)
  have hm : m ≤ d := (Submodule.finrank_le _).trans_eq (by simp)
  have hq (j : Fin m) (i : Fin d) := hS (f j) (hf j) i
  choose a ha hbound using hq
  have he : (fun j i => (a j i : ℝ)) = f := funext fun j => funext fun i => ha j i
  refine ⟨m, fun i j => a j i, hd, card_control hd hm, fun i j => hbound j i, ?_, ?_⟩
  · rwa [he]
  · rwa [he]

set_option maxHeartbeats 2000000 in
private theorem controlledGeneratedLayers (t r n C c : ℕ) : ∃ E : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
      {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
      (P : PolarizedTests φ η A C) (B : AdaptedIntegralBasis M d)
      (b : ComponentBases L) (F : Fin n → Factor t r),
      2 ≤ A → ControlledCount A C d → IsControlledBasis b B A C →
      IsControlledBasis P.bases B A C → (∀ j, (F j).Bounded A c) →
      ∀ {m : ℕ → ℕ} (e : ∀ d, Module.Basis (Fin (m d)) ℝ (ProductLayer P n (d+1))),
      (∀ d a j i, (gridBasis P.grid).repr (errorGenerator P n e ⟨d,a⟩ j) i = 0 ∨
        (gridBasis P.grid).repr (errorGenerator P n e ⟨d,a⟩ j) i = 1) →
      ∀ d, ControlledSubspace A E ((generatedLayers P F b e d).map (productCoordinates P n).toLinearMap) := by
  obtain ⟨K,hK⟩ := controlledSlopeCoeff t r c
  obtain ⟨G,hG⟩ := controlledComponentTransfer.{u,v} C
  let Z := max C (max K G + 1)
  obtain ⟨H,hH⟩ := controlledWord C Z (t+1)
  refine ⟨max (n+C) H, ?_⟩
  intro N k d L M φ η A P B b F hA hd hb hbs hF m e he i
  let gb := gridBasis P.grid
  let g := Sum.elim (syncGenerator P F b) (errorGenerator P n e)
  let wgt := Sum.elim (fun a : SyncIndex b r => syncWeight a) (fun a : Σ d, Fin (m d) => a.1)
  let eff := Sum.elim (fun a : SyncIndex b r => syncWeight a) (fun a : Σ d, Fin (m d) => a.1+1)
  let S : Set (Fin n → P.grid.group.Algebra) :=
    {x | ∃ w : Word (SyncIndex b r ⊕ (Σ d, Fin (m d))),
      i ≤ wordWeight wgt w ∧ w.eval (k := ℝ) g = x}
  have hcard : ControlledCount A C (Fintype.card (PackedIndex P)) :=
    card_control hbs.1 (Graded.packed_card P.bases (squareFree t : Set _))
  have hprod : ControlledCount A (n+C) (n * Fintype.card (PackedIndex P)) := by
    simpa only [ControlledCount, power, Nat.cast_mul, pow_add] using
      (mul_le_mul (constant_count hA n) hcard (Nat.cast_nonneg _) (by unfold power; positivity))
  have hbr (i j k : PackedIndex P) : RationalEntryHeightAtMost (gb.repr ⁅gb i,gb j⁆ k) (Q A Z) := by
    apply height_weaken _ (q_le_q hA (le_max_left _ _))
    dsimp only [gb]
    rw [gridBasis_eq_packed, Module.Basis.map_repr]
    let S : Set (Fin (t+1) → ℕ) := squareFree t
    let x := Graded.packedBasis P.bases S i
    let y := Graded.packedBasis P.bases S j
    have h : P.grid.coordinates.symm ⁅P.grid.coordinates x,P.grid.coordinates y⁆ =
        restrictedRawBracket S x y :=
      Subtype.ext ((P.grid.bracket_coordinates x y).trans (restrictedRawBracket_coe S x y).symm)
    change RationalEntryHeightAtMost ((Graded.packedBasis P.bases S).repr
      (P.grid.coordinates.symm ⁅P.grid.coordinates x,P.grid.coordinates y⁆) k) _
    rw [h]
    exact Graded.packed_bracket_height B P.bases hA hbs _ i j k
  have hgen (j : Fin n) (a) (l : PackedIndex P) :
      RationalEntryHeightAtMost (gb.repr (g a j) l) (Q A Z) := by
    have hOne : 1 ≤ Q A Z := by unfold Q; exact Real.one_le_exp (by unfold power; positivity)
    cases a with
    | inr a =>
      rcases he a.1 a.2 j l with h | h
      · rw [show gb.repr (g (.inr a) j) l = 0 from h]
        exact rational_zero hOne
      · rw [show gb.repr (g (.inr a) j) l = 1 from h]
        exact ⟨1, by simp, by simpa [LocalUniformity.rationalHeight] using hOne⟩
    | inl a =>
      change RationalEntryHeightAtMost ((gb.equivFun (syncGenerator P F b a j)) l) _
      rw [show gb = gridBasis P.grid from rfl, gridBasis_equivFun_apply]
      let z := l.1.val
      have hf := productGenerator_formula P F a.2.1.val (b.basis a.1 a.2.2) j z
      by_cases h : weight (index z) = index a.1
      · let q := slotSlopeCoeff (F j).slopes a.2.1.val (subsetOfTag z)
        have heq : (P.grid.coordinates.symm (syncGenerator P F b a j)).val z =
            (q : ℝ) • (transferDirection z h (b.basis a.1 a.2.2)) := by
          apply Subtype.ext
          have hs : index z ∈ squareFree t := l.1.property
          rw [ite_eq_left ⟨hs,h⟩] at hf
          exact hf
        have hB (i k) : (InvSizeSpec.rationalHeight ((F j).slopes i k) : ℝ) ≤ Q A c := by
          cases hj : F j with
          | mk kind cj f =>
            have hF' := hF j
            rw [hj] at hF'
            cases kind
            · refine Fin.cases ?_ (fun i => ?_) i
              · exact hF' (0 : Fin 2) k
              · exact hF' (1 : Fin 2) k
            · exact hF' i k
            · exact hF' i k
        change RationalEntryHeightAtMost ((P.bases.basis z).equivFun
          ((P.grid.coordinates.symm (syncGenerator P F b a j)).val z) l.2) _
        rw [heq, map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
        exact height_weaken (boundedCastAtQMul hA
          ⟨q,rfl,hK hA _ hB _ _⟩ (hG B hA b P.bases hd hb hbs a.1 z h a.2.2 l.2))
          (q_le_q hA (le_max_right _ _))
      · have hz : (P.grid.coordinates.symm (syncGenerator P F b a j)).val z = 0 := by
          apply Subtype.ext
          simpa [syncGenerator, h, z] using hf
        change RationalEntryHeightAtMost ((P.bases.basis z).equivFun
          ((P.grid.coordinates.symm (syncGenerator P F b a j)).val z) l.2) _
        rw [hz, map_zero, Pi.zero_apply]
        exact rational_zero hOne
  have hmem (a) : g a ∈ ProductLayer P n (eff a) := by
    cases a with
    | inl a =>
      exact fun j _ => taggedGenerator_mem _ _ _ _ _ (positiveWeight_of_ne_zero a.1.property.2)
    | inr a => exact (e a.1 a.2).property
  change ControlledSubspace A (max (n+C) H)
    ((Submodule.span ℝ S).map (productCoordinates P n).toLinearMap)
  rw [Submodule.map_span]
  apply controlledSpan (count_weaken hA (le_max_left _ _) hprod)
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ i
  obtain ⟨⟨j,l⟩,rfl⟩ := (productIndex P n).surjective i
  change RationalEntryHeightAtMost (productCoordinates P n (w.eval (k := ℝ) g)
    (productIndex P n ⟨j,l⟩)) _
  rw [productCoordinates_apply]
  change RationalEntryHeightAtMost (gb.repr (w.eval (k := ℝ) g j) l) _
  by_cases hlen : w.length ≤ t+1
  · rw [word_eval_apply]
    exact height_weaken (hH gb hA hcard hbr _ (hgen j) w hlen _) (q_le_q hA (le_max_right _ _))
  · have hpos (a) : 1 ≤ eff a := by
      cases a with
      | inl a => exact positiveWeight_of_ne_zero a.1.property.2
      | inr a => exact Nat.succ_pos _
    have hwgt := length_le_wordWeight hpos w
    have hx := word_mem_layer (productLayer_bracket P) hmem w
    have hvan : ProductLayer P n (wordWeight eff w) = ⊥ := productLayer_trivial P (by omega)
    have hz : w.eval (k := ℝ) g = 0 := (Submodule.mem_bot ℝ).mp
      (show w.eval (k := ℝ) g ∈ (⊥ : Submodule ℝ (Fin n → P.grid.group.Algebra)) from hvan ▸ hx)
    have hj : w.eval (k := ℝ) g j = 0 := congrFun hz j
    rw [hj, map_zero, Finsupp.zero_apply]
    apply rational_zero
    unfold Q
    exact Real.one_le_exp (by unfold power; positivity)

end GeneratedControl

set_option maxHeartbeats 2000000 in
theorem taggedLayers : taggedLayersStatement.{u,v} := by
  classical
  intro t r n C c
  obtain ⟨E, hE⟩ := controlledGeneratedLayers t r n C c
  refine ⟨E, ?_⟩
  intro N k d L M φ η A P B b F ht hA hd hb hbs hF hT
  dsimp only
  obtain ⟨m,e,he⟩ := rationalErrorBases P n
  let W := generatedLayers P F b e
  refine ⟨m, syncGenerator P F b, e, W, fun β => productAffineCoeff P F β.val, ?_,
    fun _ => rfl, ?_, weightedSpan_antitone _ _, ?_, ?_, ?_, adaptedCoefficients P F b e, ?_, ?_, ?_⟩
  · intro a j z
    exact productGenerator_formula P F _ _ j z
  · exact top_unique ((productLayer_one P).symm ▸ errorLayer_le P F b e 0)
  · exact le_antisymm ((layerControl P F b e _).trans (le_of_eq (productLayer_trivial P (by omega)))) bot_le
  · intro i j x y hx hy
    exact weightedSpan_bracket hx hy
  · exact hE P B b F hA hd hb hbs hF e he
  · intro j x
    exact taggedAffineCoefficient_eval P (F j).slopes (factorOffsets (F j)) x
  · intro x hx y
    have hy : y ∈ ProductLayer P n 1 := by rw [productLayer_one]; trivial
    have hz := productLayer_bracket P _ _ x y (layerControl P F b e _ hx) hy
    rwa [productLayer_trivial P (by omega), Submodule.mem_bot] at hz
  · exact topLayer_frequency_zero P F hT (fun a : SyncIndex b r => index a.1)
      (fun a => a.2.1.val) (fun a => b.basis a.1 a.2.2) (fun a => a.1.property.2)
      (fun a : Σ d, Fin (m d) => a.1) (errorGenerator P n e)
      (fun a j => (e a.1 a.2).property j (Set.mem_univ _))


end
end LocalUniformity.PolarTaggedLayers
