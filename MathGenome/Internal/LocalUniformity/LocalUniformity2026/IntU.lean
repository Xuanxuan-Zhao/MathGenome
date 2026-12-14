import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.IntU
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Splitting
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Basis.Prod
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.IntU

open InvSizeSpec InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec PolarSpec
open GradedSpec IntUSpec SplittingSpec

noncomputable section

open private nilpotent_of_filtration from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Splitting

private def OrdinaryTest {E : Type*} [NormedAddCommGroup E] {r : ℕ}
    (k : ℕ) (A : ℝ) (C : ℕ) (f : (Fin r → ℝ) → E) : Prop :=
  ∃ (G : NilpotentLieGroup.{0,0}) (X : FilteredNilmanifold G k) (d : ℕ)
    (B : AdaptedIntegralBasis X d) (p : InvPolySpec.AdaptedPolynomial X.toFilteredLieGroup r)
    (F : X.Quotient → E),
    ControlledCount A C d ∧ B.structureConstantsHeightAtMost (Q A C) ∧
    ControlledObservable B A C F ∧
    ∀ x, F (QuotientGroup.mk (p.eval x)) = f x

private abbrev rescaledTest := @rescaledValue

private def diagonalTest {G : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (n : ℝ) := rescaledValue P (fun _ => n)

private def shiftForm : AffineForm 2 := ⟨![1, 0], 0⟩
private def baseForm : AffineForm 2 := ⟨![0, 1], 0⟩
private def sumForm : AffineForm 2 := ⟨![1, 1], 0⟩

private def scalarFactor (t : ℕ) : Factor t 2 :=
  ⟨.scalar, false, ![shiftForm, baseForm]⟩

private def vectorFactor {t : ℕ} (b : Bool) (L : Fin (t + 1) → AffineForm 2) :
    Factor t 2 := ⟨.rescaled, b, L⟩

private def subsetForms {t : ℕ} (S : Finset (Fin (t + 1))) :
    Fin (t + 1) → AffineForm 2 :=
  fun i => if i ∈ S then shiftForm else baseForm

private def subsetTensor {t : ℕ} (S : Finset (Fin (t + 1))) :
    (Fin (t + 1) → Fin 2) → ℚ :=
  symmetrizedTensor (fun i => (subsetForms S i).slope)

/-- Multilinearity of the symmetrization expands the diagonal at the sum
of the two forms into one term for each choice of shift slots. -/
private theorem sumForm_tensor (t : ℕ) :
    symmetrizedTensor (fun _ : Fin (t + 1) => sumForm.slope) =
      ∑ S : Finset (Fin (t + 1)), subsetTensor S := by
  classical
  funext k
  simp only [subsetTensor, Finset.sum_apply, symmetrizedTensor]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let emb : Fin t ↪ Fin (t + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  let e : Equiv.Perm (Fin (t + 1)) := σ.viaFintypeEmbedding emb
  have he₀ : e 0 = 0 := Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by simp [emb])
  have heS (i : Fin t) : e i.succ = (σ i).succ :=
    Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
  have he {X : Type} (x : Fin (t + 1) → X) (i : Fin (t + 1)) :
      permuteTail σ x i = x (e i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [permuteTail, he₀]
    · simp [permuteTail, heS]
  simp only [he]
  have hadd (j : Fin 2) :
      sumForm.slope j = shiftForm.slope j + baseForm.slope j := by
    fin_cases j <;> norm_num [sumForm, shiftForm, baseForm]
  simp_rw [hadd]
  rw [Finset.prod_add]
  simp only [Finset.powerset_univ]
  apply Fintype.sum_equiv (Equiv.finsetCongr e) _ _
  intro S
  have hprod := Finset.prod_piecewise Finset.univ S (fun i => shiftForm.slope (k i))
    (fun i => baseForm.slope (k i))
  rw [Finset.univ_inter] at hprod
  rw [← hprod]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : e i ∈ Equiv.finsetCongr e S ↔ i ∈ S := by
      simp [Equiv.finsetCongr_apply]
    simp only [Finset.piecewise, subsetForms]
    by_cases h : i ∈ S
    · rw [ite_eq_left h, ite_eq_left (hi.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (hi.not.mpr h)]

private abbrev ManySlots (t : ℕ) := { S : Finset (Fin (t + 1)) // 2 ≤ S.card }

private def slotCases (t : ℕ) : Option (Fin (t + 1)) ⊕ ManySlots t ≃ Finset (Fin (t + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun x => x.elim ∅ fun i => {i}) Subtype.val)
    (by
      constructor
      · rintro (a | a) (b | b) hab
        · cases a <;> cases b <;> simp_all
        · exfalso
          have hc := congrArg Finset.card hab
          have hb := b.property
          change (a.elim (∅ : Finset (Fin (t + 1))) (fun i => {i})).card = b.val.card at hc
          cases a <;> simp only [Option.elim_none, Option.elim_some, Finset.card_empty, Finset.card_singleton] at hc <;> omega
        · exfalso
          have hc := congrArg Finset.card hab
          have ha := a.property
          change a.val.card = (b.elim (∅ : Finset (Fin (t + 1))) (fun i => {i})).card at hc
          cases b <;> simp only [Option.elim_none, Option.elim_some, Finset.card_empty, Finset.card_singleton] at hc <;> omega
        · exact congrArg Sum.inr (Subtype.ext hab)
      · intro S
        by_cases hs : 2 ≤ S.card
        · exact ⟨Sum.inr ⟨S, hs⟩, rfl⟩
        · have h : S.card = 0 ∨ S.card = 1 := by omega
          rcases h with h | h
          · exact ⟨Sum.inl none, (Finset.card_eq_zero.mp h).symm⟩
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
            exact ⟨Sum.inl (some i), rfl⟩)

private theorem subsetTensor_tail_singleton {t : ℕ} (i j : Fin t) :
    subsetTensor ({i.succ} : Finset (Fin (t + 1))) = subsetTensor {j.succ} := by
  classical
  funext k
  unfold subsetTensor symmetrizedTensor
  apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _
  intro σ
  apply Finset.prod_congr rfl
  intro a _
  refine Fin.cases ?_ (fun b => ?_) a
  · simp [permuteTail, subsetForms, Ne.symm (Fin.succ_ne_zero _)]
  · simp only [permuteTail, Fin.cons_succ, subsetForms, Finset.mem_singleton, Fin.succ_inj]
    have he : (Equiv.mulLeft (Equiv.swap i j) σ) b = j ↔ σ b = i := by
      change Equiv.swap i j (σ b) = j ↔ _
      calc
        _ ↔ Equiv.swap i j (σ b) = Equiv.swap i j i := by simp
        _ ↔ _ := (Equiv.swap i j).injective.eq_iff
    simp only [he]

private theorem subsetTensor_head (t : ℕ) :
    subsetTensor ({0} : Finset (Fin (t + 1))) =
      symmetrizedTensor (scalarFactor t).slopes := by
  have h : (fun i => (subsetForms ({0} : Finset (Fin (t + 1))) i).slope) =
      (scalarFactor t).slopes := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [subsetForms, scalarFactor, Factor.slopes]
    · simp [subsetForms, scalarFactor, Factor.slopes]
  exact congrArg symmetrizedTensor h

private theorem sumForm_decomposition (t : ℕ) :
    symmetrizedTensor (fun _ : Fin (t + 1) => sumForm.slope) =
      subsetTensor ∅ + subsetTensor {0} + (t : ℚ) •
        subsetTensor ({1} : Finset (Fin (t + 1))) + ∑ S : ManySlots t, subsetTensor S.val := by
  classical
  rw [sumForm_tensor, ← Fintype.sum_equiv (slotCases t)
    (fun x => subsetTensor (slotCases t x)) subsetTensor (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_option]
  change subsetTensor ∅ + (∑ i : Fin (t + 1), subsetTensor {i}) +
      (∑ S : ManySlots t, subsetTensor S.val) = _

  rw [Fin.sum_univ_succ]
  cases t with
  | zero => simp
  | succ t =>
    have h (i : Fin (t + 1)) :
        subsetTensor ({i.succ} : Finset (Fin (t + 2))) = subsetTensor {1} := by
      simpa using subsetTensor_tail_singleton i 0
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_smul_eq_nsmul]
    abel

/-- The three input factors, the conjugates of the two swap factors,
and the conjugates of the factors with at least two shifted slots. -/
private abbrev AuxIndex (t : ℕ) := (Fin t ⊕ Fin t) ⊕ ManySlots t

private abbrev FactorIndex (t : ℕ) := Fin 3 ⊕ AuxIndex t

private def integrationFactors (t : ℕ) : FactorIndex t → Factor t 2
  | .inl i => ![scalarFactor t, vectorFactor true (fun _ => sumForm),
                  vectorFactor false (fun _ => baseForm)] i
  | .inr (.inl (.inl _)) => vectorFactor true (subsetForms {0})
  | .inr (.inl (.inr _)) => vectorFactor false (subsetForms {1})
  | .inr (.inr S) => vectorFactor false (subsetForms S.val)

private theorem emptySubsetTensor (t : ℕ) :
    subsetTensor (t := t) ∅ = symmetrizedTensor (fun _ : Fin (t + 1) => baseForm.slope) := by
  simp only [subsetTensor, subsetForms, Finset.notMem_empty, ite_false]

private theorem integration_tensor_zero (t : ℕ) :
    ∑ i, (integrationFactors t i).tensor = 0 := by
  classical
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, integrationFactors,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hscalar : (scalarFactor t).tensor = ((t : ℚ) + 1) • subsetTensor {0} := by
    rw [subsetTensor_head]
    simp [Factor.tensor, Factor.sign, scalarFactor, Kind.multiplier]
  have hneg (f : Fin (t + 1) → AffineForm 2) :
      (vectorFactor true f).tensor = - symmetrizedTensor (fun i => (f i).slope) := by
    simp [Factor.tensor, Factor.sign, vectorFactor, Kind.multiplier, Factor.slopes]
  have hpos (f : Fin (t + 1) → AffineForm 2) :
      (vectorFactor false f).tensor = symmetrizedTensor (fun i => (f i).slope) := by
    simp [Factor.tensor, Factor.sign, vectorFactor, Kind.multiplier, Factor.slopes]
  have hsubset (S : Finset (Fin (t + 1))) :
      symmetrizedTensor (fun i => (subsetForms S i).slope) = subsetTensor S := rfl
  change (scalarFactor t).tensor + (vectorFactor true (fun _ => sumForm)).tensor +
      (vectorFactor false (fun _ => baseForm)).tensor +
      (t • (vectorFactor true (subsetForms {0})).tensor +
        t • (vectorFactor false (subsetForms {1})).tensor +
          ∑ S : ManySlots t, (vectorFactor false (subsetForms S.val)).tensor) = 0
  simp only [hscalar, hneg, hpos, hsubset, ← emptySubsetTensor t, sumForm_decomposition]
  rw [add_smul, one_smul, smul_neg, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ]
  abel

private theorem integrationFactors_bounded (t : ℕ) {A : ℝ} (hA : 2 ≤ A)
    (c : ℕ) (j : FactorIndex t) : (integrationFactors t j).Bounded A c := by
  have hQ : 1 ≤ Q A c := by
    unfold Q power
    exact Real.one_le_exp (pow_nonneg (by linarith) _)
  have hf (L : AffineForm 2) (hL : L = shiftForm ∨ L = baseForm ∨ L = sumForm)
      (i : Fin 2) : (rationalHeight (L.slope i) : ℝ) ≤ Q A c := by
    rcases hL with rfl | rfl | rfl <;> fin_cases i <;>
      norm_num [shiftForm, baseForm, sumForm, rationalHeight] <;> exact hQ
  have hsubset (S : Finset (Fin (t + 1))) (i : Fin (t + 1)) :
      subsetForms S i = shiftForm ∨ subsetForms S i = baseForm ∨ subsetForms S i = sumForm := by
    unfold subsetForms
    split <;> simp
  rcases j with j | ((j | j) | j)
  · fin_cases j
    · intro i a
      apply hf _ _ a
      refine Fin.cases (Or.inl rfl) (fun j => Fin.cases (Or.inr (Or.inl rfl)) (fun z => z.elim0) j) i
    · exact fun _ a => hf _ (Or.inr (Or.inr rfl)) a
    · exact fun _ a => hf _ (Or.inr (Or.inl rfl)) a
  · exact fun i a => hf _ (hsubset _ i) a
  · exact fun i a => hf _ (hsubset _ i) a
  · exact fun i a => hf _ (hsubset _ i) a

private def numberedFactors (t : ℕ) :
    Fin (Fintype.card (FactorIndex t)) → Factor t 2 :=
  integrationFactors t ∘ (Fintype.equivFin (FactorIndex t)).symm

private theorem numberedFactors_cancel (t : ℕ) : productTensor (numberedFactors t) = 0 := by
  rw [productTensor]
  exact (Fintype.sum_equiv (Fintype.equivFin (FactorIndex t)).symm _ _ (fun _ => rfl)).trans
    (integration_tensor_zero t)

private theorem integration_cancellation
    {G : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C c E : ℕ}
    (P : PolarizedTests φ η A C) (hA : 2 ≤ A)
    (hC : CancellationIn P (t + 1) 2 (Fintype.card (FactorIndex t)) c E) :
    CommonDegreeIn t (t + 1) A E (fun (j : ∀ i, Fin (P.coordCount (integrationFactors t i).kind)) x =>
      ∏ i, P.eval (integrationFactors t i) (j i) x) := by
  let e := (Fintype.equivFin (FactorIndex t)).symm
  obtain ⟨H, d, X, B, L', p, F, hL, hF, heval⟩ :=
    hC (numberedFactors t) (fun i => integrationFactors_bounded t hA c (e i))
      (numberedFactors_cancel t)
  refine ⟨H, d, X, B, L', p, fun j => F (fun i => j (e i)), hL, fun j => hF _, ?_⟩
  intro j x
  calc
    (∏ i, P.eval (integrationFactors t i) (j i) x) =
        ∏ i, P.eval (integrationFactors t (e i)) (j (e i)) x :=
      (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := heval (fun i => j (e i)) x

private theorem unitCoordinates {I : Type*} [Fintype I]
    (v : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) :
    ∑ i, v i * conjugate (v i) = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ) v
  rw [hv, one_pow] at h
  change ∑ i, v i * (starRingEnd ℂ) (v i) = 1
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
  exact_mod_cast h.symm

private theorem unitProductExpansion {I : Type*} [Fintype I] [DecidableEq I] {m : I → ℕ}
    (v : ∀ i, Fin (m i) → ℂ) (hv : ∀ i, ∑ j, v i j * conjugate (v i j) = 1) (z : ℂ) :
    z = ∑ j : (∀ i, Fin (m i)), (∏ i, v i (j i)) *
      (z * ∏ i, conjugate (v i (j i))) := by
  have h := Fintype.prod_sum (fun i j => v i j * conjugate (v i j))
  simp only [hv, Finset.prod_const_one, Finset.prod_mul_distrib] at h
  calc
    z = z * 1 := (mul_one z).symm
    _ = _ := by
      rw [h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem unitProduct_norm_le {I : Type*} [Fintype I] (v : I → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖∏ i, v i‖ ≤ 1 := by
  rw [norm_prod]
  simpa using Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ)) (fun i _ => norm_nonneg (v i))
    (fun i _ => hv i)

private theorem sum_weighted_error {I : Type*} [Fintype I] (E W T : I → ℂ)
    {δ : ℝ} (hW : ∀ i, ‖W i‖ ≤ 1) (hT : ∀ i, ‖E i - T i‖ ≤ δ) :
    ‖(∑ i, W i * E i) - ∑ i, W i * T i‖ ≤ (Fintype.card I : ℝ) * δ := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (i : I) : ‖W i * E i - W i * T i‖ ≤ δ := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hW i)).trans (hT i)
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

private def keepBaseSlots {t : ℕ} (S : ManySlots t) (i : Fin (t + 1)) :
    Option (Fin 1) :=
  if i ∈ S.val then none else some 0

private theorem manySlots_degree (t : ℕ) (S : ManySlots t) (α : Fin (t + 1) → ℕ)
    (hα : α ∈ (subsetDegree t).indices) :
    totalDegree (InvMultiSpec.projectedIndex (keepBaseSlots S) α) ≤ t - 1 := by
  classical
  rw [totalDegree, Fin.sum_univ_one]
  have hsum : InvMultiSpec.projectedIndex (keepBaseSlots S) α 0 =
      ∑ i ∈ S.valᶜ, α i := by
    have hs : S.valᶜ = Finset.univ.filter (fun i => i ∉ S.val) := by
      ext i
      simp
    rw [hs, Finset.sum_filter]
    unfold InvMultiSpec.projectedIndex
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S.val <;> simp [keepBaseSlots, hi]
  rw [hsum]
  have hcard := Finset.card_compl S.val
  have hS := S.property
  calc
    (∑ i ∈ S.valᶜ, α i) ≤ ∑ _i ∈ S.valᶜ, 1 :=
      Finset.sum_le_sum fun i _ => hα i
    _ ≤ _ := by simp only [Finset.sum_const, smul_eq_mul, mul_one]; simp at hcard; omega

private theorem subsetForms_eval {t : ℕ} (S : ManySlots t) (h n : ℝ) :
    (fun i => (subsetForms S.val i).eval ![h,n]) =
      InvMultiSpec.substitute (keepBaseSlots S) (fun _ => h) (fun _ => n) := by
  funext i
  by_cases hi : i ∈ S.val <;>
    simp [subsetForms, hi, keepBaseSlots, InvMultiSpec.substitute, AffineForm.eval,
      Fin.sum_univ_two, shiftForm, baseForm]

private theorem controlled_conj_coord {G : NilpotentLieGroup.{0,0}} {k d m : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {A : ℝ} {E : ℕ}
    {F : M.Quotient → EuclideanSpace ℂ (Fin m)} (hF : ControlledObservable B A E F)
    (j : Fin m) : ControlledObservable B A E (fun x => conjugate (F x j)) := by
  obtain ⟨a, b, ha, hb, hab, hsup, hlip⟩ := hF
  refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
  · intro x
    simpa only [conjugate, norm_star] using
      (PiLp.norm_apply_le (F x) j).trans (hsup x)
  · intro x y
    simpa only [conjugate, ← star_sub, norm_star, PiLp.sub_apply] using
      (PiLp.norm_apply_le (F x - F y) j).trans (hlip x y)

private theorem manySlots_ordinary (t C : ℕ) : ∃ E : ℕ,
    ∀ {G : NilpotentLieGroup.{u,v}} {k : ℕ}
      {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
      (P : PolarizedTests φ η A C), 2 ≤ A →
      ∀ (S : ManySlots t) (j : Fin P.m₀) (h : ℝ),
        IsOrdinaryFactor (t - 1) A E (fun n =>
          conjugate (rescaledTest P (fun i => (subsetForms S.val i).eval ![h,n]) j)) := by
  obtain ⟨E, hE⟩ :=
    InvMulti.reindexRestrictTotal.{0,0,0} (t + 1) 1 (t + 1) (t - 1) (t + 1) (t + 1) C
  refine ⟨E, ?_⟩
  intro G k L M φ η A P hA S j h
  let F : VectorTest P.filtration P.grid.space P.m₀ := ⟨P.trajectory, P.χ₀⟩
  obtain ⟨H, Y, e, B, p, f, _, _, he, hB, hf, _, heval⟩ :=
    hE P.grid.space P.grid.basis P.filtration A F (keepBaseSlots S)
      le_rfl (nilpotent_of_filtration P.grid.space) hA
      ⟨P.controlled_filtration, P.controlled_χ₀.2⟩ (manySlots_degree t S) (fun _ => h)
  refine ⟨H, Y, e, B, p, fun x => conjugate (f x j), he, hB, controlled_conj_coord hf j, ?_⟩
  intro n
  change conjugate (f (QuotientGroup.mk (p.eval (fun _ => n))) j) =
    conjugate (rescaledTest P (fun i => (subsetForms S.val i).eval ![h,n]) j)
  rw [heval, subsetForms_eval]
  rfl

section ExactExpansion

variable {G : NilpotentLieGroup.{u,v}} {t k : ℕ}
  {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}

private def integratedFunction (P : PolarizedTests φ η A C) (a b : Fin P.m₀)
    (x : Fin 2 → ℝ) : ℂ :=
  φ.eval x * conjugate (diagonalTest P (x 1 + x 0) a) * diagonalTest P (x 1) b

private abbrev AuxCoordinates (P : PolarizedTests φ η A C) :=
  ∀ i : AuxIndex t, Fin (P.coordCount (integrationFactors t (.inr i)).kind)

private def auxValue (P : PolarizedTests φ η A C) (x : Fin 2 → ℝ) (i : AuxIndex t)
    (j : Fin (P.coordCount (integrationFactors t (.inr i)).kind)) : ℂ :=
  conjugate (P.eval (integrationFactors t (.inr i)) j x)

private def allCoordinates (P : PolarizedTests φ η A C) (a b : Fin P.m₀)
    (j : AuxCoordinates P) : ∀ i : FactorIndex t, Fin (P.coordCount (integrationFactors t i).kind)
  | .inl i => Fin.cases (0 : Fin 1) (fun i => Fin.cases a (fun j => Fin.cases b (fun z => z.elim0) j) i) i
  | .inr i => j i

private theorem integration_eval (P : PolarizedTests φ η A C) (a b : Fin P.m₀)
    (j : AuxCoordinates P) (x : Fin 2 → ℝ) :
    (∏ i, P.eval (integrationFactors t i) (allCoordinates P a b j i) x) =
      integratedFunction P a b x * ∏ i, conjugate (auxValue P x i (j i)) := by
  classical
  have hH : shiftForm.eval x = x 0 := by
    simp [AffineForm.eval, shiftForm, Fin.sum_univ_two]
  have hZ : baseForm.eval x = x 1 := by
    simp [AffineForm.eval, baseForm, Fin.sum_univ_two]
  have hsum : sumForm.eval x = x 1 + x 0 := by
    simp [AffineForm.eval, sumForm, Fin.sum_univ_two, add_comm]
  have hx : ![x 0, x 1] = x := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun z => z.elim0) j) i
  rw [Fintype.prod_sum_type, Fin.prod_univ_three]
  change φ.eval (fun i => (![shiftForm, baseForm] i).eval x) *
      conjugate (diagonalTest P (sumForm.eval x) a) * diagonalTest P (baseForm.eval x) b *
      (∏ i : AuxIndex t, P.eval (integrationFactors t (.inr i)) (j i) x) = _
  have hinput : (fun i => (![shiftForm, baseForm] i).eval x) = x := by
    rw [← hx]
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => z.elim0) j) i
    · simp [AffineForm.eval, shiftForm, Fin.sum_univ_two]
    · simp [AffineForm.eval, baseForm, Fin.sum_univ_two]
  simp only [hinput, hZ, hsum, integratedFunction, auxValue, conjugate, star_star]

private theorem auxValue_unit (P : PolarizedTests φ η A C) (x : Fin 2 → ℝ) (i : AuxIndex t) :
    ∑ j, auxValue P x i j * conjugate (auxValue P x i j) = 1 := by
  rcases i with ((i | i) | S)
  · change ∑ j, conjugate (conjugate (rescaledTest P _ j)) *
      conjugate (conjugate (conjugate (rescaledTest P _ j))) = 1
    simp only [conjugate, star_star]
    exact unitCoordinates _ (P.unit_χ₀ _)
  · change ∑ j, conjugate (rescaledTest P _ j) *
      conjugate (conjugate (rescaledTest P _ j)) = 1
    simp only [conjugate, star_star, mul_comm]
    exact unitCoordinates _ (P.unit_χ₀ _)
  · change ∑ j, conjugate (rescaledTest P _ j) *
      conjugate (conjugate (rescaledTest P _ j)) = 1
    simp only [conjugate, star_star, mul_comm]
    exact unitCoordinates _ (P.unit_χ₀ _)

private theorem exactExpansion (P : PolarizedTests φ η A C) {c E : ℕ} (hA : 2 ≤ A)
    (hC : CancellationIn P (t + 1) 2 (Fintype.card (FactorIndex t)) c E)
    (a b : Fin P.m₀) :
    ∃ D : AuxCoordinates P → (Fin 2 → ℝ) → ℂ,
      CommonDegreeIn t (t + 1) A E D ∧
      ∀ x, integratedFunction P a b x =
        ∑ j : AuxCoordinates P, (∏ i, auxValue P x i (j i)) * D j x := by
  let D (j : AuxCoordinates P) (x : Fin 2 → ℝ) :=
    ∏ i, P.eval (integrationFactors t i) (allCoordinates P a b j i) x
  obtain ⟨H, d, X, B, L', p, F, hL, hF, hEval⟩ := integration_cancellation P hA hC
  refine ⟨D, ⟨H, d, X, B, L', p, fun j => F (allCoordinates P a b j),
    hL, fun j => hF _, fun j x => hEval _ x⟩, ?_⟩
  intro x
  simp only [D, integration_eval]
  exact unitProductExpansion (auxValue P x) (auxValue_unit P x) _

end ExactExpansion

/-- Splitting a total-degree coefficient on a specified ambient model.
The ambient filtration degree is fixed before the output exponent is chosen. -/
private theorem updated_precision {A : ℝ} (hA : 2 ≤ A) (p b : ℕ) :
    Q A b * precision A (max p b + 1) ≤ precision A p := by
  let m := max p b
  have hnon : 0 ≤ A := by linarith
  have hone : 1 ≤ A := by linarith
  have hp : A ^ p ≤ A ^ m := pow_le_pow_right₀ hone (le_max_left ..)
  have hb : A ^ b ≤ A ^ m := pow_le_pow_right₀ hone (le_max_right ..)
  have hpow : A ^ p + A ^ b ≤ A ^ (m + 1) := by
    rw [pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ A - 2 by linarith) (pow_nonneg hnon m)]
  unfold precision Q power
  simp only [one_div, ← Real.exp_neg, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp [m] at hpow ⊢; linarith)

private theorem projected_total_le {r s : ℕ} (ρ : Fin r → Option (Fin s))
    (α : Fin r → ℕ) :
    totalDegree (InvMultiSpec.projectedIndex ρ α) ≤ totalDegree α := by
  classical
  unfold totalDegree InvMultiSpec.projectedIndex
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  cases ρ i <;> simp

private def swapDiagonalIndex (t : ℕ) (i : Fin (t + 1)) : Option (Fin 2) :=
  some (if i = 0 then 0 else 1)

/-- Identifying the last (t) slots of the swap witness keeps total
degree (t) and retains the controlled model. -/
private theorem swapDiagonal_ordinary (t C : ℕ) : ∃ E : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ f : (Fin (t + 1) → ℝ) → ℂ, OrdinaryTest t A C f →
      OrdinaryTest t A E (fun x : Fin 2 → ℝ => f (fun i => if i = 0 then x 0 else x 1)) := by
  obtain ⟨E, hE⟩ := InvMulti.reindexRestrictTotal.{0,0,0} (t + 1) 2 t t t t C
  refine ⟨E, ?_⟩
  intro A hA f hf
  obtain ⟨G, M, d, B, p, F, hcount, hB, hF, heval⟩ := hf
  obtain ⟨L, hL, _, htrajectory⟩ := Graded.ordinary M B A C hB hcount
  obtain ⟨p', _, hp'⟩ := htrajectory p
  let T : ScalarTest L M := ⟨p', F⟩
  have hdeg (α : Fin (t + 1) → ℕ) (hα : α ∈ (totalDegreeSet (t + 1) t).indices) :
      totalDegree (InvMultiSpec.projectedIndex (swapDiagonalIndex t) α) ≤ t :=
    (projected_total_le _ α).trans hα
  obtain ⟨P, X, e, B', q, F', _, _, hcount', hB', hF', _, heval'⟩ :=
    hE M B L A T (swapDiagonalIndex t) le_rfl (nilpotent_of_filtration M) hA
      ⟨hL, hF⟩ hdeg (fun _ => 0)
  refine ⟨P, X, e, B', q, F', hcount', hB', hF', fun x => ?_⟩
  rw [heval']
  change F (QuotientGroup.mk (G.exp (p'.logPolynomial
    (InvMultiSpec.substitute (swapDiagonalIndex t) (fun _ => 0) x)))) = _
  rw [hp']
  change F (QuotientGroup.mk (p.eval
    (InvMultiSpec.substitute (swapDiagonalIndex t) (fun _ => 0) x))) = _
  rw [heval]
  congr 1
  funext i
  unfold InvMultiSpec.substitute swapDiagonalIndex
  by_cases hi : i = 0 <;> simp [hi]

/-- Normalize a common multidegree model with a fixed ambient degree. -/
private theorem normalizeAtDegree (r t k C : ℕ) : ∃ E : ℕ,
    ∀ (A : ℝ), 2 ≤ A → ∀ F : (Fin r → ℝ) → ℂ,
      CommonDegreeIn t k A C (fun _ : Unit => F) → OrdinaryTest t A E F := by
  obtain ⟨E,hE⟩ := InvMulti.restrictTotal.{0,0,0} r t k k C
  refine ⟨E, fun A hA F ⟨G,d,X,B,L,p,f,hL,hf,hEval⟩ => ?_⟩
  let T : ScalarTest L X := ⟨p, f ()⟩
  obtain ⟨_, P, Y, e, B', _, _, _, _, _, _, q, f', _, _, _, _, _, _, _, _, _,
    hd, hB, _, _, _, _, _, _, _, _, _, hf', heval, _⟩ :=
    hE X B L A T le_rfl (nilpotent_of_filtration X) hA ⟨hL, hf ()⟩
  exact ⟨P,Y,e,B',q,f',hd,hB,hf',fun x => (heval x).trans (hEval () x).symm⟩

private theorem swapPairOnBox (t Cswap : ℕ) :
    ∃ E : ℕ,
    ∀ {G : NilpotentLieGroup.{u,v}} {k : ℕ}
      {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C N : ℕ}
      (P : PolarizedTests φ η A C), 2 ≤ A → SwapOnBox P N Cswap →
      ∀ a b : Fin P.m₀, ∃ f : (Fin 2 → ℝ) → ℂ, OrdinaryTest t A E f ∧
      ∀ h ∈ initialSegment N, ∀ n ∈ initialSegment N,
        f ![(h : ℝ),(n : ℝ)] =
          rescaledTest P (fun i => (subsetForms {0} i).eval ![(h : ℝ),(n : ℝ)]) a *
            conjugate (rescaledTest P (fun i => (subsetForms {1} i).eval ![(h : ℝ),(n : ℝ)]) b) := by
  obtain ⟨C₀,h₀⟩ := normalizeAtDegree (t + 1) t t Cswap
  obtain ⟨E, hE⟩ := swapDiagonal_ordinary t C₀
  refine ⟨E, ?_⟩
  intro G k L M φ η A C N P hA hS a b
  obtain ⟨f, hf, hbox⟩ := hS a b
  refine ⟨fun x => f (fun i => if i = 0 then x 0 else x 1), hE A hA f (h₀ A hA f hf), ?_⟩
  intro h hh n hn
  have hle : h ≤ N := (Finset.mem_Icc.mp hh).2
  have hne : n ≤ N := (Finset.mem_Icc.mp hn).2
  let x : Fin (t + 1) → ℤ := fun i => if i = 0 then h else n
  have hx : ∀ i, |x i| ≤ 3 * (N : ℤ) := by
    intro i
    have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have hhle : |(h : ℤ)| ≤ N := by exact_mod_cast (Int.natAbs_natCast h ▸ hle)
    have hnle : |(n : ℤ)| ≤ N := by exact_mod_cast (Int.natAbs_natCast n ▸ hne)
    exact (show |x i| ≤ (N : ℤ) by
      by_cases hi : i = 0
      · simpa [x, hi] using hhle
      · simpa [x, hi] using hnle).trans (by omega)
  have hswap (i : Fin (t + 1)) : Equiv.swap (0 : Fin (t + 1)) 1 i = 0 ↔ i = 1 :=
    calc
      _ ↔ Equiv.swap (0 : Fin (t + 1)) 1 i = Equiv.swap (0 : Fin (t + 1)) 1 1 := by simp
      _ ↔ _ := (Equiv.swap (0 : Fin (t + 1)) 1).injective.eq_iff
  have hhead : (fun i => (x i : ℝ)) =
      (fun i => (subsetForms {0} i).eval ![(h : ℝ),(n : ℝ)]) := by
    funext i
    by_cases hi : i = 0 <;>
      simp [x, subsetForms, hi, AffineForm.eval, shiftForm, baseForm, Fin.sum_univ_two]
  have htail : (fun i => (x (Equiv.swap 0 1 i) : ℝ)) =
      (fun i => (subsetForms {1} i).eval ![(h : ℝ),(n : ℝ)]) := by
    funext i
    by_cases hi : i = 1 <;>
      simp [x, subsetForms, hswap, hi, AffineForm.eval, shiftForm, baseForm, Fin.sum_univ_two]
  have hin : (fun i : Fin (t + 1) => if i = 0 then ![(h : ℝ),(n : ℝ)] 0 else
      ![(h : ℝ),(n : ℝ)] 1) = (fun i => (x i : ℝ)) := by
    funext i
    by_cases hi : i = 0 <;> simp [x, hi]
  change f (fun i : Fin (t + 1) => if i = 0 then ![(h : ℝ),(n : ℝ)] 0 else
    ![(h : ℝ),(n : ℝ)] 1) = _
  rw [hin, hbox x hx, hhead, htail]


private theorem auxCoordinates_card {G : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (hA : 2 ≤ A) :
    (Fintype.card (AuxCoordinates P) : ℝ) ≤ Q A (C + Fintype.card (AuxIndex t)) := by
  classical
  let n := Fintype.card (AuxIndex t)
  have hcoord (i : AuxIndex t) :
      P.coordCount (integrationFactors t (.inr i)).kind = P.m₀ := by
    rcases i with ((i | i) | S) <;> rfl
  have hcard : Fintype.card (AuxCoordinates P) = P.m₀ ^ n := by
    rw [Fintype.card_pi]
    simp [hcoord, n]
  rw [hcard, Nat.cast_pow]
  have hpow (m : ℕ) : (m : ℝ) ≤ A ^ m := by
    induction m with
    | zero => simp
    | succ m hm =>
      have h1 : 1 ≤ A ^ m := one_le_pow₀ (by linarith)
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (show 0 ≤ A ^ m by positivity) (show 0 ≤ A - 2 by linarith)]
  calc
    (P.m₀ : ℝ) ^ n ≤ Q A C ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) P.controlled_χ₀.1 _
    _ = Real.exp (A ^ C * (n : ℝ)) := by rw [Q, power, ← Real.exp_nat_mul, mul_comm]
    _ ≤ Q A (C + n) := by
      rw [Q, power, pow_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hpow n) (by positivity))

private theorem auxValue_norm {G : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (x : Fin 2 → ℝ) (i : AuxIndex t)
    (j : Fin (P.coordCount (integrationFactors t (.inr i)).kind)) :
    ‖auxValue P x i j‖ ≤ 1 := by
  have hnorm (y : Fin (t + 1) → ℝ) (j : Fin P.m₀) :
      ‖rescaledTest P y j‖ ≤ 1 :=
    (PiLp.norm_apply_le (rescaledTest P y) j).trans (P.unit_χ₀ _).le
  rcases i with ((i | i) | S)
  · change ‖conjugate (conjugate (rescaledTest P _ j))‖ ≤ 1
    exact (norm_star _).trans_le ((norm_star _).trans_le (hnorm _ j))
  · change ‖conjugate (rescaledTest P _ j)‖ ≤ 1
    exact (norm_star _).trans_le (hnorm _ j)
  · change ‖conjugate (rescaledTest P _ j)‖ ≤ 1
    exact (norm_star _).trans_le (hnorm _ j)

private theorem enumerateTerms {I : Type*} [Fintype I] (l : I → ℕ)
    {A : ℝ} (hA : 2 ≤ A) (C₁ C₂ : ℕ)
    (hI : (Fintype.card I : ℝ) ≤ Q A C₁) (hl : ∀ i, (l i : ℝ) ≤ Q A C₂) :
    ∃ (m : ℕ) (e : Fin m ≃ (Σ i, Fin (l i))),
      (m : ℝ) ≤ Q A (max C₁ C₂ + 1) ∧
      ∀ (f : (Σ i, Fin (l i)) → ℂ), (∑ j, f (e j)) = ∑ i, ∑ j : Fin (l i), f ⟨i,j⟩ := by
  classical
  let J := Σ i, Fin (l i)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, e, ?_, ?_⟩
  · have hm : (Fintype.card J : ℝ) = ∑ i, (l i : ℝ) := by
      simp [J, Fintype.card_sigma]
    rw [hm]
    calc
      _ ≤ ∑ _i : I, Q A C₂ := Finset.sum_le_sum fun i _ => hl i
      _ = (Fintype.card I : ℝ) * Q A C₂ := by simp [nsmul_eq_mul]
      _ ≤ Q A C₁ * Q A C₂ := mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le
      _ ≤ Q A (max C₁ C₂ + 1) := by
        unfold Q power
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hone : 1 ≤ A := by linarith
        have h₁ := pow_le_pow_right₀ hone (le_max_left C₁ C₂)
        have h₂ := pow_le_pow_right₀ hone (le_max_right C₁ C₂)
        rw [pow_succ]
        nlinarith [mul_nonneg (show 0 ≤ A - 2 by linarith)
          (pow_nonneg (show 0 ≤ A by linarith) (max C₁ C₂))]
  · intro f
    rw [Fintype.sum_equiv e (fun j => f (e j)) f (fun _ => rfl)]
    exact Fintype.sum_sigma' (fun i j => f ⟨i,j⟩)

/-- A uniform product estimate for a fixed positive number of ordinary tests. -/
private def OrdinaryProduct : Prop :=
  ∀ (m r k C : ℕ), ∃ E : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ f : Fin (m + 1) → (Fin r → ℝ) → ℂ,
      (∀ i, OrdinaryTest k A C (f i)) →
      OrdinaryTest k A E (fun x => ∏ i, f i x)


open private Q_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
open private ordinaryFactor_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Splitting

private theorem ordinaryTest_mono {E : Type*} [NormedAddCommGroup E] {r k C C' : ℕ}
    {A : ℝ} {f : (Fin r → ℝ) → E} (hA : 2 ≤ A) (hC : C ≤ C') :
    OrdinaryTest k A C f → OrdinaryTest k A C' f := by
  rintro ⟨G, X, d, B, p, F, hd, hB, ⟨s,l,hs,hl,hsl,hsup,hlip⟩, hEval⟩
  have hpow : power A C ≤ power A C' := pow_le_pow_right₀ (by linarith) hC
  refine ⟨G, X, d, B, p, F, hd.trans hpow, ?_, ⟨s,l,hs,hl,hsl.trans (Q_mono hA hC),hsup,hlip⟩, hEval⟩
  intro i j z
  obtain ⟨q, hq, hsize⟩ := hB i j z
  exact ⟨q, hq, hsize.trans (Q_mono hA hC)⟩

private theorem ordinaryFactor_iff {k C : ℕ} {A : ℝ} {f : ℝ → ℂ} :
    IsOrdinaryFactor k A C f ↔ OrdinaryTest k A C (fun x : Fin 1 → ℝ => f (x 0)) := by
  constructor
  · rintro ⟨G,X,d,B,p,F,hd,hB,hF,heval⟩
    refine ⟨G,X,d,B,p,F,hd,hB,hF,fun x => ?_⟩
    have hx : x = fun _ => x 0 := by
      funext i; rw [Subsingleton.elim i 0]
    exact (congrArg (fun u => F (QuotientGroup.mk (p.eval u))) hx).trans (heval (x 0))
  · rintro ⟨G,X,d,B,p,F,hd,hB,hF,heval⟩
    exact ⟨G,X,d,B,p,F,hd,hB,hF,fun n => heval (fun _ => n)⟩

private theorem ordinaryFactor_mono' {k C C' : ℕ} {A : ℝ} {f : ℝ → ℂ}
    (hA : 2 ≤ A) (hC : C ≤ C') (hf : IsOrdinaryFactor k A C f) : IsOrdinaryFactor k A C' f :=
  ordinaryFactor_iff.mpr (ordinaryTest_mono hA hC (ordinaryFactor_iff.mp hf))

private theorem coeff_slice {I : Type*} {t C : ℕ} {A : ℝ} {D : I → (Fin 2 → ℝ) → ℂ}
    (hD : CommonDegreeIn t (t + 1) A C D) (j : I) : CommonDegreeIn t (t + 1) A C (fun _ : Unit => D j) := by
  obtain ⟨G,d,X,B,L,p,F,hL,hF,hEval⟩ := hD
  exact ⟨G,d,X,B,L,p,fun _ => F j,hL,fun _ => hF j,fun _ => hEval j⟩

section ProductModels

open private one_le_Q ceil_Q_bound Q_mul_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
open private basis_map_norm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Splitting
open private rational_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

local instance algebraNorm (G : NilpotentLieGroup.{0,0}) : NormedAddCommGroup G.Algebra :=
  G.modelNorm

local instance algebraNormSpace (G : NilpotentLieGroup.{0,0}) : NormedSpace ℝ G.Algebra :=
  G.modelScalar

local instance algebraFinite (G : NilpotentLieGroup.{0,0}) : FiniteDimensional ℝ G.Algebra :=
  G.finiteDimensional

private def algebraBracket (G : NilpotentLieGroup.{0,0}) :
    G.Algebra → G.Algebra → G.Algebra := fun x y => ⁅x,y⁆

@[instance_reducible] private def modelBracket (G : NilpotentLieGroup.{0,0}) :
    InvBCHSpec.RealLieBracket G.Algebra where
  bracket := algebraBracket G
  add_lie x y z := by
    have h := add_lie (L := G.Algebra) (M := G.Algebra) x y z
    exact h
  lie_add x y z := by
    have h := lie_add (L := G.Algebra) (M := G.Algebra) x y z
    exact h
  lie_self x := by
    have h := lie_self (L := G.Algebra) x
    exact h
  leibniz_lie x y z := by
    have h := leibniz_lie (x := (x : G.Algebra)) (y := (y : G.Algebra)) (m := (z : G.Algebra))
    exact h
  lie_smul r x y := by
    have h := lie_smul (R := ℝ) (L := G.Algebra) (M := G.Algebra) r x y
    exact h

@[instance_reducible] private def productBracket (G H : NilpotentLieGroup.{0,0}) :
    InvBCHSpec.RealLieBracket (G.Algebra × H.Algebra) where
  bracket x y := ((modelBracket G).bracket x.1 y.1, (modelBracket H).bracket x.2 y.2)
  add_lie x y z := Prod.ext ((modelBracket G).add_lie x.1 y.1 z.1) ((modelBracket H).add_lie x.2 y.2 z.2)
  lie_add x y z := Prod.ext ((modelBracket G).lie_add x.1 y.1 z.1) ((modelBracket H).lie_add x.2 y.2 z.2)
  lie_self x := Prod.ext ((modelBracket G).lie_self x.1) ((modelBracket H).lie_self x.2)
  leibniz_lie x y z := Prod.ext ((modelBracket G).leibniz_lie x.1 y.1 z.1)
    ((modelBracket H).leibniz_lie x.2 y.2 z.2)
  lie_smul r x y := Prod.ext ((modelBracket G).lie_smul r x.1 y.1) ((modelBracket H).lie_smul r x.2 y.2)


private def fstLie (G H : NilpotentLieGroup.{0,0}) :
    letI := productBracket G H
    (G.Algebra × H.Algebra) →ₗ⁅ℝ⁆ G.Algebra := by
  letI := productBracket G H
  exact ⟨LinearMap.fst ℝ G.Model H.Model, rfl⟩

private def sndLie (G H : NilpotentLieGroup.{0,0}) :
    letI := productBracket G H
    (G.Algebra × H.Algebra) →ₗ⁅ℝ⁆ H.Algebra := by
  letI := productBracket G H
  exact ⟨LinearMap.snd ℝ G.Model H.Model, rfl⟩

private theorem lowerCentral_prod {G H : NilpotentLieGroup.{0,0}} {s : ℕ}
    (hG : G.lowerCentral (s+1) = ⊥) (hH : H.lowerCentral (s+1) = ⊥) :
    letI := productBracket G H
    LieModule.lowerCentralSeries ℝ (G.Algebra × H.Algebra) (G.Algebra × H.Algebra) s = ⊥ := by
  let := productBracket G H
  apply le_antisymm _ bot_le
  intro z hz
  have h₁ : z.1 = 0 := by
    have hm := LieIdeal.mem_map (f := fstLie G H) hz
    rw [LieIdeal.lowerCentralSeries_map_eq s (f := fstLie G H) (fun x => ⟨(x,0),rfl⟩)] at hm
    have he : LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra s = ⊥ := by
      simpa only [NilpotentLieGroup.lowerCentral,Nat.add_sub_cancel] using hG
    exact (LieSubmodule.mem_bot _).mp (he ▸ hm)
  have h₂ : z.2 = 0 := by
    have hm := LieIdeal.mem_map (f := sndLie G H) hz
    rw [LieIdeal.lowerCentralSeries_map_eq s (f := sndLie G H) (fun x => ⟨(0,x),rfl⟩)] at hm
    have he : LieModule.lowerCentralSeries ℝ H.Algebra H.Algebra s = ⊥ := by
      simpa only [NilpotentLieGroup.lowerCentral,Nat.add_sub_cancel] using hH
    exact (LieSubmodule.mem_bot _).mp (he ▸ hm)
  exact (LieSubmodule.mem_bot _).2 (Prod.ext h₁ h₂)

private theorem rational_one {q : ℝ} (hq : 1 ≤ q) : RationalEntryHeightAtMost 1 q :=
  ⟨1, by norm_num, by simpa [rationalHeight] using hq⟩

private theorem rational_basis_coords {U : Type*} [AddCommGroup U] [Module ℝ U]
    {I : Type*} (B : Module.Basis I ℝ U) (i j : I) {q : ℝ}
    (hq : 1 ≤ q) : RationalEntryHeightAtMost (B.repr (B i) j) q := by
  classical
  rw [Module.Basis.repr_self]
  by_cases hij : i = j
  · subst j
    simpa using rational_one hq
  · simpa [Finsupp.single_eq_of_ne (Ne.symm hij)] using rational_zero hq

private def productLayer (G H : NilpotentLieGroup.{0,0})
    (U : LieSubalgebra ℝ G.Algebra) (V : LieSubalgebra ℝ H.Algebra) :
    letI := productBracket G H
    LieSubalgebra ℝ (G.Algebra × H.Algebra) := by
  letI := productBracket G H
  exact { U.toSubmodule.prod V.toSubmodule with
    lie_mem' := fun h₁ h₂ => ⟨U.lie_mem h₁.1 h₂.1, V.lie_mem h₁.2 h₂.2⟩ }

private theorem product_rational_layer
    {G H : NilpotentLieGroup.{0,0}} {k d e : ℕ} {X : FilteredNilmanifold G k}
    {Y : FilteredNilmanifold H k} (B : AdaptedIntegralBasis X d) (D : AdaptedIntegralBasis Y e)
    (U : LieSubalgebra ℝ G.Algebra) (V : LieSubalgebra ℝ H.Algebra) (i : ℕ)
    (hU : (U : Set G.Algebra) = X.lieLayer i) (hV : (V : Set H.Algebra) = Y.lieLayer i)
    {q : ℝ} (hq : 1 ≤ q) :
    letI := productBracket G H
    ∃ (m : ℕ) (f : Fin m → G.Algebra × H.Algebra), LinearIndependent ℝ f ∧
      Submodule.span ℝ (Set.range f) = (productLayer G H U V).toSubmodule ∧
      ∀ j l, RationalEntryHeightAtMost
        (((B.basis.prod D.basis).reindex finSumFinEquiv).repr (f j) l) q := by
  classical
  obtain ⟨a,_,ha⟩ := B.adapted_tail i
  obtain ⟨b,_,hb⟩ := D.adapted_tail i
  let T : Set (Fin d ⊕ Fin e) :=
    (Sum.inl '' {j : Fin d | a ≤ j.val}) ∪ (Sum.inr '' {j : Fin e | b ≤ j.val})
  let E := Fintype.equivFin T
  let f (j : Fin (Fintype.card T)) := (B.basis.prod D.basis) (E.symm j).val
  refine ⟨Fintype.card T, f, (B.basis.prod D.basis).linearIndependent.comp _
    (Subtype.val_injective.comp E.symm.injective), ?_, ?_⟩
  · have hrange : Set.range f = (B.basis.prod D.basis) '' T := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨_, (E.symm j).property, rfl⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨E ⟨j,hj⟩, by simp [f]⟩
    have hr :
        (B.basis.prod D.basis) '' T =
        LinearMap.inl ℝ G.Algebra H.Algebra '' (B.basis '' {j : Fin d | a ≤ j.val}) ∪
        LinearMap.inr ℝ G.Algebra H.Algebra '' (D.basis '' {j : Fin e | b ≤ j.val}) := by
      simp [T, Set.image_union, Set.image_image]
    rw [hrange,hr, LinearMap.span_inl_union_inr]
    change (basisTail (fun l => B.basis l) a).prod (basisTail (fun l => D.basis l) b) =
      U.toSubmodule.prod V.toSubmodule
    congr 1
    · exact SetLike.coe_injective (ha.symm.trans hU.symm)
    · exact SetLike.coe_injective (hb.symm.trans hV.symm)
  · intro j l
    simpa [f, Module.Basis.repr_reindex_apply] using
      rational_basis_coords (B.basis.prod D.basis) (E.symm j).val (finSumFinEquiv.symm l) hq

private theorem product_basis_height
    {G H : NilpotentLieGroup.{0,0}} {k d e : ℕ} {X : FilteredNilmanifold G k}
    {Y : FilteredNilmanifold H k} (B : AdaptedIntegralBasis X d) (D : AdaptedIntegralBasis Y e)
    {Q₀ : ℝ} (hq : 1 ≤ Q₀)
    (hB : B.structureConstantsHeightAtMost Q₀) (hD : D.structureConstantsHeightAtMost Q₀) :
    letI := productBracket G H
    let b := (B.basis.prod D.basis).reindex finSumFinEquiv
    ∀ i j l, RationalEntryHeightAtMost (b.repr ⁅b i,b j⁆ l) Q₀ := by
  let := productBracket G H
  intro b i j l
  dsimp [b]
  rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  generalize finSumFinEquiv.symm i = i'
  generalize finSumFinEquiv.symm j = j'
  generalize finSumFinEquiv.symm l = l'
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> rcases l' with l' | l' <;>
    first
    | exact (by
        change RationalEntryHeightAtMost (B.basis.repr ⁅(B.basis.prod D.basis _).1,
            (B.basis.prod D.basis _).1⁆ _) _
        simp only [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inr_fst,
          zero_lie, lie_zero, map_zero, Finsupp.zero_apply]
        first | exact hB _ _ _ | exact rational_zero hq)
    | exact (by
        change RationalEntryHeightAtMost (D.basis.repr ⁅(B.basis.prod D.basis _).2,
            (B.basis.prod D.basis _).2⁆ _) _
        simp only [Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_snd,
          zero_lie, lie_zero, map_zero, Finsupp.zero_apply]
        first | exact hD _ _ _ | exact rational_zero hq)

private theorem product_project_left_height
    {G H : NilpotentLieGroup.{0,0}} {k d e : ℕ} {X : FilteredNilmanifold G k}
    {Y : FilteredNilmanifold H k} (B : AdaptedIntegralBasis X d) (D : AdaptedIntegralBasis Y e)
    {Q₀ : ℝ} (hq : 1 ≤ Q₀) (i : Fin (d + e)) (j : Fin d) :
    RationalEntryHeightAtMost (B.basis.repr (((B.basis.prod D.basis).reindex finSumFinEquiv i).1 :
      G.Algebra) j) Q₀ := by
  rw [Module.Basis.reindex_apply]
  rcases finSumFinEquiv.symm i with v | v
  · rw [Module.Basis.prod_apply_inl_fst]
    exact rational_basis_coords B.basis v j hq
  · simpa [Module.Basis.prod_apply_inr_fst] using rational_zero hq

private theorem product_project_right_height
    {G H : NilpotentLieGroup.{0,0}} {k d e : ℕ} {X : FilteredNilmanifold G k}
    {Y : FilteredNilmanifold H k} (B : AdaptedIntegralBasis X d) (D : AdaptedIntegralBasis Y e)
    {Q₀ : ℝ} (hq : 1 ≤ Q₀) (i : Fin (d + e)) (j : Fin e) :
    RationalEntryHeightAtMost (D.basis.repr (((B.basis.prod D.basis).reindex finSumFinEquiv i).2 :
      H.Algebra) j) Q₀ := by
  rw [Module.Basis.reindex_apply]
  rcases finSumFinEquiv.symm i with v | v
  · simpa [Module.Basis.prod_apply_inl_snd] using rational_zero hq
  · rw [Module.Basis.prod_apply_inr_snd]
    exact rational_basis_coords D.basis v j hq

/-- A bounded grid in the product algebra covers both models. Its two
projections preserve the lattice and have controlled rational entries. -/
private theorem productGrid (k C : ℕ) : ∃ E : ℕ,
    ∀ {G H : NilpotentLieGroup.{0,0}} {d e : ℕ}
      {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold H k}
      (B : AdaptedIntegralBasis X d) (D : AdaptedIntegralBasis Y e) (A : ℝ), 2 ≤ A →
      ControlledCount A C d → ControlledCount A C e →
      B.structureConstantsHeightAtMost (Q A C) → D.structureConstantsHeightAtMost (Q A C) →
      ∃ (P : NilpotentLieGroup.{0,0}) (Z : FilteredNilmanifold P k)
        (K : AdaptedIntegralBasis Z (d + e))
        (combine : (G.Algebra × H.Algebra) →ₗ[ℝ] P.Algebra)
        (l : P.Algebra →ₗ⁅ℝ⁆ G.Algebra) (r : P.Algebra →ₗ⁅ℝ⁆ H.Algebra),
        ControlledCount A E (d + e) ∧ K.structureConstantsHeightAtMost (Q A E) ∧
        (∀ i x y, x ∈ X.lieLayer i → y ∈ Y.lieLayer i → combine (x,y) ∈ Z.lieLayer i) ∧
        (∀ x y, l (combine (x,y)) = x ∧ r (combine (x,y)) = y) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (l (K.basis i)) j) (Q A E)) ∧
        (∀ i j, RationalEntryHeightAtMost (D.basis.repr (r (K.basis i)) j) (Q A E)) ∧
        (∀ z, P.exp z ∈ Z.lattice → G.exp (l z) ∈ X.lattice ∧ H.exp (r z) ∈ Y.lattice) := by
  obtain ⟨E,hE⟩ := InvGrid.latticeOfLieAlgebra.{0,0,0} k k (C+1)
  refine ⟨max E (C+1), ?_⟩
  intro G H d e X Y B D A hA hd he hB hD
  let : InvBCHSpec.RealLieBracket (G.Algebra × H.Algebra) := productBracket G H
  let b := (B.basis.prod D.basis).reindex finSumFinEquiv
  obtain ⟨U,hU⟩ := Bch.logarithmFiltration G k X.toFilteredLieGroup
  obtain ⟨V,hV⟩ := Bch.logarithmFiltration H k Y.toFilteredLieGroup
  let S (i : ℕ) := productLayer G H (U.layer i) (V.layer i)
  have hs (i : ℕ) (z : G.Algebra × H.Algebra) : z ∈ S i ↔
      (z.1 : G.Algebra) ∈ U.layer i ∧ (z.2 : H.Algebra) ∈ V.layer i := Iff.rfl
  have hz₀ : S 0 = ⊤ := by
    ext z
    simp [hs, U.layer_zero, V.layer_zero]
  have hz₁ : S 1 = ⊤ := by
    ext z
    simp [hs, U.layer_one, V.layer_one]
  have hzb (i : ℕ) (hi : k < i) : S i = ⊥ := by
    ext z
    rw [hs, U.trivial i hi, V.trivial i hi]
    simp [LieSubalgebra.mem_bot, Prod.ext_iff]
  have hzd : Antitone S := fun i j hij z hz =>
    (hs i z).mpr ⟨U.decreasing hij ((hs j z).mp hz).1, V.decreasing hij ((hs j z).mp hz).2⟩
  have hbr (i j : ℕ) ⦃z w : G.Algebra × H.Algebra⦄ (hz : z ∈ S i) (hw : w ∈ S j) :
      ⁅z,w⁆ ∈ S (i+j) :=
    (hs (i+j) _).mpr ⟨U.bracket_mem i j ((hs i z).mp hz).1 ((hs j w).mp hw).1,
      V.bracket_mem i j ((hs i z).mp hz).2 ((hs j w).mp hw).2⟩
  let targets : Fin 2 → NilpotentLieGroup.{0,0} := ![G,H]
  let dims : Fin 2 → ℕ := ![d,e]
  let spaces (j : Fin 2) : FilteredNilmanifold (targets j) k :=
    Fin.cases X (fun i => Fin.cases Y (fun z => z.elim0) i) j
  let bases (j : Fin 2) : AdaptedIntegralBasis (spaces j) (dims j) :=
    Fin.cases B (fun i => Fin.cases D (fun z => z.elim0) i) j
  let proj (j : Fin 2) : (G.Algebra × H.Algebra) →ₗ⁅ℝ⁆ (targets j).Algebra :=
    Fin.cases (fstLie G H) (fun i => Fin.cases (sndLie G H) (fun z => z.elim0) i) j
  have hbQ : 1 ≤ Q A (C+1) := one_le_Q hA _
  have hpow : power A C ≤ power A (C+1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hQ := Q_mono hA (show C ≤ C+1 by omega)
  have hB' : B.structureConstantsHeightAtMost (Q A (C+1)) := by
    intro i j z
    obtain ⟨q, hq, hq'⟩ := hB i j z
    exact ⟨q,hq,hq'.trans hQ⟩
  have hD' : D.structureConstantsHeightAtMost (Q A (C+1)) := by
    intro i j z
    obtain ⟨q, hq, hq'⟩ := hD i j z
    exact ⟨q,hq,hq'.trans hQ⟩
  have hsum : ControlledCount A (C+1) (d+e) := by
    unfold ControlledCount power at hd he ⊢
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ A-2 by linarith) (pow_nonneg (show 0 ≤ A by linarith) C)]
  have htwo : ControlledCount A (C+1) 2 := by
    change (2 : ℝ) ≤ A ^ (C+1)
    exact hA.trans (by simpa using (pow_le_pow_right₀ (show 1 ≤ A by linarith)
      (show 1 ≤ C+1 by omega)))
  have htargets (i : Fin 2) :
      (targets i).lowerCentral (k+1) = ⊥ ∧ ControlledCount A (C+1) (dims i) ∧
      (bases i).structureConstantsHeightAtMost (Q A (C+1)) ∧
      ∀ j z, RationalEntryHeightAtMost ((bases i).basis.repr (proj i (b j)) z) (Q A (C+1)) := by
    refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun z => z.elim0) q) i
    · exact ⟨nilpotent_of_filtration X, hd.trans hpow, hB', product_project_left_height B D hbQ⟩
    · exact ⟨nilpotent_of_filtration Y, he.trans hpow, hD', product_project_right_height B D hbQ⟩
  obtain ⟨P,F,a,q,Z,K,hmul,hexp,hq,hq',hlat,hLayer,hK,hFor,hRev,hproj⟩ :=
    @hE A hA (G.Algebra × H.Algebra) _ _ (Module.Finite.of_basis b) (productBracket G H)
      _ _ b S targets dims spaces bases proj
      (lowerCentral_prod (nilpotent_of_filtration X) (nilpotent_of_filtration Y))
      hz₀ hz₁ hzd hzb hbr hsum htwo (product_basis_height B D hbQ hB' hD')
      (fun i _ => product_rational_layer B D _ _ i (hU i).1 (hV i).1 hbQ) htargets
  let l := (fstLie G H).comp a.symm.toLieHom
  let r := (sndLie G H).comp a.symm.toLieHom
  have hp₂ : Q A E ≤ Q A (max E (C+1)) := Q_mono hA (le_max_left ..)
  have hpow₂ : power A (C+1) ≤ power A (max E (C+1)) :=
    pow_le_pow_right₀ (by linarith) (le_max_right ..)
  refine ⟨P,Z,K,a.toLinearEquiv.toLinearMap,l,r,hsum.trans hpow₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j z
    obtain ⟨q, hq, hq'⟩ := hK i j z
    exact ⟨q,hq,hq'.trans hp₂⟩
  · intro i x y hx hy
    apply (hLayer i (x,y)).mpr
    apply (hs i _).mpr
    change x ∈ (U.layer i : Set G.Algebra) ∧ y ∈ (V.layer i : Set H.Algebra)
    rw [(hU i).1,(hV i).1]
    exact ⟨hx,hy⟩
  · intro x y
    change (a.symm (a (x,y))).1 = x ∧ (a.symm (a (x,y))).2 = y
    rw [a.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  · intro i j
    obtain ⟨q,hq,hq'⟩ := hFor i (finSumFinEquiv (.inl j))
    refine ⟨q, ?_, hq'.trans hp₂⟩
    change (q : ℝ) = B.basis.repr (a.symm (K.basis i)).1 j
    rw [hq]
    change ((B.basis.prod D.basis).reindex finSumFinEquiv).repr _
      (finSumFinEquiv (.inl j)) = _
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl]
  · intro i j
    obtain ⟨q,hq,hq'⟩ := hFor i (finSumFinEquiv (.inr j))
    refine ⟨q, ?_, hq'.trans hp₂⟩
    change (q : ℝ) = D.basis.repr (a.symm (K.basis i)).2 j
    rw [hq]
    change ((B.basis.prod D.basis).reindex finSumFinEquiv).repr _
      (finSumFinEquiv (.inr j)) = _
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr]
  · intro z hz
    have hz' : P.exp z ∈ (fun z => F (b.equivFun.symm z)) '' GridsSpec.Grid (d+e) q := hlat ▸ hz
    obtain ⟨w,hw,hwz⟩ := hz'
    have heq : b.equivFun.symm w = a.symm z := by
      apply a.injective
      apply (Bch.diffeomorphism P).1.injective
      exact (hexp _).trans (hwz.trans (congrArg P.exp (a.apply_symm_apply z).symm))
    have hleft := hproj 0 w hw
    have hright := hproj 1 w hw
    change G.exp (b.equivFun.symm w).1 ∈ X.lattice at hleft
    change H.exp (b.equivFun.symm w).2 ∈ Y.lattice at hright
    rw [heq] at hleft hright
    exact ⟨hleft,hright⟩

/-- Quantitative comparison for a lattice-preserving projection on a fixed-degree model. -/
private theorem projection_lipschitz (k C : ℕ) : ∃ E : ℕ,
    ∀ {G H : NilpotentLieGroup.{0,0}} {d e : ℕ}
      {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold H k}
      (B : AdaptedIntegralBasis X d) (D : AdaptedIntegralBasis Y e)
      {A : ℝ}, 2 ≤ A →
      ControlledCount A C d → ControlledCount A C e →
      B.structureConstantsHeightAtMost (Q A C) → D.structureConstantsHeightAtMost (Q A C) →
      ∀
      (l : G.Algebra →ₗ⁅ℝ⁆ H.Algebra)
      (_hl : ∀ i j, RationalEntryHeightAtMost (D.basis.repr (l (B.basis i)) j) (Q A C))
      (hΓ : ∀ g ∈ X.lattice, (Graded.exponentialMap k k (nilpotent_of_filtration X)
        (nilpotent_of_filtration Y) l) g ∈ Y.lattice),
      let π := Graded.quotientMap _ hΓ
      ∀ x y, D.quotientDistance (π x) (π y) ≤ Q A E * B.quotientDistance x y := by
  obtain ⟨J,hJ⟩ := ChainMetric.lieMapComparison.{0,0} k k k k
  obtain ⟨E,hE⟩ := Grids.budget.2.2 J (C+1) (C+2)
  refine ⟨E, ?_⟩
  intro G H d e X Y B D A hA hd he hB hD l hl hΓ π
  let f := Graded.exponentialMap k k (nilpotent_of_filtration X) (nilpotent_of_filtration Y) l
  let T := D.basis.equivFunL.toContinuousLinearMap.comp
    (l.toLinearMap.toContinuousLinearMap.comp B.basis.equivFunL.symm.toContinuousLinearMap)
  have hT (g : G.G) : ChartSpec.logCoords D.basis (f g) = T (ChartSpec.logCoords B.basis g) := by
    obtain ⟨z,rfl⟩ := (Bch.diffeomorphism G).2.1.surjective g
    have h := Graded.exponentialMap_exp k k (nilpotent_of_filtration X)
      (nilpotent_of_filtration Y) l z
    change f (G.exp z) = _ at h
    rw [h]
    change D.basis.equivFun (H.log (H.exp (l z))) =
      D.basis.equivFun (l (B.basis.equivFun.symm (B.basis.equivFun (G.log (G.exp z)))))
    rw [(Bch.diffeomorphism H).1, (Bch.diffeomorphism G).1, LinearEquiv.symm_apply_apply]
  let M := ⌈Q A (C+1)⌉₊
  have hM : Q A (C+1) ≤ (M : ℝ) := Nat.le_ceil _
  have hM₁ : 1 ≤ M := by exact_mod_cast (one_le_Q hA _).trans hM
  have hM₂ : (M : ℝ) ≤ Q A (C+2) := by
    simpa [M, Nat.add_assoc] using ceil_Q_bound hA (C+1)
  have hQ := (Q_mono hA (show C ≤ C+1 by omega)).trans hM
  have hB' : ChartSpec.RationalBasis B.basis M := by
    intro i j z
    obtain ⟨q,hq,hq'⟩ := hB i j z
    exact ⟨q,hq,hq'.trans hQ⟩
  have hD' : ChartSpec.RationalBasis D.basis M := by
    intro i j z
    obtain ⟨q,hq,hq'⟩ := hD i j z
    exact ⟨q,hq,hq'.trans hQ⟩
  have hn : ‖T‖ ≤ (M : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg M)
    intro u
    obtain ⟨z,rfl⟩ := B.basis.equivFun.surjective u
    have ht : T (B.basis.equivFun z) = D.basis.equivFun (l z) := by
      change D.basis.equivFun (l (B.basis.equivFun.symm (B.basis.equivFun z))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [ht]
    exact (basis_map_norm B.basis D.basis l.toLinearMap hA hd hl z).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hcount : ControlledCount A (C+1) (d+e) := by
    unfold ControlledCount power at hd he ⊢
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ A-2 by linarith) (pow_nonneg (show 0 ≤ A by linarith) C)]
  have h := (hJ G H d e M X Y B D (nilpotent_of_filtration X) (nilpotent_of_filtration Y)
    hM₁ hB' hD' f T hn hT hΓ).2
  have hbound : ChainMetricSpec.budget (d+e) M J ≤ Q A E := hE A (d+e) M hA hM₁ hcount hM₂
  intro x y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
  exact (h x y).trans (mul_le_mul_of_nonneg_right hbound (quotientDistance_nonneg B _ _))

private theorem controlled_mul_observable
    {G H P : NilpotentLieGroup.{0,0}} {k d e o : ℕ}
    {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold H k} {Z : FilteredNilmanifold P k}
    {B : AdaptedIntegralBasis X d} {D : AdaptedIntegralBasis Y e} {K : AdaptedIntegralBasis Z o}
    {A : ℝ} (hA : 2 ≤ A) {C J : ℕ} (π : Z.Quotient → X.Quotient)
    (σ : Z.Quotient → Y.Quotient)
    (hπ : ∀ x y, B.quotientDistance (π x) (π y) ≤ Q A J * K.quotientDistance x y)
    (hσ : ∀ x y, D.quotientDistance (σ x) (σ y) ≤ Q A J * K.quotientDistance x y)
    {F : X.Quotient → ℂ} {T : Y.Quotient → ℂ}
    (hF : ControlledObservable B A C F) (hT : ControlledObservable D A C T) :
    ControlledObservable K A (max C J + 2) (fun x => F (π x) * T (σ x)) := by
  obtain ⟨s,l,hs,hl,hsl,hsF,hlF⟩ := hF
  obtain ⟨u,v,hu,hv,huv,hsT,hlT⟩ := hT
  let q := Q A J
  have hq : 1 ≤ q := one_le_Q hA J
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  let R := max C J
  have hqR : q ≤ Q A R := Q_mono hA (le_max_right ..)
  have hCR : Q A C ≤ Q A R := Q_mono hA (le_max_left ..)
  have hq₂ : Q A R * Q A R ≤ Q A (R+1) := by simpa using Q_mul_bound hA R R
  have hq₃ : Q A (R+1) * Q A R ≤ Q A (R+2) := by
    simpa [Nat.max_eq_left (show R ≤ R + 1 by omega), Nat.add_assoc] using
      Q_mul_bound hA (R+1) R
  refine ⟨s*u, (s*v+l*u)*q, mul_nonneg hs hu,
    mul_nonneg (add_nonneg (mul_nonneg hs hv) (mul_nonneg hl hu)) hq0, ?_, ?_, ?_⟩
  · calc
      s*u + (s*v+l*u)*q ≤ ((s+l)*(u+v))*q := by
        have h₁ := mul_nonneg (mul_nonneg hs hu) (sub_nonneg.mpr hq)
        have h₂ := mul_nonneg (mul_nonneg hl hv) hq0
        nlinarith
      _ ≤ (Q A R * Q A R) * Q A R :=
        mul_le_mul (mul_le_mul (hsl.trans hCR) (huv.trans hCR)
          (add_nonneg hu hv) (Real.exp_pos _).le) hqR hq0
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hq₂ (Real.exp_pos _).le).trans hq₃
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hsF _) (hsT _) (norm_nonneg _) hs
  · intro x y
    have h₁ := (hlF (π x) (π y)).trans (mul_le_mul_of_nonneg_left (hπ x y) hl)
    have h₂ := (hlT (σ x) (σ y)).trans (mul_le_mul_of_nonneg_left (hσ x y) hv)
    calc
      ‖F (π x) * T (σ x) - F (π y) * T (σ y)‖ =
          ‖F (π x) * (T (σ x) - T (σ y)) + (F (π x) - F (π y)) * T (σ y)‖ := by ring_nf
      _ ≤ ‖F (π x) * (T (σ x) - T (σ y))‖ + ‖(F (π x) - F (π y)) * T (σ y)‖ :=
        norm_add_le _ _
      _ ≤ s * (v * (q * K.quotientDistance x y)) +
          (l * (q * K.quotientDistance x y)) * u := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul (hsF _) h₂ (norm_nonneg _) hs)
          (mul_le_mul h₁ (hsT _) (norm_nonneg _) (mul_nonneg hl (mul_nonneg hq0 (quotientDistance_nonneg K _ _))))
      _ = _ := by ring

private theorem binaryOrdinaryProduct (r k C : ℕ) : ∃ E : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ f g : (Fin r → ℝ) → ℂ, OrdinaryTest k A C f → OrdinaryTest k A C g →
      OrdinaryTest k A E (fun x => f x * g x) := by
  obtain ⟨D,hD⟩ := productGrid k C
  let M := max C D
  obtain ⟨J,hJ⟩ := projection_lipschitz k M
  let E := max (max C J + 2) D
  refine ⟨E, ?_⟩
  intro A hA f g hf hg
  obtain ⟨G,X,d,B,p,F,hd,hB,hF,hf⟩ := hf
  obtain ⟨H,Y,e,K,q,T,he,hK,hT,hg⟩ := hg
  obtain ⟨P,Z,R,c,l,s,hd',hR,hc,hproj,hl,hs,hlattice⟩ := hD B K A hA hd he hB hK
  let gl := Graded.exponentialMap k k (nilpotent_of_filtration Z) (nilpotent_of_filtration X) l
  let gs := Graded.exponentialMap k k (nilpotent_of_filtration Z) (nilpotent_of_filtration Y) s
  have hgl (x : P.G) (hx : x ∈ Z.lattice) : gl x ∈ X.lattice := by
    have h := (Bch.diffeomorphism P).2.1 x
    have he : P.exp (P.log x) ∈ Z.lattice := h.symm ▸ hx
    exact (hlattice (P.log x) he).1
  have hgs (x : P.G) (hx : x ∈ Z.lattice) : gs x ∈ Y.lattice := by
    have h := (Bch.diffeomorphism P).2.1 x
    have he : P.exp (P.log x) ∈ Z.lattice := h.symm ▸ hx
    exact (hlattice (P.log x) he).2
  let π := Graded.quotientMap gl hgl
  let σ := Graded.quotientMap gs hgs
  have hpow {j : ℕ} (hj : j ≤ M) : power A j ≤ power A M := pow_le_pow_right₀ (by linarith) hj
  have hCRM := Q_mono hA (show C ≤ M from le_max_left ..)
  have hDRM := Q_mono hA (show D ≤ M from le_max_right ..)
  have widen {z Q₁ Q₂ : ℝ} (h : RationalEntryHeightAtMost z Q₁) (hq : Q₁ ≤ Q₂) :
      RationalEntryHeightAtMost z Q₂ := by
    obtain ⟨a,ha,ha'⟩ := h
    exact ⟨a,ha,ha'.trans hq⟩
  have hRM : R.structureConstantsHeightAtMost (Q A M) :=
    fun i j z => widen (hR i j z) hDRM
  have hπ := hJ R B hA (hd'.trans (hpow (le_max_right ..))) (hd.trans (hpow (le_max_left ..)))
    hRM (fun i j z => widen (hB i j z) hCRM) l (fun i j => widen (hl i j) hDRM) hgl
  have hσ := hJ R K hA (hd'.trans (hpow (le_max_right ..))) (he.trans (hpow (le_max_left ..)))
    hRM (fun i j z => widen (hK i j z) hCRM) s (fun i j => widen (hs i j) hDRM) hgs
  have hObs := controlled_mul_observable hA π σ hπ hσ hF hT
  let w : AdaptedPolynomial Z.toFilteredLieGroup r :=
    ⟨fun i => c (p.coefficient i,q.coefficient i), fun i => hc _ _ _ (p.mem_layer i) (q.mem_layer i)⟩
  have hLp (x : Fin r → ℝ) : l (w.logPolynomial x) = p.logPolynomial x := by
    simp only [AdaptedPolynomial.logPolynomial, map_sum, map_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg _ (hproj _ _).1)
  have hSp (x : Fin r → ℝ) : s (w.logPolynomial x) = q.logPolynomial x := by
    simp only [AdaptedPolynomial.logPolynomial, map_sum, map_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg _ (hproj _ _).2)
  have hEval (x : Fin r → ℝ) :
      F (π (QuotientGroup.mk (w.eval x))) * T (σ (QuotientGroup.mk (w.eval x))) = f x * g x := by
    simp only [π, σ, Graded.quotientMap_mk, AdaptedPolynomial.eval, gl, gs,
      Graded.exponentialMap_exp, hLp, hSp]
    exact congrArg₂ (· * ·) (hf x) (hg x)
  obtain ⟨u,v,hu,hv,huv,hsup,hlip⟩ := hObs
  refine ⟨P,Z,d+e,R,w,fun x => F (π x) * T (σ x),
    hd'.trans (pow_le_pow_right₀ (by linarith) (le_max_right ..)),
    fun i j z => widen (hR i j z) (Q_mono hA (le_max_right ..)),
    ⟨u,v,hu,hv,huv.trans (Q_mono hA (le_max_left ..)),hsup,hlip⟩, hEval⟩

end ProductModels

section Assembly

variable {G : NilpotentLieGroup.{u,v}} {t k : ℕ}
  {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}

private def swapLeft (i : Fin t) : AuxIndex t := .inl (.inl i)
private def swapRight (i : Fin t) : AuxIndex t := .inl (.inr i)
private def highSlot (S : ManySlots t) : AuxIndex t := .inr S

private def swapWeight (P : PolarizedTests φ η A C) (j : AuxCoordinates P)
    (x : Fin 2 → ℝ) (i : Fin t) : ℂ :=
  auxValue P x (swapLeft i) (j (swapLeft i)) *
    auxValue P x (swapRight i) (j (swapRight i))

private def highWeight (P : PolarizedTests φ η A C) (j : AuxCoordinates P)
    (x : Fin 2 → ℝ) (i : ManySlots t) : ℂ :=
  auxValue P x (highSlot i) (j (highSlot i))

private theorem aux_partition (P : PolarizedTests φ η A C) (j : AuxCoordinates P)
    (x : Fin 2 → ℝ) :
    (∏ i, auxValue P x i (j i)) = (∏ i, swapWeight P j x i) * ∏ i, highWeight P j x i := by
  simp [AuxIndex, Fintype.prod_sum_type, swapWeight, swapLeft, swapRight, highWeight,
    highSlot, Finset.prod_mul_distrib]

private theorem swap_on_box.{a,b} (t Cswap : ℕ) :
    ∃ E : ℕ, ∀ {G : NilpotentLieGroup.{a,b}} {k : ℕ}
      {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C N : ℕ}
      (P : PolarizedTests φ η A C), 2 ≤ A → SwapOnBox P N Cswap →
      ∀ j : AuxCoordinates P, ∀ i : Fin t, ∃ f : (Fin 2 → ℝ) → ℂ, OrdinaryTest t A E f ∧
      ∀ h ∈ initialSegment N, ∀ n ∈ initialSegment N,
        f ![(h : ℝ),(n : ℝ)] = swapWeight P j ![(h : ℝ),(n : ℝ)] i := by
  obtain ⟨E,hE⟩ := swapPairOnBox t Cswap
  refine ⟨E, fun P hA hS j i => ?_⟩
  obtain ⟨f,hf,heval⟩ := hE P hA hS (j (swapLeft i)) (j (swapRight i))
  refine ⟨f,hf,fun h hh n hn => ?_⟩
  rw [heval h hh n hn]
  simp [swapWeight, swapLeft, swapRight, auxValue, integrationFactors, vectorFactor,
    PolarizedTests.eval, withConj, conjugate, rescaledValue]

private theorem high_ordinary.{a,b} (t C : ℕ) :
    ∃ E : ℕ, ∀ {G : NilpotentLieGroup.{a,b}} {k : ℕ}
      {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ}
      (P : PolarizedTests φ η A C), 2 ≤ A → ∀ j : AuxCoordinates P, ∀ i h,
      IsOrdinaryFactor (t - 1) A E (fun n => highWeight P j ![h,n] i) := by
  obtain ⟨E,hE⟩ := manySlots_ordinary t C
  exact ⟨E, fun P hA j i h => hE P hA i (j (highSlot i)) h⟩

private theorem split_ordinary_test (t C p : ℕ) (ht : 1 ≤ t) :
    ∃ E : ℕ, ∀ (A : ℝ), 2 ≤ A → ∀ F : (Fin 2 → ℝ) → ℂ, OrdinaryTest t A C F →
      ∃ (l : ℕ) (b : Fin l → ℝ → ℂ) (c : Fin l → ℝ → ℝ → ℂ),
        (l : ℝ) ≤ Q A E ∧
        (∀ j, IsOrdinaryFactor t A E (b j)) ∧
        (∀ j h, IsOrdinaryFactor (t - 1) A E (c j h)) ∧
        ∀ h n, ‖F ![h,n] - ∑ j, b j n * c j h n‖ ≤ precision A p := by
  obtain ⟨E,hE⟩ := Splitting.ordinarySplitting.{0,0} t t C p ht
  refine ⟨E, fun A hA F ⟨G,Y,d,B,g,f,hd,hB,hf,heval⟩ => ?_⟩
  obtain ⟨l,b,c,hl,hb,hc,_,ha⟩ := hE Y B g f A hA (nilpotent_of_filtration Y) hd hB hf
  exact ⟨l,b,c,hl,hb,hc,fun h n => (heval ![h,n]) ▸ ha h n⟩

private theorem approximateExpansion.{a,b} (product : OrdinaryProduct)
    (t C Ccancel Cswap p : ℕ) (ht : 1 ≤ t) :
    ∃ E : ℕ,
    ∀ {G : NilpotentLieGroup.{a,b}} {k : ℕ}
      {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
      {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {N : ℕ}
      (P : PolarizedTests φ η A C), 2 ≤ A → SwapOnBox P N Cswap →
      ∀ (a b : Fin P.m₀) (D : AuxCoordinates P → (Fin 2 → ℝ) → ℂ),
        CommonDegreeIn t (t + 1) A Ccancel D →
        (∀ x, integratedFunction P a b x =
          ∑ j : AuxCoordinates P, (∏ i, auxValue P x i (j i)) * D j x) →
        ∃ (l : ℕ) (f : Fin l → ℝ → ℂ) (g : Fin l → ℝ → ℝ → ℂ),
          (l : ℝ) ≤ Q A E ∧
          (∀ j, IsOrdinaryFactor t A E (f j)) ∧
          (∀ j h, IsOrdinaryFactor (t - 1) A E (g j h)) ∧
          (t = 1 → ∀ j h n, g j h n = g j h 0) ∧
          ∀ h ∈ initialSegment N, ∀ n ∈ initialSegment N,
            ‖integratedFunction P a b ![(h : ℝ),(n : ℝ)] -
              ∑ j, f j (n : ℝ) * g j (h : ℝ) (n : ℝ)‖ ≤ precision A p := by
  classical
  let Ccard := C + Fintype.card (AuxIndex t)
  let prec := max p Ccard + 1
  obtain ⟨C₁,hC₁⟩ := normalizeAtDegree 2 t (t + 1) Ccancel
  obtain ⟨C₂,hC₂⟩ := swap_on_box.{a,b} t Cswap
  obtain ⟨C₃,hC₃⟩ := product t 2 t (max C₁ C₂)
  obtain ⟨C₄,hC₄⟩ := split_ordinary_test t C₃ prec ht
  obtain ⟨C₅,hC₅⟩ := high_ordinary.{a,b} t C
  obtain ⟨C₆,hC₆⟩ := product (Fintype.card (ManySlots t)) 1 (t - 1) (max C₄ C₅)
  let E := max (max Ccard C₄ + 1) (max C₄ C₆)
  refine ⟨E, ?_⟩
  intro G k L M φ η A N P hA hswap a b D hD hExpansion
  have hCoeff (j : AuxCoordinates P) : OrdinaryTest t A C₁ (D j) :=
    hC₁ A hA (D j) (coeff_slice hD j)
  choose s hs hsEval using hC₂ P hA hswap
  let combined (j : AuxCoordinates P) : (Fin 2 → ℝ) → ℂ :=
    fun x => D j x * ∏ i, s j i x
  have hcombined (j : AuxCoordinates P) : OrdinaryTest t A C₃ (combined j) := by
    let factors : Fin (t + 1) → (Fin 2 → ℝ) → ℂ := Fin.cons (D j) (s j)
    have hf (i : Fin (t + 1)) : OrdinaryTest t A (max C₁ C₂) (factors i) := by
      refine Fin.cases ?_ (fun q => ?_) i
      · exact ordinaryTest_mono hA (le_max_left ..) (hCoeff j)
      · exact ordinaryTest_mono hA (le_max_right ..) (hs j q)
    convert hC₃ A hA factors hf using 1
    funext x
    rw [Fin.prod_univ_succ]
    rfl
  choose l b₀ c₀ hl hb hc happ using fun j => hC₄ A hA (combined j) (hcombined j)
  let high (j : AuxCoordinates P) (h n : ℝ) := ∏ i, highWeight P j ![h,n] i
  let Ehigh := (Fintype.equivFin (ManySlots t)).symm
  have highTest (j : AuxCoordinates P) (q : Fin (l j)) (h : ℝ) :
      IsOrdinaryFactor (t - 1) A C₆ (fun n => c₀ j q h n * high j h n) := by
    let factors : Fin (Fintype.card (ManySlots t) + 1) → (Fin 1 → ℝ) → ℂ :=
      Fin.cons (fun x => c₀ j q h (x 0)) (fun i x => highWeight P j ![h,x 0] (Ehigh i))
    have hf (i) : OrdinaryTest (t - 1) A (max C₄ C₅) (factors i) := by
      refine Fin.cases ?_ (fun z => ?_) i
      · exact ordinaryFactor_iff.mp (ordinaryFactor_mono' hA (le_max_left ..) (hc j q h))
      · exact ordinaryFactor_iff.mp (ordinaryFactor_mono' hA (le_max_right ..)
          (hC₅ P hA j (Ehigh z) h))
    apply ordinaryFactor_iff.mpr
    convert hC₆ A hA factors hf using 1
    funext x
    rw [Fin.prod_univ_succ]
    change _ = c₀ j q h (x 0) * ∏ i, highWeight P j ![h,x 0] (Ehigh i)
    rw [Fintype.prod_equiv Ehigh (fun i => highWeight P j ![h,x 0] (Ehigh i)) _ (fun _ => rfl)]
  obtain ⟨m,e,hm,he⟩ := enumerateTerms l hA Ccard C₄ (auxCoordinates_card P hA) hl
  let f (i : Fin m) := b₀ (e i).1 (e i).2
  let g (i : Fin m) (h n : ℝ) := c₀ (e i).1 (e i).2 h n * high (e i).1 h n
  have hC₄E : C₄ ≤ E := le_trans (le_max_left ..) (le_max_right ..)
  have hC₆E : C₆ ≤ E := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨m,f,g,hm.trans (Q_mono hA (le_max_left ..)),
    fun i => ordinaryFactor_mono' hA hC₄E (hb _ _),
    fun i h => ordinaryFactor_mono' hA hC₆E (highTest _ _ h), ?_, ?_⟩
  · intro ht i h n
    have htest := highTest (e i).1 (e i).2 h
    have hzero : t - 1 = 0 := by omega
    rw [hzero] at htest
    exact ordinaryFactor_zero htest n
  · intro h hh n hn
    let x : Fin 2 → ℝ := ![(h : ℝ),(n : ℝ)]
    have hx (j) : combined j x = D j x * ∏ i, swapWeight P j x i := by
      dsimp [combined]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => hsEval j i h hh n hn)
    have hexact : integratedFunction P a b x = ∑ j, high j h n * combined j x := by
      rw [hExpansion]
      apply Finset.sum_congr rfl
      intro j _
      rw [aux_partition, hx]
      dsimp [high, x]
      ring
    have hsum : (∑ i, f i n * g i h n) =
        ∑ j, high j h n * ∑ i, b₀ j i n * c₀ j i h n := by
      calc
        _ = ∑ j, ∑ i, b₀ j i n * (c₀ j i h n * high j h n) :=
          he (fun w => b₀ w.1 w.2 n * (c₀ w.1 w.2 h n * high w.1 h n))
        _ = _ := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          ring
    rw [hexact, hsum]
    have hW (j : AuxCoordinates P) : ‖high j h n‖ ≤ 1 :=
      unitProduct_norm_le _ (fun i => auxValue_norm P x (highSlot i) (j (highSlot i)))
    calc
      _ ≤ (Fintype.card (AuxCoordinates P) : ℝ) * precision A prec :=
        sum_weighted_error _ _ _ hW (fun j => happ j h n)
      _ ≤ Q A Ccard * precision A prec :=
        mul_le_mul_of_nonneg_right (auxCoordinates_card P hA) (by unfold precision Q; positivity)
      _ ≤ precision A p := updated_precision hA p Ccard

end Assembly


/-- Product over a fixed, nonempty family of controlled tests. -/
private theorem ordinaryProduct : OrdinaryProduct := by
  intro m
  induction m with
  | zero =>
    intro r k C
    exact ⟨C, fun A hA f hf => by simpa using hf 0⟩
  | succ m ih =>
    intro r k C
    obtain ⟨D,hD⟩ := ih r k C
    obtain ⟨E,hE⟩ := binaryOrdinaryProduct r k (max C D)
    refine ⟨E, fun A hA f hf => ?_⟩
    rw [show (fun x => ∏ i, f i x) = fun x => f 0 x * ∏ i : Fin (m+1), f i.succ x by
      funext x; rw [Fin.prod_univ_succ]]
    exact hE A hA (f 0) _ (ordinaryTest_mono hA (le_max_left ..) (hf 0))
      (ordinaryTest_mono hA (le_max_right ..) (hD A hA _ (fun i => hf i.succ)))


private theorem factorIndex_bound (t : ℕ) :
    Fintype.card (FactorIndex t) ≤ 3 + 2 * t + 2 ^ (t + 1) := by
  have h := Fintype.card_le_of_injective
    (fun S : ManySlots t => S.val) Subtype.val_injective
  have hp : Fintype.card (Finset (Fin (t + 1))) = 2 ^ (t + 1) := by simp
  rw [hp] at h
  simp only [FactorIndex, AuxIndex, Fintype.card_sum, Fintype.card_fin]
  omega

open private mem_supported tag_degree_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
section Diagonal

variable {G : NilpotentLieGroup.{u,v}} {t k : ℕ}
  {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}

private def diagonalComponent (P : PolarizedTests φ η A C) (i : Fin (t + 2)) :
    supported (slotFiltration L) (squareFree t : Set _) := by
  classical
  refine ⟨fun a => if index a ∈ squareFree t ∧ totalDegree (index a) = i.val
      then polarizedLog P.normalized (fun _ => 1) a else 0, ?_⟩
  apply mem_supported.mpr
  intro a ha
  exact ite_eq_right (fun h => False.elim (ha h.1))

private def diagonalPolynomial (P : PolarizedTests φ η A C) :
    P.grid.space.AdaptedPolynomial where
  coefficient i := P.grid.coordinates (diagonalComponent P i)
  mem_layer i := by
    rw [P.grid.ordinary_coordinates]
    apply mem_supported.mpr
    intro a ha
    change ¬ max 1 i.val ≤ totalDegree (index a) at ha
    have hp := tag_degree_pos a
    have hne : totalDegree (index a) ≠ i.val := by omega
    simp [diagonalComponent, hne]

private theorem diagonalPolynomial_eval (P : PolarizedTests φ η A C) (x : ℝ) :
    (diagonalPolynomial P).eval P.grid.space x = P.trajectory.eval (fun _ => x) := by
  classical
  unfold FilteredNilmanifold.AdaptedPolynomial.eval FilteredLieGroup.AdaptedPolynomial.eval Trajectory.eval
  congr 1
  apply P.grid.coordinates.symm.injective
  simp only [diagonalPolynomial, map_sum, map_smul, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [P.tagged_log]
  funext a
  rw [Submodule.coe_sum]
  change (∑ i : Fin (t + 2), x ^ i.val • (diagonalComponent P i : Model (slotFiltration L))) a = _
  rw [Finset.sum_apply]
  let i₀ : Fin (t + 2) :=
    ⟨totalDegree (index a), Nat.lt_succ_of_le ((slotDegree t).totalDegree_le _ a.property.1)⟩
  rw [Finset.sum_eq_single i₀]
  · by_cases ha : index a ∈ squareFree t
    · change index a ∈ (subsetDegree t).indices at ha
      simp [diagonalComponent, i₀, polarizedLog, ha, monomial, totalDegree,
        Finset.prod_pow_eq_pow_sum, mul_smul]
      rfl
    · change index a ∉ (subsetDegree t).indices at ha
      simp [diagonalComponent, polarizedLog, ha]
  · intro i _ hi
    have hne : totalDegree (index a) ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [diagonalComponent, hne]
  · simp

end Diagonal


/-- The rescaled diagonal has degree at most `t + 1`, and the swapped products
give a separated approximation for each integrated coordinate pair. -/
theorem integrated.{a,b} : integratedStatement.{a,b} := by
  intro t k C Ccancel Cswap p ht
  obtain ⟨E,hE⟩ := approximateExpansion.{a,b} ordinaryProduct t C Ccancel Cswap p ht
  refine ⟨E, ?_⟩
  intro A N hA _ G M L φ η P hcancel hswap
  have h₂ : 2 ≤ t + 2 := by omega
  have hb : Fintype.card (FactorIndex t) ≤
      8 * 2 ^ (t - 1) + 2 * t.factorial + (3 + 2 * t + 2 ^ (t + 1)) :=
    (factorIndex_bound t).trans (Nat.le_add_left ..)
  refine ⟨diagonalPolynomial P, diagonalPolynomial_eval P, ?_⟩
  intro i j
  obtain ⟨D,hD,hEval⟩ := exactExpansion P hA (hcancel 2 h₂ _ hb) i j
  obtain ⟨l,f,g,hl,hf,hg,_,herror⟩ := hE P hA hswap i j D hD hEval
  refine ⟨l,f,fun i h => g i h,hl,hf,fun i h _ => hg i h, ?_⟩
  intro h hh n hn
  simpa only [integratedFunction, diagonalTest, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_comm (n : ℝ) (h : ℝ)] using herror h hh n hn

end
end LocalUniformity.IntU
