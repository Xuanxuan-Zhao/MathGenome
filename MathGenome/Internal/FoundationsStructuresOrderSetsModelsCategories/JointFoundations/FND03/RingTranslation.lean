import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RingTranslation

open FirstOrder FirstOrder.Language MvPolynomial
universe u v
namespace JointFoundations.FND03.RingTranslation

theorem fieldModel (K : Type u) [Field K] :
  letI := pureModel K
  K ⊨ Theory.field := by
  let := FirstOrder.Ring.compatibleRingOfRing K
  exact inferInstanceAs (K ⊨ Theory.field)

theorem evalPolynomial {R : ℕ → Type} {α : Type} {K : Type u} [Field K]
    (r : Interpretation R K) (s : α → K) (t : (lang R).Term α) :
  letI := model r
  aeval s (polynomial t) = t.realize s := by
  let := model r
  induction t with
  | var x => exact aeval_X s x
  | func f ts ih =>
    cases f
    · exact (map_add (aeval s) (polynomial (ts 0)) (polynomial (ts 1))).trans
        (congrArg₂ (· + ·) (ih 0) (ih 1))
    · exact (map_mul (aeval s) (polynomial (ts 0)) (polynomial (ts 1))).trans
        (congrArg₂ (· * ·) (ih 0) (ih 1))
    · exact (map_neg (aeval s) (polynomial (ts 0))).trans (congrArg Neg.neg (ih 0))
    · exact map_zero (aeval s : Poly α →ₐ[ℤ] K)
    · exact map_one (aeval s : Poly α →ₐ[ℤ] K)

theorem evalTerm {R : ℕ → Type} {α : Type} {K : Type u} [Field K]
    (r : Interpretation R K) (s : α → K) (p : Poly α) :
  letI := model r
  (asTerm R p).realize s = aeval s p := by
  let := FirstOrder.Ring.compatibleRingOfRing K
  let := model r
  have h : ∀ t : pureRing.Term α, ((inclusion R).onTerm t).realize s = t.realize s := by
    intro t
    induction t with
    | var => rfl
    | func f ts ih =>
      cases f
      · exact congrArg₂ (· + ·) (ih 0) (ih 1)
      · exact congrArg₂ (· * ·) (ih 0) (ih 1)
      · exact congrArg Neg.neg (ih 0)
      · rfl
      · rfl
  have he : FreeCommRing.lift s = (aeval s : Poly α →ₐ[ℤ] K).toRingHom.comp
      (freeCommRingEquivMvPolynomialInt α).toRingHom := by
    ext x
    simp [freeCommRingEquivMvPolynomialInt]
  dsimp only [asTerm]
  rw [h, FirstOrder.Ring.realize_termOfFreeCommRing, he]
  simp

theorem familyTerms {R : ℕ → Type} {α : Type} {ι : Type v} (p : ι → Poly α) :
  ∃ t : ι → (lang R).Term α, ∀ {K : Type u} [Field K] (r : Interpretation R K) (s : α → K),
    letI := model r
    ∀ i, (t i).realize s = aeval s (p i) := by
  exact ⟨fun i => asTerm R (p i), fun r s i => evalTerm r s (p i)⟩

theorem translateTruth {R : ℕ → Type} {α : Type} {K : Type u} [Field K]
    (r : Interpretation R K) (s : α → K) {n : ℕ} (p : (lang R).BoundedFormula α n) (b : Fin n → K) :
  letI := model r
  (translate p).Holds r s b ↔ p.Realize s b := by
  let := model r
  induction p with
  | falsum => rfl
  | equal t u =>
    simp only [translate, Conditions.Holds, BoundedFormula.Realize, evalPolynomial r]
  | rel a ts =>
    simp only [translate, Conditions.Holds, BoundedFormula.Realize, evalPolynomial r]
    rfl
  | imp p q hp hq => exact imp_congr (hp b) (hq b)
  | all p hp => exact forall_congr' fun x => hp (Fin.snoc b x)

theorem formulaTruth {R : ℕ → Type} {α : Type} {K : Type u} [Field K]
    (r : Interpretation R K) (s : α → K) {n : ℕ} (p : Conditions R α n) (b : Fin n → K) :
  letI := model r
  p.formula.Realize s b ↔ p.Holds r s b := by
  let := model r
  induction p with
  | bot => rfl
  | eq t u =>
    simp only [Conditions.formula, Conditions.Holds, BoundedFormula.Realize, evalTerm r]
  | rel a ts =>
    simp only [Conditions.formula, Conditions.Holds, BoundedFormula.Realize, evalTerm r]
    rfl
  | imp p q hp hq => exact imp_congr (hp b) (hq b)
  | all p hp => exact forall_congr' fun x => hp (Fin.snoc b x)

theorem translateQF {R : ℕ → Type} {α : Type} {n : ℕ}
    (p : (lang R).BoundedFormula α n) : p.IsQF → (translate p).QF := by
  intro h
  induction h with
  | falsum => trivial
  | of_isAtomic h => cases h <;> trivial
  | imp _ _ hp hq => exact ⟨hp, hq⟩

theorem formulaQF {R : ℕ → Type} {α : Type} {n : ℕ}
    (p : Conditions R α n) : p.QF → p.formula.IsQF := by
  induction p with
  | bot => exact fun _ => .falsum
  | eq => exact fun _ => .of_isAtomic (.equal _ _)
  | rel => exact fun _ => .of_isAtomic (.rel _ _)
  | imp p q hp hq => exact fun h => .imp (hp h.1) (hq h.2)
  | all => exact fun h => False.elim h

theorem extendFractions {A : Type u} {B : Type v} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (e : A ≃+* B) :
  ∃ f : FractionRing A ≃+* FractionRing B, ∀ a,
    f (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) (e a) := by
  exact ⟨IsFractionRing.ringEquivOfRingEquiv e,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e⟩

end JointFoundations.FND03.RingTranslation
