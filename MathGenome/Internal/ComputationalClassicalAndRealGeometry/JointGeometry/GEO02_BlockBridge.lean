import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_VariableBlocks
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_BlockBridge

namespace JointGeometry.VariableBlocks

open MvPolynomial
open scoped MonomialOrder

noncomputable section

universe v w

variable {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
variable {m r n : ℕ}

theorem inclusionInjective (K : Type*) [CommSemiring K] (m r : ℕ) :
    Function.Injective (inclusion K m r) :=
  rename_injective _ (Fin.castAddEmb r).injective

theorem supportInclusion (f : MvPolynomial (Fin m) K) :
    (inclusion K m r f).support = f.support.image (extendExponent r) := by
  change (rename (Fin.castAdd r) f).support =
    f.support.image (Finsupp.embDomain (Fin.castAddEmb r))
  rw [support_rename_of_injective (f := Fin.castAdd r) (Fin.castAddEmb r).injective]
  congr 1
  funext a
  exact (Finsupp.embDomain_eq_mapDomain (Fin.castAddEmb r) a).symm

theorem coeffInclusion (f : MvPolynomial (Fin m) K) (a : Fin m →₀ ℕ) :
    (inclusion K m r f).coeff (extendExponent r a) = f.coeff a :=
  coeff_rename_embDomain (Fin.castAddEmb r) f a

private theorem exists_extendExponent (b : Fin (m + r) →₀ ℕ)
    (h : ∀ j : Fin r, b (addedIndex m r j) = 0) :
    ∃ a : Fin m →₀ ℕ, extendExponent r a = b := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => b (retainedIndex m r i)), ?_⟩
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change extendExponent r _ (retainedIndex m r j) = b (retainedIndex m r j)
    rw [extendExponent_retained]
    simp
  · change extendExponent r _ (addedIndex m r j) = b (addedIndex m r j)
    rw [extendExponent_added, h]

theorem memRangeInclusion (f : MvPolynomial (Fin (m + r)) K) :
    f ∈ Set.range (inclusion K m r) ↔
      ∀ a ∈ f.support, ∀ j : Fin r, a (addedIndex m r j) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ a ha j
    rw [supportInclusion, Finset.mem_image] at ha
    obtain ⟨b, _, rfl⟩ := ha
    exact extendExponent_added b j
  · intro h
    let e := Fin.castAddEmb (n := m) r
    refine ⟨f.killCompl e.injective, MvPolynomial.ext _ _ fun b => ?_⟩
    by_cases hb : b ∈ Set.range (extendExponent (m := m) r)
    · obtain ⟨a, rfl⟩ := hb
      rw [coeffInclusion]
      rw [coeff_killCompl]
      exact congrArg f.coeff (Finsupp.embDomain_eq_mapDomain e a).symm
    · have hf : f.coeff b = 0 := by
        apply notMem_support_iff.mp
        intro hs
        exact hb (exists_extendExponent b (h b hs))
      rw [hf]
      apply coeff_rename_eq_zero
      intro a ha
      have he : extendExponent r a = b := by
        change a.embDomain e = b
        rw [Finsupp.embDomain_eq_mapDomain]
        exact ha
      exact (hb ⟨a, he⟩).elim

theorem aevalInclusion (x : Fin (m + r) → L) (f : MvPolynomial (Fin m) K) :
    aeval x (inclusion K m r f) = aeval (project x) f :=
  aeval_rename (Fin.castAdd r) x f

private theorem lastVariable_C (a : K) :
    lastVariable K n (C a) = Polynomial.C (C a) := by
  simp [lastVariable, Specs.VariableBlocks.lastVariableValue, finSuccEquiv_apply]

theorem lastVariableInclusion (f : MvPolynomial (Fin n) K) :
    lastVariable K n (inclusion K n 1 f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    change lastVariable K n (rename (Fin.castSucc (n := n)) (C a)) = _
    rw [rename_C, lastVariable_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hx : inclusion K n 1 (X i) = X i.castSucc := rename_X _ _
    simp only [map_mul, hx, hp, lastVariable_X_castSucc]

theorem coeffLastCoefficient (f : MvPolynomial (Fin (n + 1)) K)
    (a : Fin n →₀ ℕ) (d : ℕ) :
    (lastCoefficient f d).coeff a = f.coeff (appendExponent a d) := by
  let e := finRotate (n + 1)
  have he : (appendExponent a d).embDomain e.toEmbedding = a.cons d := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hh := Finsupp.embDomain_apply_self e.toEmbedding (appendExponent a d) (Fin.last n)
      change (appendExponent a d).embDomain e.toEmbedding (finRotate (n + 1) (Fin.last n)) =
        appendExponent a d (Fin.last n) at hh
      simpa only [finRotate_last, appendExponent_last, Finsupp.cons_zero] using hh
    · have hh := Finsupp.embDomain_apply_self e.toEmbedding (appendExponent a d) j.castSucc
      have hj : finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      change (appendExponent a d).embDomain e.toEmbedding (finRotate (n + 1) j.castSucc) =
        appendExponent a d j.castSucc at hh
      simpa only [hj, appendExponent_castSucc, Finsupp.cons_succ] using hh
  change ((finSuccEquiv K n (rename e f)).coeff d).coeff a = _
  rw [finSuccEquiv_coeff_coeff, ← he]
  exact coeff_rename_embDomain e.toEmbedding f _

theorem memSupportLastCoefficient (f : MvPolynomial (Fin (n + 1)) K)
    (a : Fin n →₀ ℕ) (d : ℕ) :
    a ∈ (lastCoefficient f d).support ↔ appendExponent a d ∈ f.support := by
  simp only [mem_support_iff, coeffLastCoefficient]

theorem lastDegreeSupportEqImage (f : MvPolynomial (Fin (n + 1)) K) :
    lastDegreeSupport f = f.support.image (fun a => a (Fin.last n)) := by
  ext d
  change d ∈ (lastVariable K n f).support ↔ _
  rw [Polynomial.mem_support_iff, Finset.mem_image]
  change lastCoefficient f d ≠ 0 ↔ _
  constructor
  · intro h
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp h
    exact ⟨appendExponent a d, (memSupportLastCoefficient f a d).mp (mem_support_iff.mpr ha),
      appendExponent_last a d⟩
  · rintro ⟨b, hb, rfl⟩
    let a : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => b i.castSucc)
    have he : appendExponent a (b (Fin.last n)) = b := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [appendExponent_last]
      · simp [a]
    apply MvPolynomial.ne_zero_iff.mpr
    refine ⟨a, mem_support_iff.mp ((memSupportLastCoefficient f a _).mpr ?_)⟩
    rwa [he]

theorem coeffSpecializeLast (x : Fin n → L) (f : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    (specializeLast x f).coeff d = aeval x (lastCoefficient f d) :=
  Polynomial.coeff_map _ _

theorem evalSpecializeLast (x : Fin n → L) (z : L) (f : MvPolynomial (Fin (n + 1)) K) :
    (specializeLast x f).eval z = aeval (appendPoint x z) f := by
  change (Polynomial.map (aeval x).toRingHom (lastVariable K n f)).eval z = _
  rw [Polynomial.eval_map]
  induction f using MvPolynomial.induction_on with
  | C a => simp [lastVariable_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

private def extendExponentHom (m r : ℕ) : (Fin m →₀ ℕ) →+ (Fin (m + r) →₀ ℕ) where
  toFun := extendExponent r
  map_zero' := Finsupp.embDomain_zero _
  map_add' := Finsupp.embDomain_add (Fin.castAddEmb r)

/-- The ambient order on the additive submonoid of exponents extended by zero. -/
def restrictedOrder (large : MonomialOrder.{0, w} (Fin (m + r))) :
    MonomialOrder.{0, w} (Fin m) := by
  let e := large.toSyn.toAddMonoidHom.comp (extendExponentHom m r)
  let inj : Function.Injective e :=
    large.toSyn.injective.comp (Finsupp.embDomain_injective (Fin.castAddEmb r))
  let S := AddMonoidHom.mrange e
  letI : IsOrderedAddMonoid S :=
    Function.Injective.isOrderedAddMonoid (fun a : S => (a : large.syn))
      (fun _ _ => rfl) Iff.rfl
  exact
    { syn := S
      toSyn :=
        { Equiv.ofInjective e inj with
          map_add' := fun a b => by
            apply Subtype.ext
            change e (a + b) = e a + e b
            exact map_add e a b }
      toSyn_monotone := fun a b h =>
        large.toSyn_monotone (Finsupp.embDomain_mono (Fin.castAddEmb r) h) }

theorem restrictedOrder_isRestriction (large : MonomialOrder.{0, w} (Fin (m + r))) :
    Specs.BlockBridge.IsRestriction (restrictedOrder large) large :=
  fun _ _ => Iff.rfl

theorem existsRestrictedOrder (large : MonomialOrder.{0, w} (Fin (m + r))) :
    ∃ small : MonomialOrder.{0, w} (Fin m), Specs.BlockBridge.IsRestriction small large :=
  ⟨restrictedOrder large, restrictedOrder_isRestriction large⟩

theorem degreeInclusion (small : MonomialOrder.{0, v} (Fin m))
    (large : MonomialOrder.{0, w} (Fin (m + r)))
    (h : Specs.BlockBridge.IsRestriction small large) (f : MvPolynomial (Fin m) K) :
    large.degree (inclusion K m r f) = extendExponent r (small.degree f) := by
  by_cases hf : f = 0
  · simp [hf, extendExponent, Specs.VariableBlocks.extendExponentValue]
  apply large.toSyn.injective
  apply le_antisymm
  · apply large.degree_le_iff.mpr
    intro b hb
    rw [supportInclusion, Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact (h _ _).mp (small.le_degree ha)
  · apply large.le_degree
    rw [supportInclusion]
    exact Finset.mem_image.mpr ⟨_, small.degree_mem_support hf, rfl⟩

theorem leadingCoeffInclusion (small : MonomialOrder.{0, v} (Fin m))
    (large : MonomialOrder.{0, w} (Fin (m + r)))
    (h : Specs.BlockBridge.IsRestriction small large) (f : MvPolynomial (Fin m) K) :
    large.leadingCoeff (inclusion K m r f) = small.leadingCoeff f := by
  rw [MonomialOrder.leadingCoeff, degreeInclusion small large h, coeffInclusion]
  rfl

theorem memRangeInclusionIffDegree (large : MonomialOrder.{0, w} (Fin (m + r)))
    (h : ∀ (a : Fin m →₀ ℕ) (b : Fin (m + r) →₀ ℕ),
      (∃ j : Fin r, 0 < b (addedIndex m r j)) → extendExponent r a ≺[large] b)
    (f : MvPolynomial (Fin (m + r)) K) :
    f ∈ Set.range (inclusion K m r) ↔
      ∀ j : Fin r, large.degree f (addedIndex m r j) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ j
    rw [degreeInclusion _ _ (restrictedOrder_isRestriction large), extendExponent_added]
  · intro hf
    obtain ⟨a, ha⟩ := exists_extendExponent (large.degree f) hf
    apply (memRangeInclusion f).mpr
    intro b hb j
    by_contra! hbj
    have hlt := h a b ⟨j, Nat.pos_of_ne_zero hbj⟩
    rw [ha] at hlt
    exact (not_lt_of_ge (large.le_degree hb)) hlt

end

end JointGeometry.VariableBlocks
