import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RealQE
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RingTranslation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Elimination
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_05

open FirstOrder FirstOrder.Language JointFoundations.FND03.RingTranslation
open Specs.JointFoundations.FND03.RealQE
universe u
namespace JointFoundations.FND03.RealQE
noncomputable section
namespace G
abbrev T := JointGeometry.OrderedRing.Term ℤ
abbrev F := JointGeometry.OrderedRing.Formula ℤ
end G

private theorem termForward {α : Type} {m : ℕ} (t : expanded.Term α) (r : α → Fin m) :
    ∃ a : G.T m, ∀ (K : Type u) [Field K] [LinearOrder K] (x : Fin m → K),
      letI := model (K := K) orderRel
      a.eval (Int.castRingHom K) x = t.realize (x ∘ r) := by
  induction t with
  | var i => exact ⟨.var (r i), fun _ _ _ _ => rfl⟩
  | func f ts ih =>
    cases f
    · obtain ⟨a,ha⟩ := ih 0
      obtain ⟨b,hb⟩ := ih 1
      exact ⟨.add a b, fun K _ _ x => congrArg₂ (· + ·) (ha K x) (hb K x)⟩
    · obtain ⟨a,ha⟩ := ih 0
      obtain ⟨b,hb⟩ := ih 1
      exact ⟨.mul a b, fun K _ _ x => congrArg₂ (· * ·) (ha K x) (hb K x)⟩
    · obtain ⟨a,ha⟩ := ih 0
      exact ⟨.neg a, fun K _ _ x => congrArg Neg.neg (ha K x)⟩
    · exact ⟨.const 0, fun K _ _ _ => map_zero (Int.castRingHom K)⟩
    · exact ⟨.const 1, fun K _ _ _ => map_one (Int.castRingHom K)⟩

/-- The two maps locate free and bound variables in the geometry tuple. Each binder extends both maps and puts its witness last. -/
private theorem bounded {n k : ℕ} (p : expanded.BoundedFormula (Fin n) k)
    {m : ℕ} (f : Fin n → Fin m) (b : Fin k → Fin m) :
    ∃ q : G.F m, ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : Fin m → K),
      letI := model (K := K) orderRel
      q.interpret (Int.castRingHom K) x ↔ p.Realize (x ∘ f) (x ∘ b) := by
  induction p generalizing m with
  | falsum => exact ⟨.falsum, fun _ _ _ _ _ => Iff.rfl⟩
  | equal t s =>
    obtain ⟨a,ha⟩ := termForward.{u} t (Sum.elim f b)
    obtain ⟨c,hc⟩ := termForward.{u} s (Sum.elim f b)
    refine ⟨.atom .zero (.add a (.neg c)), ?_⟩
    intro K _ _ _ x
    let := model (K := K) orderRel
    change a.eval _ x + -c.eval _ x = 0 ↔ t.realize (Sum.elim (x ∘ f) (x ∘ b)) = s.realize (Sum.elim (x ∘ f) (x ∘ b))
    have e : x ∘ Sum.elim f b = Sum.elim (x ∘ f) (x ∘ b) := by funext i; cases i <;> rfl
    rw [ha K x, hc K x, ← sub_eq_add_neg, sub_eq_zero, e]
  | rel a ts =>
    cases a
    obtain ⟨a,ha⟩ := termForward.{u} (ts 0) (Sum.elim f b)
    obtain ⟨c,hc⟩ := termForward.{u} (ts 1) (Sum.elim f b)
    refine ⟨.atom .negative (.add a (.neg c)), ?_⟩
    intro K _ _ _ x
    let := model (K := K) orderRel
    change a.eval _ x + -c.eval _ x < 0 ↔ (ts 0).realize (Sum.elim (x ∘ f) (x ∘ b)) <
      (ts 1).realize (Sum.elim (x ∘ f) (x ∘ b))
    have e : x ∘ Sum.elim f b = Sum.elim (x ∘ f) (x ∘ b) := by funext i; cases i <;> rfl
    rw [ha K x, hc K x, ← sub_eq_add_neg, sub_neg, e]
  | imp _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih f b
    obtain ⟨c,hc⟩ := jh f b
    refine ⟨.disj (.neg a) c, ?_⟩
    intro K _ _ _ x
    exact (or_congr (not_congr (ha K x)) (hc K x)).trans imp_iff_not_or.symm
  | all _ ih =>
    obtain ⟨a,ha⟩ := ih (Fin.castSucc ∘ f) (Fin.snoc (Fin.castSucc ∘ b) (Fin.last m))
    refine ⟨.all a, ?_⟩
    intro K _ _ _ x
    apply forall_congr'
    intro y
    refine (ha K (Fin.snoc x y)).trans ?_
    have e : Fin.snoc x y ∘ (Fin.castSucc ∘ f) = x ∘ f := by ext; simp
    have d : Fin.snoc x y ∘ Fin.snoc (Fin.castSucc ∘ b) (Fin.last m) =
        Fin.snoc (x ∘ b) y := by
      funext i
      cases i using Fin.lastCases <;> simp
    rw [e,d]

theorem forward : forward_type.{u} := by
  intro n p
  obtain ⟨q,h⟩ := bounded.{u} p id Fin.elim0
  refine ⟨q, ?_⟩
  intro K _ _ _ x
  simpa [Formula.Realize, JointGeometry.OrderedRing.Formula.realize,
    Subsingleton.elim (x ∘ Fin.elim0 : Fin 0 → K) default ] using h K x

open MvPolynomial
private def backTerm {n : ℕ} (t : G.T n) : expanded.Term (Fin n ⊕ Fin 0) :=
  asTerm Binary (t.eval (Int.castRingHom _) (fun i => X (Sum.inl i)))

private theorem backEval {n : ℕ} (t : G.T n) (K : Type u) [Field K] [LinearOrder K]
    (x : Fin n → K) :
    letI := model (K := K) orderRel
    (backTerm t).realize (Sum.elim x ![]) = t.eval (Int.castRingHom K) x := by
  let := model (K := K) orderRel
  unfold backTerm
  rw [evalTerm]
  induction t <;> simp_all [JointGeometry.OrderedRing.Term.eval]

private def less {α : Type} {n : ℕ} (a b : expanded.Term (α ⊕ Fin n)) :
    expanded.BoundedFormula α n := .rel Binary.symbol ![a,b]

theorem backward : backward_type.{u} := by
  intro n q
  induction q with
  | @atom n s t =>
    intro _
    let z : expanded.Term _ := backTerm (n := n) (.const 0)
    cases s
    · refine ⟨less (backTerm t) z, .of_isAtomic (.rel _ _), ?_⟩
      intro K _ _ _ x
      let := model (K := K) orderRel
      change (backTerm t).realize (Sum.elim x ![]) < z.realize (Sum.elim x ![]) ↔
        t.eval (Int.castRingHom K) x < 0
      unfold z
      rw [backEval, backEval]
      simp [JointGeometry.OrderedRing.Term.eval]
    · refine ⟨.equal (backTerm t) z, .of_isAtomic (.equal _ _), ?_⟩
      intro K _ _ _ x
      let := model (K := K) orderRel
      change (backTerm t).realize (Sum.elim x ![]) = z.realize (Sum.elim x ![]) ↔
        t.eval (Int.castRingHom K) x = 0
      unfold z
      rw [backEval, backEval]
      simp [JointGeometry.OrderedRing.Term.eval]
    · refine ⟨less z (backTerm t), .of_isAtomic (.rel _ _), ?_⟩
      intro K _ _ _ x
      let := model (K := K) orderRel
      change z.realize (Sum.elim x ![]) < (backTerm t).realize (Sum.elim x ![]) ↔
        0 < t.eval (Int.castRingHom K) x
      unfold z
      rw [backEval, backEval]
      simp [JointGeometry.OrderedRing.Term.eval]
  | falsum => exact fun _ => ⟨⊥, .falsum, fun _ _ _ _ _ => Iff.rfl⟩
  | verum =>
    intro _
    refine ⟨⊤, .top, ?_⟩
    intro K _ _ _ x
    let := model (K := K) orderRel
    exact Formula.realize_top
  | neg _ ih =>
    intro h
    obtain ⟨a,ha,e⟩ := ih h
    exact ⟨a.not, ha.not, fun K _ _ _ x => not_congr (e K x)⟩
  | conj _ _ ih jh =>
    intro h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a,ha,e⟩ := ih h₁
    obtain ⟨b,hb,d⟩ := jh h₂
    refine ⟨a ⊓ b, ha.inf hb, ?_⟩
    intro K _ _ _ x
    let := model (K := K) orderRel
    exact Formula.realize_inf.trans (and_congr (e K x) (d K x))
  | disj _ _ ih jh =>
    intro h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a,ha,e⟩ := ih h₁
    obtain ⟨b,hb,d⟩ := jh h₂
    refine ⟨a ⊔ b, ha.sup hb, ?_⟩
    intro K _ _ _ x
    let := model (K := K) orderRel
    exact Formula.realize_sup.trans (or_congr (e K x) (d K x))
  | ex | all => intro h; contradiction

private abbrev BT (n : ℕ) := expanded.Term (Empty ⊕ Fin n)
private def v {n : ℕ} (i : Fin n) : BT n := .var (.inr i)
private def zeroT {n : ℕ} : BT n := .func ringFunc.zero ![]
private def oneT {n : ℕ} : BT n := .func ringFunc.one ![]
private def plusT {n : ℕ} (a b : BT n) : BT n := .func ringFunc.add ![a,b]
private def timesT {n : ℕ} (a b : BT n) : BT n := .func ringFunc.mul ![a,b]

private def ordAx : expanded.Sentence :=
  let a : BT 3 := v 0
  let b : BT 3 := v 1
  let c : BT 3 := v 2
  .all (.all (.all ((less a a).not ⊓
    ((less a b).imp ((less b c).imp (less a c))) ⊓
    (less a b ⊔ BoundedFormula.equal a b ⊔ less b a) ⊓
    ((less a b).imp (less (plusT a c) (plusT b c))) ⊓
    less zeroT oneT ⊓
    ((less zeroT a).imp ((less zeroT b).imp (less zeroT (timesT a b)))))))

private def squareAx : expanded.Sentence :=
  .all ((less (v 0) zeroT).not.imp
    (BoundedFormula.equal (v 0 : BT 2) (timesT (v 1) (v 1))).ex)

private def Rules (K : Type u) [Field K] [LT K] : Prop :=
  ∀ a b c : K, (((((¬ a < a) ∧ (a < b → b < c → a < c)) ∧
    ((a < b ∨ a = b) ∨ b < a)) ∧ (a < b → a + c < b + c)) ∧ (0 : K) < 1) ∧
    (0 < a → 0 < b → 0 < a*b)

section
variable (K : Type u) [Field K] [LT K]
local instance : expanded.Structure K := model orderRel

private theorem ordTruth : K ⊨ ordAx ↔ Rules K := by
  simp only [ordAx, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_imp,
    BoundedFormula.realize_not]
  rfl

private theorem sqTruth : K ⊨ squareAx ↔ ∀ a : K, ¬ a < 0 → IsSquare a := by
  simp only [squareAx, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_not]
  rfl
end

/-- Universally quantify all d+1 coefficients. Only tuples with nonzero last coefficient require a root. -/
private def rootAx (d : ℕ) : expanded.Sentence :=
  let p : Poly (Empty ⊕ Fin (d+1+1)) :=
    ∑ i : Fin (d+1), X (.inr i.castSucc) * X (.inr (Fin.last (d+1))) ^ i.val
  ((BoundedFormula.equal (v (Fin.last d)) zeroT).not.imp
    (BoundedFormula.equal (asTerm Binary p) zeroT).ex).alls

private def Roots (K : Type u) [Field K] (d : ℕ) : Prop :=
  ∀ a : Fin (d+1) → K, a (Fin.last d) ≠ 0 → ∃ x : K, ∑ i, a i * x ^ i.val = 0

private theorem rootTruth (K : Type u) [Field K] [LT K] (d : ℕ) :
    letI := model (K := K) orderRel
    K ⊨ rootAx d ↔ Roots K d := by
  let := model (K := K) orderRel
  unfold rootAx Sentence.Realize
  rw [BoundedFormula.realize_alls]
  apply forall_congr'
  intro a
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_not]
  apply imp_congr_right
  intro _
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro x
  rw [BoundedFormula.Realize, evalTerm]
  simp [map_sum]
  rfl

private theorem rootsOfClosed (K : Type u) [Field K] [IsRealClosed K] (d : ℕ) (hd : Odd d) :
    Roots K d := by
  intro a ha
  let p : Polynomial K := ∑ i : Fin (d+1), Polynomial.C (a i) * Polynomial.X ^ i.val
  have deg : p.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      unfold p
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · unfold p
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Fin.last d)]
      · simpa [Polynomial.coeff_C_mul_X_pow] using ha
      · intro i _ hi
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hi (Fin.ext h.symm))]
      · simp
  obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p) (deg.symm ▸ hd)
  exact ⟨x, by simpa [Polynomial.IsRoot.def, p, Polynomial.eval_finsetSum] using hx⟩

private theorem closedOfRoots (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sq : ∀ a : K, ¬ a < 0 → IsSquare a) (h : ∀ d, Odd d → Roots K d) : IsRealClosed K := by
  apply IsRealClosed.of_linearOrderedField (fun {a} ha => sq a (not_lt.mpr ha))
  intro p hp
  have hn : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨x,hx⟩ := h p.natDegree hp (fun i => p.coeff i.val)
    (Polynomial.leadingCoeff_ne_zero.mpr hn)
  refine ⟨x, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i)]
  exact hx

private theorem makeOrder (K : Type u) [Field K] [r : LT K] (h : Rules K) :
    ∃ o : LinearOrder K, IsStrictOrderedRing K ∧ o.toLT = r := by
  classical
  let : IsStrictTotalOrder K (· < ·) := {
    irrefl := fun a => (h a a a).1.1.1.1.1
    trans := fun a b c => (h a b c).1.1.1.1.2
    trichotomous := fun a b hab hba => (((h a b a).1.1.1.2).resolve_right hba).resolve_left hab }
  let := linearOrderOfSTO (α := K) (· < ·)
  have aux : ∀ a b : K, a ≤ b → ∀ c, a+c ≤ b+c := by
    intro a b hab c
    rcases hab.eq_or_lt with rfl | hl
    · exact le_rfl
    · exact le_of_lt ((h a b c).1.1.2 hl)
  let : IsOrderedAddMonoid K := ⟨aux, fun a b hab c => by
    simpa only [add_comm c] using aux a b hab c⟩
  let : ZeroLEOneClass K := ⟨le_of_lt (h 0 0 0).1.2⟩
  exact ⟨inferInstance, .of_mul_pos (fun a b => (h a b 0).2), rfl⟩

/-- The reduct satisfies the field axioms. The other sentences impose a strict ring order, square roots and roots in each odd degree. -/
private def axioms : expanded.Theory :=
  (inclusion Binary).onTheory Theory.field ∪
    {p | p = ordAx ∨ p = squareAx ∨ ∃ d, Odd d ∧ p = rootAx d}

private theorem axTruth (K : Type u) [s : expanded.Structure K] :
    K ⊨ axioms ↔ (letI := (inclusion Binary).reduct K;
                   K ⊨ Theory.field) ∧
      K ⊨ ordAx ∧ K ⊨ squareAx ∧ ∀ d, Odd d → K ⊨ rootAx d := by
  let := (inclusion Binary).reduct K
  let := (inclusion Binary).isExpansionOn_reduct K
  rw [← (inclusion Binary).onTheory_model (M := K) Theory.field]
  simp only [axioms, Theory.model_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun p hp => h p (.inl hp), h _ (.inr (.inl rfl)), h _ (.inr (.inr (.inl rfl))),
      fun d hd => h _ (.inr (.inr (.inr ⟨d,hd,rfl⟩)))⟩
  · rintro ⟨hf,ho,hs,hr⟩ p (hp | rfl | rfl | ⟨d,hd,rfl⟩)
    · exact hf p hp
    · exact ho
    · exact hs
    · exact hr d hd

private theorem fromField (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] :
    letI := model (K := K) orderRel
    K ⊨ axioms := by
  let := model (K := K) orderRel
  apply (axTruth K).mpr
  refine ⟨?_, (ordTruth K).mpr ?_, (sqTruth K).mpr ?_, fun d hd =>
    (rootTruth K d).mpr (rootsOfClosed K d hd)⟩
  · have he : (inclusion Binary).reduct K = pureModel K := by
      apply Structure.ext
      · rfl
      · funext n a; cases a
    exact he.symm ▸ fieldModel K
  · intro a b c
    exact ⟨⟨⟨⟨⟨lt_irrefl a, fun h g => lt_trans h g⟩, or_assoc.mpr (lt_trichotomy a b)⟩,
      fun h => add_lt_add_left h c⟩, zero_lt_one⟩, fun h g => mul_pos h g⟩
  · exact fun _ h => IsRealClosed.nonneg_iff_isSquare.mp (not_lt.mp h)

private theorem models : characterizes.{u} axioms := by
  intro K _ s
  constructor
  · intro h
    obtain ⟨hf,ho,hs,hr⟩ := (axTruth K).mp h
    let := (inclusion Binary).reduct K
    let : K ⊨ Theory.field := hf
    let := FirstOrder.Field.fieldOfModelField K
    let r : LT K := ⟨fun a b => s.RelMap Binary.symbol ![a,b]⟩
    have he : s = model (K := K) orderRel := by
      apply Structure.ext
      · funext n f
        cases f <;> apply funext <;>
          simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi] <;> intros <;> rfl
      · funext n a
        cases a
        apply funext
        simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
        intros
        rfl
    rw [he] at ho hs hr
    obtain ⟨o,strict,eq⟩ := makeOrder K ((ordTruth K).mp ho)
    refine ⟨inferInstance, o, strict, ?_, ?_⟩
    · apply closedOfRoots K
      · rw [eq]
        exact (sqTruth K).mp hs
      · exact fun d hd => (rootTruth K d).mp (hr d hd)
    · rw [eq]
      exact he
  · rintro ⟨f,o,strict,rc,rfl⟩
    exact fromField K

/-- The same first-order theory characterizes the ordered real closed fields and admits uniform elimination. -/
theorem realQE : realQE_type.{u} := by
  refine ⟨axioms, models, models, ?_⟩
  intro n p
  obtain ⟨a,ha⟩ := forward.{0} p
  obtain ⟨g,_,hg⟩ := JointGeometry.GEO13_C01_05.uniformElimination.{0,0}
  obtain ⟨hq,hu⟩ := hg a
  obtain ⟨b,hb,eb⟩ := backward.{0} _ hq
  refine ⟨b,hb,?_⟩
  have aux (K : Type) [Nonempty K] [s : expanded.Structure K] (h : K ⊨ axioms) (x : Fin n → K) :
      p.Realize x ↔ b.Realize x := by
    obtain ⟨f,o,sr,rc,rfl⟩ := (models.{0} K).mp h
    exact (ha K x).symm.trans ((hu (Int.castRingHom K) x).symm.trans (eb K x).symm)
  intro M x y
  rw [BoundedFormula.realize_iff, Subsingleton.elim y default]
  exact aux M M.is_model x

end
end JointFoundations.FND03.RealQE
