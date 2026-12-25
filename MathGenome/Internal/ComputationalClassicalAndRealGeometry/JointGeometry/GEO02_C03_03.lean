import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_03_Saturation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_03
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.IdealOperations

open MvPolynomial VariableBlocks Specs.IdealOperations Specs.GEO02.Division
open scoped BigOperators MonomialOrder Pointwise

universe u

noncomputable def intersectionIdeal : Specs.IdealOperations.intersectionIdealType :=
  intersectionIdealValue

private noncomputable def evaluateLast {K : Type u} [Field K] {n : ℕ}
    (b : P K n) : P K (n + 1) →ₐ[K] P K n :=
  aeval (Fin.snoc X b)

@[simp] private theorem evaluateLast_X {K : Type u} [Field K] {n : ℕ} (b : P K n) :
    evaluateLast b (X (Fin.last n)) = b := by
  simp [evaluateLast]

@[simp] private theorem evaluateLast_inclusion {K : Type u} [Field K] {n : ℕ} (b f : P K n) :
    evaluateLast b (inclusion K n 1 f) = f := by
  change aeval (Fin.snoc X b) (rename (Fin.castAdd 1) f) = f
  rw [aeval_rename]
  have he : (Fin.snoc X b ∘ Fin.castAdd 1 : Fin n → P K n) = X := by
    funext i
    exact Fin.snoc_castSucc _ _ _
  rw [he, aeval_X_left_apply]

theorem intersection : Specs.IdealOperations.intersectionType.{u} := by
  intro K _ n I J
  let ι := inclusion K n 1
  let x : P K (n + 1) := X (Fin.last n)
  apply le_antisymm
  · intro f hf
    change ι f ∈ intersectionIdealValue I J
    have hI : x * ι f ∈ intersectionIdealValue I J :=
      Ideal.mem_sup_left (Ideal.subset_span ⟨⟨f, hf.1⟩, rfl⟩)
    have hJ : (1 - x) * ι f ∈ intersectionIdealValue I J :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨⟨f, hf.2⟩, rfl⟩)
    convert (intersectionIdealValue I J).add_mem hI hJ using 1
    ring
  · intro f hf
    change ι f ∈ intersectionIdealValue I J at hf
    have hI : intersectionIdealValue I J ≤ Ideal.comap (evaluateLast (1 : P K n)).toRingHom I := by
      refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨g, rfl⟩
        change evaluateLast (1 : P K n) (x * ι g) ∈ I
        simp [x, ι, g.property]
      · rintro _ ⟨g, rfl⟩
        change evaluateLast (1 : P K n) ((1 - x) * ι g) ∈ I
        simp [x, ι]
    have hJ : intersectionIdealValue I J ≤ Ideal.comap (evaluateLast (0 : P K n)).toRingHom J := by
      refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨g, rfl⟩
        change evaluateLast (0 : P K n) (x * ι g) ∈ J
        simp [x, ι]
      · rintro _ ⟨g, rfl⟩
        change evaluateLast (0 : P K n) ((1 - x) * ι g) ∈ J
        simp [x, ι, g.property]
    exact ⟨by simpa [ι] using (show evaluateLast 1 (ι f) ∈ I from hI hf),
      by simpa [ι] using (show evaluateLast 0 (ι f) ∈ J from hJ hf)⟩

theorem quotientGenerators : Specs.IdealOperations.quotientGeneratorsType.{u} := by
  intro K _ n I t Q ht hQ
  change spanList (Q.map (fun q => q * t)) = _ at hQ
  have hmul : spanList Q * Ideal.span {t} = spanList (Q.map (fun q => q * t)) := by
    unfold spanList
    rw [Ideal.span_mul_span]
    congr 1
    ext a
    simp [List.mem_map]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro q hq
    apply Submodule.mem_colon_singleton.mpr
    change q * t ∈ I
    have hh : q * t ∈ spanList (Q.map (fun q => q * t)) :=
      Ideal.subset_span (List.mem_map_of_mem (f := fun q => q * t) hq)
    exact (hQ ▸ hh).1
  · intro a ha
    have hat : a * t ∈ I := Submodule.mem_colon_singleton.mp ha
    have hh : a * t ∈ spanList Q * Ideal.span {t} := by
      rw [hmul, hQ]
      exact ⟨hat, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
    obtain ⟨b, hb, he⟩ := Ideal.mem_mul_span_singleton.mp hh
    rwa [mul_right_cancel₀ ht he] at hb

theorem quotientZero : Specs.IdealOperations.quotientZeroType.{u} :=
  fun _ => Submodule.colon_singleton_zero

theorem memSaturation : Specs.Saturation.memContractionIffType.{u} :=
  Saturation.memContractionIff

theorem memRadical : Specs.Saturation.memRadicalIffType.{u} :=
  Saturation.memRadicalIff


open private ofKey from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_01

private def firstLess : (n : ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
      decide (a 0 < b 0) || (decide (a 0 = b 0) && firstLess n (a ∘ Fin.succ) (b ∘ Fin.succ))

private theorem firstLess_exact (n : ℕ) (a b : Fin n → ℕ) :
    firstLess n a b = true ↔ ∃ i, (∀ j < i, a j = b j) ∧ a i < b i := by
  induction n with
  | zero => simp [firstLess]
  | succ n ih =>
    rw [firstLess, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, ih, Fin.exists_fin_succ]
    simp only [Function.comp_apply, Fin.forall_fin_succ, Fin.not_lt_zero, false_implies,
      forall_const, true_and, Fin.succ_pos, Fin.succ_lt_succ_iff]
    aesop

private theorem firstLess_computable {A : Type*} [Primcodable A] (n : ℕ)
    (a b : Fin n → A → ℕ) (ha : ∀ i, Computable (a i)) (hb : ∀ i, Computable (b i)) :
    Computable (fun x => firstLess n (fun i => a i x) (fun i => b i x)) := by
  induction n with
  | zero => exact Computable.const false
  | succ n ih =>
    exact Primrec.or.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (ha 0) (hb 0))
      (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp (ha 0) (hb 0))
        (ih (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i => ha i.succ) (fun i => hb i.succ)))

private noncomputable def reverseKey {n : ℕ} (a : Fin n →₀ ℕ) :=
  (MonomialOrder.lex (σ := Fin n)).toSyn (Finsupp.domCongr Fin.revPerm a)

private noncomputable def eliminationOrder (n : ℕ) : MonomialOrder (Fin n) :=
  ofKey reverseKey
    ((MonomialOrder.lex (σ := Fin n)).toSyn.injective.comp
      (Finsupp.domCongr Fin.revPerm).injective)
    (fun _ _ h => MonomialOrder.lex.toSyn_monotone (fun i => by
      simpa [Finsupp.equivMapDomain_apply] using h i.rev))
    (fun a b c h => by
      simpa only [reverseKey, map_add, add_lt_add_iff_right] using h)

private theorem reverseKey_lt {n : ℕ} (a b : Fin n →₀ ℕ) :
    (eliminationOrder n).toSyn a < (eliminationOrder n).toSyn b ↔
      ∃ i : Fin n, (∀ j : Fin n, j < i → a j.rev = b j.rev) ∧ a i.rev < b i.rev := by
  change reverseKey a < reverseKey b ↔ _
  rw [reverseKey, reverseKey, JointGeometry.MonomialOrders.lex_lt_iff]
  simp [Specs.MonomialOrders.lexLess, Finsupp.equivMapDomain_apply]

private theorem added_last (n : ℕ) (j : Fin 1) : addedIndex n 1 j = Fin.last n := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

private theorem eliminationBlock (n : ℕ) (a : Fin n →₀ ℕ) (b : Fin (n + 1) →₀ ℕ)
    (hb : ∃ j : Fin 1, 0 < b (addedIndex n 1 j)) :
    extendExponent 1 a ≺[eliminationOrder (n + 1)] b := by
  obtain ⟨j, hj⟩ := hb
  rw [added_last] at hj
  apply (reverseKey_lt _ _).mpr
  refine ⟨0, by simp, ?_⟩
  simpa only [Fin.rev_zero, ← added_last n (0 : Fin 1), extendExponent_added] using hj

@[macro_inline] private def comparisonOf {n : ℕ} (m : MonomialOrder (Fin n)) (less : Exponent n → Exponent n → Bool)
    (hc : Computable₂ less)
    (he : ∀ a b, less a b = true ↔ m.toSyn (Exponent.toFinsupp a) < m.toSyn (Exponent.toFinsupp b)) :
    Comparison m where
  less := less
  computable := hc
  irrefl a := Bool.eq_false_iff.mpr (fun h => lt_irrefl _ ((he a a).mp h))
  trans hab hbc := (he _ _).mpr (lt_trans ((he _ _).mp hab) ((he _ _).mp hbc))
  total := by
    intro a b hab
    have hne : m.toSyn (Exponent.toFinsupp a) ≠ m.toSyn (Exponent.toFinsupp b) :=
      fun h => hab (Exponent.toFinsupp.injective (m.toSyn.injective h))
    exact (lt_or_gt_of_ne hne).imp (he a b).mpr (he b a).mpr
  exact_lt := he

/-- Compare exponents from the last variable to the first. -/
def largeComparison (n : ℕ) : Comparison (eliminationOrder n) :=
  comparisonOf _ (fun a b => firstLess n (fun i => a i.rev) (fun i => b i.rev))
    ((firstLess_computable n _ _
      (fun i => Computable.fin_app.comp Computable.fst (Computable.const i.rev))
      (fun i => Computable.fin_app.comp Computable.snd (Computable.const i.rev))).to₂)
    (fun a b => (firstLess_exact n _ _).trans (reverseKey_lt (Exponent.toFinsupp a) (Exponent.toFinsupp b)).symm)

private noncomputable def smallOrder (n : ℕ) : MonomialOrder (Fin n) :=
  restrictedOrder (m := n) (r := 1) (eliminationOrder (n + 1))

private def pad {n : ℕ} (a : Exponent n) : Exponent (n + 1) :=
  Fin.snoc (α := fun _ => ℕ) a 0

private theorem extend_snoc {n : ℕ} (a : Exponent n) :
    Exponent.toFinsupp (pad a) = extendExponent 1 (Exponent.toFinsupp a) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change pad a (Fin.last n) = _
    rw [pad, Fin.snoc_last, ← added_last n (0 : Fin 1), extendExponent_added]
  · change pad a j.castSucc = extendExponent 1 (Exponent.toFinsupp a) (retainedIndex n 1 j)
    rw [pad, Fin.snoc_castSucc, extendExponent_retained]
    rfl

/-- Compare retained exponents by padding with a zero for the last variable. -/
def smallComparison (n : ℕ) : Comparison (smallOrder n) :=
  comparisonOf _ (fun a b => firstLess (n + 1) (fun i => pad a i.rev) (fun i => pad b i.rev))
    (by
      have hs (i : Fin (n + 1)) : Computable (fun (a : Exponent n) => pad a i) := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [pad] using (Computable.const (0 : ℕ) : Computable (fun _ : Exponent n => (0 : ℕ)))
        · simpa [pad] using (Computable.fin_app.comp Computable.id (Computable.const j) :
            Computable (fun a : Exponent n => a j))
      exact (firstLess_computable (n + 1) _ _
        (fun i => (hs i.rev).comp Computable.fst)
        (fun i => (hs i.rev).comp Computable.snd)).to₂)
    (fun a b => by
      change (largeComparison (n + 1)).less (pad a) (pad b) = true ↔ _
      rw [(largeComparison (n + 1)).exact_lt, extend_snoc, extend_snoc]
      simp only [lt_iff_not_ge]
      exact not_congr (restrictedOrder_isRestriction (eliminationOrder (n + 1)) _ _).symm)

section Stored

open Groebner.CodedDivision

variable {K : Type u} [Field K] (E : EffectiveField K)
variable {m l : ℕ} {small : MonomialOrder (Fin m)} {large : MonomialOrder (Fin l)}
variable (c : Comparison small) (d : Comparison large)

private def recode (r : Exponent m → Exponent l) (f : Stored E c.toStorageOrder) :
    Stored E d.toStorageOrder :=
  sum E d (f.val.pmap
    (fun e h => single E d (r e.1) ⟨e.2, h⟩)
    (fun e he => (f.property.2 e he).1))

private theorem denote_recode (r : Exponent m → Exponent l) (f : Stored E c.toStorageOrder) :
    denote (recode E c d r f) =
      (f.val.map fun e => monomial (Exponent.toFinsupp (r e.1)) (E.toScalarCoding.value e.2)).sum := by
  rw [recode, denote_sum, List.map_pmap]
  congr 1
  rw [← List.pmap_eq_map (fun e he => (f.property.2 e he).1)]
  apply List.pmap_congr_left
  intro e he h₁ h₂
  simp

private def oneCode : {a // E.toScalarCoding.Valid a} :=
  ⟨E.oneCode, ⟨1, E.one_correct⟩⟩

@[simp] private theorem oneCode_value : E.toScalarCoding.value (oneCode E).val = 1 := by
  simp [oneCode, ScalarCoding.value, E.one_correct]

private def one : Stored E c.toStorageOrder := single E c 0 (oneCode E)

@[simp] private theorem denote_one : denote (one E c) = 1 := by
  have h : Exponent.toFinsupp (0 : Exponent m) = 0 := by ext i; rfl
  simp [one, h, monomial_zero']

end Stored

section Contraction

open private support_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_02

open Groebner Groebner.CodedDivision

variable {K : Type u} [Field K] (E : EffectiveField K) {n : ℕ}
variable {small : MonomialOrder (Fin n)} {large : MonomialOrder (Fin (n + 1))}
variable (c : Comparison small) (d : Comparison large)
local notation "S" => Stored E c.toStorageOrder
local notation "T" => Stored E d.toStorageOrder

private def lift (f : S) : T := recode E c d pad f

private def lower (f : T) : S := recode E d c (fun e i => e i.castSucc) f

private def retained (f : T) : Bool := f.val.all fun e => decide (e.1 (Fin.last n) = 0)

private theorem retained_exact (f : T) :
    retained E d f = true ↔ denote f ∈ Set.range (inclusion K n 1) := by
  rw [retained, List.all_eq_true, memRangeInclusion]
  constructor
  · intro h a ha j
    obtain ⟨e, he, rfl⟩ := (support_iff E d _ _).mp ha
    rw [added_last]
    exact decide_eq_true_eq.mp (h e he)
  · intro h e he
    have ha := (support_iff E d f _).mpr ⟨e, he, rfl⟩
    apply decide_eq_true
    have hh := h _ ha (0 : Fin 1)
    rw [added_last] at hh
    exact hh

@[simp] private theorem denote_lift (f : S) :
    denote (lift E c d f) = inclusion K n 1 (denote f) := by
  rw [lift, denote_recode]
  change _ = rename (Fin.castAdd 1) (List.sum _)
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  simp [rename_monomial, extend_snoc, extendExponent, Specs.VariableBlocks.extendExponentValue,
    Finsupp.embDomain_eq_mapDomain]

private theorem inclusion_lower (f : T) (hf : retained E d f = true) :
    inclusion K n 1 (denote (lower E c d f)) = denote f := by
  rw [lower, denote_recode, map_list_sum, List.map_map]
  change _ = List.sum _
  congr 1
  apply List.map_congr_left
  intro e he
  have hz : e.1 (Fin.last n) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hf e he)
  have hpad : pad (fun i => e.1 i.castSucc) = e.1 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [pad, hz]
    · simp [pad]
  change rename (Fin.castAdd 1) (monomial _ _) = monomial _ _
  rw [rename_monomial]
  apply congrArg (fun a => monomial a (E.toScalarCoding.value e.2))
  calc
    _ = extendExponent 1 (Exponent.toFinsupp (fun i => e.1 i.castSucc)) :=
      (Finsupp.embDomain_eq_mapDomain (Fin.castAddEmb 1) _).symm
    _ = _ := by rw [← extend_snoc, hpad]

private def contractList (F : List T) : List S :=
  ((Groebner.buchberger E d F).val.entries.filter (retained E d)).map (lower E c d)

private theorem contractList_correct
    (hres : Specs.BlockBridge.IsRestriction small large)
    (hblock : ∀ a b, (∃ j : Fin 1, 0 < b (addedIndex n 1 j)) → extendExponent 1 a ≺[large] b)
    (F : List T) :
    spanList ((contractList E c d F).map denote) = contraction (spanList (F.map denote)) := by
  let out := Groebner.buchberger E d F
  let I := spanList (F.map denote)
  have hfg : I.FG := Submodule.fg_span (List.finite_toSet _)
  have hgb : isGroebnerBasis large I (out.val.entries.map denote) := out.property.2.2.2
  obtain ⟨H, hH, hGB⟩ := groebnerBasisContraction small large hres hblock I _ hfg hgb
  have hsame (p : P K n) : p ∈ (contractList E c d F).map denote ↔ p ∈ H := by
    rw [hH]
    simp only [contractList, List.map_map, List.mem_map, List.mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨f, ⟨hf, hr⟩, rfl⟩
      exact ⟨f, hf, (inclusion_lower E c d f hr).symm⟩
    · rintro ⟨f, hf, hp⟩
      have hr := (retained_exact E d f).mpr ⟨p, hp.symm⟩
      exact ⟨f, ⟨hf, hr⟩, inclusionInjective K n 1 ((inclusion_lower E c d f hr).trans hp)⟩
  unfold spanList
  rw [show {p | p ∈ (contractList E c d F).map denote} = {p | p ∈ H} from Set.ext hsame]
  exact span_eq_of_isGroebnerBasis small _ _ hGB


private def lastX : T :=
  single E d (fun i => if i = Fin.last n then 1 else 0) (oneCode E)

@[simp] private theorem denote_lastX : denote (lastX E d) = X (Fin.last n) := by
  have h : Exponent.toFinsupp (fun i : Fin (n + 1) => if i = Fin.last n then 1 else 0) =
      Finsupp.single (Fin.last n) 1 := by
    ext i
    change (if i = Fin.last n then 1 else 0) = _
    simp [Finsupp.single_apply, eq_comm]
  simp [lastX, h, X]

private def intersectionInput (F G : List S) : List T :=
  F.map (fun f => mul E d (lastX E d) (lift E c d f)) ++
    G.map (fun g => mul E d (sub E d (one E d) (lastX E d)) (lift E c d g))

private theorem weightedSpan (x : P K (n + 1)) (F : List (P K n)) :
    spanList (F.map fun f => x * inclusion K n 1 f) =
      Ideal.span (Set.range fun f : spanList F => x * inclusion K n 1 f) := by
  let ι := (inclusion K n 1).toRingHom
  have hl (A : Set (P K n)) :
      Ideal.span ((fun f => x * ι f) '' A) = Ideal.span {x} * Ideal.map ι (Ideal.span A) := by
    rw [Ideal.map_span, Ideal.span_mul_span, Set.singleton_mul, Set.image_image]
  have hF : {p | p ∈ F.map (fun f => x * inclusion K n 1 f)} =
      (fun f => x * ι f) '' {p | p ∈ F} := by
    ext p
    simp [List.mem_map, ι]
  have hI : Set.range (fun f : spanList F => x * inclusion K n 1 f) =
      (fun f => x * ι f) '' (spanList F : Set (P K n)) := by
    ext p
    simp [ι]
  change Ideal.span {p | p ∈ F.map (fun f => x * inclusion K n 1 f)} = _
  rw [hF, hI, hl, hl, Ideal.span_eq]
  rfl

private theorem spanList_append {l : ℕ} (F G : List (P K l)) :
    spanList (F ++ G) = spanList F ⊔ spanList G := by
  unfold spanList
  rw [← Ideal.span_union]
  congr 1
  ext p
  simp

private theorem intersectionInput_correct (F G : List S) :
    spanList ((intersectionInput E c d F G).map denote) =
      intersectionIdealValue (spanList (F.map denote)) (spanList (G.map denote)) := by
  have he : (intersectionInput E c d F G).map denote =
      ((F.map denote).map fun f => X (Fin.last n) * inclusion K n 1 f) ++
      ((G.map denote).map fun g => (1 - X (Fin.last n)) * inclusion K n 1 g) := by
    simp [intersectionInput, List.map_map, Function.comp_def]
  rw [he, spanList_append, weightedSpan, weightedSpan]
  rfl

private def inverseInput (F : List S) (t : S) : List T :=
  sub E d (mul E d (lastX E d) (lift E c d t)) (one E d) :: F.map (lift E c d)

@[simp] private theorem inverseInput_length (F : List S) (t : S) :
    (inverseInput E c d F t).length = F.length + 1 := by simp [inverseInput]

private theorem inverseInput_denote (F : List S) (t : S) :
    (inverseInput E c d F t).map denote = inverseGenerators (F.map denote) (denote t) := by
  simp [inverseInput, inverseGenerators, List.map_map, Function.comp_def, inclusion]

private theorem inverseInput_correct (F : List S) (t : S) :
    spanList ((inverseInput E c d F t).map denote) =
      Saturation.adjoinInverseIdeal (spanList (F.map denote)) (denote t) := by
  rw [inverseInput_denote]
  change spanList (_ :: _) = Ideal.map (inclusion K n 1).toRingHom _ ⊔ Ideal.span {_}
  rw [← List.singleton_append, spanList_append, sup_comm]
  congr 1
  · unfold spanList
    rw [Ideal.map_span]
    congr 1
    ext x
    simp [List.mem_map, inclusion]
  · simp [spanList]

private def intersect (F G : List S) : List S :=
  contractList E c d (intersectionInput E c d F G)

private def saturate (F : List S) (t : S) : List S :=
  contractList E c d (inverseInput E c d F t)

variable (hres : Specs.BlockBridge.IsRestriction small large)
variable (hblock : ∀ a b, (∃ j : Fin 1, 0 < b (addedIndex n 1 j)) → extendExponent 1 a ≺[large] b)

include hres hblock in
private theorem intersect_correct (F G : List S) :
    spanList ((intersect E c d F G).map denote) = spanList (F.map denote) ⊓ spanList (G.map denote) := by
  rw [intersect, contractList_correct E c d hres hblock, intersectionInput_correct]
  exact (intersection (spanList (F.map denote)) (spanList (G.map denote))).symm

include hres hblock in
private theorem saturate_correct (F : List S) (t : S) (a : P K n) :
    a ∈ spanList ((saturate E c d F t).map denote) ↔
      ∃ e : ℕ, (denote t) ^ e * a ∈ spanList (F.map denote) := by
  rw [saturate, contractList_correct E c d hres hblock, inverseInput_correct]
  exact Saturation.memContractionIff _ _ _

private def singletonQuotient (t f : S) (ht : denote t ≠ 0) : S :=
  (divide E c [t] f (by simpa using ht)).2.1 0

private theorem singletonQuotient_correct (t f : S) (ht : denote t ≠ 0)
    (hf : denote f ∈ Ideal.span {denote t}) :
    denote (singletonQuotient E c t f ht) * denote t = denote f := by
  have hnonzero : ∀ g ∈ [t], denote g ≠ 0 := by simpa using ht
  have hc := divide_correct E c [t] f hnonzero
  unfold singletonQuotient
  generalize divide E c [t] f hnonzero = out at hc ⊢
  rcases out with ⟨states, q, r⟩
  have ho := (output_check E c [t] f q r).mp hc.2
  have he : denote f = denote (q 0) * denote t + denote r := by
    have he := ho.1
    simp only [List.map_cons, List.map_nil, List.get_eq_getElem, List.getElem_singleton,
      Fin.cast_eq_self] at he
    change denote f = (∑ i : Fin 1, denote (q i) * denote t) + denote r at he
    simpa [Fin.sum_univ_one] using he
  have hr : denote r ∈ Ideal.span {denote t} := by
    rw [show denote r = denote f - denote (q 0) * denote t by rw [he]; ring]
    exact Ideal.sub_mem _ hf (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
  have hz : denote r = 0 := by
    by_contra hn
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hr
    have hnx : x ≠ 0 := by
      rintro rfl
      exact hn (by simpa using hx.symm)
    have hd : small.degree (denote t) ≤ small.degree (denote r) := by
      rw [← hx, small.degree_mul hnx ht]
      exact le_add_of_nonneg_left (by positivity)
    exact ho.2.1 _ (small.degree_mem_support hn) ⟨0, by simp⟩ (by simpa using hd)
  simpa [hz] using he.symm

private def idealQuotient (F : List S) (t : S) : List S :=
  if h : eqb E c t (zero E c) = true then [one E c]
  else (intersect E c d F [t]).map (fun f =>
    singletonQuotient E c t f (fun hz => h (by simp [hz])))

include hres hblock in
private theorem idealQuotient_correct (F : List S) (t : S) :
    spanList ((idealQuotient E c d F t).map denote) = (spanList (F.map denote)).colon {denote t} := by
  by_cases ht : denote t = 0
  · have h : eqb E c t (zero E c) = true := by simp [ht]
    simp [idealQuotient, h, ht, Submodule.colon_singleton_zero, spanList]
  · have h : ¬ eqb E c t (zero E c) = true := by simpa using ht
    simp only [idealQuotient, dite_eq_right h]
    let H := intersect E c d F [t]
    have hH : spanList (H.map denote) = spanList (F.map denote) ⊓ Ideal.span {denote t} := by
      simpa [H, spanList] using intersect_correct E c d hres hblock F [t]
    apply quotientGenerators _ _ _ ht
    have he :
        ((List.map (fun f => singletonQuotient E c t f ht) H).map denote).map
          (fun q => q * denote t) = H.map denote := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro f hf
      apply singletonQuotient_correct
      have hm : denote f ∈ spanList (H.map denote) :=
        Ideal.subset_span (List.mem_map_of_mem (f := denote) hf)
      exact (hH ▸ hm).2
    change spanList _ = _
    rw [he, hH]


/-- A monic Gröbner basis contains the unit polynomial exactly when its ideal
contains the unit. The corresponding queue row gives the certificate. -/
private def unitCertificate (F : List T) : Option (Fin F.length → T) :=
  let G := (Groebner.buchberger E d F).val
  let i := (List.finRange G.entries.length).find?
    (fun i => eqb E d (G.entries.get i) (one E d))
  i.map G.inputCoeffs

private theorem unitCertificate_correct (F : List T) :
    (unitCertificate E d F ≠ none ↔ (1 : P K (n + 1)) ∈ spanList (F.map denote)) ∧
    ∀ q, unitCertificate E d F = some q →
      (1 : P K (n + 1)) = ∑ i : Fin F.length, denote (q i) * denote (F.get i) := by
  let out := Groebner.buchberger E d F
  let G := out.val.entries
  let I := spanList (F.map denote)
  let σ := out.val.denote (F := F)
  let isUnitEntry := fun i : Fin G.length => eqb E d (G.get i) (one E d)
  have hmatch (i : Fin G.length) : isUnitEntry i = true ↔ denote (G.get i) = 1 := by simp [isUnitEntry]
  have hgb : isGroebnerBasis large I (G.map denote) := out.property.2.2.2
  have hin (i : Fin G.length) : denote (G.get i) ∈ I :=
    (hgb.1 _ (List.mem_map_of_mem (G.get_mem i))).2
  have hvalid := out.property.2.2.1.1
  have hmonic (i : Fin G.length) : large.leadingCoeff (denote (G.get i)) = 1 := by
    have hm := (hvalid (i.cast (List.length_map _).symm)).1
    change large.leadingCoeff ((G.map denote).get (i.cast (List.length_map _).symm)) = 1 at hm
    simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] using hm
  have hunit : (∃ i : Fin G.length, denote (G.get i) = 1) ↔ (1 : P K (n + 1)) ∈ I := by
    constructor
    · rintro ⟨i, hi⟩
      exact hi ▸ hin i
    · intro hi
      have hm : monomial 0 (1 : K) ∈ leadingMonomialIdeal large (G.map denote) := by
        have hlead : leadingMonomialIdeal large (G.map denote) = initialIdeal large I := hgb.2
        rw [hlead]
        exact Ideal.subset_span ⟨1, hi, one_ne_zero, by simp [Specs.JointGeometry.Groebner.leadingMonomialValue]⟩
      obtain ⟨j, hj⟩ := (Groebner.monomial_mem_leadingMonomialIdeal_iff large (G.map denote) 0).mp hm
      let i : Fin G.length := j.cast (List.length_map _)
      have hdeg : large.degree (denote (G.get i)) = 0 := by
        have hz := le_antisymm hj (show 0 ≤ _ from zero_le)
        simpa only [i, List.get_eq_getElem, List.getElem_map, Fin.val_cast] using hz
      exact ⟨i, by rw [large.eq_C_of_degree_eq_zero hdeg, hmonic i, map_one]⟩
  change (((List.finRange G.length).find? isUnitEntry).map out.val.inputCoeffs ≠ none ↔
      (1 : P K (n + 1)) ∈ I) ∧ _
  refine ⟨?_, ?_⟩
  · refine (not_congr Option.map_eq_none_iff).trans ?_
    refine Option.isSome_iff_ne_none.symm.trans ?_
    rw [List.find?_isSome, ← hunit]
    simp [hmatch, List.mem_finRange]
  · intro q hq
    change ((List.finRange G.length).find? isUnitEntry).map out.val.inputCoeffs = some q at hq
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hq
    have he := (hvalid (i.cast (List.length_map _).symm)).2
    change (G.map denote).get (i.cast (List.length_map _).symm) =
      ∑ j : Fin (F.map (denote (E := E))).length, σ.inputCoeffs _ j * (F.map denote).get j at he
    have h1 := hmatch i |>.mp (List.find?_some hi)
    rw [show (G.map denote).get (i.cast (List.length_map _).symm) = 1 by
      simpa [List.get_eq_getElem] using h1] at he
    refine he.trans (Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun j => ?_)
    simp [σ, Specs.JointGeometry.Groebner.StoredPairQueue.denote, List.get_eq_getElem]

private def radicalQuery (F : List S) (h : S) : Option (Fin (F.length + 1) → T) :=
  (unitCertificate E d (inverseInput E c d F h)).map fun q i =>
    q (i.cast (inverseInput_length E c d F h).symm)

private theorem radicalQuery_correct (F : List S) (h : S) :
    (radicalQuery E c d F h ≠ none ↔ denote h ∈ (spanList (F.map denote)).radical) ∧
    ∀ q, radicalQuery E c d F h = some q →
      (1 : P K (n + 1)) = ∑ i : Fin (F.length + 1),
        denote (q i) * (inverseGenerators (F.map denote) (denote h)).get
          (i.cast (by simp [inverseGenerators])) := by
  let A := inverseInput E c d F h
  have hu := unitCertificate_correct E d A
  refine ⟨?_, ?_⟩
  · change ((unitCertificate E d A).map _ ≠ none) ↔ _
    refine (not_congr Option.map_eq_none_iff).trans (hu.1.trans ?_)
    rw [inverseInput_correct]
    exact (Saturation.memRadicalIff _ _).symm
  · intro q hq
    obtain ⟨row, hrow, rfl⟩ := Option.map_eq_some_iff.mp hq
    refine (hu.2 row hrow).trans
      (Fintype.sum_equiv (finCongr (inverseInput_length E c d F h)) _ _ fun i => ?_)
    have hi :
        (inverseGenerators (F.map denote) (denote h)).get ((finCongr (inverseInput_length E c d F h) i).cast
          (by simp [inverseGenerators])) = denote (A.get i) := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_of_eq (inverseInput_denote E c d F h).symm]
      simp [A]
    rw [hi]
    rfl

include hres hblock in
/-- Finite ideal operations using the supplied certified comparisons. -/
def algorithms : Algorithms E c d where
  intersection := intersect E c d
  saturation := saturate E c d
  quotient := idealQuotient E c d
  radical := radicalQuery E c d
  intersection_correct := intersect_correct E c d hres hblock
  saturation_correct := saturate_correct E c d hres hblock
  quotient_correct := idealQuotient_correct E c d hres hblock
  radical_correct := radicalQuery_correct E c d

end Contraction

theorem effectiveOperations : Specs.IdealOperations.effectiveOperationsType.{u} := by
  intro K _ n E
  exact ⟨smallOrder n, eliminationOrder (n + 1), smallComparison n, largeComparison (n + 1),
    ⟨algorithms E _ _ (restrictedOrder_isRestriction _) (eliminationBlock n)⟩⟩

end JointGeometry.IdealOperations
