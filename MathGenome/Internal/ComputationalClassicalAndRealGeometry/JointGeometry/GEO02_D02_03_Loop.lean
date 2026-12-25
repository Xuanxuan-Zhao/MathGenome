import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_Loop
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Adjunction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Presentation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_01
import Mathlib.RingTheory.Localization.LocalizationLocalization

namespace JointGeometry.Normalization

open _root_.Specs.GEO02.D02_03.Loop
open _root_.Specs.GEO02.D02_03.Adjunction
open MvPolynomial IsLocalization

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v w

section Algebra

variable {A : Type v} {K : Type w} [CommRing A] [IsDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]

private theorem finiteIntermediate [IsNoetherianRing A] [Module.Finite A (integralClosure A K)]
    (B : Subalgebra A K) (hB : B ≤ integralClosure A K) : Module.Finite A B := by
  let f := Subalgebra.inclusion hB
  letI : IsNoetherian A B := isNoetherian_of_injective f.toLinearMap (Subalgebra.inclusion_injective hB)
  infer_instance

private theorem awayBijective (a : A) (ha : a ≠ 0)
    (hn : IsIntegrallyClosed (Localization.Away a))
    (B : Subalgebra A K) (hB : B ≤ integralClosure A K) :
    Function.Bijective (IsLocalization.Away.map (Localization.Away a)
      (Localization.Away (algebraMap A B a)) (algebraMap A B) a) := by
  have hal : Function.Injective (algebraMap A B) := fun x y h =>
    IsFractionRing.injective A K (congrArg Subtype.val h)
  refine ⟨(IsLocalization.Away.map_injective_iff (Localization.Away (algebraMap A B a)) (algebraMap A B) a).mpr (fun x hx => ⟨0, by
    have : x = 0 := hal (hx.trans (map_zero _).symm)
    simp [this]⟩), (IsLocalization.Away.map_surjective_iff (Localization.Away a) (Localization.Away (algebraMap A B a)) (algebraMap A B) a).mpr ?_⟩
  have hm : Submonoid.powers a ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ ha)
  letI : Algebra (Localization.Away a) K :=
    localizationAlgebraOfSubmonoidLe (Localization.Away a) K _ _ hm
  letI : IsScalarTower A (Localization.Away a) K :=
    localization_isScalarTower_of_submonoid_le (Localization.Away a) K _ _ hm
  letI : IsFractionRing (Localization.Away a) K :=
    IsFractionRing.isFractionRing_of_isLocalization _ _ _ hm
  intro x
  have hx : IsIntegral A (x : K) := hB x.property
  obtain ⟨s, hs⟩ := (isIntegrallyClosed_iff K).mp hn (hx.tower_top (A := Localization.Away a))
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a s
  refine ⟨b, n, Subtype.ext ?_⟩
  change algebraMap A K b = algebraMap A K a ^ n * (x : K)
  simpa only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hs, mul_comm] using
    (congrArg (algebraMap (Localization.Away a) K) hb).symm

theorem intermediateInvariant :
    _root_.Specs.GEO02.D02_03.Loop.intermediateInvariant (A := A) (K := K) := by
  intro _ _ a ha hn B hB
  exact ⟨finiteIntermediate B hB, awayBijective a ha hn B hB⟩

theorem radicalTest : _root_.Specs.GEO02.D02_03.Loop.radicalTest (A := A) (K := K) := by
  intro a ha hn B hB p hpPrime hp
  apply hpPrime.radical_le_iff.mpr
  rw [Ideal.span_singleton_le_iff_mem]
  by_contra hb
  let b := algebraMap A B a
  have hb0 : b ≠ 0 := fun h => ha (IsFractionRing.injective A K
    ((show algebraMap A K a = 0 from congrArg Subtype.val h).trans (map_zero _).symm))
  let S := Localization.Away b
  letI : IsDomain S := IsLocalization.Away.isDomain (S := S) hb0
  let e : Localization.Away a ≃+* S := RingEquiv.ofBijective _
    (awayBijective a ha hn B hB)
  letI : IsIntegrallyClosed (Localization.Away a) := hn
  letI : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv e
  have hle : Submonoid.powers b ≤ p.primeCompl := by
    rintro _ ⟨n, rfl⟩
    exact (p.primeCompl).pow_mem hb n
  let T := Localization.AtPrime p
  letI : Algebra S T := localizationAlgebraOfSubmonoidLe S T _ _ hle
  letI : IsScalarTower B S T := localization_isScalarTower_of_submonoid_le S T _ _ hle
  letI : IsLocalization (p.primeCompl.map (algebraMap B S)) T :=
    IsLocalization.isLocalization_of_submonoid_le S T _ _ hle
  exact hp (isIntegrallyClosed_of_isLocalization T (p.primeCompl.map (algebraMap B S)) (by
    rintro _ ⟨y, hy, rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    exact fun h => hy ((IsLocalization.injective S
      (powers_le_nonZeroDivisors_of_noZeroDivisors hb0)) (h.trans (map_zero _).symm)
        ▸ p.zero_mem)))

private theorem fractionIntermediate (B : Subalgebra A K) : IsFractionRing B K where
  map_units z := isUnit_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp z.2)
    (Subtype.ext h))
  surj z := by
    obtain ⟨x, y, hy, hz⟩ := IsFractionRing.div_surjective A z
    have hy0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
    refine ⟨⟨algebraMap A B x, ⟨algebraMap A B y, ?_⟩⟩, ?_⟩
    · exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hy0
        (IsFractionRing.injective A K
          ((show algebraMap A K y = 0 from congrArg Subtype.val h).trans (map_zero _).symm)))
    · change z * algebraMap A K y = algebraMap A K x
      exact ((div_eq_iff (fun h => hy0 (IsFractionRing.injective A K (h.trans (map_zero _).symm)))).mp hz).symm
  exists_of_eq h := ⟨1, by simpa using Subtype.ext h⟩

private theorem closureIntermediate (B : Subalgebra A K) (hB : B ≤ integralClosure A K) :
    (integralClosure B K).restrictScalars A = integralClosure A K := by
  letI : Algebra.IsIntegral A B := ⟨fun x =>
    (isIntegral_algebraMap_iff (R := A) (A := B) (B := K)).mp
      (hB x.property)⟩
  ext x
  exact ⟨fun h => isIntegral_trans x h, fun h : IsIntegral A x => h.tower_top (A := B)⟩

private theorem finiteClosureIntermediate (B : Subalgebra A K)
    (hB : B ≤ integralClosure A K) [Module.Finite A (integralClosure A K)] :
    Module.Finite B (integralClosure B K) := by
  letI : Module.Finite A (integralClosure B K) := by
    have eq := closureIntermediate B hB
    change Module.Finite A ((integralClosure B K).restrictScalars A)
    rw [eq]
    infer_instance
  exact Module.Finite.of_restrictScalars_finite A B _

end Algebra


section Loop

variable {k : Type u} {A : Type v} {K : Type w} [Field k] [CommRing A] [Algebra k A]
  [IsDomain A] [Field K] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
  [IsFractionRing A K]
variable (E : EffectiveField k) (P : BasePresentation E.toScalarCoding A)

private noncomputable def overBase (Q : EmbeddedPresentation)
    (hQ : Q.Intermediate K P) : Subalgebra A K where
  toSubsemiring := (Q.image K P).toSubsemiring
  algebraMap_mem' := hQ.2.1

private theorem overBase_le (Q : EmbeddedPresentation) (hQ : Q.Intermediate K P) :
    overBase E P Q hQ ≤ integralClosure A K := hQ.2.2

private noncomputable def submodule (Q : EmbeddedPresentation)
    (hQ : Q.Intermediate K P) : Submodule A (integralClosure A K) :=
  (overBase E P Q hQ).toSubmodule.comap (integralClosure A K).val.toLinearMap

private theorem submodule_strict {Q R : EmbeddedPresentation}
    (hQ : Q.Intermediate K P) (hR : R.Intermediate K P) (hlt : Q.image K P < R.image K P) :
    submodule E P Q hQ < submodule E P R hR := by
  refine lt_of_le_not_ge (fun x hx => hlt.le hx) (fun h => hlt.not_ge ?_)
  intro x hx
  exact h (show (⟨x, hR.2.2 x hx⟩ : integralClosure A K) ∈ submodule E P R hR from hx)

private theorem adjoin_colon (B : Subalgebra k K) (b : B) (J : Ideal B)
    (qs : List B) (hq : Ideal.span {q | q ∈ qs} = (Ideal.span {b} * J).colon (J : Set B))
    (he : (JointGeometry.Multipliers.multipliers K J : Set K) =
      JointGeometry.Multipliers.colonFractions K J b) :
    (↑(B ⊔ Algebra.adjoin k {x | ∃ q ∈ qs, (q : K) / (b : K) = x}) : Set K) =
      (JointGeometry.Multipliers.multipliers K J : Set K) := by
  let M := JointGeometry.Multipliers.multipliers K J
  let D := B ⊔ Algebra.adjoin k {x | ∃ q ∈ qs, (q : K) / (b : K) = x}
  refine Set.Subset.antisymm ?_ ?_
  · change D ≤ M.restrictScalars k
    apply sup_le
    · intro x hx
      exact JointGeometry.Multipliers.rangeSubsetMultipliers K J ⟨⟨x, hx⟩, rfl⟩
    · apply Algebra.adjoin_le
      rintro _ ⟨q, hq', rfl⟩
      exact he.symm.subset ⟨q, hq ▸ Ideal.subset_span hq', rfl⟩
  · intro x hx
    obtain ⟨q, hq', rfl⟩ := he.subset hx
    change q ∈ (Ideal.span {b} * J).colon (J : Set B) at hq'
    rw [← hq] at hq'
    clear hx
    induction hq' using Submodule.span_induction with
    | mem y hy => exact (show _ ≤ D from le_sup_right) (Algebra.subset_adjoin ⟨y, hy, rfl⟩)
    | zero => simp
    | add y z _ _ hy hz =>
      change ((y : K) + (z : K)) / (b : K) ∈ D
      rw [add_div]
      exact D.add_mem hy hz
    | smul r y _ hy =>
      change ((r : K) * (y : K)) / (b : K) ∈ D
      rw [mul_div_assoc]
      exact D.mul_mem ((show B ≤ D from le_sup_left) r.property) hy

private theorem colon_eq_iff (B : Subalgebra k K) (b : B) (hb : b ≠ 0) (J : Ideal B)
    (he : (JointGeometry.Multipliers.multipliers K J : Set K) =
      JointGeometry.Multipliers.colonFractions K J b) :
    (Ideal.span {b} * J).colon (J : Set B) = Ideal.span {b} ↔
      (JointGeometry.Multipliers.multipliers K J : Set K) = (B : Set K) := by
  have hbK : (b : K) ≠ 0 := fun h => hb (Subtype.ext h)
  have hbase : (B : Set K) ⊆ JointGeometry.Multipliers.multipliers K J :=
    fun x hx => JointGeometry.Multipliers.rangeSubsetMultipliers K J ⟨⟨x, hx⟩, rfl⟩
  constructor
  · intro h
    refine Set.Subset.antisymm (fun x hx => ?_) hbase
    obtain ⟨q, hq, rfl⟩ := he.subset hx
    change q ∈ (Ideal.span {b} * J).colon (J : Set B) at hq
    rw [h, Ideal.mem_span_singleton] at hq
    obtain ⟨y, rfl⟩ := hq
    simp [hbK]
  · intro h
    apply le_antisymm
    · intro q hq
      have hx : (q : K) / (b : K) ∈ B := h.subset (he.symm.subset ⟨q, hq, rfl⟩)
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
      change (q : K) = (b : K) * ((q : K) / (b : K))
      rw [mul_comm, div_mul_cancel₀ _ hbK]
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply Submodule.mem_colon.mpr
      intro y hy
      exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy

set_option backward.isDefEq.respectTransparency false in
private theorem adjunction_retains (Q : EmbeddedPresentation) (a : PolynomialCode)
    (qs : List PolynomialCode) (hQ : Q.Valid K P)
    (ha : a.Valid E.toScalarCoding Q.presentation.1)
    (hqs : ∀ q ∈ qs, q.Valid E.toScalarCoding Q.presentation.1)
    (hn : Q.eval K P (a.denote E.toScalarCoding Q.presentation.1) ≠ 0)
    (f : MvPolynomial (Fin Q.presentation.1) k) :
    let R := (adjunctionProcedure E P Q a qs hQ ha hqs hn).val
    R.eval K P (rename (Fin.castAdd qs.length) f) = Q.eval K P f := by
  change AlgHom.comp ((adjunctionProcedure E P Q a qs hQ ha hqs hn).val.eval K P)
    (rename (Fin.castAdd qs.length)) f = _
  apply DFunLike.congr_fun
  ext i
  rw [AlgHom.comp_apply]
  erw [rename_X]
  simp only [EmbeddedPresentation.eval, aeval_X]
  change ((Q.2 ++ _)[i.val]?.map (FractionCode.denote K P)).getD 0 =
    (Q.2[i.val]?.map (FractionCode.denote K P)).getD 0
  rw [List.getElem?_append_left (by simp [hQ.2.1])]

open private pack unpack valid_unpack denote_unpack denote_pack extendCode denote_extendCode
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Adjunction

private structure LoopState (p : PolynomialCode) where
  code : EmbeddedPresentation
  intermediate : code.Intermediate K P
  test : PolynomialCode
  testValid : test.Valid E.toScalarCoding code.presentation.1
  testValue : code.eval K P (test.denote E.toScalarCoding code.presentation.1) =
    algebraMap A K (P.evalCode p)
  trace : Relation.ReflTransGen (advances (K := K) P (P.evalCode p)) (P.initialCode E) code


open private denote_term from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Presentation

private theorem initial_eval :
    (P.initialCode E).eval K P = (IsScalarTower.toAlgHom k A K).comp P.eval := by
  let one : PolynomialCode := [(List.ofFn (fun _ : Fin P.code.1 => 0), E.oneCode)]
  let num (i : Fin P.code.1) : PolynomialCode :=
    [(List.ofFn (fun j : Fin P.code.1 => if j = i then 1 else 0), E.oneCode)]
  have hOneValue : E.toScalarCoding.value E.oneCode = 1 := by
    simp [ScalarCoding.value, E.one_correct]
  have hOne : P.evalCode one = 1 := by
    unfold BasePresentation.evalCode one
    rw [denote_term, hOneValue]
    have hz : Exponent.toFinsupp (0 : Exponent P.code.1) = 0 := by ext i; rfl
    change P.eval (monomial (Exponent.toFinsupp (0 : Exponent P.code.1)) 1) = 1
    rw [hz, ← C_apply, map_one, map_one]
  have hNum (i : Fin P.code.1) : P.evalCode (num i) = P.eval (X i) := by
    unfold BasePresentation.evalCode num
    rw [denote_term, hOneValue]
    have he : Exponent.toFinsupp (fun j : Fin P.code.1 => if j = i then 1 else 0) =
        Finsupp.single i 1 := by
      ext j
      change (if j = i then 1 else 0) = Finsupp.single i 1 j
      simp [Finsupp.single_apply, eq_comm]
    rw [he]
    rfl
  ext i
  change Fin P.code.1 at i
  change aeval (fun j : Fin P.code.1 => ((List.ofFn
    (fun l => (num l, one)))[j.val]?.map (FractionCode.denote K P)).getD 0) (X i) = _
  rw [aeval_X, List.getElem?_eq_getElem (by simp)]
  simp [FractionCode.denote, hOne, hNum]
  rfl

private def initialState (p : PolynomialCode) (hp : p.Valid E.toScalarCoding P.code.1) :
    LoopState (K := K) E P p := by
  have h := JointGeometry.GEO02.Normalization.initialPresents (K := K) E P
  refine ⟨P.initialCode E, ⟨h.1, ?_, ?_⟩, p, hp, ?_, .refl⟩
  · intro x
    rw [h.2]
    exact ⟨x, rfl⟩
  · intro z hz
    rw [h.2] at hz
    obtain ⟨x, rfl⟩ := hz
    exact isIntegral_algebraMap
  · rw [initial_eval E P]
    rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem stepCorrect [IsNoetherianRing A] [Module.Finite A (integralClosure A K)]
    {p : PolynomialCode} (s : LoopState (K := K) E P p)
    (ha : P.evalCode p ≠ 0) (hn : IsIntegrallyClosed (Localization.Away (P.evalCode p)))
    (gs : List PolynomialCode) (hRad : s.code.RadicalGenerators K P (P.evalCode p) gs)
    (out : List PolynomialCode × Bool) (hout : quotientCorrect (K := K) E P s.code s.test gs out) :
    (out.2 = true → outputCorrect (K := K) E P (P.evalCode p) s.code) ∧
      (out.2 ≠ true → ∀ R, adjunctionCorrect (K := K) E P s.code s.test out.1 R →
        advances (K := K) P (P.evalCode p) s.code R) := by
  let Q := s.code
  let B₀ := Q.image K P
  let B := overBase E P Q s.intermediate
  have hB := overBase_le E P Q s.intermediate
  letI : IsFractionRing B K := fractionIntermediate B
  letI : Module.Finite A B := finiteIntermediate B hB
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : Module.Finite B (integralClosure B K) := finiteClosureIntermediate B hB
  let b : B₀ := Q.evalCode K P s.test
  have hbK : (b : K) ≠ 0 := fun h => ha (IsFractionRing.injective A K
    (s.testValue.symm.trans (h.trans (map_zero _).symm)))
  have hb : b ≠ 0 := fun h => hbK (congrArg Subtype.val h)
  have hab (h : algebraMap A K (P.evalCode p) ∈ B₀) :
      (⟨algebraMap A K (P.evalCode p), h⟩ : B₀) = b := Subtype.ext s.testValue.symm
  let J : Ideal B₀ := (Ideal.span {b}).radical
  have htest (I : Ideal B) [I.IsPrime] :
      ¬ IsIntegrallyClosed (Localization.AtPrime I) → J ≤ I := by
    have he : (algebraMap A B (P.evalCode p)) = b := Subtype.ext s.testValue.symm
    change ¬ IsIntegrallyClosed (Localization.AtPrime I) → (Ideal.span ({b} : Set B)).radical ≤ I
    rw [← he]
    exact radicalTest (A := A) (K := K) (P.evalCode p) ha hn B hB I
  have hmem : b ∈ J := Ideal.le_radical (Ideal.subset_span (by simp))
  have criterion := @JointGeometry.normalizerCriterion
  unfold JointGeometry.Specs.NormalizerCriterionStatement at criterion
  have hnrm := criterion (A := B) K J ⟨b, hmem⟩ hb (Ideal.radical_isRadical _) htest
  have hbase := hnrm.2.1
  have hcolon := hnrm.2.2.1
  have hint := hnrm.2.2.2.1
  have hstop := hnrm.2.2.2.2
  have hrange : Set.range (algebraMap B K) = (B₀ : Set K) := Subtype.range_val
  rw [hrange] at hbase hstop
  have hgs : Ideal.span {y | y ∈ gs.map (Q.evalCode K P)} = J := by
    obtain ⟨hh, he⟩ := hRad.2
    change _ = (Ideal.span {b}).radical
    rw [← hab hh]
    simpa only [List.mem_map] using he
  change (∀ q ∈ out.1, q.Valid E.toScalarCoding Q.presentation.1) ∧
    Ideal.span {q | q ∈ out.1.map (Q.evalCode K P)} =
      (Ideal.span {b} * Ideal.span {y | y ∈ gs.map (Q.evalCode K P)}).colon
        (↑(Ideal.span {y | y ∈ gs.map (Q.evalCode K P)}) : Set B₀) ∧
    (out.2 = true ↔
      (Ideal.span {b} * Ideal.span {y | y ∈ gs.map (Q.evalCode K P)}).colon
        (↑(Ideal.span {y | y ∈ gs.map (Q.evalCode K P)}) : Set B₀) = Ideal.span {b}) at hout
  rw [hgs] at hout
  constructor
  · intro h
    have hq := hout.2.2.mp h
    have hnormal := hstop.mp ((colon_eq_iff B₀ b hb J hcolon).mp hq)
    refine ⟨s.intermediate, s.trace, Set.Subset.antisymm s.intermediate.2.2 ?_,
      ⟨s.intermediate.2.1 _, by simpa only [hab] using hq⟩⟩
    intro x hx
    have hxB : IsIntegral B x := (show IsIntegral A x from hx).tower_top (A := B)
    obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff K).mp hnormal hxB
    exact y.property
  · intro h R hNext
    have hnq : (Ideal.span {b} * J).colon (J : Set B₀) ≠ Ideal.span {b} := fun hh =>
      h (hout.2.2.mpr hh)
    have hmul : (R.image K P : Set K) =
        (JointGeometry.Multipliers.multipliers K J : Set K) := by
      have hset :
          {x : K | ∃ q ∈ out.1, Q.eval K P (q.denote E.toScalarCoding Q.presentation.1) /
            Q.eval K P (s.test.denote E.toScalarCoding Q.presentation.1) = x} =
          {x : K | ∃ q ∈ out.1.map (Q.evalCode K P), (q : K) / (b : K) = x} := by
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨q, hq, hx⟩
          exact ⟨_, ⟨q, hq, rfl⟩, hx⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
          exact ⟨q, hq, hx⟩
      rw [hNext.2.2, hset]
      exact adjoin_colon B₀ b J (out.1.map (Q.evalCode K P)) hout.2.1 hcolon
    have hle : B₀ ≤ R.image K P := fun _ hx => hmul.symm.subset (hbase hx)
    have hlt : B₀ < R.image K P := lt_of_le_not_ge hle fun hge =>
      hnq ((colon_eq_iff B₀ b hb J hcolon).mpr (hmul.symm.trans (Set.Subset.antisymm hge hle)))
    have hi : R.Intermediate K P := by
      refine ⟨hNext.2.1, fun x => hle (s.intermediate.2.1 x), ?_⟩
      intro x hx
      have hxB := hint (hmul.subset hx)
      have hcl := closureIntermediate B hB
      change x ∈ integralClosure A K
      rw [← hcl]
      exact hxB
    exact ⟨s.intermediate, hi, s.intermediate.2.1 _, by
        simpa only [hab] using And.intro hnq (And.intro hlt (hmul.trans hcolon))⟩

set_option backward.isDefEq.respectTransparency false in
private def loopStep [IsNoetherianRing A] [Module.Finite A (integralClosure A K)]
    {p : PolynomialCode} (s : LoopState (K := K) E P p)
    (ha : P.evalCode p ≠ 0) (hn : IsIntegrallyClosed (Localization.Away (P.evalCode p)))
    (rad : RadicalAlgorithm K P (P.evalCode p)) :
    {Q : EmbeddedPresentation // outputCorrect (K := K) E P (P.evalCode p) Q} ⊕
      {t : LoopState (K := K) E P p // s.code.image K P < t.code.image K P} := by
  let Q := s.code
  let gs := rad.run Q ⟨s.intermediate, ha⟩
  let out := quotientProcedure E P Q s.test gs.val s.intermediate.1 s.testValid gs.property.1
  have hcorrect := stepCorrect E P s ha hn gs.val gs.property out.val out.property
  if h : out.val.2 = true then
    exact .inl ⟨Q, hcorrect.1 h⟩
  else
    have hbK : Q.eval K P (s.test.denote E.toScalarCoding Q.presentation.1) ≠ 0 := by
      change s.code.eval K P _ ≠ 0
      rw [s.testValue]
      exact fun hz => ha (IsFractionRing.injective A K (hz.trans (map_zero _).symm))
    let next := adjunctionProcedure E P Q s.test out.val.1 s.intermediate.1 s.testValid
      out.property.1 hbK
    let R := next.val
    have hstep := hcorrect.2 h R next.property
    have hi := hstep.2.1
    have hlt := hstep.2.2.choose_spec.2.1
    have hd : R.presentation.1 = Q.presentation.1 + out.val.1.length := next.property.1
    let test := unpack E (extendCode E out.val.1.length (pack E s.test s.testValid))
    have ht : test.Valid E.toScalarCoding R.presentation.1 := hd.symm ▸ valid_unpack E _
    have hv : R.eval K P (test.denote E.toScalarCoding R.presentation.1) =
        algebraMap A K (P.evalCode p) := by
      change R.eval K P (test.denote E.toScalarCoding (Q.presentation.1 + out.val.1.length)) = _
      rw [denote_unpack, denote_extendCode, denote_pack, adjunction_retains]
      exact s.testValue
    exact .inr ⟨⟨R, hi, test, ht, hv, s.trace.tail hstep⟩, hlt⟩

private noncomputable instance stateWellFounded [IsNoetherianRing A]
    [Module.Finite A (integralClosure A K)] (p : PolynomialCode) :
    WellFoundedRelation (LoopState (K := K) E P p) where
  rel t s := submodule E P s.code s.intermediate < submodule E P t.code t.intermediate
  wf := InvImage.wf (fun (s : LoopState (K := K) E P p) =>
    submodule E P s.code s.intermediate)
    (wellFounded_gt : WellFounded ((· > ·) : Submodule A (integralClosure A K) → _ → Prop))

private def runLoop [IsNoetherianRing A] [Module.Finite A (integralClosure A K)]
    {p : PolynomialCode} (ha : P.evalCode p ≠ 0)
    (hn : IsIntegrallyClosed (Localization.Away (P.evalCode p)))
    (rad : RadicalAlgorithm K P (P.evalCode p)) (s : LoopState (K := K) E P p) :
    {Q : EmbeddedPresentation // outputCorrect (K := K) E P (P.evalCode p) Q} :=
  match loopStep E P s ha hn rad with
  | .inl result => result
  | .inr next => runLoop ha hn rad next.val
termination_by s
decreasing_by exact submodule_strict E P s.intermediate next.val.intermediate next.property

/-- Execute ideal quotients and saturated adjunctions until the colon is principal. -/
def normalize : normalizationProcedure (k := k) (A := A) (K := K) := by
  intro _ _ _ _ E P p hp ha hn rad
  letI : IsNoetherianRing A :=
    isNoetherianRing_of_surjective _ _ P.eval.toRingHom P.surjective
  exact runLoop E P ha hn rad (initialState E P p hp)

end Loop

end JointGeometry.Normalization
