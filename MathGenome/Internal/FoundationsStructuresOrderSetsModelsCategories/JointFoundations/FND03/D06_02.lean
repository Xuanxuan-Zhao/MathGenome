import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ACVF
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Padic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Laurent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Prolong
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND03.Valued.ACVF
open ValuedSyntax
variable {K L : Type} [Field K] [Field L] (A : ValuationSubring K) (B : ValuationSubring L)

lemma charMap (f : K →+* L) : ringChar K = ringChar L := by
  apply Nat.dvd_antisymm
  · rw [← ringChar.spec, ← map_eq_zero_iff f f.injective, map_natCast, ringChar.spec]
  · rw [← ringChar.spec, ← map_natCast f, map_eq_zero_iff f f.injective, ringChar.spec]

lemma reducedZero (n : ℕ) :
    (n : Residue A) = 0 ↔ A.valuation n < 1 := by
  rw [← map_natCast (IsLocalRing.residue A), IsLocalRing.residue_eq_zero_iff,
    A.valuation_lt_one_iff]
  change A.valuation (A.subtype n) < 1 ↔ _
  rw [map_natCast]

lemma compatiblePair : Compatible (pair A) := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with h | h
  · right
    refine ⟨_,h,.inr (Prod.ext rfl (CharP.ringChar_of_prime_eq_zero h ?_))⟩
    rw [reducedZero, CharP.cast_eq_zero K (ringChar K), map_zero]
    exact zero_lt_one
  rcases CharP.char_is_prime_or_zero (Residue A) (ringChar (Residue A)) with g | g
  · exact .inr ⟨_,g,.inl (Prod.ext h rfl)⟩
  exact .inl (Prod.ext h g)

lemma ratIntegral [CharZero K] (q : ℚ) :
    (q : K) ∈ A ↔ ¬ ringChar (Residue A) ∣ q.den := by
  rw [← ringChar.spec]
  constructor
  · intro h hd
    let x : A := ⟨q,h⟩
    have he : x * q.den = (q.num : A) := by
      apply A.subtype_injective
      rw [map_mul,map_intCast,map_natCast]
      change (q : K) * _ = _
      exact_mod_cast Rat.mul_den_eq_num q
    have e := congrArg (IsLocalRing.residue A) he
    rw [map_mul,map_natCast,hd,mul_zero,map_intCast] at e
    have hn := Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff _ (ringChar (Residue A)) _).mp e.symm)
    exact CharP.ringChar_ne_one (Nat.dvd_one.mp (q.reduced.gcd_eq_one ▸
      Nat.dvd_gcd hn ((ringChar.spec _ _).mp hd) : ringChar (Residue A) ∣ 1))
  · intro hd
    rw [reducedZero, not_lt] at hd
    rw [Rat.cast_def, ← divides_iff_div_mem (Nat.cast_ne_zero.mpr q.den_ne_zero)]
    exact le_trans ((A.valuation_le_one_iff _).mpr (by rw [← map_intCast A.subtype]; exact (q.num : A).property)) hd

lemma zmodIntegral (p : ℕ) [Fact p.Prime] [CharP K p] (x : ZMod p) :
    ZMod.castHom (dvd_refl p) K x ∈ A := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← map_natCast A.subtype]
  exact (x.val : A).property

lemma ratEmbedding [CharZero K] [CharZero L]
    (h : ringChar (Residue A) = ringChar (Residue B)) :
    IsValuedEmbedding (A.comap (Rat.castHom K)) B (Rat.castHom L) := by
  apply extends_iff_comap.mpr
  ext q
  change (q : L) ∈ B ↔ (q : K) ∈ A
  rw [ratIntegral,ratIntegral,h]

lemma trivialComparison {F : Type} [Field F] (f : F →+* K) (h : ∀ x, f x ∈ A)
    (x y : F) : Divides A (f x) (f y) ↔ x ≠ 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · simp [hx,zero_divides_iff,map_eq_zero_iff f f.injective]
  rw [divides_iff_div_mem ((map_ne_zero_iff f f.injective).mpr hx), ← map_div₀]
  exact iff_of_true (h _) (.inl hx)

theorem primeFields : Laws.primeFields := by
  intro K _ A
  refine ⟨compatiblePair A, ?_, ?_, fun p _ _ => trivialComparison A _ (zmodIntegral A p)⟩
  · intro _ h
    apply trivialComparison A (Rat.castHom K)
    intro q
    change (q : K) ∈ A
    rw [ratIntegral,h,zero_dvd_iff]
    exact q.den_ne_zero
  intro _ p hp h x y
  let B := PAdic.integers p
  have hc : ringChar (Residue B) = p :=
    (charMap (PAdic.reduction p).toRingHom).trans (ringChar.eq _ p)
  have e := (show IsValuedEmbedding (A.comap (Rat.castHom K)) A (Rat.castHom K)
    from extends_iff_comap.mpr rfl) x y
  have d := e.symm.trans (ratEmbedding A B (h.trans hc.symm) x y)
  change Divides A x y ↔ Divides B (x : ℚ_[p]) (y : ℚ_[p]) at d
  rw [d]
  by_cases hy : y = 0
  · simp [hy, Divides]
  by_cases hx : x = 0
  · simp [hx,hy,zero_divides_iff]
  have hx' : (x : ℚ_[p]) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : ℚ_[p]) ≠ 0 := by exact_mod_cast hy
  rw [divides_iff_div_mem hx', or_iff_right hy, and_iff_right hx]
  change ‖(y : ℚ_[p]) / x‖ ≤ 1 ↔ _
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv,
    Padic.valuation_mul hy' (inv_ne_zero hx'), Padic.valuation_inv,
    ← sub_eq_add_neg, sub_nonneg, Padic.valuation_ratCast, Padic.valuation_ratCast]

lemma witnessOfOrder (e : Gamma A ≃+o ℤ) : Witness A (pair A) := by
  obtain ⟨B,h⟩ := exists_extension A (algebraMap K (AlgebraicClosure K))
  obtain ⟨x,hx⟩ := finiteValue_surjective A (e.symm (-1))
  refine ⟨B,h,⟨algebraMap K _ (x : K), ?_⟩,
    Prod.ext (charMap (algebraMap K _)).symm (charMap (residueMap h)).symm⟩
  rw [← IsValuedEmbedding.mem_iff h,mem_iff_value_nonneg,value_unit,hx,← WithTop.coe_zero,
    WithTop.coe_le_coe]
  intro hle
  have bad := (OrderIsoClass.map_le_map_iff e).mpr hle
  rw [map_zero, e.apply_symm_apply] at bad
  omega

lemma laurentWitness (k : Type) [Field k] :
    Witness (Laurent.ringOfIntegers k) (ringChar k,ringChar k) := by
  obtain ⟨e,_⟩ := Laurent.orders k
  obtain ⟨r,_⟩ := Laurent.constants k
  have h := witnessOfOrder _ e
  unfold pair at h
  rw [← charMap (HahnSeries.C : k →+* LaurentSeries k), charMap r.toRingHom] at h
  exact h

theorem examples : Laws.examples := by
  constructor
  · simpa only [ringChar.eq_zero] using laurentWitness ℚ
  intro p hp
  constructor
  · obtain ⟨e,_⟩ := (PAdic.values p).2.2
    have h := witnessOfOrder _ e
    unfold pair at h
    rw [ringChar.eq_zero, charMap (PAdic.reduction p).toRingHom, ringChar.eq (ZMod p) p] at h
    exact h
  · simpa only [ringChar.eq (ZMod p) p] using laurentWitness (ZMod p)

open Interpret.Atoms
def numeral : ℕ → divLanguage.Term Empty
  | 0 => Z
  | n+1 => add (numeral n) O

lemma numeral_eval (n : ℕ) :
    letI := divStructure A
    (numeral n).realize (default : Empty → K) = (n : K) := by
  let := divStructure A
  induction n with
  | zero => rw [Nat.cast_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, ← ih]
    rfl

lemma fieldTest (n : ℕ) :
    letI := divStructure A
    K ⊨ (numeral n).equal Z ↔ ringChar K ∣ n := by
  let := divStructure A
  rw [Sentence.Realize, Formula.realize_equal, numeral_eval A, ← ringChar.spec]
  rfl

lemma residueTest (n : ℕ) :
    letI := divStructure A
    K ⊨ (dv (numeral n) O).not ↔ ringChar (Residue A) ∣ n := by
  let := divStructure A
  rw [Sentence.Realize, Formula.realize_not, dv, Formula.realize_rel₂, ← ringChar.spec, reducedZero]
  change (¬ A.valuation 1 ≤ A.valuation ((numeral n).realize (default : Empty → K))) ↔ _
  rw [numeral_eval A,map_one,not_le]

lemma separate :
    letI := divStructure A
    letI := divStructure B
    ElementarilyEquivalent divLanguage K L → pair A = pair B := by
  let := divStructure A
  let := divStructure B
  intro h
  have eq (a b : ℕ) (e : ∀ n, a ∣ n ↔ b ∣ n) : a = b :=
    Nat.dvd_antisymm ((e b).mpr dvd_rfl) ((e a).mp dvd_rfl)
  exact Prod.ext
    (eq _ _ fun n => (fieldTest A n).symm.trans
      ((elementarilyEquivalent_iff.mp h _).trans (fieldTest B n)))
    (eq _ _ fun n => (residueTest A n).symm.trans
      ((elementarilyEquivalent_iff.mp h _).trans (residueTest B n)))

lemma commonBase (h : pair A = pair B) :
    ∃ (F : Type) (_ : Field F) (V : ValuationSubring F) (i : F →+* K) (j : F →+* L),
      IsValuedEmbedding V A i ∧ IsValuedEmbedding V B j := by
  have hc : ringChar K = ringChar L := congrArg Prod.fst h
  rcases CharP.exists' K with hz | ⟨p,hp,cp⟩
  · let : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp (hc.symm.trans ringChar.eq_zero)
    exact ⟨ℚ,inferInstance,A.comap (Rat.castHom K),Rat.castHom K,Rat.castHom L,
      extends_iff_comap.mpr rfl,ratEmbedding A B (congrArg Prod.snd h)⟩
  let : CharP L p := ringChar.of_eq (hc.symm.trans (ringChar.eq K p))
  let i := ZMod.castHom (dvd_refl p) K
  let j := ZMod.castHom (dvd_refl p) L
  refine ⟨ZMod p,inferInstance,A.comap i,i,j,extends_iff_comap.mpr rfl,extends_iff_comap.mpr ?_⟩
  ext x
  exact iff_of_true (zmodIntegral B p x) (zmodIntegral A p x)

lemma equivalent {T : divLanguage.Theory} (qe : EliminatesQuantifiers T)
    (h : pair A = pair B) :
    letI := divStructure A
    letI := divStructure B
    K ⊨ T → L ⊨ T → ElementarilyEquivalent divLanguage K L := by
  let := divStructure A
  let := divStructure B
  intro hk hl
  obtain ⟨F,_,V,i,j,hi,hj⟩ := commonBase A B h
  let := divStructure V
  apply elementarilyEquivalent_iff.mpr
  intro φ
  obtain ⟨q,hq,e⟩ := qe 0 (Formula.relabel (Empty.elim : Empty → Fin 0) φ)
  let x := (default : Fin 0 → F)
  have ek : K ⊨ φ ↔ q.Realize (i ∘ x) := by
    rw [← e.realize_iff,Formula.realize_relabel,Sentence.Realize]
    exact iff_of_eq (congrArg (fun v : Empty → K => Formula.Realize φ v) (Subsingleton.elim _ _))
  have el : L ⊨ φ ↔ q.Realize (j ∘ x) := by
    rw [← e.realize_iff,Formula.realize_relabel,Sentence.Realize]
    exact iff_of_eq (congrArg (fun v : Empty → L => Formula.Realize φ v) (Subsingleton.elim _ _))
  exact ek.trans ((preserve V A i hi q hq x).trans ((preserve V B j hj q hq x).symm.trans el.symm))

lemma occurs (c : ℕ × ℕ) (h : Compatible c) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (V : ValuationSubring F),
      (∃ x, x ∉ V) ∧ pair V = c := by
  have lift {E : Type} [Field E] {A : ValuationSubring E} (w : Witness A c) :
      ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (V : ValuationSubring F),
        (∃ x, x ∉ V) ∧ pair V = c := by
    obtain ⟨V,_,hv⟩ := w
    exact ⟨AlgebraicClosure E,inferInstance,inferInstance,V,hv⟩
  rcases h with rfl | ⟨p,hp,hp'⟩
  · exact lift examples.1
  let : Fact p.Prime := ⟨hp⟩
  rcases hp' with rfl | rfl
  · exact lift (examples.2 p).1
  · exact lift (examples.2 p).2

theorem classification : Laws.classification := by
  obtain ⟨T,qe,models⟩ := acvfQE
  have base (F : Type) [Field F] [IsAlgClosed F] (V : ValuationSubring F)
      (hv : ∃ x, x ∉ V) : letI := divStructure V; F ⊨ T := by
    let := divStructure V
    exact (models F).mpr ⟨inferInstance,V,rfl,inferInstance,hv⟩
  have spec (S : divLanguage.Theory) (hs : S.IsComplete)
      (F : Type) [Field F] [IsAlgClosed F] (V : ValuationSubring F)
      (hv : ∃ x, x ∉ V) :
      letI := divStructure V
      F ⊨ S → Specifies S (pair V) := by
    let := divStructure V
    intro hf E _ _ W hw
    let := divStructure W
    constructor
    · intro he
      exact separate W V (hs.models_elementarily_equivalent E F)
    · intro he
      have d := equivalent W V qe he (base E W hw) (base F V hv)
      rw [Theory.model_iff_subset_completeTheory, show divLanguage.completeTheory E =
        divLanguage.completeTheory F from d]
      exact Theory.model_iff_subset_completeTheory.mp hf
  refine ⟨T,qe,models,?_,?_,?_⟩
  · intro F E _ _ _ _ V W hv hw
    exact ⟨separate V W,fun h => equivalent V W qe h (base F V hv) (base E W hw)⟩
  · intro c hc
    obtain ⟨F,_,_,V,hv,rfl⟩ := occurs c hc
    let := divStructure V
    have h := completeTheory.isComplete divLanguage F
    exact ⟨divLanguage.completeTheory F,Theory.model_iff_subset_completeTheory.mp (base F V hv),
      h,spec _ h F V hv (Theory.model_iff_subset_completeTheory.mpr (Set.Subset.refl _))⟩
  · intro S sub hs
    obtain ⟨M⟩ := hs.1
    have hm : M ⊨ S := inferInstance
    obtain ⟨f,V,e,ac,hv⟩ := (models M).mp (hm.mono sub)
    rw [e] at hm
    refine ⟨pair V,⟨compatiblePair V,spec S hs M V hv hm⟩,?_⟩
    intro c hc
    exact ((hc.2 M V hv).mp hm).symm

end JointFoundations.FND03.Valued.ACVF
