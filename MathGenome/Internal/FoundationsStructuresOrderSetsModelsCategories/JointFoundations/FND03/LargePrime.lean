import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LargePrime
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PasSides
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Padic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Laurent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DiscreteHensel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FineUltra
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLos

namespace JointFoundations.FND03
namespace LargePrime
open Sorted ValuedSyntax Interpret Interpret.Side RingTranslation
open JointFoundations.FND03.Valued hiding denefPas signature divStructure divLanguage
open FirstOrder FirstOrder.Language Filter Topology
local notation "DP" => signature true

private abbrev truth (M : Sorted.Model.{0,0,0} DP) (p : Sorted.Sentence DP) :=
  Holds M p (fun j => j.elim)

private lemma present {I : Type} (U : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)]
    (A : ∀ i, ValuationSubring (F i)) (c : ∀ i, Angular (A i))
    (hens : ∀ i, Henselian (A i))
    (large : ∀ m n : ℕ, m ≠ n → ∀ᶠ i in U.toFilter, (m : Residue (A i)) ≠ n) :
    ∃ (K : Type) (_ : Field K) (B : ValuationSubring K) (b : Angular B),
      CharZero (Residue B) ∧ CharZero K ∧ Henselian B ∧
      ∀ p : Sorted.Sentence DP, truth (denefPas B b) p ↔
        ∀ᶠ i in U.toFilter, truth (denefPas (A i) (c i)) p := by
  let M := fun i => denefPas (A i) (c i)
  let P := reducedProduct U.toFilter M
  have los (p : Sorted.Sentence DP) :
      truth P p ↔ ∀ᶠ i in U.toFilter, truth (M i) p := by
    have h := holds_ultraproduct U M p (fun _ j => j.elim)
    refine Iff.trans ?_ h
    exact iff_of_eq (congrArg (Holds P p) (funext fun j => j.elim))
  obtain ⟨S,hS⟩ := Interpret.sortedTheory.{0} true
  have hm : Models P S := by
    intro p hp
    apply (los p).mpr
    exact Eventually.of_forall fun i => (hS (M i)).mpr
      ⟨F i,inferInstance,A i,fun _ => c i,fun _ x => x,
        ⟨fun _ => Function.injective_id,fun _ _ => rfl,fun _ _ => Iff.rfl⟩,
        fun _ => Function.surjective_id⟩ p hp
  obtain ⟨K,inst,B,d,f,hf,sf⟩ := (hS P).mp hm
  obtain ⟨b,rfl⟩ : ∃ b : Angular B, d = fun _ => b := ⟨d rfl,by funext e; rfl⟩
  have eqv (p : Sorted.Sentence DP) :
      truth (denefPas B b) p ↔ ∀ᶠ i in U.toFilter, truth (M i) p :=
    (Interpret.SortedVF.iso_truth f hf sf p).trans (los p)
  have hz : CharZero (Residue B) := by
    constructor
    intro m n he
    by_contra hn
    apply (Pas.residueZero_iff B b m n).mp ((eqv _).mpr ?_) he
    exact (large m n hn).mono fun i hi => (Pas.residueZero_iff _ (c i) m n).mpr hi
  refine ⟨K,inst,B,b,hz,?_,?_,eqv⟩
  · have : CharZero B := (IsLocalRing.residue B).charZero
    exact charZero_of_inj_zero fun n hn =>
      Nat.cast_injective (R := B) (by apply Subtype.ext; simpa using hn)
  · obtain ⟨σ,hσ⟩ := Interpret.hensel.{0}
    let := divStructure B
    apply (hσ B).2.mp
    constructor
    rintro _ ⟨n,rfl⟩
    apply (Pas.divSentence_iff B b _).mp ((eqv _).mpr ?_)
    apply Eventually.of_forall
    intro i
    let := divStructure (A i)
    exact (Pas.divSentence_iff _ (c i) _).mpr
      (((hσ (A i)).2.mpr (hens i)).realize_of_mem _ (Set.mem_range_self n))

private def sideSentence {L : Language} {s : VFSort} (D : View true L s)
    (p : L.Sentence) : Sorted.Sentence DP :=
  tr D p (Sum.elim (fun j => j.elim) Fin.elim0)

private lemma sideTruth {L : Language} {s : VFSort} {D : View true L s}
    {M : Sorted.Model.{0,0,0} DP} {N : Type} [L.Structure N] {e : N → M.D s}
    (h : Acts D M e) (p : L.Sentence) : truth M (sideSentence D p) ↔ N ⊨ p := by
  apply sat_tr h
  rintro (j|j)
  · exact j.elim
  · exact j.elim0

private lemma henselBasis {K : Type} [Field K] [UniformSpace K] [IsUniformAddGroup K]
    [CompleteSpace K] (A : ValuationSubring K) (e : Gamma A ≃+o ℤ)
    (basis : (𝓝 (0 : K)).HasBasis (fun _ : Kˣ => True)
      (fun x => {y | Valued.value A (x : K) < Valued.value A y})) : Henselian A := by
  apply discreteHensel A e
  intro s hs
  have hc : CauchySeq s := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero K, tendsto_comap_iff,
      basis.tendsto_right_iff]
    intro x _
    let g := finiteValue A x
    obtain ⟨N,hN⟩ := hs (e.symm (e g + 1))
    apply eventually_atTop.2
    refine ⟨(N,N), fun mn hmn => ?_⟩
    change Valued.value A (x : K) < Valued.value A (s mn.2 - s mn.1)
    rw [value_unit]
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) (hN _ _ hmn.2 hmn.1)
    exact (e.strictMono.lt_iff_lt).mp (by rw [e.apply_symm_apply]; exact lt_add_one _)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun g => ?_⟩
  obtain ⟨a,rfl⟩ := finiteValue_surjective A g
  have h : Tendsto (fun n => s n - x) atTop (𝓝 0) := by
    simpa using hx.sub (tendsto_const_nhds (x := x))
  apply eventually_atTop.mp
  rw [← value_unit]
  exact ((basis.tendsto_right_iff.mp h) a trivial).mono fun _ hn => le_of_lt hn

private lemma padicHensel (p : ℕ) [Fact p.Prime] : Henselian (PAdic.integers p) := by
  obtain ⟨e,_⟩ := (PAdic.values p).2.2
  apply henselBasis _ e
  have cmp (x : ℚ_[p]ˣ) (y : ℚ_[p]) :
      Valued.value (PAdic.integers p) (x : ℚ_[p]) < Valued.value (PAdic.integers p) y ↔
        ‖y‖ < ‖(x : ℚ_[p])‖ := by
    by_cases hy : y = 0
    · subst y
      simp [value_unit, value_zero, x.ne_zero]
    rw [← not_le, ← divides_iff_value_le, divides_iff_div_mem hy]
    change ¬ ‖(x : ℚ_[p]) / y‖ ≤ 1 ↔ _
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hy), one_mul, not_le]
  constructor
  intro S
  constructor
  · intro h
    obtain ⟨r,hr,hS⟩ := Metric.mem_nhds_iff.mp h
    obtain ⟨x,hx,hxr⟩ := NormedField.exists_norm_lt ℚ_[p] hr
    let u := Units.mk0 x (norm_pos_iff.mp hx)
    refine ⟨u,trivial,fun y hy => hS ?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_trans ((cmp u y).mp hy) hxr
  · rintro ⟨x,_,hx⟩
    apply Metric.mem_nhds_iff.mpr
    refine ⟨_, norm_pos_iff.mpr x.ne_zero, fun y hy => hx ((cmp x y).mpr ?_)⟩
    rwa [Metric.mem_ball,dist_zero_right] at hy

private lemma valuedHensel {K : Type} [Field K] {G : Type} [LinearOrderedCommGroupWithZero G]
    [_root_.Valued K G] [CompleteSpace K]
    (e : Gamma (_root_.Valued.v (R := K) (Γ₀ := G)).valuationSubring ≃+o ℤ) :
    Henselian (_root_.Valued.v (R := K) (Γ₀ := G)).valuationSubring := by
  let v : Valuation K G := _root_.Valued.v
  apply henselBasis _ e
  have cmp (x y : K) : Valued.value v.valuationSubring x < Valued.value v.valuationSubring y ↔
      v.restrict y < v.restrict x := by
    rw [v.restrict_lt_iff, ← not_le, value_le_iff,
      ← v.isEquiv_valuation_valuationSubring, not_le]
  constructor
  intro S
  rw [(_root_.Valued.hasBasis_nhds_zero K G).mem_iff]
  constructor
  · rintro ⟨g,_,hg⟩
    obtain ⟨x,hx⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (v : K →*₀ G) (g : v.ValueGroup₀)
    change v.restrict x = (g : v.ValueGroup₀) at hx
    have hn : x ≠ 0 := fun h => g.ne_zero (by rw [← hx,h,map_zero])
    refine ⟨Units.mk0 x hn,trivial,fun y hy => hg ?_⟩
    change v.restrict y < (g : v.ValueGroup₀)
    rw [← hx]
    exact (cmp x y).mp hy
  · rintro ⟨x,_,hx⟩
    refine ⟨Units.mk0 (v.restrict (x : K)) ((map_ne_zero _).mpr x.ne_zero),trivial,
      fun y hy => hx ((cmp _ _).mpr hy)⟩

section
variable {K L : Type} [Field K] [Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (a : Angular A) (b : Angular B)

private lemma sameGroup (e : Gamma A ≃+o Gamma B) (p : orderedGroup.Sentence) :
    truth (denefPas A a) (sideSentence (vg true) p) ↔
      truth (denefPas B b) (sideSentence (vg true) p) := by
  let := orderedModel (Gamma A)
  let := orderedModel (Gamma B)
  let f : Gamma A ≃[orderedGroup] Gamma B :=
    { toEquiv := e.toEquiv
      map_fun' := by
        intro n g x
        change GroupOp n at g
        cases g
        · exact map_zero e
        · exact map_add e _ _
        · exact map_neg e _
      map_rel' := by
        intro n r x
        change Binary n at r
        cases r
        exact e.strictMono.le_iff_le }
  exact (sideTruth (vgActs A (flag := true) (fun _ => a)) p).trans
    ((StrongHomClass.realize_sentence f p).trans
      (sideTruth (vgActs B (flag := true) (fun _ => b)) p).symm)

private lemma sameResidue (e : Residue A ≃+* Residue B) (p : pureRing.Sentence) :
    truth (denefPas A a) (sideSentence (rf true) p) ↔
      truth (denefPas B b) (sideSentence (rf true) p) := by
  let := FirstOrder.Ring.compatibleRingOfRing (Residue A)
  let := FirstOrder.Ring.compatibleRingOfRing (Residue B)
  let f := FirstOrder.Ring.languageEquivEquivRingEquiv.symm e
  exact (sideTruth (rfActs A (flag := true) (fun _ => a)) p).trans
    ((StrongHomClass.realize_sentence f p).trans
      (sideTruth (rfActs B (flag := true) (fun _ => b)) p).symm)

private lemma compareSides [CharZero (Residue A)] [CharZero (Residue B)]
    (ha : Henselian A) (hb : Henselian B)
    (hg : ∀ p : orderedGroup.Sentence, truth (denefPas A a) (sideSentence (vg true) p) ↔
      truth (denefPas B b) (sideSentence (vg true) p))
    (hr : ∀ p : pureRing.Sentence, truth (denefPas A a) (sideSentence (rf true) p) ↔
      truth (denefPas B b) (sideSentence (rf true) p)) :
    ∀ p : Sorted.Sentence DP, truth (denefPas A a) p ↔ truth (denefPas B b) p := by
  let := orderedModel (Gamma A)
  let := orderedModel (Gamma B)
  let := pureModel (Residue A)
  let := pureModel (Residue B)
  apply Pas.sidesEquiv A B ha hb a b
  · apply elementarilyEquivalent_iff.mpr
    intro p
    exact (sideTruth (vgActs A (flag := true) (fun _ => a)) p).symm.trans
      ((hg p).trans (sideTruth (vgActs B (flag := true) (fun _ => b)) p))
  · apply elementarilyEquivalent_iff.mpr
    intro p
    exact (sideTruth (rfActs A (flag := true) (fun _ => a)) p).symm.trans
      ((hr p).trans (sideTruth (rfActs B (flag := true) (fun _ => b)) p))
end

private lemma largeResidue {I : Type} (U : Ultrafilter I) (p : I → ℕ)
    (ht : Tendsto p U.toFilter atTop)
    {F : I → Type} [∀ i, Field (F i)] (A : ∀ i, ValuationSubring (F i))
    (r : ∀ i, Residue (A i) ≃+* ZMod (p i)) :
    ∀ m n : ℕ, m ≠ n → ∀ᶠ i in U.toFilter, (m : Residue (A i)) ≠ n := by
  intro m n h
  filter_upwards [ht.eventually (eventually_gt_atTop m), ht.eventually (eventually_gt_atTop n)]
    with i hm hn
  intro he
  have eq := congrArg (r i) he
  rw [map_natCast,map_natCast] at eq
  exact h ((ZMod.val_natCast_of_lt hm).symm.trans
    ((congrArg ZMod.val eq).trans (ZMod.val_natCast_of_lt hn)))

private lemma agree {I : Type} (U : Ultrafilter I) (p : I → ℕ)
    (ht : Tendsto p U.toFilter atTop)
    {F G : I → Type} [∀ i, Field (F i)] [∀ i, Field (G i)]
    (A : ∀ i, ValuationSubring (F i)) (B : ∀ i, ValuationSubring (G i))
    (a : ∀ i, Angular (A i)) (b : ∀ i, Angular (B i))
    (ha : ∀ i, Henselian (A i)) (hb : ∀ i, Henselian (B i))
    (ga : ∀ i, Gamma (A i) ≃+o ℤ) (gb : ∀ i, Gamma (B i) ≃+o ℤ)
    (ra : ∀ i, Residue (A i) ≃+* ZMod (p i)) (rb : ∀ i, Residue (B i) ≃+* ZMod (p i))
    (φ : Sorted.Sentence DP) :
    (∀ᶠ i in U.toFilter, truth (denefPas (A i) (a i)) φ) ↔
      ∀ᶠ i in U.toFilter, truth (denefPas (B i) (b i)) φ := by
  obtain ⟨K,_,C,c,hc,_,hC,l⟩ := present U F A a ha (largeResidue U p ht A ra)
  obtain ⟨L,_,D,d,hd,_,hD,r⟩ := present U G B b hb (largeResidue U p ht B rb)
  refine (l φ).symm.trans ((compareSides c d hC hD ?_ ?_ φ).trans (r φ))
  · intro q
    refine (l _).trans (Iff.trans (eventually_congr (Eventually.of_forall fun i => ?_)) (r _).symm)
    exact sameGroup (a i) (b i) ((ga i).trans (gb i).symm) q
  · intro q
    refine (l _).trans (Iff.trans (eventually_congr (Eventually.of_forall fun i => ?_)) (r _).symm)
    exact sameResidue (a i) (b i) ((ra i).trans (rb i).symm) q

private lemma laurentHensel (k : Type) [Field k] : Henselian (Laurent.ringOfIntegers k) :=
  valuedHensel (K := LaurentSeries k) (G := WithZero (Multiplicative ℤ))
    (Laurent.orders k).choose

private lemma finiteDisagreement (φ : Sorted.Sentence DP) (S : Set ℕ)
    (prime : ∀ i : S, Fact i.val.Prime)
    (disagree : ∀ i : S, letI := prime i
      ¬ (truth (denefPas (PAdic.integers i.val)
          ⟨PAdic.angular i.val,(PAdic.angularLaw i.val).1⟩) φ ↔
        truth (denefPas (Laurent.ringOfIntegers (ZMod i.val))
          ⟨Laurent.angular,Laurent.component _⟩) φ)) :
    S.Finite := by
  by_contra h
  have : Infinite S := Set.Infinite.to_subtype h
  obtain ⟨U,hU,_⟩ := extendProperFilter (cofinite : Filter S)
  have ht : Tendsto (fun i : S => i.val) U.toFilter atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite.mono_left hU
  letI : ∀ i : S, Fact i.val.Prime := prime
  have eq := agree U (fun i : S => i.val) ht
    (F := fun i => ℚ_[i.val]) (G := fun i => LaurentSeries (ZMod i.val))
    (fun i => PAdic.integers i.val) (fun i => Laurent.ringOfIntegers (ZMod i.val))
    (fun i => ⟨PAdic.angular i.val,(PAdic.angularLaw i.val).1⟩)
    (fun i => ⟨Laurent.angular,Laurent.component _⟩)
    (fun i => padicHensel i.val) (fun i => laurentHensel _)
    (fun i => (PAdic.values i.val).2.2.choose) (fun i => (Laurent.orders _).choose)
    (fun i => PAdic.reduction i.val) (fun i => (Laurent.constants _).choose) φ
  exact (Ultrafilter.eventually_imp.mpr eq.mp |>.and
    (Ultrafilter.eventually_imp.mpr eq.mpr)).exists.elim fun i hi =>
      disagree i ⟨hi.1,hi.2⟩

end LargePrime

theorem largePrime : largePrimeType := by
  intro φ
  apply LargePrime.finiteDisagreement φ _ (fun i => i.property.choose)
  intro i
  obtain ⟨hq,ht,h⟩ := i.property.choose_spec
  exact h

end JointFoundations.FND03
