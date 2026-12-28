import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Pas
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PasSides
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Pas
open Sorted ValuedSyntax VFSort Interpret Interpret.Side RingTranslation
open private matchFormula from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Pas
universe u
local notation "DP" => signature true
local notation "EL" => Sorted.expanded sides
variable {K L : Type u} [Field K] [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L}
  [CharZero (Residue A)] [CharZero (Residue B)]
  {ac : Angular A} {bc : Angular B}

/-- Use the upstream back-and-forth theorem with all pure side formulas named. -/
private lemma compareDP {I : Type} {a : I → VFSort}
    (ha : Henselian A) (hb : Henselian B)
    (x : Assignment (denefPas A ac) a) (y : Assignment (denefPas B bc) a)
    (h : QFAgree (M := angularModel A ac) (N := angularModel B bc)
      (env (angularModel A ac) x (Γ := []) (fun j => j.elim0))
      (env (angularModel B bc) y (Γ := []) (fun j => j.elim0))) :
    Agree (M := denefPas A ac) (N := denefPas B bc) x y := by
  intro p
  exact (expandFormula_holds sides (angularModel A ac) p x).symm.trans
    ((matchFormula (expandFormula sides p) (standardModels A ha ac) (standardModels B hb bc)
      x y _ _ h).trans (expandFormula_holds sides (angularModel B bc) p y))

/-- A compatible valued embedding elementary on both sides is elementary in Denef–Pas. -/
theorem sidesElementary : sidesElementaryType.{u} := by
  intro K L _ _ A B _ _ ha hb ac bc f h
  let := orderedModel (Gamma A)
  let := orderedModel (Gamma B)
  let := pureModel (Residue A)
  let := pureModel (Residue B)
  intro hc hg hr
  obtain ⟨_,_,hz,_,hadd,hle,hv,hs⟩ := Valued.side_embeddings h
  let s : Gamma A →+ Gamma B := ⟨⟨valueMap h,hz⟩,hadd⟩
  have sm : StrictMono s := fun x y e =>
    lt_of_le_not_ge ((hle x y).mpr e.le) (mt (hle y x).mp e.not_ge)
  let F := triple ac bc f (residueMap h) s
  have he : Embeds (M := angularModel A ac) (N := angularModel B bc) F := by
    apply (expand_iff sides F).mpr
    refine ⟨embedsTriple sm (fun z => ⟨(hv z).symm,hc z⟩) hs,?_⟩
    intro n a p hp x
    change Named n a p at hp
    cases hp with
    | res q =>
      exact (lift_iff (rfActs A (fun _ => ac) (flag := true)) q x).trans
        ((hr n q x).trans (lift_iff (rfActs B (fun _ => bc) (flag := true)) q _).symm)
    | val q =>
      change Fin n → WithTop (Gamma A) at x
      refine (groupName_iff ac q x).trans (Iff.trans ?_
        (groupName_iff bc q (fun j => WithTop.map s (x j))).symm)
      constructor
      · rintro ⟨v,hx,hq⟩
        exact ⟨s ∘ v,fun j => by rw [hx j]; rfl,(hg n q v).mp hq⟩
      · rintro ⟨w,hw,hq⟩
        have ex (j : Fin n) : ∃ v : Gamma A, x j = ↑v := by
          cases e : x j with
          | coe v => exact ⟨v,rfl⟩
          | top => have := hw j; simp [e] at this
        choose v hv using ex
        have ew : s ∘ v = w := funext fun j => WithTop.coe_eq_coe.mp
          ((congrArg (WithTop.map s) (hv j)).symm.trans (hw j))
        subst w
        exact ⟨v,hv,(hg n q v).mpr hq⟩
  change Elementary F
  apply (elementary_iff_named F).mpr
  intro n a p x
  apply compareDP ha hb x (fun j => F _ (x j)) _ p
  intro q hq
  let b : Bound (angularModel A ac) [] := fun j => j.elim0
  have e := embeds_qf _ he (env (angularModel A ac) x b) q hq (fun j => j.elim0)
  refine e.trans (iff_of_eq ?_)
  unfold Holds
  congr 1
  · funext i; cases i with
    | inl => rfl
    | inr j => exact j.elim0
  · funext i; exact i.elim0

/- Closed terms in the two fields and residue fields give matching integers.
   Closed group terms give either zero on both sides or infinity on both sides. -/
private def pairedInt {X Y : Type u} [Field X] [Field Y] (x : X) (y : Y) :=
  ∃ n : ℤ, x = n ∧ y = n

private def pairedGroup (x : WithTop (Gamma A)) (y : WithTop (Gamma B)) :=
  (x = 0 ∧ y = 0) ∨ (x = ⊤ ∧ y = ⊤)

private def paired (A : ValuationSubring K) (B : ValuationSubring L) :
    ∀ s, domain A s → domain B s → Prop
  | field => pairedInt
  | residueField => pairedInt
  | group => pairedGroup (A := A) (B := B)

private lemma ringPair {X Y : Type u} [Field X] [Field Y] {n}
    (F : FirstOrder.ringFunc n) (x : Fin n → X) (y : Fin n → Y)
    (h : ∀ i, pairedInt (x i) (y i)) :
    pairedInt ((pureModel X).funMap F x) ((pureModel Y).funMap F y) := by
  choose z hx hy using h
  cases F with
  | zero => exact ⟨0,(Int.cast_zero).symm,(Int.cast_zero).symm⟩
  | one => exact ⟨1,(Int.cast_one).symm,(Int.cast_one).symm⟩
  | add =>
    refine ⟨z 0 + z 1, ?_, ?_⟩
    · change x 0 + x 1 = _; rw [hx,hx,Int.cast_add]
    · change y 0 + y 1 = _; rw [hy,hy,Int.cast_add]
  | mul =>
    refine ⟨z 0 * z 1, ?_, ?_⟩
    · change x 0 * x 1 = _; rw [hx,hx,Int.cast_mul]
    · change y 0 * y 1 = _; rw [hy,hy,Int.cast_mul]
  | neg =>
    refine ⟨-z 0, ?_, ?_⟩
    · change -x 0 = _; rw [hx,Int.cast_neg]
    · change -y 0 = _; rw [hy,Int.cast_neg]

private lemma intRes (A : ValuationSubring K) (n : ℤ) : Valued.residue A n = n := by
  have e := Valued.residue_integral A (n : A)
  rw [map_intCast] at e
  simpa using e

private lemma intVal (A : ValuationSubring K) [CharZero (Residue A)] (n : ℤ) (h : n ≠ 0) :
    Valued.value A n = 0 :=
  (Valued.residue_ne_zero_iff A _).mp (by rw [intRes]; exact_mod_cast h)

private lemma intAc (ac : Angular A) (n : ℤ) : ac.val n = n := by
  by_cases h : n = 0
  · subst n; simpa using ac.property.2.2
  have e := Valued.residueAngular A ac (n : K)
  rw [intRes,ite_eq_left (intVal A n h)] at e
  exact e.symm

private lemma pairFunc {n a d} (F : Func true n a d)
    (x : (j : Fin n) → domain A (a j)) (y : (j : Fin n) → domain B (a j))
    (h : ∀ i, paired A B (a i) (x i) (y i)) :
    paired A B d ((denefPas A ac).func F x) ((denefPas B bc).func F y) := by
  cases F with
  | vf f => exact ringPair f x y h
  | rf f => exact ringPair f x y h
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | infinity => exact Or.inr ⟨rfl,rfl⟩
  | add =>
    change pairedGroup (A := A) (B := B) (x 0 + x 1) (y 0 + y 1)
    change ∀ i, pairedGroup (A := A) (B := B) (x i) (y i) at h
    rcases h 0 with ⟨e,g⟩|⟨e,g⟩ <;> rcases h 1 with ⟨r,t⟩|⟨r,t⟩ <;>
      simp [pairedGroup,e,g,r,t]
  | neg =>
    change pairedGroup (A := A) (B := B) (-(x 0 : WithTop (Gamma A))) (-(y 0 : WithTop (Gamma B)))
    change ∀ i, pairedGroup (A := A) (B := B) (x i) (y i) at h
    rcases h 0 with ⟨e,g⟩|⟨e,g⟩ <;> simp [pairedGroup,e,g]
  | val =>
    change pairedGroup (A := A) (B := B) (value A (x 0)) (value B (y 0))
    change ∀ i, pairedInt (x i : K) (y i : L) at h
    obtain ⟨m,e,g⟩ := h 0
    rw [e,g]
    by_cases hm : m = 0
    · subst m; exact Or.inr (by simp [Valued.value_zero])
    exact Or.inl ⟨intVal A m hm,intVal B m hm⟩
  | res =>
    change ∀ i, pairedInt (x i : K) (y i : L) at h
    obtain ⟨m,e,g⟩ := h 0
    exact ⟨m,(congrArg (residue A) e).trans (intRes A m),
      (congrArg (residue B) g).trans (intRes B m)⟩
  | ac =>
    change ∀ i, pairedInt (x i : K) (y i : L) at h
    obtain ⟨m,e,g⟩ := h 0
    exact ⟨m,(congrArg ac.val e).trans (intAc ac m),(congrArg bc.val g).trans (intAc bc m)⟩

private lemma pairTerm {I : Type} {a : I → VFSort}
    {x : Assignment (angularModel A ac) a} {y : Assignment (angularModel B bc) a}
    (h : ∀ i, paired A B (a i) (x i) (y i)) {d} (t : Term EL a d) :
    paired A B d (eval (angularModel A ac) x t) (eval (angularModel B bc) y t) := by
  induction t with
  | var i => exact h i
  | app F t ih => exact pairFunc (ac := ac) (bc := bc) F.down _ _ ih

section Substitution
open FirstOrder FirstOrder.Language

private lemma closedTransfer {J : Language.{0,0}} {X Y : Type u}
    [J.Structure X] [J.Structure Y] (e : X ≅[J] Y) {n}
    (p : J.Formula (Fin n)) (t : Fin n → J.Term Empty) :
    p.Realize (fun j => (t j).realize (default : Empty → X)) ↔
    p.Realize (fun j => (t j).realize (default : Empty → Y)) := by
  have h := elementarilyEquivalent_iff.mp e (p.subst t)
  unfold Sentence.Realize FirstOrder.Language.Formula.Realize at *
  simpa only [BoundedFormula.realize_subst] using h

private def natTerm : ℕ → pureRing.Term Empty
  | 0 => 0
  | n+1 => natTerm n + 1

private def intTerm : ℤ → pureRing.Term Empty
  | .ofNat n => natTerm n
  | .negSucc n => -natTerm (n+1)

private lemma intTerm_eval (X : Type u) [Field X] (n : ℤ) :
    letI := pureModel X
    (intTerm n).realize (default : Empty → X) = n := by
  let := FirstOrder.Ring.compatibleRingOfRing X
  have hn (m : ℕ) : (natTerm m).realize (default : Empty → X) = m := by
    induction m with
    | zero => simp [natTerm]
    | succ m ih => simp [natTerm,ih]
  cases n <;> simp [intTerm,hn,Int.cast_negSucc]

omit [CharZero (Residue A)] [CharZero (Residue B)] in
private lemma pairedNames {n} {a : Fin n → VFSort} {p : Sorted.Formula DP a}
    (hp : Named n a p)
    (x : Assignment (denefPas A ac) a) (y : Assignment (denefPas B bc) a)
    (h : ∀ i, paired A B (a i) (x i) (y i)) :
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    (Gamma A ≅[orderedGroup] Gamma B) → (Residue A ≅[pureRing] Residue B) →
    (Holds (denefPas A ac) p x ↔ Holds (denefPas B bc) p y) := by
  let := orderedModel (Gamma A)
  let := orderedModel (Gamma B)
  let := pureModel (Residue A)
  let := pureModel (Residue B)
  intro eg er
  cases hp with
  | res q =>
    refine (lift_iff (rfActs A (fun _ => ac) (flag := true)) q x).trans
      (Iff.trans ?_ (lift_iff (rfActs B (fun _ => bc) (flag := true)) q y).symm)
    change Fin n → Residue A at x
    change Fin n → Residue B at y
    change ∀ i, pairedInt (x i : Residue A) (y i : Residue B) at h
    choose z hx hy using h
    have e := closedTransfer er q (fun j => intTerm (z j))
    simp only [intTerm_eval] at e
    rwa [funext hx,funext hy]
  | val q =>
    change Fin n → WithTop (Gamma A) at x
    change Fin n → WithTop (Gamma B) at y
    change ∀ i, pairedGroup (A := A) (B := B) (x i) (y i) at h
    by_cases ht : ∃ i, x i = ⊤ ∧ y i = ⊤
    · obtain ⟨i,hx,hy⟩ := ht
      refine (groupName_iff ac q x).trans (Iff.trans ?_ (groupName_iff bc q y).symm)
      constructor
      · rintro ⟨v,hv,_⟩; have := hv i; simp [hx] at this
      · rintro ⟨v,hv,_⟩; have := hv i; simp [hy] at this
    have hz (i) := (h i).resolve_right (fun e => ht ⟨i,e⟩)
    have hx : x = fun _ => (↑(0 : Gamma A) : WithTop (Gamma A)) := funext fun i => (hz i).1
    have hy : y = fun _ => (↑(0 : Gamma B) : WithTop (Gamma B)) := funext fun i => (hz i).2
    subst x; subst y
    exact (groupName_coe ac q (fun _ => 0)).trans
      ((closedTransfer eg q (fun _ => .func GroupOp.zero Fin.elim0)).trans
        (groupName_coe bc q (fun _ => 0)).symm)
end Substitution

private lemma fieldIntInjective (A : ValuationSubring K) [CharZero (Residue A)] :
    Function.Injective (fun n : ℤ => (n : K)) := by
  intro n m e
  have h := congrArg (Valued.residue A) e
  change Valued.residue A (n : K) = Valued.residue A (m : K) at h
  rw [intRes,intRes] at h
  exact Int.cast_injective h

private lemma pairEqual {d} {x x' : domain A d} {y y' : domain B d}
    (h : paired A B d x y) (k : paired A B d x' y') : x = x' ↔ y = y' := by
  cases d with
  | field =>
    obtain ⟨m,rfl,rfl⟩ := h
    obtain ⟨n,rfl,rfl⟩ := k
    exact (fieldIntInjective A).eq_iff.trans (fieldIntInjective B).eq_iff.symm
  | residueField =>
    obtain ⟨m,rfl,rfl⟩ := h
    obtain ⟨n,rfl,rfl⟩ := k
    exact (Int.cast_injective (α := Residue A)).eq_iff.trans
      (Int.cast_injective (α := Residue B)).eq_iff.symm
  | group =>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

omit [CharZero (Residue A)] [CharZero (Residue B)] in
private lemma pairRel {n a} (R : (EL).Rel n a)
    (x : Assignment (angularModel A ac) a) (y : Assignment (angularModel B bc) a)
    (h : ∀ i, paired A B (a i) (x i) (y i)) :
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    FirstOrder.Language.ElementarilyEquivalent orderedGroup (Gamma A) (Gamma B) →
    FirstOrder.Language.ElementarilyEquivalent pureRing (Residue A) (Residue B) →
    ((angularModel A ac).rel R x ↔ (angularModel B bc).rel R y) := by
  intro eg er
  change Rel n a ⊕ (sides n a) at R
  cases R with
  | inr p => exact pairedNames (ac := ac) (bc := bc) p.property x y h eg er
  | inl r =>
    cases r
    change Fin 2 → WithTop (Gamma A) at x
    change Fin 2 → WithTop (Gamma B) at y
    change ∀ i, pairedGroup (A := A) (B := B) (x i) (y i) at h
    change x 0 ≤ x 1 ↔ y 0 ≤ y 1
    rcases h 0 with ⟨e,g⟩|⟨e,g⟩ <;> rcases h 1 with ⟨r,t⟩|⟨r,t⟩ <;> simp [e,g,r,t]

private lemma pairQF {I : Type} {a : I → VFSort} {G : List (EL).S}
    (x : Assignment (angularModel A ac) a) (y : Assignment (angularModel B bc) a)
    (p : BFormula EL a G) (hp : QF p)
    (b : Bound (angularModel A ac) G) (c : Bound (angularModel B bc) G)
    (h : ∀ i, paired A B (context (L := EL) a G i)
      (env (angularModel A ac) x b i) (env (angularModel B bc) y c i)) :
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    FirstOrder.Language.ElementarilyEquivalent orderedGroup (Gamma A) (Gamma B) →
    FirstOrder.Language.ElementarilyEquivalent pureRing (Residue A) (Residue B) →
    (Satisfies (angularModel A ac) x p b ↔ Satisfies (angularModel B bc) y p c) := by
  intro eg er
  induction p with
  | bot => rfl
  | eq t r => exact pairEqual (pairTerm h t) (pairTerm h r)
  | rel R t => exact pairRel (ac := ac) (bc := bc) R _ _ (fun i => pairTerm h (t i)) eg er
  | imp p q ip iq =>
    change QF p ∧ QF q at hp
    exact imp_congr (ip hp.1 b c h) (iq hp.2 b c h)
  | ex => exact False.elim hp

/-- The two pure side theories determine the full angular-component theory. -/
theorem sidesEquiv : sidesEquivType.{u} := by
  intro K L _ _ A B _ _ ha hb ac bc eg er p
  apply compareDP (ac := ac) (bc := bc) ha hb (fun j : Empty => j.elim)
    (fun j : Empty => j.elim) _ p
  intro q hq
  refine pairQF (ac := ac) (bc := bc) _ _ q hq _ _ ?_ eg er
  intro i
  rcases i with (j|j)|j
  · exact j.elim
  · exact j.elim0
  · exact j.elim0

end JointFoundations.FND03.Pas
