import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImmediateZero
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftValue
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Pas
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuedInterpret

namespace JointFoundations.FND03.Pas
open Sorted ValuedSyntax
universe u
local notation "DP" => signature true
variable {V W : Type} {τ : V → VFSort} {σ : W → VFSort} {Γ Δ : List (DP).S}
local notation "C" => context (L := DP)
local notation "T" => Term DP

private def replaceTerm (f : ∀ j, T σ (τ j)) : ∀ {s}, T τ s → T σ s
  | _, .var j => f j
  | _, .app F t => .app F (fun i => replaceTerm f (t i))

private lemma evalReplace (M : Model.{0,0,u} DP) (a : Assignment M τ)
    (b : Assignment M σ) (f : ∀ j, T σ (τ j)) (h : ∀ j, eval M b (f j) = a j)
    {s} (t : T τ s) : eval M b (replaceTerm f t) = eval M a t := by
  induction t with
  | var j => exact h j
  | app F t ih => simp only [replaceTerm, eval, ih]

private def weaken (s : VFSort) : Ren (L := DP) (C σ Δ) (C σ (s :: Δ)) :=
  ⟨shift W _, shift_sort (L := DP) (τ := σ) (Γ := Δ) s⟩

private def liftSub (f : ∀ j, T (C σ Δ) (C τ Γ j)) (s : VFSort) :
    ∀ j, T (C σ (s :: Δ)) (C τ (s :: Γ) j)
  | .inl j => (weaken s).term (f (.inl j))
  | .inr j => Fin.cases (motive := fun i => T (C σ (s :: Δ)) (C τ (s :: Γ) (.inr i))) (Term.var (L := DP) (τ := C σ (s :: Δ)) (.inr 0)) (fun i => (weaken s).term (f (.inr i))) j

private lemma substitute (p : BFormula DP τ Γ) (hp : Relative p)
    (f : ∀ j, T (C σ Δ) (C τ Γ j)) :
    ∃ q : BFormula DP σ Δ, Relative q ∧
      ∀ (M : Model.{0,0,u} DP) (a : Assignment M τ) (b : Assignment M σ)
        (e : Bound M Γ) (d : Bound M Δ),
        (∀ j, eval M (env M b d) (f j) = env M a e j) →
          (Satisfies M b q d ↔ Satisfies M a p e) := by
  induction p generalizing Δ with
  | bot => exact ⟨.bot, trivial, fun _ _ _ _ _ _ => Iff.rfl⟩
  | eq t r =>
    refine ⟨.eq (replaceTerm f t) (replaceTerm f r), trivial, ?_⟩
    intro M a b e d h
    simp only [Satisfies, evalReplace M _ _ f h]
  | rel R t =>
    refine ⟨.rel R (fun i => replaceTerm f (t i)), trivial, ?_⟩
    intro M a b e d h
    simp only [Satisfies, evalReplace M _ _ f h]
  | imp p q ip iq =>
    rw [Relative] at hp
    obtain ⟨p', h, ep⟩ := ip hp.1 f
    obtain ⟨q', k, eq⟩ := iq hp.2 f
    exact ⟨.imp p' q', by rw [Relative]; exact ⟨h,k⟩,
      fun M a b e d H => imp_congr (ep M a b e d H) (eq M a b e d H)⟩
  | ex s p ih =>
    rw [Relative] at hp
    obtain ⟨q, hq, eq⟩ := ih hp.2 (liftSub f s)
    refine ⟨.ex s q, by rw [Relative]; exact ⟨hp.1,hq⟩, ?_⟩
    intro M a b e d h
    rw [Satisfies, Satisfies]
    apply exists_congr
    intro x
    apply eq
    have hw : (weaken (σ := σ) (Δ := Δ) s).OK (env M b d) (env M b (cons M x d)) :=
      shift_env b d x
    rintro (j|j)
    · exact (Ren.eval hw (f (.inl j))).trans (h _)
    · refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · exact (Ren.eval hw (f (.inr i))).trans (h _)

private lemma pure_relative {s : VFSort} (hs : s ≠ VFSort.field)
    (p : BFormula DP τ Γ) (h : Interpret.Pure s p) : Relative p := by
  induction p with
  | imp p q ip iq =>
    rw [Interpret.Pure] at h
    rw [Relative]
    exact ⟨ip h.1,iq h.2⟩
  | ex r p ih =>
    rw [Interpret.Pure] at h
    rw [Relative]
    exact ⟨h.1 ▸ hs, ih h.2⟩
  | _ => trivial

open VFSort Interpret.Side
abbrev groupArgs (n : ℕ) := fun _ : Fin n => VFSort.group

def finiteArgs {n} : List (Fin n) → Formula DP (groupArgs n)
  | [] => .top
  | j :: l => (guard (vg true) (free true (Fin n) group (.inl j))).conj (finiteArgs l)

lemma finiteArgs_relative {n} (l : List (Fin n)) : Relative (finiteArgs l) := by
  induction l with
  | nil => exact show True ∧ True from ⟨trivial,trivial⟩
  | cons j l ih =>
    change ((True ∧ True) ∧ (Relative (finiteArgs l) ∧ True)) ∧ True
    exact ⟨⟨⟨trivial,trivial⟩,ih,trivial⟩,trivial⟩

def groupName {n} (p : Interpret.orderedGroup.Formula (Fin n)) : Formula DP (groupArgs n) :=
  (finiteArgs (List.finRange n)).conj (lift (vg true) p)

inductive Named (n : ℕ) : (a : Fin n → VFSort) → Formula DP a → Prop
  | res (p : RingTranslation.pureRing.Formula (Fin n)) :
    Named n (fun _ => residueField) (lift (rf true) p)
  | val (p : Interpret.orderedGroup.Formula (Fin n)) :
    Named n (groupArgs n) (groupName p)

abbrev sides : Selection DP := fun n a => {p | Named n a p}

lemma namedRelative {n} {a : Fin n → VFSort} {p : Formula DP a}
    (h : Named n a p) : Relative p := by
  cases h with
  | res p => exact pure_relative (by decide : residueField ≠ field) _ (pure_lift (D := rf true) p)
  | val p =>
    have h := pure_relative (by decide : group ≠ field) _ (pure_lift (D := vg true) p)
    change (Relative (finiteArgs (List.finRange n)) ∧ (Relative (lift (vg true) p) ∧ True)) ∧ True
    exact ⟨⟨finiteArgs_relative _,h,trivial⟩,trivial⟩


private def forget : ∀ {s}, Term (expanded sides) τ s → T τ s
  | _, .var j => .var j
  | _, .app F t => .app F.down (fun i => forget (t i))

private lemma forgetEval (M : Model.{0,0,u} DP) (x : Assignment M τ) {s}
    (t : Term (expanded sides) τ s) :
    eval M x (forget t) = eval (expand sides M) x t := by
  induction t with
  | var => rfl
  | app F t ih => simp only [forget, eval, ih]; rfl

private lemma forgetEnv (M : Model.{0,0,u} DP) (x : Assignment M τ) (e : Bound M Γ)
    {s} (t : Term (expanded sides) (context (L := expanded sides) τ Γ) s) :
    eval M (env M x e) (forget t) = eval (expand sides M) (env (expand sides M) x e) t := by
  refine (forgetEval M (env M x e) t).trans ?_
  exact congrArg (fun z => eval (expand sides M) z t) (by funext j; cases j <;> rfl)

theorem removeNames {Γ : List (expanded sides).S} (p : BFormula (expanded sides) τ Γ) (hp : QF p) :
    ∃ q : BFormula DP τ Γ, Relative q ∧
      ∀ (M : Model.{0,0,u} DP) (x : Assignment M τ) (e : Bound M Γ),
        Satisfies M x q e ↔ Satisfies (expand sides M) x p e := by
  induction p with
  | bot => exact ⟨.bot,trivial,fun _ _ _ => Iff.rfl⟩
  | eq t r =>
    refine ⟨.eq (forget t) (forget r), trivial, ?_⟩
    intro M x e
    exact iff_of_eq (congrArg₂ Eq (forgetEnv M x e t) (forgetEnv M x e r))
  | @rel Γ n a R t =>
    cases R with
    | inl R =>
      refine ⟨.rel R (fun i => forget (t i)), trivial, ?_⟩
      intro M x e
      exact iff_of_eq (congrArg (M.rel R) (funext fun i => forgetEnv M x e (t i)))
    | inr R =>
      have h := namedRelative R.property
      obtain ⟨q,hq,eq⟩ := substitute.{u} (σ := τ) (Δ := Γ) R.val h
        (fun j => match j with
          | .inl i => forget (t i)
          | .inr i => Fin.elim0 i)
      refine ⟨q,hq,?_⟩
      intro M x e
      apply eq M (fun i => eval (expand sides M) (env (expand sides M) x e) (t i)) x
        (fun j => Fin.elim0 j) e
      rintro (i|i)
      · exact forgetEnv M x e (t i)
      · exact Fin.elim0 i
  | imp p q ip iq =>
    change QF p ∧ QF q at hp
    obtain ⟨p',h,ep⟩ := ip hp.1
    obtain ⟨q',k,eq⟩ := iq hp.2
    exact ⟨.imp p' q', show Relative p' ∧ Relative q' from ⟨h,k⟩,
      fun M x e => imp_congr (ep M x e) (eq M x e)⟩
  | ex => exact False.elim hp

/-- The model-theoretic criterion needed only on models of the original theory. -/
theorem relativeQE_of_agreement (S : Theory DP)
    (hs : ∀ {K : Type u} [Field K] (A : ValuationSubring K) [CharZero (Valued.Residue A)],
      Valued.Henselian A → ∀ ac, Models (denefPas A ac) S)
    (ha : ∀ (M N : Model.{0,0,u} DP), Models M S → Models N S →
      ∀ (n : ℕ) (τ : Fin n → VFSort) (x : Assignment M τ) (y : Assignment N τ),
        QFAgree (M := expand sides M) (N := expand sides N) x y →
        Agree (M := expand sides M) (N := expand sides N) x y) :
    relativeQEType.{u} := by
  obtain ⟨U,hU⟩ := expansionTheory.{0,0,u} sides S
  have criterion (M N : Model.{0,0,u} (expanded sides)) (hM : Models M U) (hN : Models N U) :
      ∀ (n : ℕ) (τ : Fin n → VFSort) (x : Assignment M τ) (y : Assignment N τ),
        QFAgree x y → Agree x y := by
    obtain ⟨M',hm,rfl⟩ := (hU M).mp hM
    obtain ⟨N',hn,rfl⟩ := (hU N).mp hN
    exact ha M' N' hm hn
  intro n τ p
  obtain ⟨q,hq,eq⟩ := sortedQE U criterion n τ (expandFormula sides p)
  obtain ⟨r,hr,er⟩ := removeNames.{u} q hq
  refine ⟨r,hr,?_⟩
  intro K _ A _ h ac x
  let M := denefPas A ac
  have hu := (hU (expand sides M)).mpr ⟨M,hs A h ac,rfl⟩
  exact (er M x (fun j => Fin.elim0 j)).trans
    ((eq _ hu x).trans (expandFormula_holds sides (expand sides M) p x))

open private renameQF models_of_elementary from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLogic

section Criterion
variable {L : Signature.{0,0}} {A B : Model.{0,0,u} L}
    {I J : Type} {a : I → L.S} {b : J → L.S} {G : List L.S}

private lemma qfRename (x : Assignment A a) (y : Assignment B a)
    (e : Bound A G) (d : Bound B G) (X : Assignment A b) (Y : Assignment B b)
    (r : Ren (L := L) (Ctx (L := L) a G) (Ctx (L := L) b []))
    (hx : r.OK (env A x e) (env A X (fun j => j.elim0)))
    (hy : r.OK (env B y d) (env B Y (fun j => j.elim0)))
    (h : QFAgree X Y) (p : BFormula L a G) (hp : QF p) :
    Satisfies A x p e ↔ Satisfies B y p d :=
  (rename_sat p x X e _ r hx).symm.trans
    ((h _ (renameQF p hp r)).trans (rename_sat p y Y d _ r hy))

private lemma qfCons (x : Assignment A a) (y : Assignment B a)
    (e : Bound A G) (d : Bound B G) {s : L.S} (z : A.D s) (w : B.D s)
    (h : QFAgree (push A (env A x e) z) (push B (env B y d) w)) :
    QFAgree (env A x (cons A z e)) (env B y (cons B w d)) := by
  let r : Ren (L := L) (Ctx (L := L) a (s :: G)) (extend (Ctx (L := L) a G) s) :=
    ⟨Sum.elim (fun i => some (.inl i)) (Fin.cases none (fun i => some (.inr i))),
      by rintro (j|j); exact rfl; refine Fin.cases ?_ (fun i => ?_) j <;> rfl⟩
  intro p hp
  have ok (M : Model.{0,0,u} L) (v : Assignment M a) (t : Bound M G) (m : M.D s) :
      r.OK (env M v (cons M m t)) (push M (env M v t) m) := by
    rintro (j|j)
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  exact (reindex_holds r p _ _ (ok A x e z)).symm.trans
    ((h (reindex r p) (renameQF p hp _)).trans (reindex_holds r p _ _ (ok B y d w)))

end Criterion

section Field
open JointFoundations.FND03.Valued Valued.Lift
variable {K L : Type*} [Field K] [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    {ac : Angular A} {bc : Angular B}
    {r : Residue A →+* Residue B} {s : Gamma A →+ Gamma B}

def Compatible (ac : Angular A) (bc : Angular B) (r : Residue A →+* Residue B)
    (s : Gamma A →+ Gamma B) (R : Subring (K × L)) : Prop :=
  ∀ z ∈ R, Good ac.val bc.val r s z.1 z.2


theorem maximalCompatible {R : Subring (K × L)} (h : Compatible ac bc r s R) :
    ∃ M, R ≤ M ∧ Maximal (Compatible ac bc r s) M := by
  apply zorn_le_nonempty₀ {M | Compatible ac bc r s M} _ R h
  intro c hc hchain y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  refine ⟨⨆ i : c, i.val, ?_, fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
  intro z hz
  obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed hchain.directedOn.directed_val).mp hz
  exact hc i.property z hi

theorem maximalField {M : Subring (K × L)} (h : Maximal (Compatible ac bc r s) M) :
    ∃ (E : Subfield K) (f : E →+* L),
      (∀ z : E, Good ac.val bc.val r s z (f z)) ∧
      M = (E.subtype.prod f).range := by
  let u := (RingHom.fst K L).comp M.subtype
  let v := (RingHom.snd K L).comp M.subtype
  obtain ⟨E,f,he,hf⟩ := fractions u v ac.property bc.property
    (r := r) (s := s) (fun p => h.1 _ p.property)
  refine ⟨E,f,hf,?_⟩
  have le : M ≤ (E.subtype.prod f).range := by
    intro z hz
    obtain ⟨x,hx,hy⟩ := he ⟨z,hz⟩
    exact ⟨x,Prod.ext hx hy⟩
  refine le_antisymm le (h.2 ?_ le)
  rintro _ ⟨z,rfl⟩
  exact hf z

variable {E : Subfield K} {f : E →+* L}

lemma compatibleValued (hs : StrictMono s)
    (hf : ∀ z : E, Good ac.val bc.val r s z (f z)) :
    IsValuedEmbedding (A.comap E.subtype) B f := by
  have he : IsValuedEmbedding (A.comap E.subtype) A E.subtype := extends_iff_comap.mpr rfl
  intro x y
  rw [he x y, divides_iff_value_le, divides_iff_value_le, (hf x).1, (hf y).1]
  exact hs.withTop_map.le_iff_le.symm

lemma compatibleResidue (hs : StrictMono s)
    (hf : ∀ z : E, Good ac.val bc.val r s z (f z)) (z : E) :
    r (residue A z) = residue B (f z) := by
  classical
  refine (congrArg r (residueAngular A ac z)).trans (Eq.trans ?_ (residueAngular B bc (f z)).symm)
  rw [(hf z).1, (hf z).2]
  have hz : WithTop.map s (0 : WithTop (Gamma A)) = 0 := by simp
  by_cases h : value A z = 0
  · simp [h,hz]
  · have hn : WithTop.map s (value A z) ≠ 0 := fun e =>
      h (hs.withTop_map.injective (e.trans hz.symm))
    simp [h,hn]

lemma maximalContains (hm : Maximal (Compatible ac bc r s) (E.subtype.prod f).range)
    {D : Subfield K} {F : D →+* L}
    (h : E ≤ D) (he : ∀ z : E, F ⟨z,h z.property⟩ = f z)
    (hg : ∀ z : D, Good ac.val bc.val r s z (F z)) : D ≤ E := by
  have hh : Compatible ac bc r s (D.subtype.prod F).range := by
    rintro _ ⟨z,rfl⟩
    exact hg z
  have le : (E.subtype.prod f).range ≤ (D.subtype.prod F).range := by
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z,h z.property⟩,Prod.ext rfl (he z)⟩
  intro x hx
  obtain ⟨z,hz⟩ := hm.2 hh le
    (show (x,F ⟨x,hx⟩) ∈ (D.subtype.prod F).range from ⟨⟨x,hx⟩,rfl⟩)
  have hx' : (z : K) = x := congrArg Prod.fst hz
  exact hx' ▸ z.property

set_option maxHeartbeats 800000 in
theorem maximalResidues [CharZero (Residue A)] (hA : Henselian A) (hB : Henselian B)
    (hs : StrictMono s) (hf : ∀ z : E, Good ac.val bc.val r s z (f z))
    (hm : Maximal (Compatible ac bc r s) (E.subtype.prod f).range)
    (t : Residue A) : ∃ z : E, residue A z = t := by
  let V := A.comap E.subtype
  have he : IsValuedEmbedding V A (algebraMap E K) := extends_iff_comap.mpr rfl
  let := (residueMap he).toAlgebra
  have : CharZero (Residue V) := (residueMap he).charZero
  have ht : Transcendental (Residue V) t ∨ IsSeparable (Residue V) t := by
    by_cases h : IsAlgebraic (Residue V) t
    · exact .inr (minpoly.irreducible h.isIntegral).separable
    · exact .inl h
  obtain ⟨x,hx,F,hext,hv,_,_,hang⟩ := extend_residue_embedding he f
    (compatibleValued hs hf) r s hA hB hs (fun z => (hf z).1.symm)
    (compatibleResidue hs hf) t ht
  let D := IntermediateField.adjoin E ({(x : K)} : Set K)
  have le : E ≤ D.toSubfield := fun z hz => D.algebraMap_mem ⟨z,hz⟩
  have ha := hang ac.val bc.val ac.property bc.property (fun z => (hf z).2.symm)
  have back := maximalContains hm (F := F) le hext (fun z => ⟨(hv z).symm,(ha z).symm⟩)
  have hmem : (x : K) ∈ D := IntermediateField.subset_adjoin E _ (Set.mem_singleton _)
  exact ⟨⟨x,back hmem⟩,(residue_integral A x).trans hx⟩

theorem maximalValues [CharZero (Residue A)] [CharZero (Residue B)]
    (hA : Henselian A) (hB : Henselian B) (hs : StrictMono s)
    (hf : ∀ z : E, Good ac.val bc.val r s z (f z))
    (hm : Maximal (Compatible ac bc r s) (E.subtype.prod f).range)
    (g : Gamma A) : ∃ z : E, value A z = ↑g := by
  by_contra! h
  obtain ⟨D,le,F,he,hg,z,hz⟩ := liftValue A B _ _ hA hB ac.property bc.property r s hs
    E f (maximalResidues hA hB hs hf hm) hf g h
  exact h ⟨z,maximalContains hm le he hg z.property⟩ hz

open private transport_eq transport_lt immediate_criterion from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private henselian_of_closed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselData

theorem maximalRange {H : Type*} [Field H] {D : ValuationSubring H}
    (hf : ∀ z : E, Good ac.val bc.val r s z (f z))
    (hm : Maximal (Compatible ac bc r s) (E.subtype.prod f).range)
    (full : ∀ g : Gamma A, ∃ z : E, value A z = ↑g)
    (j : E →+* H) (g : H →+* K) (i : H →+* L)
    (hg : IsValuedEmbedding D A g) (hi : IsValuedEmbedding D B i)
    (eg : g.comp j = E.subtype) (ei : i.comp j = f)
    (ha : ∀ z, r (ac.val (g z)) = bc.val (i z)) (z : H) : g z ∈ E := by
  have left (x : E) : g (j x) = x := DFunLike.congr_fun eg x
  have right (x : E) : i (j x) = f x := DFunLike.congr_fun ei x
  have le : (E.subtype.prod f).range ≤ (g.prod i).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨j x, Prod.ext (left x) (right x)⟩
  have ok : Compatible ac bc r s (g.prod i).range := by
    rintro _ ⟨w,rfl⟩
    refine ⟨?_,(ha w).symm⟩
    change value B (i w) = WithTop.map s (value A (g w))
    obtain ⟨x,hx⟩ : ∃ x : E, value A (g w) = value A x := by
      cases h : value A (g w) with
      | top => exact ⟨0,by simp⟩
      | coe d =>
        obtain ⟨x,hx⟩ := full d
        exact ⟨x,hx.symm⟩
    have hv := (transport_eq hg w (j x)).mp (by rw [left]; exact hx)
    refine ((transport_eq hi _ _).mpr hv).trans ?_
    change value B (i (j x)) = _
    rw [right, hx]
    exact (hf x).1
  obtain ⟨x,hx⟩ := hm.2 ok le (show (g z,i z) ∈ (g.prod i).range from ⟨z,rfl⟩)
  exact (show (x : K) = g z from congrArg Prod.fst hx) ▸ x.property

theorem maximalHenselian [CharZero (Residue A)] [CharZero (Residue B)]
    (hA : Henselian A) (hB : Henselian B) (hs : StrictMono s)
    (hf : ∀ z : E, Good ac.val bc.val r s z (f z))
    (hm : Maximal (Compatible ac bc r s) (E.subtype.prod f).range) :
    Henselian (A.comap E.subtype) := by
  let V := A.comap E.subtype
  have hj : IsValuedEmbedding V A E.subtype := extends_iff_comap.mpr rfl
  obtain ⟨Ω,hC⟩ := exists_extension V (algebraMap E (AlgebraicClosure E))
  obtain ⟨H,hh,⟨he,_⟩,g,i,hg,hi,eg,ei,ha⟩ :=
    henselizationAngular hC hA hB hj (compatibleValued hs hf) ac bc r (fun z => (hf z).2.symm)
  apply henselian_of_closed he hh.2.2.2.1
  intro _ _ z _
  have hz := maximalRange hf hm (maximalValues hA hB hs hf hm) _ g i hg hi eg ei ha z
  refine ⟨⟨g z,hz⟩,g.injective ?_⟩
  exact DFunLike.congr_fun eg ⟨g z,hz⟩

theorem maximalImmediate [CharZero (Residue A)] [CharZero (Residue B)]
    (hA : Henselian A) (hB : Henselian B) (hs : StrictMono s)
    (hf : ∀ z : E, Good ac.val bc.val r s z (f z))
    (hm : Maximal (Compatible ac bc r s) (E.subtype.prod f).range)
    (j : IsValuedEmbedding (A.comap E.subtype) A E.subtype) : Immediate j := by
  constructor
  · intro d
    obtain ⟨z,hz⟩ := maximalValues hA hB hs hf hm d
    have hn : z ≠ 0 := fun h => neZeroOfValue hz (congrArg E.subtype h)
    refine ⟨finiteValue _ (Units.mk0 z hn),?_⟩
    rw [valueMap_finiteValue, ← WithTop.coe_eq_coe, ← value_unit]
    exact hz
  · intro t
    obtain ⟨z,hz⟩ := maximalResidues hA hB hs hf hm t
    exact ⟨residue _ z,(residueMap_residue j z).trans hz⟩

open IntermediateField
set_option maxHeartbeats 1000000 in
theorem maximalTotal [CharZero (Residue A)] [CharZero (Residue B)]
    (hA : Henselian A) (hB : Henselian B) (hs : StrictMono s)
    (hf : ∀ z : E, Good ac.val bc.val r s z (f z))
    (hm : Maximal (Compatible ac bc r s) (E.subtype.prod f).range)
    {κ : Cardinal.{u}} (hk : HasCardinalLT K κ)
    (sat : letI := ValuedSyntax.divStructure B
           IsSaturated ValuedSyntax.divLanguage L κ) (x : K) : x ∈ E := by
  let V := A.comap E.subtype
  have hj : IsValuedEmbedding V A E.subtype := extends_iff_comap.mpr rfl
  have hi := maximalImmediate hA hB hs hf hm hj
  have hh := maximalHenselian hA hB hs hf hm
  have : CharZero (Residue V) := (residueMap hj).charZero
  let := f.toAlgebra
  let Ω := AlgebraicClosure K
  let u := IsScalarTower.toAlgHom E K Ω
  obtain ⟨W,hw⟩ := exists_extension A u.toRingHom
  have hW : IsValuedEmbedding A W u.toRingHom := hw
  have he : IsValuedEmbedding V W (algebraMap E Ω) := by
    intro a b
    exact (hj a b).trans (hW _ _)
  have him : ImmediateIntermediate V W u.fieldRange := by
    apply (immediate_criterion he u.fieldRange).mpr
    rintro _ ⟨y,rfl⟩ hy
    obtain ⟨z,hz⟩ := immediate_improve hj hi y (by rintro rfl; simp at hy)
    have ht := (transport_lt hW _ _).mpr hz
    rw [map_sub] at ht
    exact ⟨z,ht⟩
  by_contra hx
  have hn : u x ∉ Set.range (algebraMap E Ω) := by
    rintro ⟨y,hy⟩
    exact hx ((show (y : K) = x from u.injective hy) ▸ y.property)
  have hmem : u x ∈ u.fieldRange := ⟨x,rfl⟩
  have hB' : IsValuedEmbedding V B (algebraMap E L) := compatibleValued hs hf
  obtain ⟨_,y,_,i,_,hi',_,hang⟩ := immediateEmbedZero hh he hB' u.fieldRange him
    (u x) hmem hn (hk.of_injective E.subtype E.subtype.injective) sat
  let D := E⟮u x⟯
  let k : D →ₐ[E] u.fieldRange := inclusion (adjoin_simple_le_iff.mpr hmem)
  let g := u.equivFieldRange.symm.toAlgHom.comp k
  have hl (z : D) : u (g z) = (z : Ω) :=
    congrArg Subtype.val (u.equivFieldRange.apply_symm_apply (k z))
  have hg : IsValuedEmbedding (W.comap D.val.toRingHom) A g.toRingHom := by
    have hv : IsValuedEmbedding (W.comap D.val.toRingHom) W D.val.toRingHom :=
      extends_iff_comap.mpr rfl
    intro a b
    refine (hv a b).trans (Iff.trans ?_ (hW (g a) (g b)).symm)
    change _ ↔ Valued.Divides W (u (g a)) (u (g b))
    rw [hl,hl]
    rfl
  have eg : g.toRingHom.comp (algebraMap E D) = E.subtype := RingHom.ext (fun z => g.commutes z)
  have ei : i.toRingHom.comp (algebraMap E D) = f := RingHom.ext (fun z => i.commutes z)
  have ha := hang g.toRingHom hg ac bc r (fun z => by
    change r (ac.val (g (algebraMap E D z))) = bc.val (f z)
    rw [g.commutes]
    exact (hf z).2.symm)
  let z : D := AdjoinSimple.gen E (u x)
  have hz := maximalRange hf hm (maximalValues hA hB hs hf hm) _ _ _ hg hi' eg ei ha z
  exact hx ((show g z = x from u.injective (hl z)) ▸ hz)

/-- Extend a compatible ring of pairs to the graph of a total embedding.
Maximality simultaneously closes under fractions, side lifts, Henselization
and immediate transcendental extensions. -/
theorem extendGraph [CharZero (Residue A)] [CharZero (Residue B)]
    (hA : Henselian A) (hB : Henselian B) (hs : StrictMono s)
    {R : Subring (K × L)} (hR : Compatible ac bc r s R)
    {κ : Cardinal.{u}} (hk : HasCardinalLT K κ)
    (sat : letI := ValuedSyntax.divStructure B
           IsSaturated ValuedSyntax.divLanguage L κ) :
    ∃ f : K →+* L, (∀ z ∈ R, f z.1 = z.2) ∧
      (∀ x, Good ac.val bc.val r s x (f x)) ∧
      (∀ x, r (residue A x) = residue B (f x)) ∧ IsValuedEmbedding A B f := by
  obtain ⟨M,le,hm⟩ := maximalCompatible hR
  obtain ⟨E,f,hf,rfl⟩ := maximalField hm
  have total := maximalTotal hA hB hs hf hm hk sat
  let j : K →+* E := (RingHom.id K).codRestrict E total
  refine ⟨f.comp j,?_,fun x => hf (j x),fun x => compatibleResidue hs hf (j x),?_⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := le hz
    rfl
  · have he : IsValuedEmbedding (A.comap E.subtype) A E.subtype := extends_iff_comap.mpr rfl
    intro x y
    exact (he (j x) (j y)).symm.trans (compatibleValued hs hf _ _)

end Field

section Embedding
open VFSort RingTranslation
open JointFoundations.FND03.Valued (Residue Gamma Henselian)
open Valued.Lift (Good)
variable {K L : Type*} [Field K] [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    {ac : Angular A} {bc : Angular B}
    {r : Residue A →+* Residue B} {s : Gamma A →+ Gamma B}

private lemma ringMap {n} (f : K →+* L) (F : FirstOrder.ringFunc n) (x : Fin n → K) :
    f ((pureModel K).funMap F x) = (pureModel L).funMap F (fun i => f (x i)) := by
  cases F with
  | zero => exact map_zero f
  | one => exact map_one f
  | add => exact map_add f (x 0) (x 1)
  | mul => exact map_mul f (x 0) (x 1)
  | neg => exact map_neg f (x 0)

def triple (ac : Angular A) (bc : Angular B) (f : K →+* L)
    (r : Residue A →+* Residue B) (s : Gamma A →+ Gamma B) :
    Sorted.Map (denefPas A ac) (denefPas B bc)
  | field => f
  | residueField => r
  | group => WithTop.map s

lemma embedsTriple (hs : StrictMono s) {f : K →+* L}
    (hf : ∀ z, Good ac.val bc.val r s z (f z))
    (hr : ∀ z, r (Valued.residue A z) = Valued.residue B (f z)) :
    Embeds (triple ac bc f r s) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    cases t
    · exact f.injective
    · exact r.injective
    · exact hs.withTop_map.injective
  · intro n a t F x
    change Func true n a t at F
    cases F with
    | vf F => exact ringMap f F x
    | rf F => exact ringMap r F x
    | zero => exact show WithTop.map s (0 : WithTop (Gamma A)) = 0 by simp
    | infinity => rfl
    | add => exact WithTop.map_add s (x 0) (x 1)
    | neg =>
      change Fin 1 → WithTop (Gamma A) at x
      change WithTop.map s (-(x 0 : WithTop (Gamma A))) = -WithTop.map s (x 0)
      cases (x 0 : WithTop (Gamma A)) with
      | top => rfl
      | coe d => simp [← WithTop.LinearOrderedAddCommGroup.coe_neg]
    | val => exact (hf (x 0)).1.symm
    | res => exact hr (x 0)
    | ac => exact (hf (x 0)).2.symm
  · intro n a R x
    change Rel n a at R
    cases R
    exact hs.withTop_map.le_iff_le.symm

/-- All pairs obtained by evaluating the same field term on the two tuples. -/
def termPairs (x : Assignment (denefPas A ac) τ) (y : Assignment (denefPas B bc) τ) :
    Subring (K × L) where
  carrier := {z | ∃ t : T τ field, eval (denefPas A ac) x t = z.1 ∧
    eval (denefPas B bc) y t = z.2}
  zero_mem' := ⟨.app (.vf .zero) (fun i => i.elim0),rfl,rfl⟩
  one_mem' := ⟨.app (.vf .one) (fun i => i.elim0),rfl,rfl⟩
  add_mem' := by
    rintro _ _ ⟨t,h,k⟩ ⟨u,m,n⟩
    exact ⟨.app (.vf .add) ![t,u],congrArg₂ (· + ·) h m,congrArg₂ (· + ·) k n⟩
  mul_mem' := by
    rintro _ _ ⟨t,h,k⟩ ⟨u,m,n⟩
    exact ⟨.app (.vf .mul) ![t,u],congrArg₂ (· * ·) h m,congrArg₂ (· * ·) k n⟩
  neg_mem' := by
    rintro _ ⟨t,h,k⟩
    exact ⟨.app (.vf .neg) (fun _ => t),congrArg (fun z : K => -z) h,congrArg (fun z : L => -z) k⟩

def SideData (x : Assignment (denefPas A ac) τ) (y : Assignment (denefPas B bc) τ)
    (r : Residue A →+* Residue B) (s : Gamma A →+ Gamma B) : Prop :=
  StrictMono s ∧
  (∀ t : T τ residueField, r (eval (denefPas A ac) x t) = eval (denefPas B bc) y t) ∧
  (∀ t : T τ group, WithTop.map s (eval (denefPas A ac) x t) = eval (denefPas B bc) y t) ∧
  ∀ (n : ℕ) (a : Fin n → VFSort) (p : Formula DP a), p ∈ sides n a →
    ∀ (f : K →+* L) (v : Assignment (denefPas A ac) a),
      Holds (denefPas A ac) p v ↔ Holds (denefPas B bc) p (fun j => triple ac bc f r s _ (v j))

lemma compatiblePairs {x : Assignment (denefPas A ac) τ} {y : Assignment (denefPas B bc) τ}
    (h : SideData x y r s) : Compatible ac bc r s (termPairs x y) := by
  rintro z ⟨t,hx,hy⟩
  rw [← hx,← hy]
  exact ⟨(h.2.2.1 (.app .val (fun _ => t))).symm,
    (h.2.1 (.app (.ac rfl) (fun _ => t))).symm⟩

noncomputable abbrev angularModel (A : ValuationSubring K) (ac : Angular A) := expand sides (denefPas A ac)

theorem embedFromSides [CharZero (Residue A)] [CharZero (Residue B)]
    (hA : Henselian A) (hB : Henselian B)
    {x : Assignment (denefPas A ac) τ} {y : Assignment (denefPas B bc) τ}
    (h : SideData x y r s) {κ : Cardinal.{u}} (hk : HasCardinalLT K κ)
    (sat : letI := ValuedSyntax.divStructure B
           IsSaturated ValuedSyntax.divLanguage L κ) :
    ∃ f : Sorted.Map (angularModel A ac) (angularModel B bc), Embeds f ∧
      ∀ j, f _ (x j) = y j := by
  obtain ⟨f,he,hf,hr,_⟩ := extendGraph hA hB h.1 (compatiblePairs h) hk sat
  refine ⟨triple ac bc f r s, (expand_iff sides (triple ac bc f r s)).mpr
    ⟨embedsTriple h.1 hf hr,fun n a p hp => h.2.2.2 n a p hp f⟩,?_⟩
  have aux {d : VFSort} (t : T τ d) :
      triple ac bc f r s d (eval (denefPas A ac) x t) = eval (denefPas B bc) y t := by
    cases d with
    | field => exact he (_,_) ⟨t,rfl,rfl⟩
    | residueField => exact h.2.1 t
    | group => exact h.2.2.1 t
  exact fun j => aux (.var j)
end Embedding


section SideMaps
open Interpret RingTranslation
open JointFoundations.FND03.Valued (Residue Gamma)
variable {K L : Type*} [Field K] [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    {ac : Angular A} {bc : Angular B}
    {n : ℕ}

lemma totalSide {J : FirstOrder.Language.{0,0}} {X Y : Type*}
    [J.Structure X] [J.Structure Y] [Nonempty X] [Nonempty Y]
    {κ : Cardinal.{u}} (hk : HasCardinalLT X κ) (sat : IsSaturated J Y κ)
    {R : Set (X × Y)} (hR : BF.Good J R) :
    ∃ e : FirstOrder.Language.ElementaryEmbedding J X Y, ∀ x y, (x,y) ∈ R → e x = y := by
  have ub : ∀ c ⊆ {S | BF.Good J (M := X) (N := Y) S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ S ∈ {S | BF.Good J S}, ∀ D ∈ c, D ⊆ S := by
    intro c hc hd hn
    refine ⟨⋃₀ c,?_,fun _ h => Set.subset_sUnion_of_mem h⟩
    intro n x y h p
    obtain ⟨D,hD,sub⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hn
      hd.directedOn (Set.finite_range (fun j => (x j,y j))) (Set.range_subset_iff.mpr h)
    exact hc hD x y (fun j => sub (Set.mem_range_self j)) p
  obtain ⟨S,le,hS,hm⟩ := zorn_subset_nonempty _ ub R hR
  change BF.Good J S at hS
  have small : HasCardinalLT S κ := by
    apply hk.of_injective (fun p : S => p.val.1)
    intro p q he
    exact Subtype.ext (Prod.ext he ((hS.eq p.property q.property).mp he))
  have all (x : X) : ∃ y, (x,y) ∈ S := by
    obtain ⟨y,hy⟩ := hS.add sat small x
    exact ⟨y,hm hy (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  choose f hf using all
  exact ⟨⟨f,fun _ p x => (hS x (f ∘ x) (fun j => hf _) p).symm⟩,
    fun x y h => (hS.eq (hf x) (le h)).mp rfl⟩

lemma finiteArgs_iff (ac : Angular A) (l : List (Fin n)) (x : Fin n → WithTop (Gamma A)) :
    Holds (denefPas A ac) (finiteArgs l) x ↔ ∀ i ∈ l, x i ≠ ⊤ := by
  induction l with
  | nil => exact iff_of_true (fun h => h) (by simp)
  | cons j l ih =>
    erw [finiteArgs, holds_conj,ih]
    simp only [List.forall_mem_cons]
    rfl

lemma groupName_iff (ac : Angular A) (p : orderedGroup.Formula (Fin n))
    (x : Fin n → WithTop (Gamma A)) :
    letI := orderedModel (Gamma A)
    Holds (denefPas A ac) (groupName p) x ↔
      ∃ v : Fin n → Gamma A, (∀ j, x j = ↑(v j)) ∧ p.Realize v := by
  let := orderedModel (Gamma A)
  erw [groupName,holds_conj,finiteArgs_iff]
  constructor
  · rintro ⟨h,hp⟩
    have ex (j : Fin n) : ∃ v : Gamma A, x j = ↑v := by
      exact ⟨(x j).untop (h j (by simp)),(WithTop.coe_untop _ _).symm⟩
    choose v hv using ex
    refine ⟨v,hv,?_⟩
    rw [funext hv] at hp
    exact (lift_iff (vgActs A (fun _ => ac) (flag := true)) p v).mp hp
  · rintro ⟨v,hv,hp⟩
    rw [funext hv]
    exact ⟨fun _ _ => WithTop.coe_ne_top,(lift_iff (vgActs A (fun _ => ac) (flag := true)) p v).mpr hp⟩

lemma groupName_coe (ac : Angular A) (p : orderedGroup.Formula (Fin n))
    (v : Fin n → Gamma A) :
    letI := orderedModel (Gamma A)
    Holds (denefPas A ac) (groupName p) (fun j => (↑(v j) : WithTop (Gamma A))) ↔ p.Realize v := by
  let := orderedModel (Gamma A)
  refine (groupName_iff ac p _).trans ⟨?_, fun h => ⟨v,fun _ => rfl,h⟩⟩
  rintro ⟨w,hw,hp⟩
  exact (show w = v from funext fun j => WithTop.coe_eq_coe.mp (hw j).symm) ▸ hp

variable {x : Assignment (denefPas A ac) τ} {y : Assignment (denefPas B bc) τ}

abbrev SameAtoms (x : Assignment (denefPas A ac) τ) (y : Assignment (denefPas B bc) τ) :=
  QFAgree (M := angularModel A ac) (N := angularModel B bc) (τ := τ) x y

private def arg {d : VFSort} (t : T τ d) :
    Term (Sorted.expanded sides) (context (L := Sorted.expanded sides) τ []) d :=
  expandTerm sides ((show Ren (L := DP) τ (C τ []) from ⟨Sum.inl,fun _ => rfl⟩).term t)

private lemma argEval {d : VFSort} (t : T τ d) (x : Assignment (denefPas A ac) τ) :
    eval (angularModel A ac) (env (angularModel A ac) x (Γ := []) (fun j => j.elim0))
      (arg t) = eval (denefPas A ac) x t := by
  let r : Ren (L := DP) τ (C τ []) := ⟨Sum.inl,fun _ => rfl⟩
  let z := env (denefPas A ac) x (Γ := []) (fun j => j.elim0)
  have ok : r.OK x z := fun _ => HEq.rfl
  refine Eq.trans ?_ ((expandTerm_eval sides (angularModel A ac) z (r.term t)).trans (Ren.eval ok t))
  exact congrArg (fun w => eval (angularModel A ac) w (arg t)) (by funext j; cases j <;> rfl)

lemma namedAgree (h : SameAtoms x y) {a : Fin n → VFSort} {p : Formula DP a}
    (hp : Named n a p) (t : ∀ i, T τ (a i)) :
    Holds (denefPas A ac) p (fun j => eval (denefPas A ac) x (t j)) ↔
    Holds (denefPas B bc) p (fun j => eval (denefPas B bc) y (t j)) := by
  let q : Formula (Sorted.expanded sides) τ :=
    .rel (Sum.inr (⟨p,hp⟩ : sides n a)) (fun j => arg (t j))
  have e := h q trivial
  unfold q Holds at e
  simp only [Satisfies,argEval] at e
  exact e

lemma topAgree (h : SameAtoms x y) (t : T τ group) :
    (eval (denefPas A ac) x t : WithTop (Gamma A)) = (⊤ : WithTop (Gamma A)) ↔
      (eval (denefPas B bc) y t : WithTop (Gamma B)) = (⊤ : WithTop (Gamma B)) := by
  let inf : T τ group := .app .infinity (fun i => i.elim0)
  have e := h (.eq (arg t) (arg inf)) trivial
  unfold Holds at e
  simp only [Satisfies,argEval] at e
  exact e

lemma residueGraph (h : SameAtoms x y) :
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    BF.Good pureRing (M := Residue A) (N := Residue B)
      {z | ∃ t : T τ residueField, eval (denefPas A ac) x t = z.1 ∧
        eval (denefPas B bc) y t = z.2} := by
  let := pureModel (Residue A)
  let := pureModel (Residue B)
  intro m a b hab p
  choose t ht hu using hab
  have e := namedAgree h (.res p) t
  have ea : (fun j => eval (denefPas A ac) x (t j)) = a := funext ht
  have eb : (fun j => eval (denefPas B bc) y (t j)) = b := funext hu
  rw [ea,eb] at e
  exact (lift_iff (rfActs A (fun _ => ac) (flag := true)) p a).symm.trans
    (e.trans (lift_iff (rfActs B (fun _ => bc) (flag := true)) p b))

lemma valueGraph (h : SameAtoms x y) :
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    BF.Good orderedGroup (M := Gamma A) (N := Gamma B)
      {z | ∃ t : T τ group, eval (denefPas A ac) x t = (↑z.1 : WithTop (Gamma A)) ∧
        eval (denefPas B bc) y t = (↑z.2 : WithTop (Gamma B))} := by
  let := orderedModel (Gamma A)
  let := orderedModel (Gamma B)
  intro m a b hab p
  choose t ht hu using hab
  have e := namedAgree h (.val p) t
  have ea : (fun j => eval (denefPas A ac) x (t j)) = (fun j => (↑(a j) : WithTop (Gamma A))) := funext ht
  have eb : (fun j => eval (denefPas B bc) y (t j)) = (fun j => (↑(b j) : WithTop (Gamma B))) := funext hu
  rw [ea,eb] at e
  exact (groupName_coe ac p a).symm.trans (e.trans (groupName_coe bc p b))

set_option maxHeartbeats 900000 in
theorem getSides (h : SameAtoms x y) {κ : Cardinal.{u}} (hk : HasCardinalLT K κ)
    (sat : letI := ValuedSyntax.divStructure B
           IsSaturated ValuedSyntax.divLanguage L κ) :
    ∃ (r : Residue A →+* Residue B) (s : Gamma A →+ Gamma B), SideData x y r s := by
  let := pureModel (Residue A)
  let := pureModel (Residue B)
  let := orderedModel (Gamma A)
  let := orderedModel (Gamma B)
  have hr : HasCardinalLT (Residue A) κ := hk.of_surjective _ (Valued.residue_surj A)
  have hu : HasCardinalLT Kˣ κ := hk.of_injective _ Units.val_injective
  have hg : HasCardinalLT (Gamma A) κ := hu.of_surjective _ (Valued.finiteValue_surjective A)
  obtain ⟨sg,sr,_⟩ := saturation B κ sat
  obtain ⟨e,he⟩ := totalSide hr sr (residueGraph h)
  obtain ⟨g,hg⟩ := totalSide hg sg (valueGraph h)
  let r : Residue A →+* Residue B := {
    toFun := e
    map_zero' := e.map_fun FirstOrder.ringFunc.zero (fun j => j.elim0)
    map_one' := e.map_fun FirstOrder.ringFunc.one (fun j => j.elim0)
    map_add' := fun a b => e.map_fun FirstOrder.ringFunc.add ![a,b]
    map_mul' := fun a b => e.map_fun FirstOrder.ringFunc.mul ![a,b] }
  let s : Gamma A →+ Gamma B := {
    toFun := g
    map_zero' := g.map_fun GroupOp.zero (fun j => j.elim0)
    map_add' := fun a b => g.map_fun GroupOp.add ![a,b] }
  refine ⟨r,s,?_,fun t => he _ _ ⟨t,rfl,rfl⟩,?_,?_⟩
  · intro a b hab
    exact lt_of_le_not_ge ((g.map_rel Binary.symbol ![a,b]).mpr hab.le)
      (fun hba => hab.not_ge ((g.map_rel Binary.symbol ![b,a]).mp hba))
  · intro t
    have ht := topAgree h t
    generalize ha : eval (denefPas A ac) x t = a at ht ⊢
    generalize hb : eval (denefPas B bc) y t = b at ht ⊢
    change WithTop (Gamma A) at a
    change WithTop (Gamma B) at b
    cases a with
    | top => exact (ht.mp rfl).symm
    | coe a =>
      cases b with
      | top => exact False.elim (WithTop.coe_ne_top (ht.mpr rfl))
      | coe b =>
        exact congrArg (fun v : Gamma B => (↑v : WithTop (Gamma B))) (hg a b ⟨t,ha,hb⟩)
  · intro m a p hp f v
    change Named m a p at hp
    cases hp with
    | res q =>
      change Fin m → Residue A at v
      exact (lift_iff (rfActs A (fun _ => ac) (flag := true)) q v).trans
        ((e.map_formula q v).symm.trans
          (lift_iff (rfActs B (fun _ => bc) (flag := true)) q (e ∘ v)).symm)
    | val q =>
      change Fin m → WithTop (Gamma A) at v
      refine (groupName_iff ac q v).trans (Iff.trans ?_
        (groupName_iff bc q (fun j => WithTop.map s (v j))).symm)
      constructor
      · rintro ⟨w,hw,hwq⟩
        exact ⟨g ∘ w,fun j => by rw [hw]; rfl,(g.map_formula q w).mpr hwq⟩
      · rintro ⟨w,hw,hwq⟩
        have aux (j : Fin m) : ∃ t : Gamma A, v j = ↑t ∧ g t = w j := by
          specialize hw j
          cases h' : v j with
          | top => rw [h'] at hw; exact absurd hw (WithTop.coe_ne_top.symm)
          | coe t =>
            rw [h'] at hw
            exact ⟨t,rfl,WithTop.coe_eq_coe.mp hw⟩
        choose t ht heq using aux
        rw [← funext heq] at hwq
        exact ⟨t,ht,(g.map_formula q t).mp hwq⟩

theorem embedSmall [CharZero (Residue A)] [CharZero (Residue B)]
    (hA : Valued.Henselian A) (hB : Valued.Henselian B)
    (h : SameAtoms x y) {κ : Cardinal.{u}} (hk : HasCardinalLT K κ)
    (sat : letI := ValuedSyntax.divStructure B
           IsSaturated ValuedSyntax.divLanguage L κ) :
    ∃ f : Sorted.Map (angularModel A ac) (angularModel B bc), Embeds f ∧
      ∀ j, f _ (x j) = y j := by
  obtain ⟨r,s,hd⟩ := getSides h hk sat
  exact embedFromSides hA hB hd hk sat

end SideMaps

section Div
open FirstOrder
open ValuedSyntax
universe v
variable {I : Type v} {a : I → VFSort} {n : ℕ}

private def fieldTerm {W : Type v} (z : W → T a field) : divLanguage.Term W → T a field
  | .var j => z j
  | .func f t => .app (.vf f) (fun j => fieldTerm z (t j))

private lemma fieldEval {W : Type v} {K : Type u} [Field K] (A : ValuationSubring K) (ac : Angular A)
    (z : W → T a field) (b : Assignment (denefPas A ac) a) (v : W → K)
    (h : ∀ j, eval (denefPas A ac) b (z j) = v j) (t : divLanguage.Term W) :
    letI := divStructure A
    eval (denefPas A ac) b (fieldTerm z t) = t.realize v := by
  let := divStructure A
  induction t with
  | var j => exact h j
  | func f t ih =>
    simp only [fieldTerm,eval,ih,Language.Term.realize_func]
    rfl

private def divMore {J : Type v} (z : J ⊕ Fin n → T (C a Γ) field) :
    J ⊕ Fin (n+1) → T (C a (field::Γ)) field :=
  let w : Ren (L := DP) (C a Γ) (C a (field::Γ)) :=
    ⟨shift I _,shift_sort (L := DP) (τ := a) (Γ := Γ) field⟩
  Sum.elim (fun j => w.term (z (.inl j))) (Fin.lastCases
    (motive := fun _ => T (C a (field::Γ)) field)
    (Term.var (L := DP) (τ := C a (field::Γ)) (.inr 0))
    (fun j => w.term (z (.inr j))))

private def divTest (x y : T (C a Γ) field) : BFormula DP a Γ :=
  .rel .le ![.app .val (fun _ => x),.app .val (fun _ => y)]

private def divTr {J : Type v} : ∀ {m}, divLanguage.BoundedFormula J m → ∀ {G},
    (J ⊕ Fin m → T (C a G) field) → BFormula DP a G
  | _, .falsum, _, _ => .bot
  | _, .equal t q, _, z => .eq (fieldTerm z t) (fieldTerm z q)
  | _, .rel RingTranslation.Binary.symbol t, _, z => divTest (fieldTerm z (t 0)) (fieldTerm z (t 1))
  | _, .imp p q, _, z => .imp (divTr p z) (divTr q z)
  | _, .all p, _, z => .all field (divTr p (divMore z))

private lemma divSat {K : Type u} [Field K] (A : ValuationSubring K) (ac : Angular A)
    {J : Type v} (p : divLanguage.BoundedFormula J n) (z : J ⊕ Fin n → T (C a Γ) field)
    (b : Assignment (denefPas A ac) a) (e : Bound (denefPas A ac) Γ)
    (v : J → K) (w : Fin n → K)
    (h : ∀ j, eval (denefPas A ac) (env (denefPas A ac) b e) (z j) = Sum.elim v w j) :
    letI := divStructure A
    Satisfies (denefPas A ac) b (divTr p z) e ↔ p.Realize v w := by
  let := divStructure A
  induction p generalizing Γ with
  | falsum => rfl
  | equal t q =>
    rw [divTr,Satisfies,fieldEval A ac _ _ _ h,fieldEval A ac _ _ _ h]
    rfl
  | rel R t =>
    change RingTranslation.Binary _ at R
    cases R
    change (Valued.value A (eval _ (env _ b e) (fieldTerm z (t 0))) ≤
      Valued.value A (eval _ (env _ b e) (fieldTerm z (t 1)))) ↔ _
    erw [fieldEval A ac _ _ _ h,fieldEval A ac _ _ _ h]
    exact Valued.value_le_iff A _ _
  | imp p q ip iq => exact imp_congr (ip z e w h) (iq z e w h)
  | all p ih =>
    rw [divTr,Language.BoundedFormula.realize_all]
    have all (q : BFormula DP a (field :: Γ)) :
        Satisfies (denefPas A ac) b (.all field q) e ↔
          ∀ x : K, Satisfies (denefPas A ac) b q (cons _ x e) := by
      simp [BFormula.all,BFormula.neg,Satisfies]
      rfl
    rw [all]
    apply forall_congr'
    intro x
    apply ih
    let r : Ren (L := DP) (C a Γ) (C a (field::Γ)) :=
      ⟨shift I _,shift_sort (L := DP) (τ := a) (Γ := Γ) field⟩
    have ok : r.OK (env _ b e) (env _ b (cons _ x e)) := shift_env (s := field) b e x
    rintro (j|j)
    · exact (Ren.eval ok _).trans (h (.inl j))
    · cases j using Fin.lastCases
      · erw [divMore,Sum.elim_inr,Fin.lastCases_last,Sum.elim_inr,Fin.snoc_last]
        rfl
      · erw [divMore,Sum.elim_inr,Fin.lastCases_castSucc,Sum.elim_inr,Fin.snoc_castSucc]
        exact (Ren.eval ok _).trans (h (.inr _))

def divSentence (p : divLanguage.Sentence) : Sorted.Sentence DP :=
  divTr p (Sum.elim (fun j => j.elim) Fin.elim0)

lemma divSentence_iff {K : Type u} [Field K] (A : ValuationSubring K) (ac : Angular A)
    (p : divLanguage.Sentence) :
    letI := divStructure A
    Holds (denefPas A ac) (divSentence p) (fun j => j.elim) ↔ K ⊨ p := by
  let := divStructure A
  apply divSat
  rintro (j|j)
  · exact j.elim
  · exact j.elim0

private def numeral : ℕ → T (C (fun j : Empty => j.elim) []) residueField
  | 0 => .app (.rf .zero) (fun j => j.elim0)
  | n+1 => .app (.rf .add) ![numeral n,.app (.rf .one) (fun j => j.elim0)]

private lemma numeral_eval {K : Type u} [Field K] (A : ValuationSubring K) (ac : Angular A)
    (x : Assignment (denefPas A ac) (C (fun j : Empty => j.elim) [])) (m : ℕ) :
    eval (denefPas A ac) x (numeral m) = (m : Valued.Residue A) := by
  induction m with
  | zero => exact (Nat.cast_zero (R := Valued.Residue A)).symm
  | succ m ih =>
    rw [Nat.cast_succ,← ih]
    rfl

def residueZero (m n : ℕ) : Sorted.Sentence DP := (.eq (numeral m) (numeral n) : Sorted.Sentence DP).neg

lemma residueZero_iff {K : Type u} [Field K] (A : ValuationSubring K) (ac : Angular A)
    (m n : ℕ) : Holds (denefPas A ac) (residueZero m n) (fun j => j.elim) ↔
      (m : Valued.Residue A) ≠ n := by
  simp only [Holds,residueZero,BFormula.neg,Satisfies]
  erw [numeral_eval A ac _ m,numeral_eval A ac _ n]
  rfl

end Div

def pasTheory : Theory DP := {p | ∀ {K : Type u} [Field K] (A : ValuationSubring K)
    [CharZero (Valued.Residue A)], Valued.Henselian A → ∀ ac,
    Holds (denefPas A ac) p (fun j => j.elim)}

lemma standardModels {K : Type u} [Field K] (A : ValuationSubring K)
    [CharZero (Valued.Residue A)] (h : Valued.Henselian A) (ac : Angular A) :
    Models (denefPas A ac) pasTheory.{u} := fun _ hp => hp A h ac

theorem presentModel {M : Model.{0,0,u} DP} (h : Models M pasTheory.{u}) :
    ∃ (K : Type u) (_ : Field K) (A : ValuationSubring K) (ac : Angular A)
      (f : Sorted.Map (denefPas A ac) M), CharZero (Valued.Residue A) ∧ Valued.Henselian A ∧
      Embeds f ∧ ∀ s, Function.Surjective (f s) := by
  obtain ⟨S,hS⟩ := Interpret.sortedTheory.{u} true
  have hm : Models M S := by
    intro p hp
    apply h p
    intro K _ A _ _ ac
    exact (hS (denefPas A ac)).mpr
      ⟨K,inferInstance,A,fun _ => ac,fun _ x => x,
        ⟨fun _ => Function.injective_id,fun _ _ => rfl,fun _ _ => Iff.rfl⟩,
        fun _ => Function.surjective_id⟩ p hp
  obtain ⟨K,inst,A,c,f,hf,sf⟩ := (hS M).mp hm
  obtain ⟨ac, rfl⟩ : ∃ ac : Angular A, c = fun _ => ac := ⟨c rfl,by funext e; rfl⟩
  have hh : Models (denefPas A ac) pasTheory.{u} :=
    fun p hp => (Interpret.SortedVF.iso_truth f hf sf p).mpr (h p hp)
  refine ⟨K,inst,A,ac,f,?_,?_,hf,sf⟩
  · constructor
    intro m n he
    by_contra hne
    apply (residueZero_iff A ac m n).mp (hh _ ?_) he
    intro F _ D _ _ bc
    exact (residueZero_iff D bc m n).mpr (Nat.cast_injective.ne hne)
  · obtain ⟨σ,hσ⟩ := Interpret.hensel.{u}
    let := divStructure A
    apply (hσ A).2.mp
    constructor
    rintro _ ⟨n,rfl⟩
    apply (divSentence_iff A ac _).mp (hh _ ?_)
    intro F _ D _ hd bc
    let := divStructure D
    exact (divSentence_iff D bc _).mpr
      (((hσ D).2.mpr hd).realize_of_mem _ (Set.mem_range_self n))

open private consMap from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLogic
open private finiteWitness from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes

lemma isoElementary {J : Signature.{0,0}} {M N : Model.{0,0,u} J}
    {f : Sorted.Map M N} (hf : Embeds f) (onto : ∀ s, Function.Surjective (f s)) :
    Elementary f := by
  apply (elementary_iff_named f).mpr
  intro n a p x
  have aux {G} (q : BFormula J a G) (b : Bound M G) :
      Satisfies M x q b ↔ Satisfies N (fun j => f _ (x j)) q (fun j => f _ (b j)) := by
    induction q with
    | bot => rfl
    | eq t r => exact embeds_qf f hf x (.eq t r) trivial b
    | rel R t => exact embeds_qf f hf x (.rel R t) trivial b
    | imp p q ip iq => exact imp_congr (ip b) (iq b)
    | ex s p ih =>
      rw [Satisfies,Satisfies,(onto s).exists]
      apply exists_congr
      intro z
      rw [consMap]
      exact ih _
  have he := aux p (fun j => j.elim0)
  have ee : (fun j : Fin 0 => f (([] : List J.S).get j) (Fin.elim0 j)) =
      (fun j : Fin 0 => (Fin.elim0 j : N.D (([] : List J.S).get j))) := by
    funext j; exact j.elim0
  exact he.trans (iff_of_eq (congrArg (Satisfies N (fun j => f _ (x j)) p) ee))

section Saturation
open Filter FirstOrder
open scoped Cardinal
local notation "DPL" => Sorted.expanded sides
variable {K : Type u} [Field K] {A : ValuationSubring K} {ac : Angular A}
    {M : Model.{0,0,u} DP}

lemma liftIso {g : Sorted.Map (denefPas A ac) M} (hg : Embeds g)
    (onto : ∀ s, Function.Surjective (g s)) :
    Embeds (M := angularModel A ac) (N := expand sides M) g :=
  (expand_iff sides g).mpr ⟨hg,fun _ _ p _ x => elementary_apply g (isoElementary hg onto) x p⟩

private abbrev fields (X : Type u) := fun _ : X => VFSort.field

private lemma encodeParameter (ac : Angular A) (U : Set K)
    (p : divLanguage[[U]].Formula (Fin 1)) :
    letI := divStructure A
    ∃ q : Formula DPL (extend (fields U) field), ∀ v : Fin 1 → K,
      Holds (angularModel A ac) q
        (@push DPL U (fields U) (angularModel A ac) (fun j => j.val) field (v 0)) ↔
      p.Realize v := by
  let := divStructure A
  let a := extend (fields U) field
  let z : (U ⊕ Fin 1) ⊕ Fin 0 → T (C a []) field :=
    Sum.elim (Sum.elim (fun j => Term.var (L := DP) (τ := C a []) (.inl (some j))) (fun _ => Term.var (L := DP) (τ := C a []) (.inl none))) Fin.elim0
  let q : Formula DP a := divTr (Language.BoundedFormula.constantsVarsEquiv p) z
  refine ⟨expandFormula sides q,?_⟩
  intro v
  let b := @push DP U (fields U) (denefPas A ac) (fun j => j.val) field (v 0)
  refine (expandFormula_holds sides (angularModel A ac) q b).trans ?_
  refine Iff.trans ?_ (namesToVariables (L := divLanguage) v default p)
  apply divSat A ac _ z b
  rintro ((i|i)|i)
  · rfl
  · rw [Subsingleton.elim i 0]; rfl
  · exact i.elim0

private lemma divLimit {g : Sorted.Map (denefPas A ac) M} (hg : Embeds g)
    (onto : ∀ s, Function.Surjective (g s)) {κ : Cardinal.{u}}
    (sat : Saturated (expand sides M) κ) (U : Set K) (hu : HasCardinalLT U κ)
    {I : Type*} (D : Ultrafilter I) (v : I → Fin 1 → K) :
    letI := divStructure A
    ∃ w : Fin 1 → K, ∀ p : divLanguage[[U]].Formula (Fin 1),
      p.Realize w ↔ ∀ᶠ j in D.toFilter, p.Realize (v j) := by
  let := divStructure A
  let f : Sorted.Map (angularModel A ac) (expand sides M) := g
  let b : Assignment (expand sides M) (fields U) := fun j => f field j.val
  obtain ⟨y,hy⟩ := sortedLimitVars sat b hu D (s := field) (fun i => f field (v i 0))
  obtain ⟨w,hw⟩ := onto field y
  refine ⟨fun _ => w,?_⟩
  intro p
  obtain ⟨q,hq⟩ := encodeParameter ac U p
  have eq (v : Fin 1 → K) : p.Realize v ↔
      Holds (expand sides M) q (push _ b (s := field) (f field (v 0))) := by
    refine (hq v).symm.trans ((elementary_apply f (isoElementary (liftIso hg onto) onto) _ q).trans ?_)
    apply iff_of_eq
    congr 1
    funext j
    cases j <;> rfl
  refine (eq _).trans ?_
  change f field w = y at hw
  rw [hw]
  exact (hy q).trans (eventually_congr (Eventually.of_forall fun i => (eq _).symm))

theorem divSaturated {g : Sorted.Map (denefPas A ac) M} (hg : Embeds g)
    (onto : ∀ s, Function.Surjective (g s)) {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    (sat : Saturated (expand sides M) κ) :
    letI := divStructure A
    IsSaturated divLanguage K κ := by
  let := divStructure A
  refine ⟨hk,?_⟩
  intro U hu p
  let S := Language.Formula.equivSentence ⁻¹' p.toTheory
  have hs : IsPartialTypeOver divLanguage U S :=
    p.isMaximal.1.mono (Set.union_subset p.subset (Set.image_preimage_subset _ _))
  choose v hv using finiteWitness divLanguage[[U]] K S hs
  obtain ⟨w,hw⟩ := divLimit hg onto sat U hu (Ultrafilter.of atTop) v
  refine ⟨w,?_⟩
  apply SetLike.ext
  have inc : p.toTheory ⊆ ((namedTheory divLanguage U).typeOf w).toTheory := by
    intro q hq
    obtain ⟨r,rfl⟩ := Language.Formula.equivSentence.surjective q
    exact Language.Theory.CompleteType.formula_mem_typeOf.mpr
      ((hw r).mpr ((eventual_mem (⟨r,hq⟩ : S)).mono fun d hd => hv d _ hd))
  intro q
  exact ⟨fun h => by
    by_contra hn
    exact (((namedTheory divLanguage U).typeOf w).not_mem_iff q).mp
      (inc ((p.not_mem_iff q).mpr hn)) h,fun h => inc h⟩
end Saturation

section Finish
local notation "EL" => Sorted.expanded sides
open Cardinal
variable {M N : Model.{0,0,u} DP} {I : Type} {a : I → (EL).S}

private lemma mapPush {J : Signature.{0,0}} {P Q : Model.{0,0,u} J}
    {b : I → J.S} {f : Sorted.Map P Q} (hf : Embeds f)
    {x : Assignment P b} {y : Assignment Q b} (he : ∀ i, f _ (x i) = y i)
    {s : J.S} {z : P.D s} {w : Q.D s} (hz : f s z = w) :
    QFAgree (push P x z) (push Q y w) := by
  intro p hp
  have h := embeds_qf f hf (push P x z) p hp (fun j => j.elim0)
  refine h.trans ?_
  unfold Holds
  apply iff_of_eq
  congr 1
  · funext j
    cases j with
    | none => exact hz
    | some i => exact he i
  · funext j
    exact j.elim0

/-- The target may grow elementarily at each move. This permits using the
entire source field without a cardinality bound on the language. -/
private theorem witness (hM : Models M pasTheory.{u}) (hN : Models N pasTheory.{u})
    (x : Assignment (expand sides M) a) (y : Assignment (expand sides N) a)
    (h : QFAgree x y) (s : (EL).S) (z : M.D s) :
    ∃ (P : Model.{0,0,u} DP) (e : Sorted.Map (expand sides N) (expand sides P)),
      Models P pasTheory.{u} ∧ Elementary e ∧ ∃ w : P.D s,
        QFAgree (push (expand sides M) x z)
          (push (expand sides P) (τ := a) (fun j => e _ (y j)) w) := by
  obtain ⟨K,k,A,ac,f,ca,ha,hf,sf⟩ := presentModel hM
  let κ := Order.succ (max (#K) ℵ₀)
  have hk : HasCardinalLT K κ := (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr
    (lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _))
  have hκ : ℵ₀ ≤ κ := (le_max_right _ _).trans (Order.le_succ _)
  obtain ⟨U,hU⟩ := expansionTheory.{0,0,u} sides pasTheory.{u}
  obtain ⟨Q,e,ee,sat⟩ := satExtension (expand sides N) κ hκ
  have hQ := models_of_elementary ee ((hU _).mpr ⟨N,hN,rfl⟩)
  obtain ⟨P,hP,rfl⟩ := (hU Q).mp hQ
  obtain ⟨L,l,B,bc,g,cb,hb,hg,sg⟩ := presentModel hP
  let F : Sorted.Map (angularModel A ac) (expand sides M) := f
  let G : Sorted.Map (angularModel B bc) (expand sides P) := g
  have ef : Embeds F := liftIso hf sf
  have eg : Embeds G := liftIso hg sg
  choose X hx using fun j => sf (a j) (x j)
  choose Y hy using fun j => sg (a j) (e _ (y j))
  have hxy : SameAtoms (τ := a) (ac := ac) (bc := bc) X Y := by
    intro p hp
    have ex := elementary_apply F (isoElementary ef sf) (τ := a) X p
    have ey := elementary_apply G (isoElementary eg sg) (τ := a) Y p
    have fx : (fun i => F (a i) (X i)) = x := funext hx
    have gy : (fun i => G (a i) (Y i)) = (fun j => e _ (y j)) := funext hy
    rw [fx] at ex
    rw [gy] at ey
    exact ex.trans ((h p hp).trans ((elementary_apply e ee y p).trans ey.symm))
  obtain ⟨i,hi,ei⟩ := embedSmall ha hb hxy hk (divSaturated hg sg hκ sat)
  obtain ⟨u,hu⟩ := sf s z
  refine ⟨P,e,hP,ee,G s (i s u),?_⟩
  have h1 := mapPush ef (x := X) (y := x) hx (s := s) (z := u) (w := z) hu
  have h2 := mapPush hi (x := X) (y := Y) ei (s := s) (z := u) rfl
  have h3 := mapPush eg (x := Y) (y := fun j => e _ (y j)) hy (s := s) (z := i s u) rfl
  exact fun p hp => (h1 p hp).symm.trans ((h2 p hp).trans (h3 p hp))

open private envMap from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLogic

private theorem matchFormula {G : List (EL).S} (p : BFormula EL a G)
    (hM : Models M pasTheory.{u}) (hN : Models N pasTheory.{u})
    (x : Assignment (expand sides M) a) (y : Assignment (expand sides N) a)
    (b : Bound (expand sides M) G) (d : Bound (expand sides N) G)
    (h : QFAgree (env _ x b) (env _ y d)) :
    Satisfies (expand sides M) x p b ↔ Satisfies (expand sides N) y p d := by
  induction p generalizing M N with
  | bot => rfl
  | eq t r =>
    exact qfRename x y b d _ _ ⟨Sum.inl,fun _ => rfl⟩ (fun _ => HEq.rfl)
      (fun _ => HEq.rfl) h (.eq t r) trivial
  | rel R t =>
    exact qfRename x y b d _ _ ⟨Sum.inl,fun _ => rfl⟩ (fun _ => HEq.rfl)
      (fun _ => HEq.rfl) h (.rel R t) trivial
  | imp p q ip iq =>
    exact imp_congr (ip hM hN x y b d h) (iq hM hN x y b d h)
  | @ex G s p ih =>
    have forward {X Y : Model.{0,0,u} DP} (hx : Models X pasTheory.{u})
        (hy : Models Y pasTheory.{u}) (v : Assignment (expand sides X) a)
        (w : Assignment (expand sides Y) a) (c : Bound (expand sides X) G)
        (k : Bound (expand sides Y) G) (hv : QFAgree (env _ v c) (env _ w k)) :
        Satisfies (expand sides X) v (.ex s p) c → Satisfies (expand sides Y) w (.ex s p) k := by
      rw [Satisfies]
      rintro ⟨z,hz⟩
      obtain ⟨P,e,hP,ee,t,ht⟩ := witness hx hy _ _ hv s z
      apply (elementary_bounded e ee (.ex s p) w k).mpr
      rw [Satisfies]
      refine ⟨t,(ih hx hP v _ (cons _ z c) _ ?_).mp hz⟩
      apply qfCons
      rw [envMap]
      exact ht
    exact ⟨forward hM hN x y b d h,forward hN hM y x d b (fun q hq => (h q hq).symm)⟩

/-- Relative quantifier elimination for Henselian angular-component fields
of residue characteristic zero. -/
theorem relativeQE : relativeQEType.{u} := by
  apply relativeQE_of_agreement pasTheory.{u} (fun A _ h ac => standardModels A h ac)
  intro M N hM hN n a x y h p
  apply matchFormula p hM hN x y
  let r : Ren (L := EL) (Ctx (L := EL) a []) a :=
    ⟨Sum.elim id Fin.elim0, by rintro (j|j); exact rfl; exact j.elim0⟩
  have ok (X : Model.{0,0,u} EL) (z : Assignment X a) :
      r.OK (env X z (Γ := []) (fun j => j.elim0)) z := by
    rintro (j|j)
    · rfl
    · exact j.elim0
  intro q hq
  exact (reindex_holds r q _ _ (ok (expand sides M) x)).symm.trans
    ((h (reindex r q) (renameQF q hq _)).trans (reindex_holds r q _ _ (ok (expand sides N) y)))

end Finish
end JointFoundations.FND03.Pas
