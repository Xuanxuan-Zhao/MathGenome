import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RetainedCompacta
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_05b
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_11a
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.RetainedCompacta
open FND05 Lightface SequenceTrees C05_01 C05_02 FastCodes PartialNames C05_05a
open FND04.PairData FND04.Pair Oracle Analytic C02_01 Spaces
open private transportSigma from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResidualCodes
open private evenBit oddBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
universe u v
set_option maxHeartbeats 350000
variable {z : Base} {m r : ℕ}

lemma oldRead (z : Base) (x : Baire) (n t : ℕ) :
    Reads (base z x) (fun _ : Args n t => oracle z) := by
  let E := ctx (base z x) n t
  apply (((C.last E).map Primrec.nat_double).map Primrec.nat_double).query.eq
  intro a
  simp [E,ctx,Env.more,inputOracle,characteristic,evenBit,base,oracle]

lemma pointRead (z : Base) (x : Baire) (n t : ℕ) :
    RC (ctx (base z x) n t) (fun _ => x) := by
  let E := ctx (base z x) n t
  let D : Env ℕ := ⟨fun _ => oracle (base z x),id⟩
  have c := (C.input D).readReal (Z := fun _ => oracle z) (w := fun _ => x) (fun _ => rfl)
  apply C.subst (E := E.more) c Prod.snd (C.last E)
  apply ((C.last E.more).map Primrec.nat_double).query.eq
  intro a
  simp [D,E,ctx,Env.more,inputOracle,characteristic,evenBit]

lemma recursiveC (w : Base) (P : Lightface.Relation m r) :
    RecursiveTest w P ↔ C (ctx w m r) (fun a => truth (P a.1 a.2)) := by
  constructor
  · rintro ⟨e,h⟩
    exact (C.const _ e).run (C.input _) (fun a => h a.1 a.2)
  · intro h
    obtain ⟨k,hk⟩ := h.program
    exact ⟨k,fun a y => hk (a,y)⟩

lemma liftTest {w : Base} (read : Reads w (fun _ : Args m r => oracle z)) {P : Lightface.Relation m r} (h : RecursiveTest z P) :
    RecursiveTest w P := by
  rw [recursiveC] at h ⊢
  let E := ctx w m r
  have g : Reads w (fun a : Args m r => graph (real a.2)) :=
    by
      apply ((C.last E).map Primrec.nat_double_succ).query.eq
      intro a
      simp [E,ctx,Env.more,inputOracle,characteristic,oddBit,real]
  exact C.subst h id (C.input E) (joinRC read g)

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X]
  [mx : MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

lemma canon (D : Presented.Data X) : Measurable (Presented.canonical D) := by
  rw [show mx = borel X from BorelSpace.measurable_eq]
  exact (D03_01.canonicalMeas D).1

def mix (E : Presented.Data X) (D : Presented.Data Y) (p : X × Y) : Baire :=
  fun i => pairT (Presented.canonical E p.1 i) (Presented.canonical D p.2 i)

lemma sections (E : Presented.Data X) (D : Presented.Data Y)
    (P : Set (X × Y)) (hp : MeasurableSet P) :
    ∃ z, Available z D ∧ ∀ x, Available (base z (Presented.canonical E x)) D ∧
      Presented.Delta11 (base z (Presented.canonical E x)) D (sectionAt P x) := by
  have hm : Measurable (mix E D) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_of_countable (fun p : ℕ × ℕ => pairT p.1 p.2)).comp
      (((measurable_pi_apply i).comp ((canon E).comp measurable_fst)).prodMk
       ((measurable_pi_apply i).comp ((canon D).comp measurable_snd)))
  have inj : Function.Injective (mix E D) := by
    intro a b h
    apply Prod.ext
    · apply (D03_01.canonicalMeas E).2
      exact funext fun i => by simpa [mix,(projections _ _).1] using congrArg fstT (congrFun h i)
    · apply (D03_01.canonicalMeas D).2
      exact funext fun i => by simpa [mix,(projections _ _).2] using congrArg sndT (congrFun h i)
  let A := fun b : Bool => if b then P else Pᶜ
  have ha : ∀ b, MeasurableSet (A b) := by rintro (_|_); exact hp.compl; exact hp
  choose T ht using fun b => D03_01.treeCode (analytic_image hm (analytic_of_borel (ha b)))
  obtain ⟨Z,hZ,hT⟩ := D03_01.parameter D T
  refine ⟨some Z,Or.inl hZ,fun x => ⟨Or.inl ⟨liftTest (oldRead _ _ _ _) hZ.1,liftTest (oldRead _ _ _ _) hZ.2⟩,?_⟩⟩
  let q := Presented.canonical E x
  have s (b : Bool) : Presented.Sigma11 (base (some Z) q) D (sectionAt (A b) x) := by
    have h := transportSigma (oldRead (some Z) q)
      ((trees (some Z) (projects (T b))).mpr ⟨T b,hT b,rfl⟩)
    refine ⟨_,mapSigma (m := 0) (r := 1) h (fun _ _ => Fin.elim0)
      (fun _ w => one (fun i => pairT (q i) (w 0 i))) (C.const _ _)
      (by apply combine; intro j; exact C.pair (pointRead _ _ 0 1) (parts _ 0 1 0)),?_⟩
    intro y
    rw [ht]
    exact ⟨fun h => ⟨(x,y),h,rfl⟩,fun ⟨p,h,e⟩ => show (x,y) ∈ A b from (inj (show mix E D p = mix E D (x,y) from e)) ▸ h⟩
  exact ⟨s true,s false⟩

lemma realize {P : Lightface.Relation 1 r} (h : Sigma11 z P)
    {e : X → ℕ} (he : Measurable e) {w : X → Reals r} (hw : ∀ j, Measurable fun x => w x j) :
    analytic {x | P (one (e x)) (w x)} := by
  obtain ⟨T,_,rfl⟩ := (trees z P).mp h
  let L (p : X × Baire) := rows (Fin.cons p.2 (w p.1) : Reals (r+1))
  let S := {p : X × Baire | L p ∈ body (T (one (e p.1)))}
  have hs : MeasurableSet S := by
    have eq : S = ⋂ n : ℕ, {p | SequenceTrees.initial (L p) n ∈ (T (one (e p.1))).val} := by
      ext p
      simp [S,body]
    rw [eq]
    apply MeasurableSet.iInter
    intro n
    let f (p : X × Baire) : ℕ × (Fin n → Numbers (r+1)) :=
      (e p.1,fun i => L p i.val)
    have hf : Measurable f := by
      apply (he.comp measurable_fst).prodMk
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      cases j using Fin.cases with
      | zero => exact (measurable_pi_apply i.val).comp measurable_snd
      | succ j => exact (measurable_pi_apply i.val).comp ((hw j).comp measurable_fst)
    exact hf (Set.to_countable {p : ℕ × (Fin n → Numbers (r+1)) |
      List.ofFn p.2 ∈ (T (one p.1)).val}).measurableSet
  have eq : {x | projects T (one (e x)) (w x)} = Prod.fst '' S := by
    ext x
    exact ⟨fun ⟨y,t⟩ => ⟨(x,y),t,rfl⟩,fun ⟨⟨_,y⟩,t,rfl⟩ => ⟨y,t⟩⟩
  rw [eq]
  exact analytic_projection (analytic_of_borel hs)

lemma inter {A B : Set X} (a : analytic A) (b : analytic B) : analytic (A ∩ B) := by
  let S : Bool → Set X := fun i => if i then A else B
  have e : A ∩ B = ⋂ i, S i := by ext; simp [S,and_comm]
  rw [e]
  exact analytic_iInter (by rintro (_|_); exact b; exact a)

lemma union {A B : Set X} (a : analytic A) (b : analytic B) : analytic (A ∪ B) := by
  let S : Bool → Set X := fun i => if i then A else B
  have e : A ∪ B = ⋃ i, S i := by ext; simp [S,or_comm]
  rw [e]
  exact analytic_iUnion (by rintro (_|_); exact b; exact a)

variable (E : Presented.Data X) (D : Presented.Data Y)

def hit (z : Base) (b : Prop) : Set (X × ℕ × Y) :=
  {p | ∃ c, PartialNames.run z p.2.1 (Presented.canonical E p.1) c ∧
    (p.2.2 ∈ K D c ↔ b)}

lemma hitAnalytic (hd : Available z D) (b : Prop) : analytic (hit E D z b) := by
  obtain ⟨P,hp,p⟩ := membership z D hd
  have mem := arithSub (m := 1) (r := 3) hp (fun _ => Fin.elim0)
    (fun a => ![a.2 0,a.2 2]) (C.const _ _) (by
      apply combine
      intro i
      fin_cases i
      · exact parts z 1 3 0
      · exact parts z 1 3 2)
  have test : Arithmetic (m := 1) (r := 3) z
      (fun _ w => (P Fin.elim0 ![w 0,w 2] ↔ b)) := by
    by_cases h : b
    · simp only [h,iff_true]; exact mem
    · simp only [h,iff_false]; exact Arith.neg mem
  have s := (tests z (0 : Fin 2) _ test).2
  let w := fun t : X × ℕ × Y => ![Presented.canonical E t.1,Presented.canonical D t.2.2]
  have hw : ∀ i, Measurable fun t => w t i := by
    intro i
    fin_cases i
    · exact (canon E).comp measurable_fst
    · exact (canon D).comp (measurable_snd.comp measurable_snd)
  have a := realize s (measurable_fst.comp measurable_snd) hw
  refine Eq.mp (congrArg analytic ?_) a
  ext t
  apply exists_congr
  intro c
  exact and_congr Iff.rfl (iff_congr (p c t.2.2).symm Iff.rfl)

def allowed (z : Base) (P : Set (X × Y)) : Set (X × ℕ) :=
  {p | V z p.2 (Presented.canonical E p.1) ∧
    ∀ y, (p.1,p.2,y) ∈ hit E D z True → (p.1,y) ∈ P}

lemma allowedCo (hd : Available z D) {P : Set (X × Y)} (hp : MeasurableSet P) :
    coanalytic (allowed E D z P) := by
  let A : Set (X × ℕ) := {p | ¬ V z p.2 (Presented.canonical E p.1)}
  have a : analytic A := realize (validity (m := 0) z (0 : Fin 1)) measurable_snd
    (w := fun p _ => Presented.canonical E p.1) (fun _ => (canon E).comp measurable_fst)
  let B : Set ((X × ℕ) × Y) := {p | (p.1.1,p.1.2,p.2) ∈ hit E D z True ∧ (p.1.1,p.2) ∉ P}
  have b : analytic B := inter
    (analytic_preimage (f := fun p : (X × ℕ) × Y => (p.1.1,p.1.2,p.2))
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (hitAnalytic E D hd True))
    (analytic_of_borel (hp.compl.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have eq : (allowed E D z P)ᶜ = A ∪ Prod.fst '' B := by
    ext t
    simp [allowed,A,B,Set.mem_image,Prod.exists,imp_iff_not_or]
  rw [coanalytic_iff,eq]
  exact union a (analytic_projection b)

lemma hitValue {x : X} {e : ℕ} {c : Baire}
    (h : value z e (Presented.canonical E x) c) (y : Y) (b : Prop) :
    (x,e,y) ∈ hit E D z b ↔ (y ∈ K D c ↔ b) := by
  constructor
  · rintro ⟨d,hd,m⟩
    have eq : d = c := (defined h.1).unique ⟨h.1,hd⟩ h
    exact eq ▸ m
  · exact fun m => ⟨c,h.2,m⟩

lemma covering {P : Set (X × Y)}
    (hs : ∀ x, Available (base z (Presented.canonical E x)) D ∧
      Presented.Delta11 (base z (Presented.canonical E x)) D (sectionAt P x))
    (hc : ∀ x, ∃ L : ℕ → Set Y, (∀ n, IsCompact (L n)) ∧ sectionAt P x = ⋃ n, L n) :
    D03_11a.Covers P (allowed E D z P) (hit E D z False) := by
  intro x y hy
  obtain ⟨c,hc',m,sub⟩ := C05_05b.cover _ D (hs x).1 _ (hs x).2 (hc x) y hy
  obtain ⟨e,h⟩ := ((enumeration z (Presented.canonical E x)).2 c).mp hc'
  refine ⟨e,⟨h.1,fun t ht => sub (((hitValue E D h t True).mp ht).mpr trivial)⟩,?_⟩
  exact fun t => ((hitValue E D h y False).mp t).mp m

include E D in
lemma retain (P : Set (X × Y)) (hp : MeasurableSet P)
    (hc : ∀ x, ∃ L : ℕ → Set Y, (∀ n, IsCompact (L n)) ∧ sectionAt P x = ⋃ n, L n) :
    ∃ R : ℕ → Set (X × Y), (∀ e, MeasurableSet (R e)) ∧
      (∀ e x, IsCompact (sectionAt (R e) x)) ∧ P = ⋃ e, R e := by
  classical
  obtain ⟨w,hd,hs⟩ := sections E D P hp
  obtain ⟨B,sub,hB,cov⟩ := D03_11a.classicalShrink P _ _ (analytic_of_borel hp)
    (allowedCo E D hd hp) (hitAnalytic E D hd False) (covering E D hs hc)
  have mb : MeasurableSet B := by rwa [@BorelSpace.measurable_eq (X × ℕ) _ _ _]
  let R := fun e : ℕ => {p : X × Y | (p.1,e) ∈ B ∧ (p.1,e,p.2) ∈ hit E D w True}
  refine ⟨R,?_,?_,?_⟩
  · intro e
    have a : MeasurableSet {p : X × Y | (p.1,e) ∈ B} :=
      mb.preimage (measurable_fst.prodMk measurable_const)
    have b (t : Prop) : analytic {p : X × Y | (p.1,e,p.2) ∈ hit E D w t} :=
      analytic_preimage (f := fun p : X × Y => (p.1,e,p.2))
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) (hitAnalytic E D hd t)
    rw [@BorelSpace.measurable_eq (X × Y) _ _ _,D03_01.borelTest]
    refine ⟨inter (analytic_of_borel a) (b True),?_⟩
    have eq : (R e)ᶜ = {p : X × Y | (p.1,e) ∈ B}ᶜ ∪
        {p : X × Y | (p.1,e,p.2) ∈ hit E D w False} := by
      ext ⟨x,y⟩
      by_cases h : (x,e) ∈ B
      · obtain ⟨c,t,_⟩ := defined (sub h).1
        simp [R,h,hitValue E D t]
      · simp [R,h]
    rw [eq]
    exact union (analytic_of_borel a.compl) (b False)
  · intro e x
    by_cases h : (x,e) ∈ B
    · obtain ⟨c,t,_⟩ := defined (sub h).1
      have eq : sectionAt (R e) x = K D c := by
        ext y
        simp [sectionAt,R,h,hitValue E D t]
      rw [eq]
      exact compact D c
    · have eq : sectionAt (R e) x = ∅ := by ext; simp [sectionAt,R,h]
      rw [eq]
      exact isCompact_empty
  · ext ⟨x,y⟩
    rw [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨e,he,hn⟩ := cov x y h
      obtain ⟨c,t,_⟩ := defined (sub he).1
      refine ⟨e,he,?_⟩
      simp [hitValue E D t] at hn ⊢
      exact hn
    · rintro ⟨e,he,hy⟩
      exact (sub he).2 y hy

theorem cover : Expected.cover.{u,v} := by
  intro X Y _ _ _ _ _ _ P hp hc
  letI := upgradeStandardBorel X
  cases isEmpty_or_nonempty (X × Y) with
  | inl h =>
    refine ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun _ _ => isCompact_empty,?_⟩
    ext p
    exact isEmptyElim p
  | inr h =>
    obtain ⟨⟨x,y⟩⟩ := h
    letI : Nonempty X := ⟨x⟩
    letI : Nonempty Y := ⟨y⟩
    obtain ⟨E,_⟩ := D03_01.presentation X
    obtain ⟨D,_⟩ := D03_01.presentation Y
    exact retain E D P hp hc

end
end PC2D1.FND06.RetainedCompacta
