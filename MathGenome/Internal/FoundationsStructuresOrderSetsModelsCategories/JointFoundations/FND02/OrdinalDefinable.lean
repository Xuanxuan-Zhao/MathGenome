import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDefinable
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Truth Core.ClassRec Codes Codes.Grid Reflection
namespace Core.OD
open private extSet two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private makeSeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
  {P : Programs} {V : Rel 0} {α : Type}
local notation "N" => Num E o
local notation "η" => D.ops.num
abbrev rel (E : M → M → Prop) (p : Rel 0) := instanceRel E p Fin.elim0

def atRel (p : Rel 0) (x y : α) : Form α :=
  Formula.relabel (fun i => i.elim y (fun j => j.elim x Fin.elim0)) p

theorem relSpec (p : Rel 0) (v : α → M) (x y : α) :
    satisfies E (atRel p x y) v ↔ rel E p (v x) (v y) := by
  let _ := interpret E
  refine Formula.realize_relabel.trans (iff_of_eq ?_)
  unfold rel instanceRel satisfies
  congr 1
  funext i
  rcases i with _|(_|j)
  · rfl
  · rfl
  · exact Fin.elim0 j

theorem ordinalSpec (v : α → M) (x : α) :
    satisfies E (ordinal x) v ↔ isOrdSet E (v x) := (ordinalRealize E v x).2.1

def atSat (P : Programs) (m e c s : α) : Form α :=
  Formula.relabel ![m,e,m,c,s] (satisfaction P false 0 1 2 3 4)

theorem atSatSpec (v : α → M) (m e c s : α) :
    satisfies E (atSat P m e c s) v ↔ TrueAt E P false (v m) (v e) (v m) (v c) (v s) := by
  let _ := interpret E
  refine Formula.realize_relabel.trans (iff_of_eq ?_)
  unfold TrueAt satisfies
  congr 1
  funext x
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))) x

variable (C : Context D P)
include C

local notation "up2" x:max => (some (some x))
local notation "up3" x:max => (some (some (some x)))
local notation "up4" x:max => (some (some (some (some x))))
local notation "up5" x:max => (some (some (some (some (some x)))))
local notation "up6" x:max => (some (some (some (some (some (some x))))))
local notation "up7" x:max => (some (some (some (some (some (some (some x)))))))
local notation "up8" x:max => (some (some (some (some (some (some (some (some x))))))))

def fitForm (P : Programs) (c n : α) : Form α :=
  exist (omegaForm none ⊓ bex none (empty none ⊓
    bex (some none) (bex (up2 none)
      (Core.eq (some none) (up4 c) ⊓
       (Core.eq none (up4 n) ⊓
        bex (up3 none) (call P .pair (up4 none)
          (some none) (up2 none) (some none) none ⊓
          sectionForm P false (up4 none) (up3 none) none))))))

theorem fitSpec (v : α → M) (c n : α) :
    satisfies E (fitForm P c n) v ↔ ∃ a b : N, v c = a.val ∧ v n = b.val ∧
      D.accepts false D.ops.zero a ∧ ¬ E (D.ops.succ b).val (width D a).val := by
  rw [fitForm,withOmega C]
  simp only [sat_bex,Option.elim,subEx (E := E) (o := o),sat_inf,sat_eq,call_clause]
  refine exists_congr fun a => exists_congr fun b =>
    and_congr (eq_comm) (and_congr (eq_comm) ?_)
  have u := C.R .pair b a b
  simp only [u,Machine.exec,Subtype.val_inj,exists_eq_left]
  exact (section_clause C.H C.Lw C.R false _ _ _ _ (D.ops.pair b a) rfl rfl rfl).trans
    (by simp only [Machine.sectionOK,C.Lw.fst,C.Lw.snd,Truth.width])

def agF (i f g : α) : Form α :=
  univ ((mem none (some i)).imp (univ ((Core.eval (up2 f) (some none) none).imp (Core.eval (up2 g)
      (some none) none))))

theorem agFSpec (v : α → M) (i f g : α) :
    satisfies E (agF i f g) v ↔
    agree E (v i) (v f) (v g) := by
  simp only [agF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,agree]

def lexF (n f g : α) : Form α :=
  exist ((mem none (some n) ⊓
    (agF none (some f) (some g) ⊓
    exist (exist ((Core.eval (up3 f) (up2 none) (some none) ⊓
    (Core.eval (up3 g) (up2 none) none ⊓
    mem (some none) none)))))))

theorem lexFSpec (v : α → M) (n f g : α) :
    satisfies E (lexF n f g) v ↔
    lex E (v n) (v f) (v g) := by
  simp only [lexF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,agFSpec C,lex]

def earlyF (a c n f b d k g : α) : Form α :=
  (mem a b ⊔
    (Core.eq a b ⊓
    (mem c d ⊔
    (Core.eq c d ⊓
    (mem n k ⊔
    (Core.eq n k ⊓
    lexF n f g))))))

theorem earlyFSpec (v : α → M) (a c n f b d k g : α) :
    satisfies E (earlyF a c n f b d k g) v ↔
    earlier E ⟨(v a),(v c),(v n),(v f)⟩ ⟨(v b),(v d),(v k),(v g)⟩ := by
  simp only [earlyF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,lexFSpec C,earlier]

def packF (a c n f p : α) : Form α :=
  exist (exist ((pair (up2 a) (up2 c) (some none) ⊓
    (pair (up2 n) (up2 f) none ⊓
    pair (some none) none (some (some p))))))

theorem packFSpec (v : α → M) (a c n f p : α) :
    satisfies E (packF a c n f p) v ↔
    pack E ⟨(v a),(v c),(v n),(v f)⟩ (v p) := by
  simp only [packF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,pack]

def graphF (m e : α) : Form α :=
  (structureForm false m e m ⊓
    univ (univ ((mem (some none) (up2 m)).imp ((mem none (up2 m)).imp ((Core.eval (up2 e) (some
      none) none).iff (mem (some none) none))))))

theorem graphFSpec (v : α → M) (m e : α) :
    satisfies E (graphF m e) v ↔
    membershipGraph E (v m) (v e) := by
  simp only [graphF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,structSpec,membershipGraph]

def solF (P : Programs) (w m e c n f y : α) : Form α :=
  (mem y m ⊓
    exist ((mapEntry (some w) (some m) none ⊓
    (agF (some n) (some f) none ⊓
    (Core.eval none (some n) (some y) ⊓
    atSat P (some m) (some e) (some c) none)))))

theorem solFSpec (v : α → M) (w m e c n f y : α) :
    satisfies E (solF P w m e c n f y) v ↔
    solution E P (v w) (v m) (v e) (v c) (v n) (v f) (v y) := by
  simp only [solF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,satMap C,agFSpec C,atSatSpec,solution]

def admF (P : Programs) (V : Rel 0) (a c n f : α) : Form α :=
  (fitForm P c n ⊓
    exist ((atRel V (some a) none ⊓
    (mapEntry (some n) none (some f) ⊓
    univ (univ ((Core.eval (up3 f) (some none) none).imp (ordinal none)))))))

theorem admFSpec (v : α → M) (a c n f : α) :
    satisfies E (admF P V a c n f) v ↔
    admissible E D (rel E V) ⟨(v a),(v c),(v n),(v f)⟩ := by
  simp only [admF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,fitSpec C,relSpec,satMap C,ordinalSpec,admissible,← exists_and_right,and_assoc]

def descF (P : Programs) (V : Rel 0) (a c n f x : α) : Form α :=
  (admF P V a c n f ⊓
    exist ((omegaForm none ⊓
    exist (exist ((atRel V (up3 a) (some none) ⊓
    (graphF (some none) none ⊓
    univ ((solF P (up3 none) (up2 none) (some none) (up4 c) (up4 n) (up4 f) none).iff (Core.eq none
      (up4 x))))))))))

theorem descFSpec (v : α → M) (a c n f x : α) :
    satisfies E (descF P V a c n f x) v ↔
    describes E D P (rel E V) ⟨(v a),(v c),(v n),(v f)⟩ (v x) := by
  simp only [descF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,admFSpec C,omegaSpec C,relSpec,graphFSpec C,solFSpec C,describes,exists_eq_left]

theorem ex4 {R : Description M → Prop} :
    (∃ a c n f, R ⟨a,c,n,f⟩) ↔ ∃ d, R d :=
  ⟨fun ⟨a,c,n,f,h⟩ => ⟨⟨a,c,n,f⟩,h⟩,fun ⟨⟨a,c,n,f⟩,h⟩ => ⟨a,c,n,f,h⟩⟩

theorem all4 {R : Description M → Prop} :
    (∀ a c n f, R ⟨a,c,n,f⟩) ↔ ∀ d, R d :=
  ⟨fun h ⟨a,c,n,f⟩ => h a c n f,fun h a c n f => h ⟨a,c,n,f⟩⟩
local notation "B" => admissible E D (rel E V)
local notation "R" => describes E D P (rel E V)

-- Quantify over the four fields of a description without requiring a tuple sort.
def bestF (P : Programs) (V : Rel 0) (a c n f x : α) : Form α :=
  (descF P V a c n f x ⊓
    univ (univ (univ (univ ((descF P V (up3 none) (up2 none) (some none) none (up4 x)).imp ((earlyF
      (up3 none) (up2 none) (some none) none (up4 a) (up4 c) (up4 n) (up4 f)).not))))))

theorem bestFSpec (v : α → M) (a c n f x : α) :
    satisfies E (bestF P V a c n f x) v ↔
    best E R ⟨(v a),(v c),(v n),(v f)⟩ (v x) := by
  simp only [bestF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,descFSpec C,earlyFSpec C,best,sat_not,← all4 C]

def odF (P : Programs) (V : Rel 0) (x : α) : Form α :=
  exist (exist (exist (exist (descF P V (up3 none) (up2 none) (some none) none (up4 x)))))

theorem odFSpec (v : α → M) (x : α) :
    satisfies E (odF P V x) v ↔
    ∃ d, R d (v x) := by
  simp only [odF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,descFSpec C,← ex4 C]

def ltF (P : Programs) (V : Rel 0) (x y : α) : Form α :=
  exist (exist (exist (exist (exist (exist (exist (exist ((bestF P V (up7 none) (up6 none) (up5
      none) (up4 none) (up8 x) ⊓
    (bestF P V (up3 none) (up2 none) (some none) none (up8 y) ⊓
    earlyF (up7 none) (up6 none) (up5 none) (up4 none) (up3 none) (up2 none) (some none) none))))))))))

theorem ltFSpec (v : α → M) (x y : α) :
    satisfies E (ltF P V x y) v ↔
    ∃ d e, best E R d (v x) ∧ best E R e (v y) ∧ earlier E d e := by
  simp only [ltF,sat_ex,sat_all,sat_inf,sat_or,sat_eq,sat_imp,sat_iff,memClause,
    sat_eval,sat_pair,Option.elim,bestFSpec C,earlyFSpec C,← ex4 C]


def domainF (P : Programs) (V : Rel 0) : Dom 0 := odF P V none
def orderF (P : Programs) (V : Rel 0) : Rel 0 := ltF P V (some none) none
local notation "A" => point E (domainF P V) Fin.elim0
local notation "Lr" => rel E (orderF P V)

theorem domIff (x : M) : A x ↔ ∃ d, R d x := odFSpec C _ _
theorem ltIff (x y : M) : Lr x y ↔
    ∃ d e, best E R d x ∧ best E R e y ∧ earlier E d e := ltFSpec C _ _ _

omit C
abbrev DefP (E : M → M → Prop) (p : M → Prop) :=
  Reflection.D E (fun v : Unit → M => p (v ()))

theorem cutP (H : modelsZF E) (a : M) {p : M → Prop} (h : DefP E p) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ p x := by
  obtain ⟨k,q,v,hq⟩ := one (P := p) h
  obtain ⟨b,hb,_⟩ := exactSubset E H q v a
  exact ⟨b,fun x => (hb x).trans (and_congr_right' (hq x))⟩

theorem param {p : M → Prop} (h : DefP E p) (x : α) :
    Reflection.D E (fun v => p (v x)) := h.sub (fun _ => .inl x)

theorem minOrd (H : modelsZF E) {p : M → Prop} (h : DefP E p)
    (he : ∃ x, p x) (ord : ∀ x, p x → isOrdSet E x) :
    ∃ x, p x ∧ ∀ y, p y → ¬ E y x := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,⟨_,hb,m⟩,_⟩ := least H (P := p) h ⟨a,ord a ha,ha⟩
  exact ⟨b,hb,fun y hy l => m y l hy⟩

theorem memD (a : M) (x : α) : Reflection.D E (fun s => E (s x) a) :=
  (D.mem E true false).sub (fun b => if b then .inl x else .inr a)

theorem valueProjection {p : M → Prop} (h : DefP E p) (a : M) :
    DefP E (fun y => ∃ x, p x ∧ graphValue E x a y) := by
  apply D.ex
  exact (param (p := p) h none).and ((graphD E (0 : Fin 3) 1 2).sub ![.inl none,.inr a,.inl (some ())])

variable {n f g h i j a b : M}

def good (E : M → M → Prop) (n f : M) :=
  graphOn E f n ∧ ∀ i x, graphValue E f i x → isOrdSet E x

theorem valEq (hf : graphOn E f n) (u : graphValue E f i a) (v : graphValue E f i b) :
    a = b := (hf.1.2 _ ((hf.1.1 i).mpr ⟨_,u⟩)).unique u v

theorem agree.sym (hf : graphOn E f n) (hg : graphOn E g n)
    (s : setIncl E i n) (u : agree E i f g) : agree E i g f := by
  intro j hj x hx
  obtain ⟨y,hy⟩ := (hf.1.1 j).mp (s j hj)
  rwa [valEq hg hx (u j hj _ hy)]

theorem graphSub (H : modelsZF E) (hf : graphOn E f n) (u : agree E n f g) :
    incl E f g := by
  intro k hk
  obtain ⟨j,hj,x,hx⟩ := hf.2 k hk
  obtain ⟨l,hl,pl⟩ := u j hj x ⟨k,hk,hx⟩
  rwa [(pairExists E H j x).unique hx pl]

theorem lexIr (H : modelsZF E) (hf : good E n f) : ¬ lex E i f f := by
  rintro ⟨_,_,_,x,y,u,v,l⟩
  exact noLoop H y (valEq hf.1 u v ▸ l)

theorem lexTrans (hn : isOrdSet E n) (hf : good E n f) (hg : good E n g) (hh : good E n h)
    (u : lex E n f g) (v : lex E n g h) : lex E n f h := by
  obtain ⟨i,hi,p,a,b,ua,ub,l⟩ := u
  obtain ⟨j,hj,q,c,d,vc,vd,k⟩ := v
  have ag {t} (s : setIncl E t i) (r : setIncl E t j) : agree E t f h :=
    fun z hz x hx => q z (r z hz) x (p z (s z hz) x hx)
  rcases hn.2.2.2.1 i hi j hj with rfl|ij|ji
  · have e := valEq hg.1 ub vc
    subst c
    exact ⟨i,hi,ag (fun _ => id) (fun _ => id),a,d,ua,vd,(hh.2 _ _ vd).1 b k a l⟩
  · exact ⟨i,hi,ag (fun _ => id) ((ordMember hn hj).1 i ij),a,b,ua,q i ij b ub,l⟩
  · obtain ⟨x,hx⟩ := (show graphOn E f n from hf.1).1.1 j |>.mp hj
    have e := valEq hg.1 (p j ji x hx) vc
    subst x
    exact ⟨j,hj,ag ((ordMember hn hi).1 j ji) (fun _ => id),c,d,hx,vd,k⟩

theorem lexCompare (H : modelsZF E) (hn : isOrdSet E n) (hf : good E n f)
    (hg : good E n g) : agree E n f g ∨ lex E n f g ∨ lex E n g f := by
  by_cases u : agree E n f g
  · exact .inl u
  right
  let p := fun j => E j n ∧ ¬ ∀ x, graphValue E f j x → graphValue E g j x
  have dp : DefP E p := by
    refine (memD n ()).and (D.neg ?_)
    apply D.all
    apply D.imp
    · exact (graphD E (0 : Fin 3) 1 2).sub ![.inr f,.inl (some ()),.inl none]
    · exact (graphD E (0 : Fin 3) 1 2).sub ![.inr g,.inl (some ()),.inl none]
  have ex : ∃ j, p j := by
    by_contra h
    exact u fun j hj => Classical.byContradiction fun e => h ⟨j,hj,e⟩
  obtain ⟨j,⟨hj,bad⟩,m⟩ := minOrd H (p := p) dp ex (fun _ h => ordMember hn h.1)
  have s := hn.1 j hj
  have ag : agree E j f g := fun k hk => Classical.byContradiction fun e =>
    m k ⟨s k hk,e⟩ hk
  obtain ⟨x,hx⟩ := (hf.1.1.1 j).mp hj
  obtain ⟨y,hy⟩ := (hg.1.1.1 j).mp hj
  rcases (ordinalComparison E H x y (hf.2 _ _ hx) (hg.2 _ _ hy)).1 with l|rfl|l
  · exact .inl ⟨j,hj,ag,x,y,hx,hy,l⟩
  · exact (bad fun z hz => (valEq hf.1 hx hz) ▸ hy).elim
  · exact .inr ⟨j,hj,agree.sym hf.1 hg.1 s ag,y,x,hy,hx,l⟩

include C in
/-- Minimize the prefix of length i by induction inside the model. At a successor,
minimize the next entry among all previous minimizers. -/
theorem lexMin (H : modelsZF E) (ho : leastInductive E o) (hn : E n o)
    {p : M → Prop} (dp : DefP E p) (ex : ∃ f, p f) (ok : ∀ f, p f → good E n f) :
    ∃ f, p f ∧ ∀ g, p g → ¬ lex E n g f := by
  let q := fun i => setIncl E i n → ∃ f, p f ∧ ∀ g, p g → ¬ lex E i g f
  have dq : DefP E q := by
    apply Reflection.D.imp
    · exact ⟨Fin 2,inferInstance,Core.subset 0 1,![.inl (),.inr n],fun s => by
        simp only [Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim]; rfl⟩
    apply Reflection.D.ex
    refine (param (p := p) dp none).and ?_
    apply Reflection.D.all
    refine (param (p := p) dp none).imp (Reflection.D.neg ?_)
    exact ⟨Fin 3,inferInstance,lexF 0 1 2,![.inl (some (some ())),.inl none,.inl (some none)],
      fun _ => lexFSpec C _ _ _ _⟩
  obtain ⟨k,t,v,ht⟩ := one (P := q) dq
  suffices h : n ∈ classSet E ⟨k,t,v⟩ from (ht n).mp h (fun _ => id)
  apply omegaInduction E H o ho _ _ _ n hn
  · intro z hz
    obtain ⟨x,hx⟩ := ex
    exact (ht z).mpr fun _ => ⟨x,hx,fun _ _ ⟨i,hi,_⟩ => hz i hi⟩
  intro i j hi sj ih
  apply (ht j).mpr
  intro sub
  have si : setIncl E i n := fun x h => sub x ((sj x).mpr (.inl h))
  have m := sub i ((sj i).mpr (.inr rfl))
  let r := fun f => p f ∧ ∀ g, p g → ¬ lex E i g f
  have dr : DefP E r := by
    refine dp.and ?_
    apply Reflection.D.all
    refine (param (p := p) dp none).imp (Reflection.D.neg ?_)
    exact ⟨Fin 3,inferInstance,lexF 0 1 2,![.inr i,.inl none,.inl (some ())],
      fun _ => lexFSpec C _ _ _ _⟩
  obtain ⟨x,hx⟩ := (ht i).mp ih si
  obtain ⟨y,hy⟩ := ((ok x hx.1).1.1.1 i).mp m
  obtain ⟨a,⟨f,hf,va⟩,ma⟩ := minOrd H (p := fun a => ∃ f, r f ∧ graphValue E f i a)
    (valueProjection (p := r) dr i) ⟨y,x,hx,hy⟩ (fun _ ⟨z,hz,h⟩ => (ok z hz.1).2 _ _ h)
  refine ⟨f,hf.1,?_⟩
  rintro g hg ⟨l,hl,ag,b,c,vb,vc,bc⟩
  rcases (sj l).mp hl with h|rfl
  · exact hf.2 g hg ⟨l,h,ag,b,c,vb,vc,bc⟩
  have rg : r g := by
    refine ⟨hg,?_⟩
    rintro z hz ⟨t,ti,u,d,e,vd,ve,de⟩
    exact hf.2 z hz ⟨t,ti,fun k hk w hw => ag k (((omegaOrder E H o ho).2 _ hi).1 t ti k hk)
      w (u k hk w hw),d,e,vd,ag t ti e ve,de⟩
  exact ma b ⟨g,rg,vb⟩ ((valEq (ok f hf.1).1 vc va) ▸ bc)

def Def4 (E : M → M → Prop) (p : Description M → Prop) :=
  Reflection.D E (fun s : Fin 4 → M => p ⟨s 0,s 1,s 2,s 3⟩)

variable {T : M → M → Prop} (G : hierarchy E T (rel E V))
  {d e u : Description M}

include C in
theorem natOrd (m : M) (hm : E m o) : isOrdSet E m := by
  obtain ⟨t,l⟩ := omegaOrder E C.H o C.ho
  exact ordOfTransitiveMembers C.H (l m hm).1 (fun i hi => (l i (t m hm i hi)).1)

include G in
theorem info (h : B d) : isOrdSet E d.stage ∧ E d.formula o ∧ E d.len o ∧
    good E d.len d.params := by
  obtain ⟨c,n,hc,hn,_,_,m,hm,hf,l⟩ := h
  exact ⟨G.2.1 _ _ hm,hc.symm ▸ c.property,hn.symm ▸ n.property,hf.1,l⟩

include C G
theorem codeMin {p : Description M → Prop} (dp : Def4 E p)
    (ok : ∀ d, p d → B d) (ex : ∃ d, p d) :
    ∃ d, p d ∧ ∀ e, p e → ¬ earlier E e d := by
  let p1 := fun a => ∃ c n f, p ⟨a,c,n,f⟩
  have h1 : DefP E p1 := by
    apply Reflection.D.ex
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact Reflection.D.sub dp ![.inl (some (some (some ()))),.inl (some (some none)),.inl (some none),.inl none]
  obtain ⟨⟨a,c,n,f⟩,h⟩ := ex
  obtain ⟨s,⟨c₁,n₁,f₁,h₁⟩,ms⟩ := minOrd C.H (p := p1) h1 ⟨a,c,n,f,h⟩
    (fun _ ⟨_,_,_,l⟩ => (info G (ok _ l)).1)
  let p2 := fun c => ∃ n f, p ⟨s,c,n,f⟩
  have h2 : DefP E p2 := by
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact Reflection.D.sub dp ![.inr s,.inl (some (some ())),.inl (some none),.inl none]
  obtain ⟨t,⟨n₂,f₂,h₂⟩,mt⟩ := minOrd C.H (p := p2) h2 ⟨c₁,n₁,f₁,h₁⟩
    (fun _ ⟨_,_,l⟩ => natOrd C _ (info G (ok _ l)).2.1)
  let p3 := fun n => ∃ f, p ⟨s,t,n,f⟩
  have h3 : DefP E p3 := by
    apply Reflection.D.ex
    exact Reflection.D.sub dp ![.inr s,.inr t,.inl (some ()),.inl none]
  obtain ⟨k,⟨f₃,h₃⟩,mk⟩ := minOrd C.H (p := p3) h3 ⟨n₂,f₂,h₂⟩
    (fun _ ⟨_,l⟩ => natOrd C _ (info G (ok _ l)).2.2.1)
  obtain ⟨g,hg,mg⟩ := lexMin C C.H C.ho (info G (ok _ h₃)).2.2.1
    (p := fun g => p ⟨s,t,k,g⟩) (Reflection.D.sub dp ![.inr s,.inr t,.inr k,.inl ()])
    ⟨_,h₃⟩ (fun _ l => (info G (ok _ l)).2.2.2)
  refine ⟨_,hg,?_⟩
  rintro ⟨a',c',n',f'⟩ l
  simp only [earlier]
  rintro (m|⟨rfl,m|⟨rfl,m|⟨rfl,m⟩⟩⟩)
  · exact ms _ ⟨_,_,_,l⟩ m
  · exact mt _ ⟨_,_,l⟩ m
  · exact mk _ ⟨_,l⟩ m
  · exact mg _ l m

theorem ir (hd : B d) : ¬ earlier E d d := by
  rintro (m|⟨_,m|⟨_,m|⟨_,m⟩⟩⟩)
  · exact noLoop C.H _ m
  · exact noLoop C.H _ m
  · exact noLoop C.H _ m
  · exact lexIr C.H (info G hd).2.2.2 m

theorem cmp (hd : B d) (he : B e) : d = e ∨ earlier E d e ∨ earlier E e d := by
  obtain ⟨a,c,n,f⟩ := d
  obtain ⟨b,k,m,g⟩ := e
  obtain ⟨oa,hc,hn,hf⟩ := info G hd
  obtain ⟨ob,hk,hm,hg⟩ := info G he
  dsimp only at *
  rcases (ordinalComparison E C.H a b oa ob).1 with l|rfl|l
  · exact .inr (.inl (.inl l))
  · rcases (ordinalComparison E C.H c k (natOrd C _ hc) (natOrd C _ hk)).1 with l|rfl|l
    · exact .inr (.inl (.inr ⟨rfl,.inl l⟩))
    · rcases (ordinalComparison E C.H n m (natOrd C _ hn) (natOrd C _ hm)).1 with l|rfl|l
      · exact .inr (.inl (.inr ⟨rfl,.inr ⟨rfl,.inl l⟩⟩))
      · rcases lexCompare C.H (natOrd C _ hn) hf hg with ag|l|l
        · have eq := extSet C.H fun t => Iff.intro (graphSub C.H hf.1 ag t)
            (graphSub C.H hg.1 (agree.sym hf.1 hg.1 (fun _ => id) ag) t)
          subst g
          exact .inl rfl
        · exact .inr (.inl (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,l⟩⟩⟩))
        · exact .inr (.inr (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,l⟩⟩⟩))
      · exact .inr (.inr (.inr ⟨rfl,.inr ⟨rfl,.inl l⟩⟩))
    · exact .inr (.inr (.inr ⟨rfl,.inl l⟩))
  · exact .inr (.inr (.inl l))

omit C G in
theorem transKey {x y z : M} {p q r : Prop} (oz : isOrdSet E z)
    (l : E x y ∨ x = y ∧ p) (k : E y z ∨ y = z ∧ q)
    (h : x = y → y = z → p → q → r) : E x z ∨ x = z ∧ r := by
  rcases l with l|⟨rfl,hp⟩ <;> rcases k with k|⟨rfl,hq⟩
  · exact .inl (oz.1 _ k _ l)
  · exact .inl l
  · exact .inl k
  · exact .inr ⟨rfl,h rfl rfl hp hq⟩

theorem trans (hd : B d) (he : B e) (hu : B u) (l : earlier E d e)
    (k : earlier E e u) : earlier E d u := by
  obtain ⟨oa,hc,hn,hf⟩ := info G hu
  refine transKey oa l k fun _ _ p q => transKey (natOrd C _ hc) p q fun _ _ r s =>
    transKey (natOrd C _ hn) r s ?_
  intro de eu v w
  rw [de,eu] at v ⊢
  rw [eu] at w
  apply lexTrans (natOrd C _ hn) _ _ hf v w
  · rw [← eu,← de]; exact (info G hd).2.2.2
  · rw [← eu]; exact (info G he).2.2.2

/-- Pull the order back through unique, injective choices of descriptions. -/
theorem transfer {X : M → Prop} {r : M → M → Prop} {W : Description M → M → Prop}
    (valid : ∀ d x, W d x → B d)
    (total : ∀ x, X x ↔ ∃ d, W d x)
    (single : ∀ d e x, W d x → W e x → d = e)
    (inj : ∀ d x y, W d x → W d y → x = y)
    (link : ∀ x y, r x y ↔ ∃ d e, W d x ∧ W e y ∧ earlier E d e)
    (defin : ∀ b, Def4 E (fun d => ∃ x, E x b ∧ W d x))
    (sl : ∀ x, X x → ∃ b, ∀ y, E y b ↔ r y x) : wellOrderOn E X r := by
  refine ⟨?_,?_,?_,?_,?_,sl⟩
  · intro x y h
    obtain ⟨d,e,u,v,_⟩ := (link x y).mp h
    exact ⟨(total x).mpr ⟨_,u⟩,(total y).mpr ⟨_,v⟩⟩
  · intro x h
    obtain ⟨d,e,u,v,l⟩ := (link x x).mp h
    exact ir C G (valid _ _ v) (single _ _ _ u v ▸ l)
  · intro x y z l k
    obtain ⟨d,e,u,v,i⟩ := (link x y).mp l
    obtain ⟨e',f,v',w,j⟩ := (link y z).mp k
    have eq := single _ _ _ v' v
    subst e'
    exact (link x z).mpr ⟨_,_,u,w,trans C G (valid _ _ u) (valid _ _ v) (valid _ _ w) i j⟩
  · intro x y hx hy
    obtain ⟨d,u⟩ := (total x).mp hx
    obtain ⟨e,v⟩ := (total y).mp hy
    rcases cmp C G (valid _ _ u) (valid _ _ v) with rfl|l|l
    · exact .inl (inj _ _ _ u v)
    · exact .inr (.inl ((link _ _).mpr ⟨_,_,u,v,l⟩))
    · exact .inr (.inr ((link _ _).mpr ⟨_,_,v,u,l⟩))
  · rintro b sub ⟨x,hx⟩
    obtain ⟨d,hd⟩ := (total x).mp (sub x hx)
    obtain ⟨e,⟨y,hy,v⟩,m⟩ := codeMin C G (defin b)
      (fun _ ⟨_,_,w⟩ => valid _ _ w) ⟨d,x,hx,hd⟩
    refine ⟨y,hy,?_⟩
    intro z hz l
    obtain ⟨f,e',w,v',k⟩ := (link z y).mp l
    exact m f ⟨z,hz,w⟩ (single _ _ _ v' v ▸ k)

omit C G in
theorem boundedSet (H : modelsZF E) {p : M → Prop} (dp : DefP E p)
    (a : M) (h : ∀ x, p x → E x a) : ∃ b, ∀ x, E x b ↔ p x := by
  obtain ⟨b,hb⟩ := cutP H a (p := p) dp
  exact ⟨b,fun x => (hb x).trans ⟨And.right,fun u => ⟨h x u,u⟩⟩⟩

theorem packedSet (oa : isOrdSet E a) {p : Description M → Prop} (dp : Def4 E p)
    (bd : ∀ d, p d → B d ∧ (E d.stage a ∨ d.stage = a)) :
    ∃ b, ∀ x, E x b ↔ ∃ d, p d ∧ pack E d x := by
  obtain ⟨s,os,as'⟩ := bigger C.H oa
  obtain ⟨m,hm,_⟩ := G.2.2.1 a oa
  obtain ⟨t,ht,_⟩ := (finiteSequences E C.H o C.ho m).1
  obtain ⟨l,hl,_⟩ := existsProduct E C.H s o
  obtain ⟨r,hr,_⟩ := existsProduct E C.H o t
  obtain ⟨u,hu,_⟩ := existsProduct E C.H l r
  apply boundedSet C.H _ u
  · rintro x ⟨d,hd,i,j,hi,hj,hx⟩
    obtain ⟨h,k⟩ := bd d hd
    obtain ⟨_,hc,hn,_⟩ := info G h
    obtain ⟨_,_,_,_,_,_,m',hm',hf,_⟩ := h
    have ds : E d.stage s := k.elim (os.1 a as' _) (fun e => e.symm ▸ as')
    have sub : setIncl E m' m := by
      rcases k with lt|eq
      · exact (G.2.2.2.1 _ _ hm').2.2.2.2.1 _ _ hm lt
      · rw [eq] at hm'
        rw [(G.2.2.1 a oa).unique hm' hm]
        exact fun _ => id
    have mt := (ht d.params).mpr ⟨_,hn,hf.1,fun i y v => sub _ (hf.2 i y v)⟩
    exact (hu x).mpr ⟨i,(hl i).mpr ⟨_,ds,_,hc,hi⟩,j,(hr j).mpr ⟨_,hn,_,mt,hj⟩,hx⟩
  · simp only [DefP,← ex4 C]
    iterate 4 apply Reflection.D.ex
    apply Reflection.D.and
    · exact Reflection.D.sub dp ![.inl (some (some (some none))),.inl (some (some none)),.inl (some none),.inl none]
    · exact ⟨Fin 5,inferInstance,packF 0 1 2 3 4,
        ![.inl (some (some (some none))),.inl (some (some none)),.inl (some none),.inl none,
          .inl (some (some (some (some ()))))],fun _ => packFSpec C _ _ _ _ _ _⟩

theorem admD : Def4 E B :=
  ⟨Fin 4,inferInstance,admF P V 0 1 2 3,Sum.inl,fun _ => admFSpec C _ _ _ _ _⟩

theorem prior (hd : B d) :
    ∃ b, ∀ p, E p b ↔ ∃ e, B e ∧ earlier E e d ∧ pack E e p := by
  simp only [← and_assoc]
  apply packedSet C G (info G hd).1
  · refine Reflection.D.and (admD C G) ?_
    exact ⟨Fin 8,inferInstance,earlyF 0 1 2 3 4 5 6 7,
      ![.inl 0,.inl 1,.inl 2,.inl 3,.inr d.stage,.inr d.formula,.inr d.len,.inr d.params],
      fun _ => earlyFSpec C _ _ _ _ _ _ _ _ _⟩
  · exact fun _ h => ⟨h.1,h.2.imp_right And.left⟩

theorem level (oa : isOrdSet E a) :
    ∃ b, ∀ p, E p b ↔ ∃ d, B d ∧ d.stage = a ∧ pack E d p := by
  simp only [← and_assoc]
  apply packedSet C G oa
  · exact Reflection.D.and (admD C G)
      ⟨Fin 2,inferInstance,Core.eq 0 1,![.inl 0,.inr a],fun _ => Iff.rfl⟩
  · exact fun _ h => ⟨h.1,.inr h.2⟩

theorem packedOrder : wellOrderOn E (fun p => ∃ d, B d ∧ pack E d p)
    (fun p q => ∃ d e, B d ∧ B e ∧ pack E d p ∧ pack E e q ∧ earlier E d e) := by
  have single : ∀ d e x, B d ∧ pack E d x → B e ∧ pack E e x → d = e := by
    rintro ⟨a,c,n,f⟩ ⟨b,k,m,g⟩ x ⟨_,i,j,hi,hj,hx⟩ ⟨_,u,v,hu,hv,hy⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ hx hy).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ hi hu).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ hj hv).mp rfl
    rfl
  apply transfer C G (W := fun d x => B d ∧ pack E d x) (fun _ _ => And.left)
    (fun _ => Iff.rfl) single
  · rintro d x y ⟨_,i,j,hi,hj,hx⟩ ⟨_,u,v,hu,hv,hy⟩
    exact (pairEquality E C.H _ _ _ _ _ _ hx hy).mpr
      ⟨(pairExists E C.H _ _).unique hi hu,(pairExists E C.H _ _).unique hj hv⟩
  · intro x y
    exact exists_congr fun d => exists_congr fun e =>
      ⟨fun ⟨h,k,l,m,n⟩ => ⟨⟨h,l⟩,⟨k,m⟩,n⟩,fun ⟨⟨h,l⟩,⟨k,m⟩,n⟩ => ⟨h,k,l,m,n⟩⟩
  · intro b
    apply Reflection.D.ex
    refine (memD b none).and (Reflection.D.and (Reflection.D.sub (admD C G)
      (fun i => .inl (some i))) ?_)
    exact ⟨Fin 5,inferInstance,packF 0 1 2 3 4,
      ![.inl (some 0),.inl (some 1),.inl (some 2),.inl (some 3),.inl none],
      fun _ => packFSpec C _ _ _ _ _ _⟩
  · rintro x ⟨d,h,k⟩
    obtain ⟨b,hb⟩ := prior C G h
    refine ⟨b,fun y => (hb y).trans ?_⟩
    constructor
    · rintro ⟨e,u,l,v⟩
      exact ⟨_,_,u,h,v,k,l⟩
    · rintro ⟨e,f,u,w,v,z,l⟩
      exact ⟨_,u,single _ _ x ⟨w,z⟩ ⟨h,k⟩ ▸ l,v⟩

theorem monoStage {m k : M} (u : rel E V a m) (v : rel E V b k)
    (h : E a b ∨ a = b) : setIncl E m k := by
  rcases h with l|rfl
  · exact (G.2.2.2.1 _ _ u).2.2.2.2.1 _ _ v l
  · rw [(G.2.2.1 _ (G.2.1 _ _ u)).unique u v]
    exact fun _ => id

omit C G in
theorem graphUnique (H : modelsZF E) {m : M}
    (u : membershipGraph E m f) (v : membershipGraph E m g) : f = g := by
  have sub {r s} (l : membershipGraph E m r) (k : membershipGraph E m s) : incl E r s := by
    intro z hz
    obtain ⟨x,hx,y,hy,p⟩ := l.1.2.1 _ hz
    obtain ⟨w,hw,q⟩ := (k.2 x y hx hy).mpr ((l.2 x y hx hy).mp ⟨_,hz,p⟩)
    rwa [(pairExists E H _ _).unique p q]
  exact extSet H fun _ => ⟨sub u v _,sub v u _⟩

theorem functional {x y : M} (u : R d x) (v : R d y) : x = y := by
  obtain ⟨_,m,f,hm,hf,h⟩ := u
  obtain ⟨_,k,g,hk,hg,l⟩ := v
  have e := (G.2.2.1 _ (G.2.1 _ _ hm)).unique hk hm
  subst k
  have e := graphUnique C.H hg hf
  subst g
  exact (l x).mp ((h x).mpr rfl)

theorem uniqueBest {x : M} (h : best E R d x) (k : best E R e x) : d = e := by
  rcases cmp C G h.1.1 k.1.1 with eq|l|l
  · exact eq
  · exact (k.2 _ h.1 l).elim
  · exact (h.2 _ k.1 l).elim

theorem hasBest (x : M) (h : A x) : ∃! d, best E R d x := by
  have dp : Def4 E (fun d => R d x) :=
    ⟨Fin 5,inferInstance,descF P V 0 1 2 3 4,![.inl 0,.inl 1,.inl 2,.inl 3,.inr x],
      fun _ => descFSpec C _ _ _ _ _ _⟩
  obtain ⟨d,l,m⟩ := codeMin C G dp (fun _ => And.left) ((domIff C x).mp h)
  exact ⟨d,⟨l,m⟩,fun _ k => uniqueBest C G k ⟨l,m⟩⟩

theorem ordered : wellOrderOn E A Lr := by
  apply transfer C G (W := best E R) (fun _ _ h => h.1.1)
    (fun x => ⟨fun h => (hasBest C G x h).exists,fun ⟨d,u⟩ => (domIff C x).mpr ⟨d,u.1⟩⟩)
    (fun _ _ _ => uniqueBest C G) (fun _ _ _ h k => functional C G h.1 k.1) (ltIff C)
  · intro b
    apply Reflection.D.ex
    refine (memD b none).and ?_
    exact ⟨Fin 5,inferInstance,bestF P V 0 1 2 3 4,
      ![.inl (some 0),.inl (some 1),.inl (some 2),.inl (some 3),.inl none],
      fun _ => bestFSpec C _ _ _ _ _ _⟩
  · intro x hx
    obtain ⟨d,hd,_⟩ := hasBest C G x hx
    obtain ⟨_,m,_,hm,_⟩ := hd.1
    apply boundedSet C.H _ m
    · intro y hy
      obtain ⟨e,u,he,hu,l⟩ := (ltIff C y x).mp hy
      have eq := uniqueBest C G hu hd
      subst u
      obtain ⟨_,k,_,hk,_,s⟩ := he.1
      exact monoStage C G hk hm (l.imp_right And.left) _ ((s y).mpr rfl).1
    · exact ⟨Fin 2,inferInstance,atRel (orderF P V) 0 1,![.inl (),.inr x],fun s => relSpec (orderF P V) (Sum.elim s id ∘ ![.inl (),.inr x]) 0 1⟩

omit C G
-- Apply the ordinal-valued rank rule to the OD order itself.
def indexed (E : M → M → Prop) (X : M → Prop) (r F : M → M → Prop) :=
  (∀ x a, F x a → X x ∧ isOrdSet E a) ∧ (∀ x, X x → ∃! a, F x a) ∧
  ∀ x y a b, F x a → F y b → r x y → E a b

theorem indexFrom {p : Recursion.Rule 0} {X : Dom 0} {r q : Rel 0}
    (spec : ∀ x g y, Recursion.ruleValue E p Fin.elim0 x g y ↔ Rank.step E g y)
    (ord : ∀ x g y, Recursion.ruleValue E p Fin.elim0 x g y → isOrdSet E y)
    (sol : solves E X r Fin.elim0 p (rel E q)) :
    indexed E (point E X Fin.elim0) (rel E r) (rel E q) := by
  have hist {x y : M} (h : rel E q x y) :
      ∃ g, Recursion.ruleValue E p Fin.elim0 x g y ∧
        ∀ i z, graphValue E g i z ↔ edge E X r Fin.elim0 i x ∧ rel E q i z := by
    obtain ⟨u,b,hb,g,hg,k,v,hv,l⟩ := sol.2 x (sol.1 _ _ h)
    have e := u.unique hv h
    subst v
    refine ⟨g,l,fun i z => ?_⟩
    rw [← hb]
    exact ⟨fun a => let m := (hg.1.1 i).mpr ⟨_,a⟩; ⟨m,(k i m z).mp a⟩,
      fun ⟨m,a⟩ => (k i m z).mpr a⟩
  have o' {x y} (h : rel E q x y) : isOrdSet E y := by
    obtain ⟨g,l,_⟩ := hist h
    exact ord _ _ _ l
  refine ⟨fun _ _ h => ⟨sol.1 _ _ h,o' h⟩,fun _ h => (sol.2 _ h).1,?_⟩
  intro x y a b ha hb l
  obtain ⟨g,u,k⟩ := hist hb
  exact ((spec y g b).mp u a).mpr ⟨fun i z v => o' ((k i z).mp v).2,
    x,a,(k x a).mpr ⟨⟨sol.1 _ _ ha,l⟩,ha⟩,.inr rfl⟩

theorem recProps {X : Dom 0} {r : Rel 0}
    (wo : wellOrderOn E (point E X Fin.elim0) (rel E r)) :
    setLikeRel E X r Fin.elim0 ∧ wellFoundedSets E X r Fin.elim0 := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨b,hb⟩ := wo.2.2.2.2.2 x hx
    exact ⟨b,fun y => (hb y).trans ⟨fun h => ⟨(wo.1 _ _ h).1,h⟩,And.right⟩⟩
  · intro b h ne
    obtain ⟨x,hx,m⟩ := wo.2.2.2.2.1 b h ne
    exact ⟨x,hx,fun y hy k => m y hy k.2⟩

set_option maxHeartbeats 160000
variable {q : Rel 0} (J : indexed E (point E (domainF P V) Fin.elim0) (rel E (orderF P V)) (rel E q))
include C G J
theorem injectIndex {x y t : M} (h : rel E q x t) (k : rel E q y t) : x = y := by
  rcases (ordered C G).2.2.2.1 x y (J.1 x t h).1 (J.1 y t k).1 with e|l|l
  · exact e
  · exact (noLoop C.H _ (J.2.2 _ _ _ _ h k l)).elim
  · exact (noLoop C.H _ (J.2.2 _ _ _ _ k h l)).elim

-- The ordinal index disambiguates the possibly internally finite tuple.
def decoder (P : Programs) (V q : Rel 0) : TupleForm 4 :=
  atRel q 0 3 ⊓ exist (exist (descF P V (some (some 1)) (some (some 2))
    (some none) none (some (some 0))))

theorem decodeSpec (d : Description M) (x : M) (h : R d x) :
    ∃ a, isOrdSet E a ∧ isOrdSet E d.stage ∧ isOrdSet E d.formula ∧
      ∀ y, satisfies E (decoder P V q) ![y,d.stage,d.formula,a] ↔ y = x := by
  obtain ⟨t,ht,_⟩ := J.2.1 x ((domIff (V := V) C x).mpr ⟨d,h⟩)
  obtain ⟨oa,hc,_⟩ := info G h.1
  refine ⟨t,(J.1 x t ht).2,oa,natOrd C _ hc,?_⟩
  intro y
  rw [decoder,sat_inf,relSpec]
  constructor
  · exact fun k => injectIndex C G J k.1 ht
  · rintro rfl
    refine ⟨ht,?_⟩
    simp only [sat_ex,descFSpec C,Option.elim]
    exact ⟨d.len,d.params,h⟩

noncomputable def substitute {k : ℕ} (q : Rel 0) (p : Dom k) : Dom k :=
  let u : Option (Fin k) → Option (Fin k) ⊕ Fin k := fun i => i.elim (.inl none) Sum.inr
  Formula.iExs (Fin k) (Formula.relabel u p ⊓
    Formula.iInf (fun i : Fin k => atRel q (.inr i) (.inl (some i))))

theorem substituteOD (x : M) (h : definedFrom E A x) :
    definedFrom E (isOrdSet E) x := by
  obtain ⟨k,p,v,hv,hp⟩ := h
  choose w hw using fun i => (J.2.1 (v i) (hv i)).exists
  refine ⟨k,substitute q p,w,fun i => (J.1 (v i) (w i) (hw i)).2,?_⟩
  intro y
  let _ := interpret E
  have eqn : satisfies E (substitute q p) (fun i => i.elim y w) ↔
      ∃ u : Fin k → M, satisfies E p (fun i => i.elim y u) ∧ ∀ i, rel E q (u i) (w i) := by
    refine Formula.realize_iExs.trans (exists_congr fun u =>
      Formula.realize_inf.trans (and_congr (Formula.realize_relabel.trans ?_)
        (Formula.realize_iInf.trans (forall_congr' fun i => relSpec q _ _ _))))
    apply iff_of_eq
    unfold satisfies
    congr 1
    funext i
    cases i <;> rfl
  rw [eqn,← hp]
  constructor
  · rintro ⟨u,l,m⟩
    rwa [show v = u from funext fun i => injectIndex C G J (hw i) (m i)]
  · exact fun l => ⟨v,l,hw⟩

theorem inV (x : M) (h : A x) : definedFrom E (isOrdSet E) x := by
  apply substituteOD C G J
  exact ⟨1,Core.eq none (some 0),fun _ => x,fun _ => h,fun _ => Iff.rfl⟩

omit C G J
theorem containsTuple (H : modelsZF E) {k : ℕ} (x : M) (v : Fin k → M) :
    ∃ b, E x b ∧ ∀ i, E (v i) b := by
  induction k with
  | zero =>
    obtain ⟨b,hb⟩ := two H x x
    exact ⟨b,(hb x).mpr (.inl rfl),fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨b,hx,hb⟩ := ih (fun i => v i.succ)
    obtain ⟨s,hs⟩ := two H (v 0) (v 0)
    obtain ⟨p,hp⟩ := two H b s
    obtain ⟨u,hu⟩ := unionSet H p
    refine ⟨u,(hu x).mpr ⟨_,(hp b).mpr (.inl rfl),hx⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (hu _).mpr ⟨_,(hp s).mpr (.inr rfl),(hs _).mpr (.inl rfl)⟩
    | succ j => exact (hu _).mpr ⟨_,(hp b).mpr (.inl rfl),hb j⟩

include C
theorem stdIndex (k : ℕ) (x : M) (h : E x (η k).val) :
    ∃ i : Fin k, x = (η i.val).val := by
  induction k with
  | zero => exact (C.Lw.empty x h).elim
  | succ k ih =>
    rcases (C.Lw.next (η k) x).mp h with l|rfl
    · obtain ⟨i,hi⟩ := ih l
      exact ⟨i.castSucc,hi⟩
    · exact ⟨Fin.last k,rfl⟩

theorem tupleFit {k : ℕ} (p : TupleForm (k+1)) :
    let c := η (code (tree Fin.val p))
    D.accepts false D.ops.zero c ∧ ¬ E (D.ops.succ (η k)).val (Truth.width D c).val := by
  have h := (C.Lw.section_num false (sectionCode k (tree Fin.val p))).mpr (by
    simpa only [sectionCode,Nat.unpair_pair] using (tuple_section k p).2)
  simp only [sectionCode,← C.Lw.standardPair,Machine.sectionOK,C.Lw.fst,C.Lw.snd] at h
  exact h

def reflectsOne (E : M → M → Prop) (V : Rel 0) :=
  ∀ k (p : TupleForm k) (b : M), ∃ a m e, rel E V a m ∧ incl E b m ∧ membershipGraph E m e ∧
    ∀ s : Fin k → {y // E y m}, truth E p (fun i => (s i).val) ↔ Core.inside E {y | E y m} p s

/-- The last free variable names the solution and the preceding slots name its parameters. -/
theorem reflected (ref : reflectsOne E V) (x : M) (h : definedFrom E (isOrdSet E) x) :
    A x := by
  obtain ⟨k,p,v,ov,hp⟩ := h
  let r : Option (Fin k) → Fin (k+1) := fun i => i.elim (Fin.last k) Fin.castSucc
  let t := Formula.relabel r p
  obtain ⟨b,hx,hv⟩ := containsTuple C.H x v
  obtain ⟨a,m,e,hm,sub,he,agreeT⟩ := ref _ t b
  let u : Fin k → {y // E y m} := fun i => ⟨v i,sub _ (hv i)⟩
  obtain ⟨f,hf,vals⟩ := makeSeq C u
  let c := η (code (tree Fin.val t))
  have read (j z : M) (l : graphValue E f j z) : ∃ i, j = (η i.val).val ∧ z = v i := by
    obtain ⟨i,rfl⟩ := stdIndex C k j ((hf.1.1.1 _).mpr ⟨_,l⟩)
    exact ⟨i,rfl,valEq hf.1 l (vals i)⟩
  apply (domIff C x).mpr
  refine ⟨⟨a,c.val,(η k).val,f⟩,⟨c,η k,rfl,rfl,(tupleFit C t).1,(tupleFit C t).2,
    m,hm,hf,?_⟩,m,e,hm,he,?_⟩
  · intro j z l
    obtain ⟨i,_,rfl⟩ := read j z l
    exact ov i
  intro y
  by_cases hy : E y m
  · let w : Fin (k+1) → {y // E y m} := Fin.snoc u ⟨y,hy⟩
    have evalT : truth E t (fun i => (w i).val) ↔ y = x := by
      let _ := interpret E
      refine Formula.realize_relabel.trans (Iff.trans ?_ (hp y))
      apply iff_of_eq
      unfold satisfies
      congr 1
      funext i
      cases i <;> simp [Function.comp_apply,r,w,Option.elim,u]
    have sat (s : M) (hs : finiteSeq E m o s)
        (l : ∀ i, graphValue E s (η i.val).val (w i).val) :
        TrueAt E P false m e m c.val s ↔ y = x :=
      (standardSat E C.H o C.ho D P C.Lw C.R m e he.1 (fun a b => E a.val b.val)
        (fun i j => he.2 _ _ i.property j.property) t Fin.val w s hs l).trans
        ((agreeT w).symm.trans evalT)
    constructor
    · rintro ⟨_,s,hs,ag,last,truthS⟩
      refine (sat s hs ?_).mp truthS
      intro i
      cases i using Fin.lastCases with
      | last => rw [show w (Fin.last k) = ⟨y,hy⟩ by simp [w] ]; exact last
      | cast i =>
        rw [show w i.castSucc = u i by simp [w] ]
        exact ag _ ((C.Lw.lt_num _ _).mpr i.isLt) _ (vals i)
    · intro eq
      obtain ⟨s,hs,l⟩ := (finiteSat E C.H o C.ho D P C.Lw C.R m e he.1 _ t w).1
      refine ⟨hy,s,hs,?_,?_,(sat s hs l).mpr eq⟩
      · intro j _ z lz
        obtain ⟨i,rfl,rfl⟩ := read j z lz
        have li := l i.castSucc
        rw [show w i.castSucc = u i by simp [w] ] at li
        exact li
      · have ll := l (Fin.last k)
        rw [show w (Fin.last k) = ⟨y,hy⟩ by simp [w] ] at ll
        exact ll
  · exact iff_of_false (fun l => hy l.1) (fun eq => hy (eq.symm ▸ sub _ hx))

include G J
theorem assemble (ref : reflectsOne E V) : presentation E D P (rel E V) A Lr (decoder P V q) :=
  ⟨fun _ => prior C G,fun _ => level C G,packedOrder C G,domIff C,hasBest C G,ltIff C,
    ordered C G,decodeSpec C G J,fun x => ⟨inV C G J x,reflected C ref x⟩,
    fun x h => reflected C ref x (substituteOD C G J x h)⟩

end Core.OD
open Core.OD

set_option maxHeartbeats 400000
theorem ordinalDefinable : Specs.JointFoundations.FND02.ordinalDefinable_type.{w} := by
  obtain ⟨P,hP⟩ := internalCodes.{w}
  obtain ⟨rank,V,hV⟩ := finiteReflection.{w} |>.2
  obtain ⟨p,_,hp⟩ := rankRecursion.{w}
  obtain ⟨q,hq⟩ := classRecursion.{w} (domainF P V) (orderF P V) p
  refine ⟨P,rank,V,domainF P V,orderF P V,decoder P V q,?_⟩
  intro M _ E H
  obtain ⟨G,F⟩ := hV E H Fin.elim0
  refine ⟨G,?_⟩
  intro o ho
  obtain ⟨D,l,r,_⟩ := hP E H o ho
  refine ⟨D,l,r,?_⟩
  have C : Context D P := ⟨H,ho,l,r⟩
  obtain ⟨spec,total,_⟩ := hp E H Fin.elim0
  obtain ⟨sl,wf⟩ := recProps (ordered C G)
  have sol := (hq E H Fin.elim0 sl wf (fun x _ _ _ g _ => (total x g).1)).1
  have j := indexFrom (q := q) spec (fun x g => (total x g).2) sol
  apply assemble C G j
  intro k t b
  have oz := natOrd C _ D.ops.zero.property
  obtain ⟨a,m,_,_,hm,_,sub,agreeT,sat⟩ := F [⟨k,t⟩] _ ((ordIff E _).mpr oz) b
  obtain ⟨e,he,_⟩ := sat o ho D P l r
  exact ⟨a,m,e,hm,sub,he,agreeT k t (by simp)⟩

end JointFoundations.FND02
