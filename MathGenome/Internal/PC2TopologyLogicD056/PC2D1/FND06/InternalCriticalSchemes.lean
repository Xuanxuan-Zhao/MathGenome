import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCriticalSchemes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalDescentDiagram
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
open Core.Absolute Core.ClassRec
universe u
namespace PC2D1.FND06.InternalCriticalSchemes
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private coversValue coversValue_iff CoversValue from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalDescentDiagram
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o β B k : M} {S : Set M}

theorem belowHeight (Z : modelsZF E) (lv : Level E S β B)
    (ok : isOrdSet E k) (hk : E k B) : E k β := by
  obtain ⟨_,_,_,_,L⟩ := Ladder.tableOf lv
  have irr := L.induction Z (fun i U => ¬ E i U)
    (fun i U => (Reflection.D.mem E i U).neg) (by
      intro i U v ih hi
      obtain ⟨_,j,W,ji,w,s⟩ := (L.rule _ _ v _).mp hi
      exact ih j W ji w (s _ ji))
  rcases (ordinalComparison E Z k β ok L.ord).1 with h|h|h
  · exact h
  · exact (irr _ _ L.top (h ▸ hk)).elim
  · exact (irr _ _ L.top (L.trans L.top _ hk _ h)).elim

omit [Nonempty M] in
/-- Bound the ranks of all values of a short graph, choosing the covering
levels in the stage so that regularity applies to the resulting graph. -/
theorem graphInLevel [Nonempty S] (Z : SetTheory.models (rel E S) Core.ZFC)
    (d : Down E S) (ho : leastInductive E o) (reg : Regular E S o β)
    (lv : Level E S β B) (hk : E k B) (kb : E k β)
    {f : M} (sf : f ∈ S) (hf : Into E f k B) : E f B := by
  obtain ⟨_,H,_,sh,L⟩ := Ladder.tableOf lv
  let a : S := ⟨β,lv.1⟩
  let u : S := ⟨k,lv.members _ hk⟩
  let F : S := ⟨f,sf⟩
  let T : S := ⟨H,sh⟩
  have z : modelsZF (rel E S) := fun σ h => Z σ (.inr h)
  have lim (x) (hx : E x β) : ∃ y, E y β ∧ E x y := by
    have so := d _ _ reg.2.2.1 lv.1
    have ha : isInitial (rel E S) a := reg.2.2.2.1.choose_spec
    have l := infiniteInitialLimit _ z a ⟨o,so⟩ ha (omegaDown d ho so) (ha.1.1 _ reg.2.2.1)
    obtain ⟨y,h,yx⟩ := higher ha.1 l (x := ⟨x,d _ _ hx lv.1⟩) hx
    exact ⟨y.val,h,yx⟩
  let p : Rel 2 := coversValue (some (some 0)) (some (some 1)) (some none) none
  have sp (i j : S) : instanceRel (rel E S) p ![F,T] i j ↔ CoversValue (rel E S) F T i j :=
    coversValue_iff _ _ _ _ (fun l : Option (Option (Fin 2)) => l.elim j (fun m => m.elim i ![F,T]))
  obtain ⟨g,hg,val⟩ := Arithmetic.uniform z (Z _ (.inl rfl)) u a _ p ![F,T] sp (by
    intro i hi
    obtain ⟨x,v,_⟩ := hf.1.1.2 _ hi
    obtain ⟨sx,j,W,hj,w,s⟩ := (L.rule _ _ L.top x).mp (hf.2 _ _ v)
    let J : S := ⟨j,d _ _ hj lv.1⟩
    let U : S := ⟨W,(valueMem d (f := T) w).2⟩
    exact ⟨J,hj,⟨x,sx⟩,U,(valueIff d F i _).mpr v,(valueIff d T J U).mpr w,
      fun y h => s _ h⟩)
  obtain ⟨b,hb,small⟩ := reg.2.2.2.2 k g.val kb g.property
    ((intoIff d g u a).mp ⟨hg,fun i j v => (val i j v).1⟩)
  obtain ⟨V,w,_⟩ := L.atIndex hb
  obtain ⟨c,hc,bc⟩ := lim b hb
  obtain ⟨U,v,_⟩ := L.atIndex hc
  have sv := (valueMem d (f := T) w).2
  have Vb := L.subTop v V ((L.rule _ _ v V).mpr ⟨sv,b,V,bc,w,fun _ h => h⟩)
  apply L.pairRoom lim d hk Vb sf
  intro t ht
  obtain ⟨i,hi,y,hy⟩ := hf.1.2 t ht
  let I : S := ⟨i,d _ _ hi u.property⟩
  obtain ⟨j,r,_⟩ := hg.1.2 I hi
  obtain ⟨_,x,W,p₁,p₂,s⟩ := val I j r
  have eq := (hf.1.1.2 _ hi).unique (show graphValue E f i y from ⟨t,ht,hy⟩)
    ((valueIff d F I x).mp p₁)
  refine ⟨i,hi,y,?_,hy⟩
  rw [eq]
  exact (L.rule _ _ w _).mpr ⟨x.property,_,_,small.2 _ _ ((valueIff d g I j).mp r),
    (valueIff d T j W).mp p₂,fun l hl => s ⟨l,d _ _ hl x.property⟩ hl⟩


open Codes.Grid FirstOrder.Language
-- A two-place update gives priority to the first slot when the indices coincide.
def change (E : M → M → Prop) (s i j x y d v : M) :=
  (d = i ∧ v = x) ∨ (d ≠ i ∧ ((d = j ∧ v = y) ∨ (d ≠ j ∧ graphValue E s d v)))

def updated (E : M → M → Prop) (o s i j x y t : M) :=
  graphOn E t o ∧ ∀ d v, graphValue E t d v ↔ E d o ∧ change E s i j x y d v

def matrix (E : M → M → Prop) (P : Programs) (o B a c s i j x y : M) :=
  ∃ t, updated E o s i j x y t ∧ TrueAt E P false B a B c t

section
variable {α : Type}
local notation "u2" x:max => some (some (x))
local notation "v0" => none
local notation "v1" => some none

def changeForm (s i j x y d v : α) :=
  (Core.eq d i ⊓ Core.eq v x) ⊔ ((Core.eq d i).not ⊓
    ((Core.eq d j ⊓ Core.eq v y) ⊔ ((Core.eq d j).not ⊓ Core.eval s d v)))

def updF (o s i j x y t : α) :=
  Core.functionGraph t o ⊓ Core.univ (Core.univ ((Core.eval (u2 t) v1 v0).iff
    (Core.mem v1 (u2 o) ⊓ changeForm (u2 s) (u2 i) (u2 j) (u2 x) (u2 y) v1 v0)))

lemma updLaw (b : α → M) (o s i j x y t : α) :
    Core.satisfies E (updF o s i j x y t) b ↔
      updated E (b o) (b s) (b i) (b j) (b x) (b y) (b t) := by
  simp only [updF,changeForm,sat_inf,Core.Hull.graphLaw,sat_all,Core.Truth.sat_iff,Grid.sat_eval,
    memClause,sat_or,sat_eq,sat_not,Option.elim,updated,change,ne_eq]


def matrixForm (p : Programs) (o B a c s i j x y : α) :=
  Core.exist (updF (some o) (some s) (some i) (some j) (some x) (some y) none ⊓
    Formula.relabel ![some B,some a,some B,some c,none] (satisfaction p false 0 1 2 3 4))

lemma matrixReal (p : Programs) (o B a c s i j x y : α) (w : α → M) :
    Core.satisfies E (matrixForm p o B a c s i j x y) w ↔
      matrix E p (w o) (w B) (w a) (w c) (w s) (w i) (w j) (w x) (w y) := by
  simp only [matrixForm,sat_ex,sat_inf,updLaw,Option.elim,matrix]
  refine exists_congr fun t => and_congr Iff.rfl ?_
  let _ := Core.interpret E
  unfold TrueAt Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext n
  fin_cases n <;> rfl
end

variable {p : Programs} {I : Machine E o}

def Test (E : M → M → Prop) (p : Programs) (o B a c s i j x y : M) :=
  ∃ v, Into E v o B ∧ graphValue E v i x ∧ graphValue E v j y ∧
    (∀ n, E n o → n ≠ i → n ≠ j → ∀ z, graphValue E v n z ↔ graphValue E s n z) ∧
    TrueAt E p false B a B c v

theorem testMatrix {a c s i j x y : M} (hs : Into E s o B)
    (hi : E i o) (hj : E j o) (hx : E x B) (hy : E y B) (same : i = j → x = y) :
    Test E p o B a c s i j x y ↔ matrix E p o B a c s i j x y := by
  constructor
  · rintro ⟨v,hv,vx,vy,agree,t⟩
    refine ⟨v,⟨hv.1,fun n z => ?_⟩,t⟩
    have eq (w) (h : E n o) (r : graphValue E v n w) : graphValue E v n z ↔ z = w :=
      ⟨fun g => (hv.1.1.2 n h).unique g r,fun e => e.symm ▸ r⟩
    by_cases ni : n = i
    · subst n
      simp [change,hi,eq x hi vx]
    by_cases nj : n = j
    · subst n
      simp [change,ni,hj,eq y hj vy]
    simp only [change,ni,nj,false_and,false_or]
    exact ⟨fun h => let hn := (hv.1.1.1 n).mpr ⟨_,h⟩
                    ⟨hn,ni,nj,(agree n hn ni nj z).mp h⟩,
      fun h => (agree n h.1 ni nj z).mpr h.2.2.2⟩
  rintro ⟨v,⟨g,rule⟩,t⟩
  refine ⟨v,⟨g,?_⟩,(rule _ _).mpr ⟨hi,.inl ⟨rfl,rfl⟩⟩,?_,?_,t⟩
  · intro n z h
    rcases ((rule _ _).mp h).2 with ⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,w⟩⟩
    · exact hx
    · exact hy
    · exact hs.2 _ _ w
  · apply (rule _ _).mpr
    by_cases e : j = i
    · exact ⟨hj,.inl ⟨e,(same e.symm).symm⟩⟩
    exact ⟨hj,.inr ⟨e,.inl ⟨rfl,rfl⟩⟩⟩
  · intro n hn ni nj z
    simp [rule,change,hn,ni,nj]

theorem testUp [Nonempty S] (d : Down E S) {w A a c s i j x y : S}
    (hs : Into E s.val w.val A.val)
    (cl : ∀ v, Into E v w.val A.val → v ∈ S)
    (abs : ∀ v : S, Into E v.val w.val A.val →
      (TrueAt (rel E S) p false A a A c v ↔ TrueAt E p false A.val a.val A.val c.val v.val)) :
    Test (rel E S) p w A a c s i j x y ↔
    Test E p w.val A.val a.val c.val s.val i.val j.val x.val y.val := by
  constructor
  · rintro ⟨v,hv,vx,vy,r,t⟩
    have h := (intoIff d _ _ _).mp hv
    refine ⟨v.val,h,(valueIff d _ _ _).mp vx,(valueIff d _ _ _).mp vy,?_,(abs v h).mp t⟩
    intro n hn ni nj z
    let N : S := ⟨n,d _ _ hn w.property⟩
    have eq (Z : S) := (valueIff d v N Z).symm.trans
      ((r N hn (fun e => ni (congrArg Subtype.val e)) (fun e => nj (congrArg Subtype.val e)) Z).trans
        (valueIff d s N Z))
    exact ⟨fun g => (eq ⟨z,d _ _ (h.2 _ _ g) A.property⟩).mp g,
      fun g => (eq ⟨z,d _ _ (hs.2 _ _ g) A.property⟩).mpr g⟩
  rintro ⟨v,hv,vx,vy,r,t⟩
  let V : S := ⟨v,cl v hv⟩
  refine ⟨V,(intoIff d _ _ _).mpr hv,(valueIff d _ _ _).mpr vx,
    (valueIff d _ _ _).mpr vy,?_,(abs V hv).mpr t⟩
  intro n hn ni nj z
  exact (valueIff d V n z).trans ((r n.val hn (fun e => ni (Subtype.ext e))
    (fun e => nj (Subtype.ext e)) z.val).trans (valueIff d s n z).symm)

local notation "up2" x:max => some (some x)

theorem chooseMatrix (Z : SetTheory.models E Core.ZFC)
    (p : Programs) (o B a c s i j k : M) (hk : E k B) :
    ∃ f, Into E f k B ∧ ∀ x, (∃ y, E y B ∧ matrix E p o B a c s i j x y) →
      ∀ y, graphValue E f x y → matrix E p o B a c s i j x y := by
  classical
  let R := matrix E p o B a c s i j
  let q : Rel 7 := matrixForm p (up2 0) (up2 1) (up2 2) (up2 3)
    (up2 4) (up2 5) (up2 6) (some none) none
  let v := ![o,B,a,c,s,i,j]
  let q' : Rel 7 := q ⊔ (Core.exist (Core.mem none (some (up2 1)) ⊓
    matrixForm p (some (up2 0)) (some (up2 1)) (some (up2 2)) (some (up2 3))
      (some (up2 4)) (some (up2 5)) (some (up2 6)) (up2 none) none)).not
  have sp (x y) : instanceRel E q' v x y ↔ R x y ∨ ¬ ∃ z, E z B ∧ R x z := by
    simp only [instanceRel,q',q,sat_or,sat_not,sat_ex,sat_inf,memClause,matrixReal,Option.elim]
    rfl
  have z : modelsZF E := fun σ h => Z σ (.inr h)
  obtain ⟨f,g,h⟩ := Arithmetic.uniform z (Z _ (.inl rfl)) k B _ q' v sp (by
    intro x _
    by_cases e : ∃ y, E y B ∧ R x y
    · obtain ⟨y,hy,r⟩ := e
      exact ⟨y,hy,.inl r⟩
    exact ⟨k,hk,.inr e⟩)
  exact ⟨f,⟨g,fun x y w => (h x y w).1⟩,fun x a y w => (h x y w).2.resolve_right (fun n => n a)⟩

theorem separateMatrix (Z : modelsZF E) (p : Programs) (o B a c s i k : M) :
    ∃ X, ∀ x, E x X ↔ E x k ∧ matrix E p o B a c s i i x x := by
  let q : Form (Option (Fin 6)) := matrixForm p (some 0) (some 1) (some 2)
    (some 3) (some 4) (some 5) (some 5) none none
  obtain ⟨X,h,_⟩ := exactSubset E Z q ![o,B,a,c,s,i] k
  exact ⟨X,fun x => (h x).trans (and_congr Iff.rfl
    (matrixReal p _ _ _ _ _ _ _ _ _ _))⟩

/-- The two schemes in any regular row, for any ordinal in that row.
Closure of the stage is used for assignments, independently of their width. -/
theorem stageSchemes (Z : SetTheory.models E Core.ZFC) (C : Context I p)
    {tree b : M} (treeOK : OmegaTree E o tree) (st : InternalStages.Result E o tree o)
    (reg : Regular E (Domain E o tree b) o β)
    (lv : Level E (Domain E o tree b) β B) (ok : isOrdSet E k) (hk : E k B) :
    SchemesAt E I p B k := by
  let S : Set M := Domain E o tree b
  let A : S := ⟨B,lv.2.1⟩
  let : Nonempty S := ⟨A⟩
  have nb := lv.1.1
  have d : Down E S := (st.models b nb).2.1
  have z := Heights.submodel (S := S) (st.models b nb)
  have zf : modelsZF (rel E S) := fun σ h => z σ (.inr h)
  let w : S := ⟨o,d _ _ reg.2.2.1 lv.1⟩
  let K : S := ⟨k,d _ _ hk A.property⟩
  have cl (v) (h : Into E v o B) : v ∈ S :=
    st.closed b nb o (D01_09b1.Internal.omegaLength Z C.ho) v h.1
      (fun _ _ r => d _ _ (h.2 _ _ r) A.property)
  obtain ⟨⟨_,_,ctx⟩,abs⟩ := DescentEdgeTruth.stageTruth C treeOK st nb
  obtain ⟨a,ma⟩ := DescentEdgeTruth.membershipCode ctx (v := A) (fun h => h K hk)
  have mem := DescentEdgeTruth.membershipUp d A a ma
  intro a' ma' c _ s hs i j
  obtain rfl := Membership.unique C.H ma' mem
  let t : S := ⟨s,cl _ hs⟩
  let n (m : Num E o) : S := ⟨m.val,d _ _ m.property w.property⟩
  have bridge (x y : S) (hx : E x.val B) (hy : E y.val B)
      (same : i = j → x.val = y.val) :
      matrix (rel E S) p w A a (n c) t (n i) (n j) x y ↔
      Test E p o B a.val c.val s i.val j.val x.val y.val := by
    exact (testMatrix ((intoIff d t w A).mpr hs) i.property j.property hx hy
      (fun e => Subtype.ext (same (Subtype.ext (congrArg (fun z : S => z.val) e))))).symm.trans
      (testUp d hs cl (fun v hv => abs A a (n c) v mem.1 c.property hv))
  constructor
  · intro eq
    subst j
    obtain ⟨X,hX⟩ := separateMatrix zf p w A a (n c) t (n i) K
    have sub : setIncl E X.val k := fun x hx => ((hX ⟨x,d _ _ hx X.property⟩).mp hx).1
    have inB : E X.val B := by
      obtain ⟨_,_,_,_,L⟩ := Ladder.tableOf (S := S) lv
      obtain ⟨_,j,U,hj,v,u⟩ := (L.rule _ _ L.top k).mp hk
      exact (L.rule _ _ L.top _).mpr ⟨X.property,j,U,hj,v,fun x hx => u x (sub x hx)⟩
    refine ⟨X.val,inB,fun x => ?_⟩
    by_cases hx : E x k
    · let y : S := ⟨x,d _ _ hx K.property⟩
      have hy := lv.transitive _ hk _ hx
      exact (hX y).trans (and_congr Iff.rfl (bridge y y hy hy (fun _ => rfl)))
    exact iff_of_false (fun h => hx (sub _ h)) (fun h => hx h.1)
  intro ne
  obtain ⟨f,hf,choice⟩ := chooseMatrix z p w A a (n c) t (n i) (n j) K hk
  have g := (intoIff d f K A).mp hf
  refine ⟨f.val,graphInLevel z d C.ho reg lv hk (belowHeight C.H lv ok hk) f.property g,
    g.1,?_⟩
  rintro x hx ⟨y,hy,h⟩ u v
  let X : S := ⟨x,d _ _ hx K.property⟩
  let Y : S := ⟨y,d _ _ hy A.property⟩
  have hu := g.2 _ _ v
  let U : S := ⟨u,d _ _ hu A.property⟩
  have xb := lv.transitive _ hk _ hx
  exact (bridge X U xb hu (fun e => (ne e).elim)).mp (choice X
    ⟨Y,hy,(bridge X Y xb hy (fun e => (ne e).elim)).mpr h⟩ U ((valueIff d f X U).mpr v))

theorem moveOrdinal {A f l : M} (Z : modelsZF E)
    (ta : Core.transSet E A) (tb : Core.transSet E B) (ins : Instances E A B f)
    (hk : E k A) (hl : E l B) (kl : graphValue E f k l) (ok : isOrdSet E k) :
    isOrdSet E l := by
  let U : Set M := {x | E x A}
  let V : Set M := {x | E x B}
  have du : Down E U := fun _ _ h m => ta _ m _ h
  have dv : Down E V := fun _ _ h m => tb _ m _ h
  let x : U := ⟨k,hk⟩
  let y : V := ⟨l,hl⟩
  let : Nonempty U := ⟨x⟩
  let : Nonempty V := ⟨y⟩
  have h := ins 1 (Core.ordinal 0) ![x] ![y] (by intro i; fin_cases i; exact kl)
  exact ordUp Z dv (a := y) (((ordinalRealize (rel E V) ![y] 0).2.1).mp
    (h.mp (((ordinalRealize (rel E U) ![x] 0).2.1).mpr (ordDown du (a := x) ok))))

/-- It suffices to reflect the instances at the uncollapsed row and to
push them along the embedding into the countably closed parent. -/
theorem reduce (reflect :
    ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
      {I : Machine E o} {p : Programs} {A B f k l : M},
      SetTheory.models E Core.ZFC → Context I p →
      Fragment E (fun x => E x A) A k → Core.transSet E B →
      Embedding E I A B f → Instances E A B f → graphValue E f k l →
      SchemesAt E I p B l → SchemesAt E I p A k)
    (push :
    ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
      {I : Machine E o} {p : Programs} {A B f k l : M},
      SetTheory.models E Core.ZFC → Context I p →
      Fragment E (fun x => E x A) A k → Fragment E (fun x => E x B) B l →
      Target E I A B f → Instances E A B f → graphValue E f k l → E o A → E o B →
      SchemesAt E I p A k → SchemesAt E I p B l) : Expected.schemes.{u} := by
  intro V _ e Z o ho tree rows htree diag I pr laws rep ins v H T q₀ t D red
    i j P σ hi next hist b k r g β A C U J γ B Y Z' O d Q G X M N P' s π
    act row par child hN hP hs hπ l φ F images step tgt parent fn fp leg op
    agree shared coding W S L K col ran const intoL intoK names atom
  have ctx : Context I pr := ⟨fun σ h => Z σ (.inr h),ho,laws,rep⟩
  obtain ⟨δ,R,C',U',J',f,orig,_,rb,_,_,_,emb,_⟩ := red.lifts _ _ _ _ _ _ par
  obtain ⟨reg,lv⟩ := diag.levels _ _ _ _ _ _ orig
  have inst := ins _ _ _ emb
  have hk := step.legal.2.2.2.1
  obtain ⟨m,km,_⟩ := emb.1.1.1.2 k hk
  have hm := emb.1.2 _ _ km
  have ok := ordMember step.legal.2.2.2.2.2.2.1.1 step.legal.2.2.2.2.1
  have om := moveOrdinal ctx.H step.parent.1 lv.transitive inst hk hm km ok
  have st := InternalStages.stages e Z o ho tree o (.inr rfl) htree
  have src := reflect Z ctx step.parent lv.transitive emb inst km (stageSchemes Z ctx htree st reg lv om hm)
  have ob : e o B := by
    have h := ordinalsInLevel ctx.H (st.models b lv.1.1).2.1 lv o reg.2.2.1
    obtain ⟨a,ma,iso,_⟩ := red.collapse
    exact (iso.2.2.2.2.2.2 _ _ _ _ red.fixed.1 rb).mp ((ma.2 _ _).mpr
      ⟨iso.2.2.1 _ _ red.fixed.1,iso.2.2.1 _ _ rb,h⟩)
  exact ⟨src,push Z ctx step.parent fp parent (ins _ _ _ parent.2.2.1) images.2.1 ob op src⟩


/- The two tables use one track over a common superset. Both comparisons are
inside the existential over the new code. The slot and track construction
adapts the FND02 LocalEmbedding translation to the available truth and
hierarchy APIs. No local ultrapower or hereditary size theorem is needed. -/
namespace Joint
open Core.Hull
abbrev Part (E : M → M → Prop) (X : M) := {x // E x X}
abbrev edge (E : M → M → Prop) (X : M) (x y : Part E X) := E x.val y.val
def MembershipStructure (E : M → M → Prop) (X a : M) :=
  StructureOK E false X a X ∧ ∀ x y, E x X → E y X → (graphValue E a x y ↔ E x y)

omit [Nonempty M] in
lemma downPart (tr : Core.transSet E B) : Down E {x | E x B} :=
  fun x y xy yB => tr y yB x xy

omit [Nonempty M] in
lemma evalAbsolute (tr : Core.transSet E B) (f x y : Part E B) :
    graphValue (edge E B) f x y ↔ graphValue E f.val x.val y.val :=
  valueIff (downPart tr) f x y

omit [Nonempty M] in
lemma graphAbsolute (tr : Core.transSet E B) (f x : Part E B) :
    graphOn (edge E B) f x ↔ graphOn E f.val x.val :=
  graphIff (downPart tr) f x

lemma varTerm {β : Type} (t : L.Term β) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i,rfl⟩
  | func f => nomatch f

section
variable {s h g a e l : M}
variable {D : Machine E o} {P : Programs} {α : Type}
local notation "N" => Codes.Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nd" a:max x:max y:max => D.ops.mkNode (D.ops.num a) x y
variable (T : Core.Truth.Context D P) {n m x y : Codes.Num E o}

open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
def seqF (X n f : α) :=
  Core.functionGraph f n ⊓ Core.univ (Core.univ
    ((Core.eval (some (some f)) (some none) none).imp (Core.mem none (some (some X)))))

lemma seqLaw (b : α → M) (X n f : α) :
    Core.satisfies E (seqF X n f) b ↔ finiteSeq E (b X) (b n) (b f) := by
  simp only [seqF,sat_inf,graphLaw,sat_all,sat_imp,Grid.sat_eval,memClause,Option.elim,finiteSeq]

lemma appVal {i v : M} (z : modelsZF E) (q : appended E h i v g) (j y : M) :
    graphValue E g j y ↔ graphValue E h j y ∨ j = i ∧ y = v := by
  constructor
  · rintro ⟨t,ht,p⟩
    exact ((q t).mp ht).imp (fun r => ⟨t,r,p⟩) (Arithmetic.coords z p)
  · rintro (⟨t,ht,p⟩|⟨rfl,rfl⟩)
    · exact ⟨t,(q t).mpr (.inl ht),p⟩
    obtain ⟨t,p,_⟩ := pairExists E z j y
    exact ⟨t,(q t).mpr (.inr p),p⟩

include T
lemma pairIndices {i j k r : N} (q : D.ops.pair i j = D.ops.pair k r) :
    i = k ∧ j = r := by
  simpa only [T.Lw.fst,T.Lw.snd] using And.intro (congrArg D.ops.left q) (congrArg D.ops.right q)

lemma tags {a b : ℕ} {i j : N}
    (q : (D.ops.pair (D.ops.num a) i).val = (D.ops.pair (D.ops.num b) j).val) :
    a = b ∧ i = j :=
  by
    obtain ⟨h,r⟩ := pairIndices T (show D.ops.pair (D.ops.num a) i = D.ops.pair (D.ops.num b) j from Subtype.ext q)
    exact ⟨T.Lw.inject h,r⟩

lemma readUnique (hs : graphOn E s o) (hh : graphOn E h n.val)
    {a b : M} (ha : readVar D s h x a) (hb : readVar D s h x b) : a = b := by
  rcases ha with ⟨i,⟨rfl,u⟩|⟨rfl,u⟩⟩ <;> rcases hb with ⟨j,⟨e,v⟩|⟨e,v⟩⟩ <;>
    obtain ⟨p,q⟩ := pairIndices T e
  · subst j
    exact (hs.1.2 _ i.property).unique u v
  · exact ((base T).nz j p).elim
  · exact ((base T).nz i p.symm).elim
  · have := (base T).inj p
    subst j
    exact (hh.1.2 _ ((hh.1.1 _).mpr ⟨_,u⟩)).unique u v

lemma checkRead {f y : M} (hs : finiteSeq E B o s) (hh : finiteSeq E B n.val h)
    (rx : readVar D s h x f) :
    readVar D s h x y ↔ y = f :=
  ⟨fun t => readUnique T hs.1 hh.1 t rx,fun t => t.symm ▸ rx⟩

def Slot (D : Machine E o) (n x : Num E o) :=
  (∃ i, D.ops.pair D.ops.zero i = x) ∨
  (∃ i : Num E o, E i.val n.val ∧ D.ops.pair (D.ops.succ i) D.ops.zero = x)

include T

lemma slotStats (u : Slot D n x) :
    D.ops.variableStep .malformed Z Z x = Z ∧
    ¬ E n.val (D.ops.variableStep .levels Z Z x).val := by
  rcases u with ⟨i,rfl⟩|⟨i,h,rfl⟩
  · simp [Ops.variableStep,T.Lw.fst,(T.Lw.select Z Z _ _).1 rfl,T.Lw.empty _]
  · simp only [Ops.variableStep,T.Lw.fst,T.Lw.snd,
      (T.Lw.select (S i) Z Z Z).2 ((base T).nz i),(T.Lw.select Z Z _ _).1 rfl,true_and]
    exact fun p => ((base T).ltS _ _).mp p |>.elim ((base T).asymm h)
      (fun e => noLoop T.H _ (e ▸ h : E i.val i.val))

lemma underMax (a b : N) (ha : ¬ E n.val a.val) (hb : ¬ E n.val b.val) :
    ¬ E n.val (D.ops.max a b).val := by
  by_cases h : E a.val b.val
  · rwa [(T.Lw.maximum a b).1 h]
  rwa [(T.Lw.maximum a b).2 h]

lemma atomOK (a : Slot D n x) (b : Slot D n y) :
    D.accepts false n (nd 0 x y) ∧ D.accepts false n (nd 1 x y) := by
  obtain ⟨i,j⟩ := slotStats T a
  obtain ⟨k,r⟩ := slotStats T b
  have z := (T.Lw.maximum Z Z).2 (T.Lw.empty _)
  have m := underMax T _ _ j r
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [i,k,z,m]

lemma impOK (a : D.accepts false n x) (b : D.accepts false n y) :
    D.accepts false n (nd 3 x y) := by
  have z := (T.Lw.maximum Z Z).2 (T.Lw.empty _)
  have m := underMax T _ _ a.2.1 b.2.1
  have h := a.2.2.resolve_left (by decide)
  have j := b.2.2.resolve_left (by decide)
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [a.1,b.1,h,j,z,m]

lemma allOK (a : D.accepts false (S n) x) :
    D.accepts false n (nd 4 x Z) := by
  have h := a.2.2.resolve_left (by decide)
  have m : ¬ E n.val (D.ops.pred (D.compute .levels Z Z x)).val := by
    have k := a.2.1
    generalize D.compute .levels Z Z x = d at k ⊢
    rcases (base T).casesN d with rfl|⟨j,rfl⟩
    · rw [show D.ops.pred (base T).z = Z from T.Lw.predZero]
      exact T.Lw.empty _
    rw [show D.ops.pred ((base T).s j) = j from T.Lw.predSucc j]
    exact mt ((base T).sLt n j).mpr k
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [a.1,h,m]

lemma botOK (n : N) : D.accepts false n Z := by
  have z (t) : D.compute t Z Z Z = Z := by
    rw [T.Lw.recursion,Ops.step,(T.Lw.select Z Z _ _).1 rfl]
  simp [Machine.accepts,z,T.Lw.empty _]



lemma oldSlot (a : Slot D n x) : Slot D (S n) x := by
  rcases a with h|⟨i,hi,q⟩
  · exact .inl h
  exact .inr ⟨i,((base T).ltS _ _).mpr (.inl hi),q⟩

lemma oldRead {v : M} (p : appended E h n.val a g) (r : readVar D s h x v) :
    readVar D s g x v := by
  obtain ⟨j,q|⟨q,hj⟩⟩ := r
  · exact ⟨j,.inl q⟩
  exact ⟨j,.inr ⟨q,(appVal T.H p _ _).mpr (.inl hj)⟩⟩

lemma impLaw (hl : Graph D false B e B l) (hs : finiteSeq E B o s) (hh : finiteSeq E B n.val h)
    (a : D.accepts false n x) (b : D.accepts false n y) :
    Holds E l (nd 3 x y).val s h ↔ (Holds E l x.val s h → Holds E l y.val s h) := by
  rw [holdsStep T hl (impOK T a b) hs hh,nodeBranch T]
  simp [Branch,T.Lw.inject.eq_iff]

local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (u4 x)
local notation "u6" x:max => some (u5 x)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

omit T
variable {W v : M}

/- W records pairs of source and target environments. Each environment consists of an assignment and a stack. -/
def Track (E : M → M → Prop) (W s h v g : M) :=
  ∃ a, kuratowski E s h a ∧ Holds E W a v g
def trackF (W s h v g : α) :=
  Core.exist (Core.pair (some s) (some h) v0 ⊓ holds (some W) v0 (some v) (some g))
lemma trackLaw (b : α → M) (W s h v g : α) :
    Core.satisfies E (trackF W s h v g) b ↔ Track E (b W) (b s) (b h) (b v) (b g) := by
  simp only [trackF,sat_ex,sat_inf,sat_pair,satHolds,Option.elim,Track]

def SeqOK (E : M → M → Prop) (B o n m W : M) :=
  ∀ s h v g, Track E W s h v g →
    finiteSeq E B o s ∧ finiteSeq E B n h ∧ finiteSeq E B o v ∧ finiteSeq E B m g
def seqOKF (B o n m W : α) :=
  Core.univ (Core.univ (Core.univ (Core.univ ((trackF (u4 W) v3 v2 v1 v0).imp
    (seqF (u4 B) (u4 o) v3 ⊓ (seqF (u4 B) (u4 n) v2 ⊓
    (seqF (u4 B) (u4 o) v1 ⊓ seqF (u4 B) (u4 m) v0)))))))
lemma seqOKLaw (b : α → M) (B o n m W : α) :
    Core.satisfies E (seqOKF B o n m W) b ↔ SeqOK E (b B) (b o) (b n) (b m) (b W) := by
  simp only [seqOKF,sat_all,sat_imp,sat_inf,trackLaw,seqLaw,Option.elim,SeqOK]

-- An input variable is absent, copied from a slot, or obtained by evaluation.
def Recipe (D : Machine E o) (W : M) (x j k : Num E o) (f : Bool) :=
  ∀ s h v g, Track E W s h v g → ∃ a b,
    readVar D v g j a ∧ readVar D v g k b ∧
    ∀ y, readVar D s h x y ↔ if f then graphValue E a b y else y = a

def Access (D : Machine E o) (W : M) :=
  ∀ x : Num E o, (∀ s h v g, Track E W s h v g → ∀ y, ¬ readVar D s h x y) ∨
    ∃ j k : Num E o, Recipe D W x j k false ∨ Recipe D W x j k true

def recipeF (P : Programs) (o z W x j k : α) (f : Bool) :=
  Core.univ (Core.univ (Core.univ (Core.univ ((trackF (u4 W) v3 v2 v1 v0).imp
    (Core.exist (Core.exist (lookupVar P (u6 o) (u6 z) (u2 v1) (u2 v0) (u6 j) v1 ⊓
      (lookupVar P (u6 o) (u6 z) (u2 v1) (u2 v0) (u6 k) v0 ⊓ Core.univ
        ((lookupVar P (u3 (u4 o)) (u3 (u4 z)) (u3 v3) (u3 v2) (u3 (u4 x)) v0).iff
          (if f then Core.eval v2 v1 v0 else Core.eq v0 v2))))))))))

def accessF (P : Programs) (o z W : α) :=
  Core.ball o (Core.univ (Core.univ (Core.univ (Core.univ ((trackF (u5 W) v3 v2 v1 v0).imp
    (Core.univ (lookupVar P (u6 o) (u6 z) (some v3) (some v2) (some v4) v0).not))))) ⊔
    Core.bex (some o) (Core.bex (u2 o)
      (recipeF P (u3 o) (u3 z) (u3 W) v2 v1 v0 false ⊔ recipeF P (u3 o) (u3 z) (u3 W) v2 v1 v0 true)))

include T
lemma recipeLaw (a : α → M) (w z W x j k : α) (f : Bool) (i p q : N)
    (hw : a w = o) (hz : a z = D.ops.zero.val) (hx : a x = i.val) (hj : a j = p.val) (hk : a k = q.val) :
    Core.satisfies E (recipeF P w z W x j k f) a ↔ Recipe D (a W) i p q f := by
  cases f <;> simp only [recipeF,sat_all,sat_imp,trackLaw,sat_ex,sat_inf,Core.Truth.sat_iff,
    sat_eq,sat_eval,Option.elim,Recipe,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    refine forall_congr' fun s => forall_congr' fun h => forall_congr' fun v =>
      forall_congr' fun g => imp_congr_right fun _ => exists_congr fun b =>
      exists_congr fun c => and_congr (lookupSpec T _ _ _ _ _ _ _ p (by exact hw) (by exact hz) (by exact hj))
        (and_congr (lookupSpec T _ _ _ _ _ _ _ q (by exact hw) (by exact hz) (by exact hk)) (forall_congr' fun y =>
          iff_congr (lookupSpec T _ _ _ _ _ _ _ i (by exact hw) (by exact hz) (by exact hx)) Iff.rfl))

lemma accessLaw (a : α → M) (w z W : α) (hw : a w = o) (hz : a z = D.ops.zero.val) :
    Core.satisfies E (accessF P w z W) a ↔ Access D (a W) := by
  simp only [accessF,Core.ball,sat_all,sat_imp,memClause,sat_or,sat_bex,sat_not,trackLaw,Option.elim,
    hw,subAll (E := E) (o := o),subEx (E := E) (o := o),Access]
  refine forall_congr' fun i => or_congr ?_ (exists_congr fun j => exists_congr fun k =>
    or_congr (recipeLaw T _ _ _ _ _ _ _ _ i j k (by exact hw) (by exact hz) rfl rfl rfl)
      (recipeLaw T _ _ _ _ _ _ _ _ i j k (by exact hw) (by exact hz) rfl rfl rfl))
  exact forall_congr' fun s => forall_congr' fun h => forall_congr' fun v =>
    forall_congr' fun g => imp_congr_right fun _ => forall_congr' fun y =>
      not_congr (lookupSpec T _ _ _ _ _ _ _ i (by exact hw) (by exact hz) rfl)

open private seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- A common bound for all environments, including stacks of any
internal finite length. This bound is independent of the code. -/
lemma environmentBound (B : M) :
    ∃ d, ∀ s h, finiteSeq E B o s → ∀ i : N, finiteSeq E B i.val h →
      ∀ t, kuratowski E s h t → E t d := by
  obtain ⟨maps,hm,_⟩ := existsMaps E T.H o B
  obtain ⟨stackSet,hg,_⟩ := (finiteSequences E T.H o T.ho B).1
  obtain ⟨d,hd,_⟩ := existsProduct E T.H maps stackSet
  refine ⟨d,fun s h hs i hi t ht => (hd t).mpr ⟨s,?_,h,?_,ht⟩⟩
  · exact (hm s).mpr ((seqIff T.H _ _ _).mp hs)
  · exact (hg h).mpr ⟨i.val,i.property,hi⟩

lemma buildTrack (n m : N) (B : M) (R : M → M → M → M → Prop) {j}
    (p : Form (Option (Option (Option (Option (Fin j)))))) (b : Fin j → M)
    (law : ∀ s h v g, Core.satisfies E p (fun i => i.elim g (fun i => i.elim v
      (fun i => i.elim h (fun i => i.elim s b)))) ↔ R s h v g)
    (ok : ∀ s h v g, R s h v g →
      finiteSeq E B o s ∧ finiteSeq E B n.val h ∧ finiteSeq E B o v ∧ finiteSeq E B m.val g) :
    ∃ W, SeqOK E B o n.val m.val W ∧ ∀ s h v g, Track E W s h v g ↔ R s h v g := by
  obtain ⟨env,bound⟩ := environmentBound T B
  obtain ⟨d,hd,_⟩ := existsProduct E T.H env env
  let Q := fun z => ∃ s h v g, R s h v g ∧ ∃ a, kuratowski E s h a ∧ Key E a v g z
  let q : Form (Option (Fin j)) :=
    Core.exist (Core.exist (Core.exist (Core.exist
      (Formula.relabel (Option.map (Option.map (Option.map (Option.map some)))) p ⊓
        Core.exist (Core.pair v4 v3 v0 ⊓ key v0 v2 v1 (some v4))))))
  have qlaw (z) : Core.satisfies E q (fun i => i.elim z b) ↔ Q z := by
    simp only [q,sat_ex,sat_inf,sat_pair,satKey,Option.elim,Q]
    refine exists_congr fun s => exists_congr fun h => exists_congr fun v =>
      exists_congr fun g => and_congr ?_ Iff.rfl
    let _ := Core.interpret E
    unfold Core.satisfies
    rw [Formula.realize_relabel]
    refine Iff.trans ?_ (law s h v g)
    apply iff_of_eq
    apply congrArg (Formula.Realize p)
    funext i
    rcases i with _|(_|(_|(_|i))) <;> rfl
  obtain ⟨W,hw,_⟩ := exactSubset E T.H q b d
  have mem (z) : E z W ↔ E z d ∧ Q z :=
    (hw z).trans (and_congr Iff.rfl (qlaw z))
  have sound (s h v g) (w : Track E W s h v g) : R s h v g := by
    obtain ⟨i,hi,z,hz,key₁⟩ := w
    obtain ⟨s',h',v',g',r,i',hi',key₂⟩ := ((mem z).mp hz).2
    obtain ⟨rfl,rfl,rfl⟩ := keyInj T key₁ key₂
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords T.H hi hi'
    exact r
  refine ⟨W,fun s h v g w => ok _ _ _ _ (sound s h v g w),
    fun s h v g => ⟨sound s h v g,fun r => ?_⟩⟩
  obtain ⟨i,hi,_⟩ := pairExists E T.H s h
  obtain ⟨j,hj,_⟩ := pairExists E T.H v g
  obtain ⟨z,hz,_⟩ := pairExists E T.H i j
  have keyZ : Key E i v g z := ⟨j,hj,hz⟩
  obtain ⟨hs,hh,hv,hg⟩ := ok s h v g r
  have inD := (hd z).mpr ⟨i,bound s h hs n hh i hi,j,bound v g hv m hg j hj,hz⟩
  exact ⟨i,hi,z,(mem z).mpr ⟨inD,s,h,v,g,r,i,hi,keyZ⟩,keyZ⟩

lemma readBeforePush {v y : M} (ne : D.ops.pair (S n) Z ≠ x)
    (q : appended E h n.val v g) : readVar D s g x y ↔ readVar D s h x y := by
  refine ⟨?_,oldRead T q⟩
  rintro ⟨i,free|⟨e,r⟩⟩
  · exact ⟨i,.inl free⟩
  refine ⟨i,.inr ⟨e,((appVal T.H q _ _).mp r).resolve_right ?_⟩⟩
  intro h
  have hi : i = n := Subtype.ext h.1
  exact ne (hi ▸ e)

def Pushed (E : M → M → Prop) (B n m W s a v b : M) :=
  ∃ h g y, Track E W s h v g ∧ E y B ∧ appended E h n y a ∧ appended E g m y b

/- Pushing the same element onto both stacks preserves access to the old variables and makes the new variable directly readable. -/
lemma push (seq : SeqOK E B o n.val m.val W) (acc : Access D W) :
    ∃ V, SeqOK E B o (S n).val (S m).val V ∧ Access D V ∧
      ∀ s a v b, Track E V s a v b ↔ Pushed E B n.val m.val W s a v b := by
  let p : Form (Option (Option (Option (Option (Fin 4))))) :=
    Core.exist (Core.exist (Core.exist
      (trackF (u3 (u4 0)) (u3 v3) v2 (u3 v1) v1 ⊓
        (Core.mem v0 (u3 (u4 1)) ⊓
          (appendForm v2 (u3 (u4 2)) v0 (u3 v2) ⊓ appendForm v1 (u3 (u4 3)) v0 (u3 v0))))))
  obtain ⟨V,hV,r⟩ := buildTrack T (S n) (S m) B (Pushed E B n.val m.val W)
    p ![W,B,n.val,m.val] (by
      intro s a v b
      simp only [p,sat_ex,sat_inf,trackLaw,memClause,appendForm,sat_all,Core.Truth.sat_iff,
        sat_or,sat_pair,Option.elim,Pushed,appended]
      rfl) (by
      rintro s a v b ⟨h,g,y,q,hy,pa,pb⟩
      obtain ⟨hs,hh,hv,hg⟩ := seq _ _ _ _ q
      exact ⟨hs,appendSeq T hh hy pa,hv,appendSeq T hg hy pb⟩)
  refine ⟨V,hV,?_,r⟩
  intro x
  by_cases j : D.ops.pair (S n) Z = x
  · subst x
    refine .inr ⟨D.ops.pair (S m) Z,D.ops.pair (S m) Z,.inl ?_⟩
    intro s a v b q
    obtain ⟨h,g,y,t,hy,pa,pb⟩ := (r _ _ _ _).mp q
    have rd : readVar D v b (D.ops.pair (S m) Z) y := ⟨m,.inr ⟨rfl,lastRead T pb⟩⟩
    have rx : readVar D s a (D.ops.pair (S n) Z) y := ⟨n,.inr ⟨rfl,lastRead T pa⟩⟩
    obtain ⟨hs,ha,_⟩ := hV _ _ _ _ q
    exact ⟨y,y,rd,rd,fun _ => checkRead T hs ha rx⟩
  have lift {i k f} (w : Recipe D W x i k f) : Recipe D V x i k f := by
    intro s a v b q
    obtain ⟨h,g,y,t,hy,pa,pb⟩ := (r _ _ _ _).mp q
    obtain ⟨c,d,hc,hd,u⟩ := w _ _ _ _ t
    exact ⟨c,d,oldRead T pb hc,oldRead T pb hd,fun z => (readBeforePush T j pa).trans (u z)⟩
  rcases acc x with w|⟨i,k,w⟩
  · refine .inl fun s a v b q z => ?_
    obtain ⟨h,g,y,t,hy,pa,pb⟩ := (r _ _ _ _).mp q
    exact mt (readBeforePush T j pa).mp (w _ _ _ _ t z)
  exact .inr ⟨i,k,w.imp lift lift⟩

def getF (f : Bool) (a b x : α) := if f then Core.eval a b x else Core.eq x a

def atomF (f r : Bool) (tag : ℕ) : Form (Fin 4) :=
  Core.exist (Core.exist (getF f (u2 0) (u2 1) v1 ⊓
    (getF r (u2 2) (u2 3) v0 ⊓ (if tag = 0 then Core.eq v1 v0 else Core.mem v1 v0))))

omit T [Nonempty M] in
lemma slotOf {v a} (q : graphOn E h m.val) (r : readVar D v h x a) : Slot D m x := by
  obtain ⟨i,⟨j,_⟩|⟨j,u⟩⟩ := r
  · exact .inl ⟨i,j⟩
  exact .inr ⟨i,(q.1.1 _).mpr ⟨_,u⟩,j⟩

omit T [Nonempty M] in
lemma getLaw (tr : Core.transSet E B) [Nonempty (Part E B)] (v : α → Part E B)
    (f : Bool) (a b y : α) :
    Core.satisfies (edge E B) (getF f a b y) v ↔
      if f then graphValue E (v a).val (v b).val (v y).val else (v y).val = (v a).val := by
  cases f
  · exact (sat_eq _ _ _).trans Subtype.ext_iff
  · exact (sat_eval _ _ _ _).trans (evalAbsolute tr _ _ _)


end
variable {D : Machine E o} {P : Programs} {α : Type}
local notation "N" => Codes.Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nd" a:max x:max y:max => D.ops.mkNode (D.ops.num a) x y
variable (T : Core.Truth.Context D P) {n m x y : Codes.Num E o}
include T
-- Uniform variant of FND02 LocalEmbedding.lean, Translate.compile.
-- In particular the chosen code precedes the model quantifier.
lemma uniformCompile
    {j : ℕ} (p : L.BoundedFormula α j) (f : α ⊕ Fin j → N) (hf : ∀ i, Slot D n (f i)) :
    ∃ z : N, D.accepts false n z ∧
      ∀ B e l, Graph D false B e B l → MembershipStructure E B e →
      letI := Core.interpret (edge E B)
      ∀ s h, finiteSeq E B o s → finiteSeq E B n.val h →
      ∀ (v : α → Part E B) (b : Fin j → Part E B),
      (∀ i, readVar D s h (f i) (Sum.elim v b i).val) →
      (Holds E l z.val s h ↔ p.Realize v b) := by
  induction p generalizing n with
  | falsum => exact ⟨Z,botOK T n,fun B e l hl eb s h _ _ _ _ _ => iff_of_false (botFalse T hl s h) id⟩
  | equal a b =>
    obtain ⟨i,rfl⟩ := varTerm a
    obtain ⟨j,rfl⟩ := varTerm b
    have ok := (atomOK T (hf i) (hf j)).1
    refine ⟨_,ok,fun B e l hl eb s h hs hh v b r => ?_⟩
    have read (i y) : readVar D s h (f i) y ↔ y = (Sum.elim v b i).val :=
      ⟨fun t => readUnique T hs.1 hh.1 t (r i),fun t => t.symm ▸ r i⟩
    rw [holdsStep T hl ok hs hh,nodeBranch T]
    simp [Branch,T.Lw.inject.eq_iff,read,Subtype.val_inj]
    rfl
  | rel a ts =>
    let i := Fin.cast a.down.symm 0
    let j := Fin.cast a.down.symm 1
    obtain ⟨k,hk⟩ := varTerm (ts i)
    obtain ⟨m,hm⟩ := varTerm (ts j)
    have ok := (atomOK T (hf k) (hf m)).2
    refine ⟨_,ok,fun B e l hl eb s h hs hh v b r => ?_⟩
    have read (i y) : readVar D s h (f i) y ↔ y = (Sum.elim v b i).val :=
      ⟨fun t => readUnique T hs.1 hh.1 t (r i),fun t => t.symm ▸ r i⟩
    rw [holdsStep T hl ok hs hh,nodeBranch T]
    let _ := Core.interpret (edge E B)
    change _ ↔ edge E B ((ts i).realize (Sum.elim v b)) ((ts j).realize (Sum.elim v b))
    rw [hk,hm]
    simpa [Branch,T.Lw.inject.eq_iff,read] using eb.2 _ _ (Sum.elim v b k).property
      (Sum.elim v b m).property
  | imp p q ip iq =>
    obtain ⟨x,hx,rx⟩ := ip f hf
    obtain ⟨y,hy,ry⟩ := iq f hf
    refine ⟨_,impOK T hx hy,fun B e l hl eb s h hs hh v b r => ?_⟩
    exact (impLaw T hl hs hh hx hy).trans (imp_congr (rx B e l hl eb s h hs hh v b r) (ry B e l hl eb s h hs hh v b r))
  | @all j p ih =>
    let f' := Sum.elim (f ∘ Sum.inl) (Fin.snoc (f ∘ Sum.inr) (D.ops.pair (S n) Z))
    have ok : ∀ i, Slot D (S n) (f' i) := by
      rintro (i|i)
      · exact oldSlot T (hf (.inl i))
      cases i using Fin.lastCases with
      | last => simp only [f',Sum.elim_inr,Fin.snoc_last]; exact .inr ⟨n,(base T).self n,rfl⟩
      | cast i => simpa [f'] using oldSlot T (hf (.inr i))
    obtain ⟨x,hx,rx⟩ := ih f' ok
    refine ⟨_,allOK T hx,fun B e l hl eb s h hs hh v b r => ?_⟩
    let _ := Core.interpret (edge E B)
    rw [nodeAll T hl (allOK T hx) hs hh,BoundedFormula.realize_all]
    have step (y : Part E B) (g) (q : appended E h n.val y.val g) :
        Holds E l x.val s g ↔ p.Realize v (Fin.snoc b y) := by
      apply rx B e l hl eb s g hs (appendSeq T hh y.property q)
      rintro (i|i)
      · exact oldRead T q (r (.inl i))
      cases i using Fin.lastCases with
      | last =>
        simp only [f',Sum.elim_inr,Fin.snoc_last]
        exact ⟨n,.inr ⟨rfl,lastRead T q⟩⟩
      | cast i => simpa [f'] using oldRead T q (r (.inr i))
    constructor
    · intro a y
      obtain ⟨g,q,w⟩ := a y.val y.property
      exact (step y g q).mp w
    · intro a y hy
      obtain ⟨g,⟨q,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ n.property).2 h hh).2.2 y hy _ (T.Lw.next n)
      exact ⟨g,q,(step ⟨y,hy⟩ g q).mpr (a _)⟩

theorem sharedTemplate (p : Form α) (f : α → N) (hf : ∀ i, Slot D n (f i)) :
    ∃ z : N, D.accepts false n z ∧
      ∀ B e l, Graph D false B e B l → MembershipStructure E B e →
      ∀ s h, finiteSeq E B o s → finiteSeq E B n.val h →
      ∀ v : α → Part E B, (∀ i, readVar D s h (f i) (v i).val) →
      (Holds E l z.val s h ↔ Core.truth (edge E B) p v) := by
  obtain ⟨z,hz,q⟩ := uniformCompile T p (Sum.elim f Fin.elim0)
    (Sum.rec hf (fun i => i.elim0))
  refine ⟨z,hz,fun B e l h b s g hs hg v r => q B e l h b s g hs hg v Fin.elim0 ?_⟩
  rintro (i|i)
  · exact r i
  exact i.elim0

variable {A L R U W : M}

def Side (A L B R X l : M) := X = A ∧ l = L ∨ X = B ∧ l = R
def Inputs (E : M → M → Prop) (X o n m s h v g : M) :=
  finiteSeq E X o s ∧ finiteSeq E X n h ∧ finiteSeq E X o v ∧ finiteSeq E X m g

def CommonCode (D : Machine E o) (A L B R W : M) (n m p : Num E o) :=
  ∃ q : Num E o, D.accepts false m q ∧
    ∀ X l, Side A L B R X l → ∀ s h v g, Track E W s h v g →
      Inputs E X o n.val m.val s h v g → (Holds E l p.val s h ↔ Holds E l q.val v g)

def Below (D : Machine E o) (U A L B R : M) (d : Num E o) :=
  ∀ p : Num E o, E (depth D p).val d.val → ∀ n m : Num E o, ∀ W,
    SeqOK E U o n.val m.val W → Access D W → CommonCode D A L B R W n m p

local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (u4 x)
local notation "u6" x:max => some (u5 x)
local notation "u7" x:max => some (u6 x)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))

def commonF (P : Programs) (o z A L B R W n m p : α) :=
  Core.bex o (validAt P false (some o) (some z) (some m) v0 ⊓
    Core.univ (Core.univ ((((Core.eq v1 (u3 A) ⊓ Core.eq v0 (u3 L)) ⊔
      (Core.eq v1 (u3 B) ⊓ Core.eq v0 (u3 R)))).imp
    (Core.univ (Core.univ (Core.univ (Core.univ ((trackF (u7 W) v3 v2 v1 v0).imp
      ((seqF v5 (u7 o) v3 ⊓ (seqF v5 (u7 n) v2 ⊓
        (seqF v5 (u7 o) v1 ⊓ seqF v5 (u7 m) v0))).imp
      ((holds v4 (u7 p) v3 v2).iff (holds v4 v6 v1 v0)))))))))))

def belowF (P : Programs) (w z U A L B R d : α) :=
  Core.ball w ((Core.exist (test P .depth (u2 w) (u2 z) v1 v0 ⊓ Core.mem v0 (u2 d))).imp
    (Core.ball (some w) (Core.ball (u2 w) (Core.univ
      ((seqOKF (u4 U) (u4 w) v2 v1 v0).imp ((accessF P (u4 w) (u4 z) v0).imp
        (commonF P (u4 w) (u4 z) (u4 A) (u4 L) (u4 B) (u4 R) v0 v2 v1 v3)))))))

lemma commonLaw (a : α → M) (w z A L B R W n m p : α) (i j k : N)
    (hw : a w = o) (hz : a z = D.ops.zero.val) (hn : a n = i.val)
    (hm : a m = j.val) (hp : a p = k.val) :
    Core.satisfies E (commonF P w z A L B R W n m p) a ↔
    CommonCode D (a A) (a L) (a B) (a R) (a W) i j k := by
  simp only [commonF,sat_bex,sat_inf,sat_all,sat_imp,trackLaw,Core.Truth.sat_iff,
    satHolds,Option.elim,hw,subEx (E := E) (o := o),hp,CommonCode,Inputs,Side,
    sat_eq,sat_or,seqLaw,hn,hm]
  refine exists_congr fun q => and_congr ?_ Iff.rfl
  exact accepts_clause T.R false _ _ _ _ _ j q (by exact hw) (by exact hz) (by exact hm) rfl

lemma belowLaw (a : α → M) (w z U A L B R d : α) (i : N)
    (hw : a w = o) (hz : a z = D.ops.zero.val) (hd : a d = i.val) :
    Core.satisfies E (belowF P w z U A L B R d) a ↔ Below D (a U) (a A) (a L) (a B) (a R) i := by
  have R' := T.R
  unfold Machine.represents at R'
  simp only [belowF,Core.ball,sat_all,sat_imp,sat_inf,sat_ex,memClause,seqOKLaw,
    test,show @operation = @call from rfl,call_clause,Option.elim,hw,hz,hd,
    subAll (E := E) (o := o),R',Machine.exec,exists_eq_left,Below,depth]
  exact forall_congr' fun p => imp_congr_right fun _ => forall_congr' fun n =>
    forall_congr' fun m => forall_congr' fun W => imp_congr_right fun _ =>
      imp_congr (accessLaw T _ _ _ _ (by exact hw) (by exact hz))
        (commonLaw T _ _ _ _ _ _ _ _ _ _ _ n m p (by exact hw) (by exact hz) rfl rfl rfl)

structure PairModels (D : Machine E o) (U A L B R : M) : Prop where
  info : ∀ X l, Side A L B R X l → setIncl E X U ∧ Core.transSet E X ∧
    ∃ e, Graph D false X e X l ∧ MembershipStructure E X e

variable (Mdl : PairModels D U A L B R)
include Mdl

theorem impossible (p : N)
    (fail : ∀ X l, Side A L B R X l → ∀ s h v g, Track E W s h v g →
      Inputs E X o n.val m.val s h v g → ¬ Holds E l p.val s h) :
    CommonCode D A L B R W n m p := by
  refine ⟨_,botOK T m,fun X l u s h v g w a => ?_⟩
  obtain ⟨_,_,_,hl,_⟩ := Mdl.info X l u
  exact iff_of_false (fail X l u s h v g w a) (botFalse T hl v g)

-- The recipe indices are shared, even for tracks belonging to just one side.
lemma sharedAtom
    (seq : SeqOK E U o n.val m.val W) (ne : ∃ s h v g, Track E W s h v g)
    {tag i j k d : N} {f r : Bool}
    (rx : Recipe D W x i j f) (ry : Recipe D W y k d r)
    (ht : tag = D.ops.num 0 ∨ tag = D.ops.num 1)
    (hp : D.accepts false n (D.ops.mkNode tag x y)) :
    CommonCode D A L B R W n m (D.ops.mkNode tag x y) := by
  classical
  let t : ℕ := if tag = D.ops.num 0 then 0 else 1
  have slots : ∀ z, Slot D m (![i,j,k,d] z) := by
    obtain ⟨s,h,v,g,w⟩ := ne
    obtain ⟨_,_,hv,hg⟩ := seq _ _ _ _ w
    obtain ⟨a,b,p,q,_⟩ := rx _ _ _ _ w
    obtain ⟨c,u,o,z,_⟩ := ry _ _ _ _ w
    intro j
    fin_cases j
    · exact slotOf hg.1 p
    · exact slotOf hg.1 q
    · exact slotOf hg.1 o
    · exact slotOf hg.1 z
  obtain ⟨z,hz,law⟩ := sharedTemplate T (atomF f r t) ![i,j,k,d] slots
  refine ⟨z,hz,fun X l u s h v g w a => ?_⟩
  obtain ⟨_,tr,e,hl,eb⟩ := Mdl.info X l u
  obtain ⟨hs,hh,hv,hg⟩ := a
  obtain ⟨a,b,pa,pb,ax⟩ := rx _ _ _ _ w
  obtain ⟨c,u,pc,pu,ay⟩ := ry _ _ _ _ w
  let args : Fin 4 → Part E X := ![⟨a,readIn hv hg pa⟩,⟨b,readIn hv hg pb⟩,
    ⟨c,readIn hv hg pc⟩,⟨u,readIn hv hg pu⟩]
  have q := law X e l hl eb v g hv hg args (by
    intro i
    fin_cases i
    · exact pa
    · exact pb
    · exact pc
    · exact pu)
  rw [q,holdsStep T hl hp hs hh,nodeBranch T]
  let _ : Nonempty (Part E X) := ⟨args 0⟩
  have eq : (∃ A C, readVar D s h x A ∧ readVar D s h y C ∧
      (if t = 0 then A = C else E A C)) ↔
      Core.satisfies (edge E X) (atomF f r t) args := by
    simp only [atomF,sat_ex,sat_inf,getLaw tr,Option.elim]
    have endLaw (A C : Part E X) : Core.satisfies (edge E X)
        (if t = 0 then Core.eq v1 v0 else Core.mem v1 v0)
        (fun i => i.elim C (fun i => i.elim A args)) ↔
        (if t = 0 then A.val = C.val else E A.val C.val) := by
      split
      · exact (sat_eq ..).trans Subtype.ext_iff
      · exact memClause ..
    constructor
    · rintro ⟨A,C,p,q,v⟩
      exact ⟨⟨A,readIn hs hh p⟩,⟨C,readIn hs hh q⟩,(ax _).mp p,(ay _).mp q,(endLaw _ _).mpr v⟩
    · rintro ⟨A,C,p,q,v⟩
      exact ⟨A.val,C.val,(ax _).mpr p,(ay _).mpr q,(endLaw _ _).mp v⟩
  refine Iff.trans ?_ eq
  have edge (a b) (p : readVar D s h x a) (q : readVar D s h y b) :=
    eb.2 a b (readIn hs hh p) (readIn hs hh q)
  rcases ht with rfl|rfl <;> simp [Branch,T.Lw.inject.eq_iff,t]
  exact exists_congr fun a => and_congr_right fun p => exists_congr fun b =>
    and_congr_right fun q => edge a b p q

lemma commonStep (p : N) (ih : Below D U A L B R (depth D p))
    (seq : SeqOK E U o n.val m.val W) (acc : Access D W) :
    CommonCode D A L B R W n m p := by
  by_cases ne : ∃ s h v g, Track E W s h v g
  case neg => exact impossible T Mdl p (fun X l u s h v g w a => (ne ⟨s,h,v,g,w⟩).elim)
  by_cases hp : D.accepts false n p
  case neg =>
    apply impossible T Mdl
    intro X l u s h v g w a
    obtain ⟨_,_,_,hl,_⟩ := Mdl.info X l u
    exact mt (validOf T hl a.2.1) hp
  by_cases node : ∃ tag x y, D.ops.mkNode tag x y = p
  case neg =>
    apply impossible T Mdl
    intro X l u s h v g w a q
    obtain ⟨_,_,_,hl,_⟩ := Mdl.info X l u
    obtain ⟨hs,hh,_⟩ := a
    obtain ⟨tag,x,y,e,_⟩ := (holdsStep T hl hp hs hh).mp q
    exact node ⟨_,_,_,e⟩
  obtain ⟨tag,x,y,rfl⟩ := node
  by_cases all : tag = D.ops.num 4
  · subst tag
    obtain ⟨V,sv,av,ev⟩ := push T seq acc
    rw [(node4 T x y).1] at ih
    obtain ⟨z,hz,q⟩ := ih x ((base T).self _) _ _ V sv av
    refine ⟨_,allOK T hz,fun X l u s h v g w a => ?_⟩
    obtain ⟨subX,_,_,hl,_⟩ := Mdl.info X l u
    obtain ⟨hs,hh,hv,hg⟩ := a
    rw [nodeAll T hl hp hs hh,nodeAll T hl (allOK T hz) hv hg]
    constructor
    · intro allx a ha
      obtain ⟨b,pb,hb⟩ := allx a ha
      obtain ⟨c,⟨pc,_⟩,_⟩ := (((finiteSequences E T.H o T.ho X).2 _ m.property).2 g hg).2.2 a ha _ (T.Lw.next m)
      exact ⟨c,pc,(q X l u s b v c ((ev ..).mpr ⟨h,g,a,w,subX _ ha,pb,pc⟩) ⟨hs,appendSeq T hh ha pb,hv,appendSeq T hg ha pc⟩).mp hb⟩
    · intro allx a ha
      obtain ⟨c,pc,hc⟩ := allx a ha
      obtain ⟨b,⟨pb,_⟩,_⟩ := (((finiteSequences E T.H o T.ho X).2 _ n.property).2 h hh).2.2 a ha _ (T.Lw.next n)
      exact ⟨b,pb,(q X l u s b v c ((ev ..).mpr ⟨h,g,a,w,subX _ ha,pb,pc⟩) ⟨hs,appendSeq T hh ha pb,hv,appendSeq T hg ha pc⟩).mpr hc⟩
  by_cases imp : tag = D.ops.num 3
  · subst tag
    rw [(node3 T x y).1] at ih
    have bounds (a b : N) : E a.val (S (D.ops.max a b)).val ∧ E b.val (S (D.ops.max a b)).val := by
      by_cases ab : E a.val b.val
      · rw [(T.Lw.maximum a b).1 ab]
        exact ⟨((base T).ltS _ _).mpr (.inl ab),(base T).self _⟩
      rw [(T.Lw.maximum a b).2 ab]
      exact ⟨(base T).self _,((base T).ltS _ _).mpr (leCases T ab)⟩
    have z := bounds (depth D x) (depth D y)
    obtain ⟨a,ha,ra⟩ := ih x z.1 n m W seq acc
    obtain ⟨b,hb,rb⟩ := ih y z.2 n m W seq acc
    refine ⟨_,impOK T ha hb,fun X l u s h v g w a => ?_⟩
    obtain ⟨subX,_,_,hl,_⟩ := Mdl.info X l u
    obtain ⟨hs,hh,hv,hg⟩ := a
    rw [impLaw T hl hv hg ha hb,holdsStep T hl hp hs hh,nodeBranch T]
    simpa [Branch,T.Lw.inject.eq_iff] using imp_congr (ra X l u s h v g w ⟨hs,hh,hv,hg⟩) (rb X l u s h v g w ⟨hs,hh,hv,hg⟩)
  have unary : tag ≠ D.ops.num 2 := by
    rintro rfl
    have bad := hp.2.2.resolve_left (by decide)
    change D.compute .usesUnary Z Z (nd 2 x y) = Z at bad
    rw [computeNode T] at bad
    simp only [Ops.branch,Machine.Laws.zero_num D.ops,
      Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T] at bad
    simp [T.Lw.inject.eq_iff] at bad
  have yes (X l) (u : Side A L B R X l) (s h v g) (w : Track E W s h v g) (a : Inputs E X o n.val m.val s h v g) (q : Holds E l (D.ops.mkNode tag x y).val s h) :
      (tag = D.ops.num 0 ∨ tag = D.ops.num 1) ∧ ∃ a b, readVar D s h x a ∧ readVar D s h y b := by
    obtain ⟨_,_,_,hl,_⟩ := Mdl.info X l u
    obtain ⟨hs,hh,_⟩ := a
    rw [holdsStep T hl hp hs hh,nodeBranch T] at q
    simp only [Branch,unary,imp,all,false_and,or_false] at q
    obtain ⟨a,b,pa,pb,r⟩ := q
    exact ⟨r.imp And.left And.left,a,b,pa,pb⟩
  by_cases ht : tag = D.ops.num 0 ∨ tag = D.ops.num 1
  case neg => exact impossible T Mdl _ fun X l u s h v g w a q => ht (yes X l u s h v g w a q).1
  rcases acc x with no|⟨i,j,r⟩
  · apply impossible T Mdl
    intro X l u s h v g w a q
    obtain ⟨a,_,ha,_⟩ := (yes X l u s h v g w a q).2
    exact no s h v g w a ha
  rcases acc y with no|⟨k,d,t⟩
  · apply impossible T Mdl
    intro X l u s h v g w a q
    obtain ⟨_,b,_,hb⟩ := (yes X l u s h v g w a q).2
    exact no s h v g w b hb
  rcases r with r|r <;> rcases t with t|t <;> exact sharedAtom T Mdl seq ne r t ht hp

lemma commonSimulation (p : N)
    (seq : SeqOK E U o n.val m.val W) (acc : Access D W) :
    CommonCode D A L B R W n m p := by
  have ind : ∀ d, Below D U A L B R d := by
    refine indN (base T) (Below D U A L B R) (belowF P (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) none)
      ![o,D.ops.zero.val,U,A,L,B,R] (fun i => belowLaw T _ _ _ _ _ _ _ _ _ i rfl rfl rfl)
      (fun _ h => (T.Lw.empty _ h).elim) ?_
    intro i prev x hx n m W seq acc
    apply commonStep T Mdl x _ seq acc
    intro y hy
    rcases ((base T).ltS _ _).mp hx with h|h
    · exact prev y (transLT T hy h)
    rw [show depth D x = i from h] at hy
    exact prev y hy
  exact ind (S (depth D p)) p ((base T).self _) _ _ W seq acc

open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
omit T Mdl
/-- A formula in both models with r bound slots. The free slot i carries
the critical point. It can be reused because the matrix overwrites it. -/
def Real (D : Machine E o) (A L B R : M) (i : Num E o) (r : ℕ)
    (H : M → M → M → M → (Fin r → M) → Prop) :=
  ∃ c : Num E o, D.accepts false (D.ops.num r) c ∧
    ∀ X l a, Side A L B R X l → Graph D false X a X l → InternalDescentDiagram.Membership E X a →
    ∀ s g k, finiteSeq E X o s → finiteSeq E X (D.ops.num r).val g → graphValue E s i.val k →
    ∀ b : Fin r → M, (∀ j, graphValue E g (D.ops.num j.val).val (b j)) →
      (Holds E l c.val s g ↔ H X a s k b)

variable {r : ℕ} {i j : Num E o} {H K : M → M → M → M → (Fin r → M) → Prop}
include T
lemma neg (h : Real D A L B R i r H) :
    Real D A L B R i r (fun X a s k b => ¬ H X a s k b) := by
  obtain ⟨c,hc,w⟩ := h
  refine ⟨_,impOK T hc (botOK T _),fun X l a u hl ma s g k hs hg hk b hb => ?_⟩
  rw [impLaw T hl hs hg hc (botOK T _),w X l a u hl ma s g k hs hg hk b hb]
  exact imp_congr Iff.rfl (iff_false_intro (botFalse T hl s g))

lemma impl (h : Real D A L B R i r H) (q : Real D A L B R i r K) :
    Real D A L B R i r (fun X a s k b => H X a s k b → K X a s k b) := by
  obtain ⟨c,hc,w⟩ := h
  obtain ⟨t,ht,v⟩ := q
  refine ⟨_,impOK T hc ht,fun X l a u hl ma s g k hs hg hk b hb => ?_⟩
  rw [impLaw T hl hs hg hc ht,w X l a u hl ma s g k hs hg hk b hb,
    v X l a u hl ma s g k hs hg hk b hb]

omit T [Nonempty M] in
lemma equiv (h : Real D A L B R i r H)
    (e : ∀ X a s k b, H X a s k b ↔ K X a s k b) : Real D A L B R i r K := by
  obtain ⟨c,hc,w⟩ := h
  exact ⟨c,hc,fun X l a u hl ma s g k hs hg hk b hb =>
    (w X l a u hl ma s g k hs hg hk b hb).trans (e X a s k b)⟩

lemma conj (h : Real D A L B R i r H) (q : Real D A L B R i r K) :
    Real D A L B R i r (fun X a s k b => H X a s k b ∧ K X a s k b) :=
  equiv (neg T (impl T h (neg T q))) (by intros; tauto)

lemma bi (h : Real D A L B R i r H) (q : Real D A L B R i r K) :
    Real D A L B R i r (fun X a s k b => H X a s k b ↔ K X a s k b) :=
  equiv (conj T (impl T h q) (impl T q h)) (by intros; tauto)

variable {J : M → M → M → M → (Fin (r+1) → M) → Prop}
lemma universal (h : Real D A L B R i (r+1) J) :
    Real D A L B R i r (fun X a s k b => ∀ x, E x X → J X a s k (Fin.snoc b x)) := by
  obtain ⟨c,hc,w⟩ := h
  let t := D.ops.num r
  change D.accepts false (S t) c at hc
  refine ⟨_,allOK T hc,fun X l a u hl ma s g k hs hg hk b hb => ?_⟩
  rw [nodeAll T hl (allOK T hc) hs hg]
  have step (x) (hx : E x X) (v) (av : appended E g t.val x v) :
      Holds E l c.val s v ↔ J X a s k (Fin.snoc b x) := by
    apply w X l a u hl ma s v k hs (appendSeq T (n := t) hg hx av) hk
    intro j
    cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact lastRead T av
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (appVal T.H av _ _).mpr (.inl (hb j))
  constructor
  · intro h x hx
    obtain ⟨v,av,hv⟩ := h x hx
    exact (step x hx v av).mp hv
  intro h x hx
  obtain ⟨v,⟨av,_⟩,_⟩ := (((finiteSequences E T.H o T.ho X).2 _ t.property).2 g hg).2.2
    x hx _ (T.Lw.next t)
  exact ⟨v,av,(step x hx v av).mpr (h x hx)⟩

lemma existential (h : Real D A L B R i (r+1) J) :
    Real D A L B R i r (fun X a s k b => ∃ x, E x X ∧ J X a s k (Fin.snoc b x)) :=
  equiv (neg T (universal T (neg T h))) (by intros; simp)

omit T [Nonempty M] in
theorem memberStruct {X a : M} (ma : InternalDescentDiagram.Membership E X a) :
    MembershipStructure E X a :=
  ⟨ma.1,fun x y hx hy => (ma.2 x y).trans (by simp [hx,hy])⟩

include Mdl
theorem atomic {d : ℕ} (p : TupleForm d) (f : Fin d → Option (Fin r))
    (Q : M → (Fin d → M) → Prop)
    (law : ∀ X, Core.transSet E X → ∀ v : Fin d → Part E X,
      Core.truth (edge E X) p v ↔ Q X (Subtype.val ∘ v)) :
    Real D A L B R i r (fun X _ _ k b => Q X (fun j => (f j).elim k b)) := by
  let slot : Option (Fin r) → N
    | none => D.ops.pair Z i
    | some j => D.ops.pair (S (D.ops.num j.val)) Z
  have ok (j) : Slot D (D.ops.num r) (slot (f j)) := by
    cases f j with
    | none => exact .inl ⟨i,rfl⟩
    | some j => exact .inr ⟨_,(T.Lw.lt_num _ _).mpr j.isLt,rfl⟩
  obtain ⟨c,hc,w⟩ := sharedTemplate T p _ ok
  refine ⟨c,hc,fun X l a u hl ma s g k hs hg hk b hb => ?_⟩
  let v (j) : Part E X := ⟨(f j).elim k b,by
    cases f j with
    | none => exact hs.2 _ _ hk
    | some j => exact hg.2 _ _ (hb j)⟩
  refine (w X a l hl (memberStruct ma) s g hs hg v ?_).trans
    (law X (Mdl.info X l u).2.1 v)
  intro j
  change readVar D s g (slot (f j)) ((f j).elim k b)
  cases f j with
  | none => exact ⟨i,.inl ⟨rfl,hk⟩⟩
  | some j => exact ⟨_,.inr ⟨rfl,hb j⟩⟩

omit T Mdl
lemma update {s X x y : M} (z : modelsZF E) (hs : finiteSeq E X o s)
    (i j : M) (hx : E x X) (hy : E y X) :
    ∃ t, updated E o s i j x y t ∧ finiteSeq E X o t := by
  let p : Rel 5 := changeForm (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0
  let b := ![s,i,j,x,y]
  have sp (d v) : instanceRel E p b d v ↔ change E s i j x y d v := by
    simp only [instanceRel,p,changeForm,change,sat_or,sat_inf,sat_not,sat_eq,Grid.sat_eval,Option.elim,ne_eq]
    rfl
  obtain ⟨t,⟨ht,w⟩,_⟩ := exactGraph E z p b o (by
    intro d hd
    simp only [sp,change]
    by_cases hi : d = i
    · simp [hi]
    by_cases hj : d = j
    · subst j; simp [hi]
    simpa [hi,hj] using hs.1.1.2 d hd)
  simp only [sp] at w
  refine ⟨t,⟨ht,w⟩,ht,fun d v hv => ?_⟩
  rcases ((w d v).mp hv).2 with ⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,g⟩⟩
  · exact hx
  · exact hy
  · exact hs.2 _ _ g

def Match (E : M → M → Prop) (U o z m i j a b t h s g : M) :=
  finiteSeq E U o t ∧ h = z ∧ finiteSeq E U o s ∧ finiteSeq E U m g ∧
    ∃ x y, graphValue E g a x ∧ graphValue E g b y ∧ updated E o s i j x y t

def matchF (U o z m i j a b t h s g : α) :=
  seqF U o t ⊓ (Core.eq h z ⊓ (seqF U o s ⊓ (seqF U m g ⊓
  Core.exist (Core.exist (Core.eval (u2 g) (u2 a) v1 ⊓ (Core.eval (u2 g) (u2 b) v0 ⊓
    updF (u2 o) (u2 s) (u2 i) (u2 j) v1 v0 (u2 t)))))))

include T
theorem matchTrack (U : M) (i j m a b : N) :
    ∃ W, SeqOK E U o D.ops.zero.val m.val W ∧ Access D W ∧ ∀ t h s g,
      Track E W t h s g ↔ Match E U o D.ops.zero.val m.val i.val j.val a.val b.val t h s g := by
  let p : Form (Option (Option (Option (Option (Fin 8))))) :=
    matchF (u4 0) (u4 1) (u4 2) (u4 3) (u4 4) (u4 5) (u4 6) (u4 7) v3 v2 v1 v0
  obtain ⟨W,seq,law⟩ := buildTrack T Z m U
    (Match E U o D.ops.zero.val m.val i.val j.val a.val b.val) p
    ![U,o,D.ops.zero.val,m.val,i.val,j.val,a.val,b.val] (by
      intros
      simp only [p,matchF,sat_inf,sat_eq,sat_ex,Grid.sat_eval,seqLaw,updLaw,
        Option.elim,Match]
      rfl) (by
      rintro t h s g ⟨ht,rfl,hs,hg,_⟩
      exact ⟨ht,Core.Truth.emptySeq T U,hs,hg⟩)
  refine ⟨W,seq,?_,law⟩
  intro x
  by_cases free : ∃ d, D.ops.pair Z d = x
  case neg =>
    refine .inl fun t h s g w y rd => ?_
    exact (slotOf (seq _ _ _ _ w).2.1.1 rd).elim free (fun ⟨_,lt,_⟩ => T.Lw.empty _ lt)
  obtain ⟨d,rfl⟩ := free
  classical
  let f := if d.val = i.val then D.ops.pair (S a) Z else
    if d.val = j.val then D.ops.pair (S b) Z else D.ops.pair Z d
  refine .inr ⟨f,f,.inl ?_⟩
  intro t h s g w
  obtain ⟨ht,hh,hs,hg⟩ := seq _ _ _ _ w
  obtain ⟨_,_,_,_,u,v,hu,hv,_,r⟩ := (law _ _ _ _).mp w
  suffices ∃ y, readVar D s g f y ∧ graphValue E t d.val y by
    obtain ⟨y,rd,q⟩ := this
    exact ⟨y,y,rd,rd,fun _ => checkRead T ht hh ⟨d,.inl ⟨rfl,q⟩⟩⟩
  unfold f
  split
  · rename_i e
    exact ⟨u,⟨a,.inr ⟨rfl,hu⟩⟩,(r _ _).mpr ⟨d.property,.inl ⟨e,rfl⟩⟩⟩
  rename_i e
  split
  · rename_i e'
    exact ⟨v,⟨b,.inr ⟨rfl,hv⟩⟩,(r _ _).mpr ⟨d.property,.inr ⟨e,.inl ⟨e',rfl⟩⟩⟩⟩
  rename_i e'
  obtain ⟨y,q,_⟩ := hs.1.1.2 _ d.property
  exact ⟨y,⟨d,.inl ⟨rfl,q⟩⟩,(r _ _).mpr ⟨d.property,.inr ⟨e,.inr ⟨e',q⟩⟩⟩⟩

include Mdl
theorem realTest (c i j : N) (a b : Fin r) (same : i = j → a = b) :
    Real D A L B R i r (fun X e s _ t =>
      Test E P o X e c.val s i.val j.val (t a) (t b)) := by
  let m := D.ops.num r
  obtain ⟨W,seq,acc,law⟩ := matchTrack T U i j m (D.ops.num a.val) (D.ops.num b.val)
  obtain ⟨q,hq,v⟩ := commonSimulation T Mdl c seq acc
  refine ⟨q,hq,fun X l e side hl me s g k hs hg _ t ht => ?_⟩
  have subX := (Mdl.info X l side).1
  have lift {f d} (h : finiteSeq E X d f) : finiteSeq E U d f :=
    ⟨h.1,fun _ _ w => subX _ (h.2 _ _ w)⟩
  have ha := hg.2 _ _ (ht a)
  have hb := hg.2 _ _ (ht b)
  dsimp only
  rw [testMatrix hs i.property j.property ha hb (fun h => congrArg t (same (Subtype.ext h)))]
  have read (u) (hu : finiteSeq E X o u) (w : updated E o s i.val j.val (t a) (t b) u) :
      TrueAt E P false X e X c.val u ↔ Holds E l q.val s g := by
    rw [trueSpec T me.1 hl]
    exact v X l side u _ s g ((law ..).mpr
      ⟨lift hu,rfl,lift hs,lift hg,_,_,ht a,ht b,w⟩)
      ⟨hu,Core.Truth.emptySeq T X,hs,hg⟩
  constructor
  · intro h
    obtain ⟨u,w,hu⟩ := update T.H hs i.val j.val ha hb
    exact ⟨u,w,(read u hu w).mpr h⟩
  rintro ⟨u,w,h⟩
  refine (read u ⟨w.1,?_⟩ w).mp h
  intro d y hv
  rcases ((w.2 _ _).mp hv).2 with ⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,r'⟩⟩
  · exact ha
  · exact hb
  · exact hs.2 _ _ r'

lemma belongCode (x y : Option (Fin r)) :
    Real D A L B R i r (fun _ _ _ k b => E (x.elim k b) (y.elim k b)) :=
  atomic T Mdl (Core.mem 0 1) ![x,y] (fun _ v => E (v 0) (v 1))
    (fun _ _ _ => Iff.rfl)

lemma graphReal :
    Real D A L B R i 1 (fun _ _ _ k b => graphOn E (b 0) k) := by
  apply atomic T Mdl (Core.functionGraph 0 1) ![some 0,none] (fun _ v => graphOn E (v 0) (v 1))
  intro X tr v
  let : Nonempty (Part E X) := ⟨v 0⟩
  exact (graphLaw v 0 1).trans (graphAbsolute tr (v 0) (v 1))

lemma valueReal :
    Real D A L B R i 3 (fun _ _ _ _ b => graphValue E (b 0) (b 1) (b 2)) := by
  apply atomic T Mdl (Core.eval 0 1 2) ![some 0,some 1,some 2]
    (fun _ v => graphValue E (v 0) (v 1) (v 2))
  intro X tr v
  let : Nonempty (Part E X) := ⟨v 0⟩
  exact (Grid.sat_eval v 0 1 2).trans (evalAbsolute tr (v 0) (v 1) (v 2))

def Sep (E : M → M → Prop) (X k : M) (H : M → M → Prop) :=
  ∃ f, E f X ∧ ∀ x, E x X → (E x f ↔ E x k ∧ H x x)

def Pick (E : M → M → Prop) (X k : M) (H : M → M → Prop) :=
  ∃ f, E f X ∧ graphOn E f k ∧ ∀ x, E x X → E x k → (∃ y, E y X ∧ H x y) →
    ∀ y, E y X → graphValue E f x y → H x y

lemma sepReal (c i : N) :
    Real D A L B R i 0 (fun X a s k _ => Sep E X k (Test E P o X a c.val s i.val i.val)) := by
  have test := realTest T Mdl c i i (1 : Fin 2) 1 (fun _ => rfl)
  have f := belongCode T Mdl (i := i) (r := 2) (some 1) (some 0)
  have d := belongCode T Mdl (i := i) (r := 2) (some 1) none
  exact existential T (universal T (bi T f (conj T d test)))

lemma pickReal (c i j : N) (ne : i ≠ j) :
    Real D A L B R i 0 (fun X a s k _ => Pick E X k (Test E P o X a c.val s i.val j.val)) := by
  have test := realTest T Mdl c i j (1 : Fin 3) 2 (fun h => (ne h).elim)
  have d := belongCode T Mdl (i := i) (r := 2) (some 1) none
  exact existential T (conj T (graphReal T Mdl)
    (universal T (impl T d (impl T (existential T test) (universal T (impl T (valueReal T Mdl) test))))))

omit Mdl T
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {a b f : M}

theorem pairModels (z : modelsZF E) (ta : Core.transSet E A) (tb : Core.transSet E B)
    (ma : InternalDescentDiagram.Membership E A a) (mb : InternalDescentDiagram.Membership E B b)
    (ga : Graph D false A a A L) (gb : Graph D false B b B R) :
    ∃ U, PairModels D U A L B R := by
  obtain ⟨q,hq⟩ := two z A B
  obtain ⟨U,hU⟩ := unionSet z q
  refine ⟨U,⟨fun X l u => ?_⟩⟩
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨fun x h => (hU x).mpr ⟨_,(hq _).mpr (.inl rfl),h⟩,ta,a,ga,memberStruct ma⟩
  · exact ⟨fun x h => (hU x).mpr ⟨_,(hq _).mpr (.inr rfl),h⟩,tb,b,gb,memberStruct mb⟩

open scoped Classical
def Request (E : M → M → Prop) (P : Programs) (o X a c s k i j : M) :=
  if i = j then Sep E X k (Test E P o X a c s i j)
  else Pick E X k (Test E P o X a c s i j)

lemma requestIff (tr : Core.transSet E A) (hk : E k A) (c i j : N) (s : M) :
    Request E P o A a c.val s k i.val j.val ↔
    let h := Test E P o A a c.val s i.val j.val
    (i = j → ∃ X, E X A ∧ ∀ x, E x X ↔ E x k ∧ h x x) ∧
    (i ≠ j → ∃ g, E g A ∧ graphOn E g k ∧
      ∀ x, E x k → (∃ y, E y A ∧ h x y) → ∀ y, graphValue E g x y → h x y) := by
  dsimp only
  unfold Request
  split
  · rename_i e
    have eq : i = j := Subtype.ext e
    constructor
    · rintro ⟨F,hf,r⟩
      refine ⟨fun _ => ⟨F,hf,fun x => ?_⟩,fun n => (n eq).elim⟩
      by_cases h : E x A
      · exact r x h
      exact iff_of_false (fun m => h (tr _ hf _ m)) (fun m => h (tr _ hk _ m.1))
    intro h
    obtain ⟨F,hf,r⟩ := h.1 eq
    exact ⟨F,hf,fun x _ => r x⟩
  rename_i e
  have ne : i ≠ j := fun h => e (congrArg Subtype.val h)
  constructor
  · rintro ⟨F,hf,g,r⟩
    refine ⟨fun h => (ne h).elim,fun _ => ⟨F,hf,g,fun x hx p y v => ?_⟩⟩
    have d : Down E {x | E x A} := fun _ _ h m => tr _ m _ h
    exact r x (tr _ hk _ hx) hx p y (valueMem d (f := ⟨F,hf⟩) v).2 v
  intro h
  obtain ⟨F,hf,g,r⟩ := h.2 ne
  exact ⟨F,hf,g,fun x _ hx p y _ => r x hx p y⟩

include T Mdl
lemma requestReal (c i j : N) :
    Real D A L B R i 0 (fun X a s k _ => Request E P o X a c.val s k i.val j.val) := by
  by_cases h : i = j
  · subst j
    simpa [Request] using sepReal T Mdl c i
  have n : i.val ≠ j.val := fun e => h (Subtype.ext e)
  simpa [Request,n] using pickReal T Mdl c i j h

omit Mdl
/-- Replacing entry i by the critical point leaves every test unchanged. -/
theorem characterization (tr : Core.transSet E A) (hk : E k A)
    (ma : InternalDescentDiagram.Membership E A a) :
    SchemesAt E D P A k ↔
    ∀ c, D.accepts false Z c → ∀ i j : N, ∀ s, Into E s o A → graphValue E s i.val k →
      Request E P o A a c.val s k i.val j.val := by
  constructor
  · exact fun h c hc i j s hs _ => (requestIff tr hk c i j s).mpr (h a ma c hc s hs i j)
  intro h a' ma' c hc s hs i j
  obtain rfl := InternalDescentDiagram.Membership.unique T.H ma ma'
  obtain ⟨t,w,ht⟩ := update T.H hs i.val i.val hk hk
  have val := (w.2 _ _).mpr ⟨i.property,.inl ⟨rfl,rfl⟩⟩
  have eq : Test E P o A a c.val t i.val j.val = Test E P o A a c.val s i.val j.val := by
    funext x y
    apply propext
    unfold Test
    refine exists_congr fun v => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
    exact forall_congr' fun n => imp_congr_right fun hn => imp_congr_right fun ni =>
      imp_congr_right fun _ => forall_congr' fun z => by simp [w.2,change,ni,hn]
  have v := (requestIff tr hk c i j t).mp (h c hc i j t ht val)
  dsimp only at v
  rw [eq] at v
  exact v

theorem reflectSchemes (ta : Core.transSet E A) (tb : Core.transSet E B)
    {l : M} (hk : E k A) (emb : InternalDescentDiagram.Embedding E D A B f)
    (kl : graphValue E f k l) (h : SchemesAt E D P B l) : SchemesAt E D P A k := by
  obtain ⟨ef,a,b,L,R,ma,mb,ga,gb,el⟩ := emb
  obtain ⟨U,mdl⟩ := pairModels T.H ta tb ma mb ga gb
  apply (characterization T ta hk ma).mpr
  intro c hc i j s hs sk
  obtain ⟨t,ht,map,move⟩ := el s hs
  obtain ⟨q,hq,w⟩ := requestReal T mdl c i j
  have tl := map _ _ _ sk kl
  have dst := (characterization T tb (ef.2 _ _ kl) mb).mp h c hc i j t ht tl
  exact (w A L a (.inl ⟨rfl,rfl⟩) ga ma s _ k hs (Core.Truth.emptySeq T A) sk Fin.elim0
    (fun j => j.elim0)).mp ((move q hq).mpr ((w B R b (.inr ⟨rfl,rfl⟩) gb mb t _ l ht
      (Core.Truth.emptySeq T B) tl Fin.elim0 (fun j => j.elim0)).mpr dst))

open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem fixesNumbers (ta : Core.transSet E A) (tb : Core.transSet E B)
    (ef : Into E f A B) (inst : Instances E A B f) (oa : E o A) (ob : E o B) :
    graphValue E f o o ∧ ∀ i, E i o → graphValue E f i i := by
  let X : Set M := {x | E x A}
  let Y : Set M := {x | E x B}
  have d : Down E X := fun _ _ h m => ta _ m _ h
  have e : Down E Y := fun _ _ h m => tb _ m _ h
  let w : X := ⟨o,oa⟩
  let u : Y := ⟨o,ob⟩
  let : Nonempty X := ⟨w⟩
  let : Nonempty Y := ⟨u⟩
  have om := omegaDown d T.ho oa
  have om' := omegaDown e T.ho ob
  have ext := (extensionalitySemantics E).mp (T.H _ (by simp [Core.ZF]))
  constructor
  · obtain ⟨y,v,_⟩ := ef.1.1.2 o oa
    let z : Y := ⟨y,ef.2 _ _ v⟩
    have h := inst 1 (omegaForm 0) ![w] ![z] (by intro i; fin_cases i; exact v)
    have m : leastInductive (sub E Y) z :=
      (omegaReal ![z] 0).mp (h.mp ((omegaReal ![w] 0).mpr om))
    have eq : y = o := ext y o fun t =>
      ⟨fun ht => m.2 u om'.1 ⟨t,e _ _ ht z.property⟩ ht,
       fun ht => om'.2 z m.1 ⟨t,e _ _ ht ob⟩ ht⟩
    rwa [eq] at v
  let p : Form (Option (Fin 1)) := Core.eval (some 0) none none
  apply indBy T.H T.ho (fun i => graphValue E f i i) p ![f]
    (fun _ => Grid.sat_eval _ _ _ _)
  · intro z hz
    obtain ⟨x,hx,h⟩ := T.ho.1.1
    obtain rfl := ext x z fun t => iff_of_false (h t) (hz t)
    let a : X := ⟨x,ta _ oa _ hx⟩
    obtain ⟨y,v,_⟩ := ef.1.1.2 x a.property
    let b : Y := ⟨y,ef.2 _ _ v⟩
    have r := inst 1 (Core.empty 0) ![a] ![b] (by intro i; fin_cases i; exact v)
    have u : voidSet (sub E Y) b := (sat_empty ![b] 0).mp
      (r.mp ((sat_empty ![a] 0).mpr (fun t => h t.val)))
    rwa [ext y x (fun t => iff_of_false (voidUp e u t) (h t))] at v
  intro x y hx ny vx
  obtain ⟨q,hq,nq⟩ := T.ho.1.2 _ hx
  have hy : E y o := (ext q y fun t => (nq t).trans (ny t).symm) ▸ hq
  let a : X := ⟨x,ta _ oa _ hx⟩
  let b : X := ⟨y,ta _ oa _ hy⟩
  let a' : Y := ⟨x,tb _ ob _ hx⟩
  obtain ⟨z,v,_⟩ := ef.1.1.2 y b.property
  let b' : Y := ⟨z,ef.2 _ _ v⟩
  have r := inst 2 (Core.successor 0 1) ![a,b] ![a',b'] (by
    intro i; fin_cases i; exact vx; exact v)
  have n : nextSet (sub E X) a b := fun t => (ny t.val).trans
    (or_congr Iff.rfl (show t.val = a.val ↔ t = a from Subtype.ext_iff.symm))
  have m : nextSet (sub E Y) a' b' := (Compiler.sat_succ ![a',b'] 0 1).mp
    (r.mp ((Compiler.sat_succ ![a,b] 0 1).mpr n))
  rwa [ext z y (fun t => (nextUp e m t).trans (ny t).symm)] at v

local notation "tag" a:max t:max => D.ops.pair (D.ops.num a) t

omit T
def Enumerates (D : Machine E o) (v : M) :=
  ∀ n : Num E o, graphValue E v (D.ops.pair D.ops.zero n).val n.val

def enumF (P : Programs) (w z v : α) :=
  Core.ball w (Core.ball (some w)
    ((paired P (u2 w) (u2 z) v1 v0).imp (Core.eval (u2 v) v0 v1)))

include T
lemma enumLaw (b : α → M) (w z v : α) (hw : b w = o) (hz : b z = D.ops.zero.val) :
    Core.satisfies E (enumF P w z v) b ↔ Enumerates D (b v) := by
  have R := T.R
  unfold Machine.represents at R
  simp only [enumF,Core.ball,sat_all,sat_imp,memClause,paired,show @operation = @call from rfl,
    call_clause,Grid.sat_eval,Option.elim,hw,hz,subAll (E := E) (o := o),R,Machine.exec]
  constructor
  · intro h n
    exact h n (D.ops.pair Z n) rfl
  intro h n j e
  have eq : D.ops.pair Z n = j := Subtype.ext e.symm
  subst j
  exact h n

lemma enumeration (ac : Core.satisfies E Core.choiceAx default) (oa : E o A) (hk : E k A)
    (ta : Core.transSet E A) :
    ∃ v, Into E v o A ∧ Enumerates D v ∧ graphValue E v (tag 1 Z).val k ∧
      graphValue E v (tag 2 Z).val o := by
  let p : Rel 6 :=
    Core.ball (u2 0) ((paired P (u3 0) (u3 1) v0 v2).imp (Core.eq v1 v0)) ⊓
      (((Core.eq v1 (u2 2)).imp (Core.eq v0 (u2 3))) ⊓
        ((Core.eq v1 (u2 4)).imp (Core.eq v0 (u2 5))))
  let b := ![o,D.ops.zero.val,(tag 1 Z).val,k,(tag 2 Z).val,o]
  let Q (x y : M) := (∀ n : N, x = (tag 0 n).val → y = n.val) ∧
    (x = (tag 1 Z).val → y = k) ∧ (x = (tag 2 Z).val → y = o)
  have sp (x y) : instanceRel E p b x y ↔ Q x y := by
    have R := T.R
    unfold Machine.represents at R
    simp only [instanceRel,p,Core.ball,sat_all,sat_imp,sat_inf,sat_eq,memClause,paired,
      show @operation = @call from rfl,call_clause,Option.elim,b,Matrix.cons_val_zero,
      Matrix.cons_val_one,subAll (E := E) (o := o),R,Machine.exec,Q]
    rfl
  obtain ⟨v,g,w⟩ := Arithmetic.uniform T.H ac o A Q p b sp (by
    intro x _
    by_cases a : ∃ n : N, x = (tag 0 n).val
    · obtain ⟨n,rfl⟩ := a
      exact ⟨n.val,ta _ oa _ n.property,fun m h => congrArg Subtype.val (tags T h).2,
        fun h => (by decide : 0 ≠ 1) (tags T h).1 |>.elim,
        fun h => (by decide : 0 ≠ 2) (tags T h).1 |>.elim⟩
    by_cases h : x = (tag 2 Z).val
    · subst x
      exact ⟨o,oa,fun n e => (a ⟨n,e⟩).elim,
        fun e => (by decide : 2 ≠ 1) (tags T e).1 |>.elim,fun _ => rfl⟩
    exact ⟨k,hk,fun n e => (a ⟨n,e⟩).elim,fun _ => rfl,fun e => (h e).elim⟩)
  refine ⟨v,⟨g,fun _ _ h => (w _ _ h).1⟩,?_,?_,?_⟩
  · intro n
    obtain ⟨y,h,_⟩ := g.1.2 _ (tag 0 n).property
    rwa [(w _ _ h).2.1 n rfl] at h
  · obtain ⟨y,h,_⟩ := g.1.2 _ (tag 1 Z).property
    rwa [(w _ _ h).2.2.1 rfl] at h
  · obtain ⟨y,h,_⟩ := g.1.2 _ (tag 2 Z).property
    rwa [(w _ _ h).2.2.2 rfl] at h

def ReadAssignment (D : Machine E o) (U t h v g : M) :=
  finiteSeq E U o t ∧ h = D.ops.zero.val ∧ finiteSeq E U o v ∧
    finiteSeq E U (D.ops.num 1).val g ∧ graphValue E g D.ops.zero.val t ∧ Enumerates D v

theorem assignmentTrack (U : M) :
    ∃ W, SeqOK E U o D.ops.zero.val (D.ops.num 1).val W ∧ Access D W ∧ ∀ t h v g,
      Track E W t h v g ↔ ReadAssignment D U t h v g := by
  let p : Form (Option (Option (Option (Option (Fin 4))))) :=
    seqF (u4 0) (u4 1) v3 ⊓ (Core.eq v2 (u4 2) ⊓
     (seqF (u4 0) (u4 1) v1 ⊓ (seqF (u4 0) (u4 3) v0 ⊓
      (Core.eval v0 (u4 2) v3 ⊓ enumF P (u4 1) (u4 2) v1))))
  obtain ⟨W,seq,law⟩ := buildTrack T Z (D.ops.num 1) U (ReadAssignment D U) p
    ![U,o,D.ops.zero.val,(D.ops.num 1).val] (by
      intros
      simp only [p,sat_inf,sat_eq,Grid.sat_eval,seqLaw,Option.elim,ReadAssignment]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (and_congr Iff.rfl (enumLaw T _ _ _ _ rfl rfl)))))) (by
      rintro t h v g ⟨ht,rfl,hv,hg,_⟩
      exact ⟨ht,Core.Truth.emptySeq T U,hv,hg⟩)
  refine ⟨W,seq,?_,law⟩
  intro x
  by_cases free : ∃ d, D.ops.pair Z d = x
  case neg =>
    refine .inl fun t h v g w y rd => ?_
    exact (slotOf (seq _ _ _ _ w).2.1.1 rd).elim free (fun ⟨_,lt,_⟩ => T.Lw.empty _ lt)
  obtain ⟨d,rfl⟩ := free
  refine .inr ⟨D.ops.pair (S Z) Z,D.ops.pair Z (tag 0 d),.inr ?_⟩
  intro t h v g w
  obtain ⟨ht,hh,_,_⟩ := seq _ _ _ _ w
  obtain ⟨_,_,_,_,q,r⟩ := (law _ _ _ _).mp w
  obtain ⟨y,hy,uy⟩ := ht.1.1.2 _ d.property
  refine ⟨t,d.val,⟨Z,.inr ⟨rfl,q⟩⟩,⟨_,.inl ⟨rfl,r d⟩⟩,fun z => ?_⟩
  rw [checkRead T ht hh (show readVar D t h (D.ops.pair Z d) y from ⟨d,.inl ⟨rfl,hy⟩⟩)]
  exact ⟨fun e => e.symm ▸ hy,uy z⟩

def guard : TupleForm 4 := Core.functionGraph 0 1 ⊓ Core.eval 0 2 3

theorem guardTerm (i : N) :
    ∃ q : N, D.accepts false (D.ops.num 1) q ∧
      ∀ X a l, Graph D false X a X l → InternalDescentDiagram.Membership E X a →
      Core.transSet E X → ∀ v g t k, finiteSeq E X o v → finiteSeq E X (D.ops.num 1).val g →
      Enumerates D v → graphValue E v (tag 1 Z).val k → graphValue E v (tag 2 Z).val o →
      graphValue E g D.ops.zero.val t →
      (Holds E l q.val v g ↔ graphOn E t o ∧ graphValue E t i.val k) := by
  let f := ![D.ops.pair (S Z) Z,D.ops.pair Z (tag 2 Z),D.ops.pair Z (tag 0 i),D.ops.pair Z (tag 1 Z)]
  have ok (j) : Slot D (D.ops.num 1) (f j) := by
    fin_cases j
    · exact .inr ⟨Z,(base T).self _,rfl⟩
    all_goals exact .inl ⟨_,rfl⟩
  obtain ⟨c,hc,w⟩ := sharedTemplate T guard f ok
  refine ⟨c,hc,fun X a l hl ma tr v g t k hv hg en vk vo gt => ?_⟩
  let args : Fin 4 → Part E X := ![⟨t,hg.2 _ _ gt⟩,⟨o,hv.2 _ _ vo⟩,
    ⟨i.val,hv.2 _ _ (en i)⟩,⟨k,hv.2 _ _ vk⟩]
  let : Nonempty (Part E X) := ⟨args 0⟩
  rw [w X a l hl (memberStruct ma) v g hv hg args (by
    intro j
    fin_cases j
    · exact ⟨Z,.inr ⟨rfl,gt⟩⟩
    · exact ⟨_,.inl ⟨rfl,vo⟩⟩
    · exact ⟨_,.inl ⟨rfl,en i⟩⟩
    · exact ⟨_,.inl ⟨rfl,vk⟩⟩)]
  change Core.satisfies (edge E X) guard args ↔ _
  exact (sat_inf ..).trans (and_congr
    ((graphLaw args 0 1).trans (graphAbsolute tr (args 0) (args 1)))
    ((Grid.sat_eval args 0 2 3).trans (evalAbsolute tr (args 0) (args 2) (args 3))))

def AllRequests (E : M → M → Prop) (P : Programs) (o X a c k i j : M) :=
  ∀ t, E t X → graphOn E t o → graphValue E t i k → Request E P o X a c t k i j

include Mdl
/-- Bind the assignment itself, using a parameter listing every internal number.
The guard leaves only functions on omega taking the designated value at i. -/
theorem allCode (c i j : N) :
    ∃ q : N, D.accepts false Z q ∧
      ∀ X l a, Side A L B R X l → Graph D false X a X l →
      InternalDescentDiagram.Membership E X a → ∀ v k, finiteSeq E X o v →
      Enumerates D v → graphValue E v (tag 1 Z).val k → graphValue E v (tag 2 Z).val o →
      (Holds E l q.val v D.ops.zero.val ↔ AllRequests E P o X a c.val k i.val j.val) := by
  obtain ⟨p,hp,w⟩ := requestReal T Mdl c i j
  obtain ⟨W,seq,acc,law⟩ := assignmentTrack T U
  obtain ⟨b,hb,sim⟩ := commonSimulation T Mdl p seq acc
  obtain ⟨q,hq,gd⟩ := guardTerm T i
  have step := impOK T hq hb
  refine ⟨_,allOK T (n := Z) step,fun X l a side hl ma v k hv en vk vo => ?_⟩
  obtain ⟨inc,tr,_⟩ := Mdl.info X l side
  have lift {f d} (h : finiteSeq E X d f) : finiteSeq E U d f :=
    ⟨h.1,fun _ _ r => inc _ (h.2 _ _ r)⟩
  have empty := Core.Truth.emptySeq T X
  have test (t) (ht : E t X) (g) (ap : appended E D.ops.zero.val D.ops.zero.val t g) :
      Holds E l (nd 3 q b).val v g ↔
        (graphOn E t o → graphValue E t i.val k → Request E P o X a c.val t k i.val j.val) := by
    have hg := appendSeq T (n := Z) empty ht ap
    have gt := lastRead T ap
    rw [impLaw T hl hv hg hq hb,gd X a l hl ma tr v g t k hv hg en vk vo gt,← and_imp]
    refine imp_congr_right fun ⟨graph,tk⟩ => ?_
    have dt : Down E {x | E x X} := fun _ _ e h => tr _ h _ e
    have ht' : finiteSeq E X o t := ⟨graph,fun _ _ h => (valueMem dt (f := ⟨t,ht⟩) h).2⟩
    exact (sim X l side t _ v g ((law ..).mpr ⟨lift ht',rfl,lift hv,lift hg,gt,en⟩)
      ⟨ht',empty,hv,hg⟩).symm.trans
      (w X l a side hl ma t _ k ht' empty tk Fin.elim0 (fun j => j.elim0))
  erw [nodeAll T hl (allOK T (n := Z) step) hv empty]
  constructor
  · intro h t ht
    obtain ⟨g,ap,u⟩ := h t ht
    exact (test t ht g ap).mp u
  intro h t ht
  obtain ⟨g,⟨ap,_⟩,_⟩ := (((finiteSequences E T.H o T.ho X).2 _ D.ops.zero.property).2
    _ empty).2.2 t ht _ (T.Lw.next Z)
  exact ⟨g,ap,(test t ht g ap).mpr (h t ht)⟩

omit Mdl
theorem pushSchemes (ac : Core.satisfies E Core.choiceAx default)
    (ta : Core.transSet E A) (tb : Core.transSet E B) {l : M}
    (hk : E k A) (emb : InternalDescentDiagram.Embedding E D A B f)
    (inst : Instances E A B f) (kl : graphValue E f k l) (oa : E o A) (ob : E o B)
    (cl : InternalDescentDiagram.Closed E o B) (src : SchemesAt E D P A k) :
    SchemesAt E D P B l := by
  obtain ⟨ef,a,b,L,R,ma,mb,ga,gb,el⟩ := emb
  obtain ⟨U,mdl⟩ := pairModels T.H ta tb ma mb ga gb
  obtain ⟨fo,fn⟩ := fixesNumbers T ta tb ef inst oa ob
  obtain ⟨v,hv,en,vk,vo⟩ := enumeration T ac oa hk ta
  obtain ⟨w,hw,map,move⟩ := el v hv
  have en' : Enumerates D w := fun n => map _ _ _ (en n) (fn _ n.property)
  apply (characterization T tb (ef.2 _ _ kl) mb).mpr
  intro c hc i j s hs sl
  obtain ⟨q,hq,law⟩ := allCode T mdl c i j
  have r : AllRequests E P o A a c.val k i.val j.val := by
    intro t ht graph tk
    have dt : Down E {x | E x A} := fun _ _ e h => ta _ h _ e
    exact (characterization T ta hk ma).mp src c hc i j t
      ⟨graph,fun _ _ h => (valueMem dt (f := ⟨t,ht⟩) h).2⟩ tk
  have h := (law A L a (.inl ⟨rfl,rfl⟩) ga ma v k hv en vk vo).mpr r
  exact (law B R b (.inr ⟨rfl,rfl⟩) gb mb w l hw en' (map _ _ _ vk kl)
    (map _ _ _ vo fo)).mp ((move q hq).mp h) s (cl _ hs) hs.1 sl

end Joint

/-- Localized separation and witness choice at both parents of a copy step. -/
theorem schemes : Expected.schemes.{u} := by
  apply reduce
  · intro M _ E o I p A B f k l _ ctx fr tr emb _ kl
    obtain ⟨hk,_⟩ := fr.2.2.2
    exact Joint.reflectSchemes ctx fr.1 tr hk emb kl
  intro M _ E o I p A B f k l z ctx fr _ tgt inst kl oa ob
  obtain ⟨hk,_⟩ := fr.2.2.2
  exact Joint.pushSchemes ctx (z _ (.inl rfl)) fr.1 tgt.1 hk tgt.2.2.1 inst kl oa ob tgt.2.1

end PC2D1.FND06.InternalCriticalSchemes

