import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CompactFromTree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TreeFromCompact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_01
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CompactFromTree
universe w
namespace JointFoundations.FND02
open Core Core.LocalPower Codes Codes.Grid PowerProof
open private extSet two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private Clubs.strictTail from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubIntersections
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private selfCard higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private MahloProof.siReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_01
namespace ClubReflection
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k K B N j c o : M}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))

-- A short map with values strictly cofinal in d.
private def shortMap {α : Type} (d : α) : Form α :=
  Core.bex d (Core.exist (Core.functionGraph v0 v1 ⊓
    Core.ball v1 (Core.bex (u3 d) (Core.eval v2 v1 v0)) ⊓
    Core.ball (u2 d) (Core.bex v2 (Core.bex (some (u3 d))
      (Core.eval v3 v1 v0 ⊓ Core.mem v2 v0)))))

private def shortWitness (E : M → M → Prop) (d : M) :=
  ∃ m, E m d ∧ ∃ f, graphOn E f m ∧
    (∀ i, E i m → ∃ y, E y d ∧ graphValue E f i y) ∧
    ∀ x, E x d → ∃ i, E i m ∧ ∃ y, E y d ∧ graphValue E f i y ∧ E x y

private theorem shortLaw {α : Type} (v : α → M) (d : α) :
    Core.satisfies E (shortMap d) v ↔ shortWitness E (v d) := by
  simp only [shortMap,Core.bex,Core.ball,sat_ex,sat_inf,sat_all,sat_imp,memClause,
    Core.Hull.graphLaw,sat_eval,Option.elim,shortWitness,and_assoc]

private def reflectForm : Form (Fin 3) :=
  Core.bex 0 (Core.mem (some 1) v0 ⊓
    Core.ball v0 (Core.bex v1 (Core.mem v0 (u3 2) ⊓ Core.mem v1 v0)) ⊓
    (shortMap v0).not)

private theorem reflectLaw (a b t : M) :
    Core.satisfies E reflectForm ![a,b,t] ↔
    ∃ d, E d a ∧ E b d ∧ (∀ x, E x d → ∃ y, E y d ∧ E y t ∧ E x y) ∧
      ¬ shortWitness E d := by
  simp only [reflectForm,Core.bex,Core.ball,sat_ex,sat_inf,sat_all,sat_imp,memClause,
    sat_not,shortLaw,Option.elim,and_assoc]
  rfl

private theorem noShort (C : Clubs.Context E k) (tr : Core.transSet E N)
    (a : Part E N) (ha : a.val = k) : ¬ shortWitness (rel E N) a := by
  subst k
  rintro ⟨m,hm,f,g,h,w⟩
  have gf := (graphAbsolute tr f m).mp g
  have into (i y) (hiy : graphValue E f.val i y) : E y a.val := by
    have hi := (gf.1.1 i).mpr ⟨_,hiy⟩
    let z : Part E N := ⟨i,tr _ m.property _ hi⟩
    obtain ⟨t,ht,v⟩ := h z hi
    have e := (gf.1.2 _ hi).unique ((evalAbsolute tr f z t).mp v) hiy
    exact e ▸ (show E t.val a.val from ht)
  obtain ⟨b,hb,bound⟩ := Clubs.bound C (inclusionInjection C.zf (fun _ h => h))
    (show E m.val a.val from hm) gf into
  obtain ⟨i,_,y,hy,v,by'⟩ := w ⟨b,tr _ a.property _ hb⟩ hb
  exact noSelf C.zf b ((ordMember C.ord hb).1 _ (bound _ _ ((evalAbsolute tr f i y).mp v)) b by')

private theorem regular (C : Clubs.Context E k) (D : Domain E k K B)
    (d : Part E B) (hd : E d.val k) (lim : isLimitOrdinal E d.val)
    (init : isInitial E d.val) (h : ¬ shortWitness (rel E B) d) :
    isCofinality E d.val d.val := by
  obtain ⟨⟨m,cm,_⟩,data⟩ := cofinalSequences E C.zf C.ac d.val lim.1
  rcases (ordinalComparison E C.zf m d.val (data m cm).1.1 lim.1).1 with lt|eq|gt
  · obtain ⟨f,g,⟨s,rs,cs⟩,_⟩ := ((data m cm).2.2.2.1 lim.2).2.2
    have into (i y) (v : graphValue E f i y) := cs.2.1 y ((rs y).mpr ⟨i,v⟩)
    have tr := D.1
    have fb := D.2.2.2.2.2.1 f ⟨m,C.ord.1 _ hd _ lt,g,
      fun i y v => tr _ d.property _ (into i y v)⟩
    let t : Part E B := ⟨m,tr _ d.property _ lt⟩
    let p : Part E B := ⟨f,fb⟩
    exfalso
    refine h ⟨t,lt,p,(graphAbsolute tr p t).mpr g,?_,?_⟩
    · intro i hi
      obtain ⟨y,v⟩ := (g.1.1 i.val).mp hi
      exact ⟨⟨y,tr _ d.property _ (into _ _ v)⟩,into _ _ v,(evalAbsolute tr p i _).mpr v⟩
    · intro x hx
      obtain ⟨z,hz,xz⟩ := higher lim.1 lim.2 (show E x.val d.val from hx)
      obtain ⟨y,hy,e⟩ := cs.2.2 z hz
      obtain ⟨i,v⟩ := (rs y).mp hy
      have hi := (g.1.1 i).mpr ⟨_,v⟩
      refine ⟨⟨i,tr _ t.property _ hi⟩,hi,⟨y,tr _ d.property _ (cs.2.1 y hy)⟩,
        cs.2.1 y hy,(evalAbsolute tr p _ _).mpr v,?_⟩
      rcases e with e|rfl
      · exact (ordMember lim.1 (cs.2.1 y hy)).1 _ e _ xz
      · exact xz
  · exact eq ▸ cm
  · exact (cm.2 _ gt ⟨_,⟨lim.1,fun _ u => u,fun x hx => ⟨x,hx,.inr rfl⟩⟩,
      selfCard C.zf init⟩).elim

private theorem reflectPoint (C : Clubs.Context E k) (D : Domain E k K B)
    (tr : Core.transSet E N) (J : Embedding E k K B N j)
    (cb : E c B) (hc : isClub E k c) (ok : E o k) :
    ∃ d : Part E B, E d.val k ∧ E o d.val ∧ E d.val c ∧
      isLimitOrdinal E d.val ∧ ¬ shortWitness (rel E B) d := by
  obtain ⟨g,into,el,_,fix,⟨l,kl,_,lt⟩,_⟩ := J
  obtain ⟨t,ct⟩ := (g.1.1 c).mp cb
  let a : Part E B := ⟨k,D.2.2.1⟩
  let b : Part E B := ⟨o,D.2.2.2.1 _ ok⟩
  let s : Part E B := ⟨c,cb⟩
  let a' : Part E N := ⟨l,into _ _ kl⟩
  let b' : Part E N := ⟨o,into _ _ (fix _ ok)⟩
  let s' : Part E N := ⟨t,into _ _ ct⟩
  let u : Part E N := ⟨k,tr _ a'.property _ lt⟩
  let _ : Nonempty (Part E B) := ⟨a⟩
  let _ : Nonempty (Part E N) := ⟨u⟩
  have sub (y) (yc : E y c) : E y t := by
    have fy := fix _ (hc.2.1 _ yc)
    let yb : Part E B := ⟨y,D.1 _ cb _ yc⟩
    let yn : Part E N := ⟨y,into _ _ fy⟩
    have e := el (Core.mem (0 : Fin 2) 1) ![yb,s] ![yn,s'] (by
      intro i
      fin_cases i
      · exact fy
      · exact ct)
    exact (memClause (rel E N) ![yn,s'] 0 1).mp (e.mp
      ((memClause (rel E B) ![yb,s] 0 1).mpr yc))
  have h := el reflectForm ![a,b,s] ![a',b',s'] (by
    intro i
    fin_cases i
    · exact kl
    · exact fix _ ok
    · exact ct)
  have top : Core.satisfies (rel E N) reflectForm ![a',b',s'] := by
    refine (reflectLaw _ _ _).mpr ⟨u,lt,ok,?_,noShort C tr u rfl⟩
    intro x hx
    obtain ⟨y,hy,yc,xy⟩ := Clubs.strictTail C.lim hc.2.2.2 (show E x.val k from hx)
    exact ⟨⟨y,tr _ u.property _ hy⟩,hy,sub y yc,xy⟩
  obtain ⟨d,hd,od,tails,ns⟩ := (reflectLaw (E := rel E B) a b s).mp (h.mpr top)
  change E d.val k at hd
  change E o d.val at od
  have cof (x) (hx : E x d.val) : ∃ y, E y d.val ∧ E y c ∧ E x y := by
    obtain ⟨y,hy,yc,xy⟩ := tails ⟨x,D.1 _ d.property _ hx⟩ hx
    exact ⟨y.val,hy,yc,xy⟩
  have lim : isLimitOrdinal E d.val := by
    refine ⟨ordMember C.ord hd,fun z => z o od,?_⟩
    rintro ⟨x,sx⟩
    obtain ⟨y,hy,_,xy⟩ := cof x ((sx x).mpr (.inr rfl))
    rcases (sx y).mp hy with yx|rfl
    · exact noSelf C.zf x ((ordMember (ordMember C.ord hd) ((sx x).mpr (.inr rfl))).1 y yx x xy)
    · exact noSelf C.zf _ xy
  refine ⟨d,hd,od,hc.2.2.1 _ hd lim ?_,lim,ns⟩
  intro x hx
  obtain ⟨y,hy,yc,xy⟩ := cof x hx
  exact ⟨y,hy,yc,.inl xy⟩

private theorem hullEmbedding (C : Clubs.Context E k)
    (hi : Core.satisfies E (stronglyInaccessible ()) (fun _ => k))
    (tp : Core.satisfies E (treeProperty ()) (fun _ => k)) (hc : setIncl E c k) :
    ∃ K B N j, Domain E k K B ∧ E c B ∧ Core.transSet E N ∧ Embedding E k K B N j := by
  obtain ⟨o,ho,ok⟩ := C.reg.2.2
  obtain ⟨P,hP⟩ := internalCodes.{w}
  obtain ⟨D,laws,rep,_⟩ := hP E C.zf o ho
  obtain ⟨r,q,hq⟩ := cumulativeHierarchy.{w}
  have hier := hq E C.zf Fin.elim0
  obtain ⟨K,hK,_⟩ := hier.2.2.1 k C.ord
  obtain ⟨p,hp⟩ := two C.zf c c
  have inj : injectsInto E p k := by
    refine (buildInjection C.zf p k (fun _ y => y = o)
      (Core.eq none (some (some (0 : Fin 1)))) ![o] (fun _ _ => sat_eq ..)
      (fun _ _ => ⟨o,rfl,fun _ h => h⟩) (fun _ _ _ h => h.symm ▸ ok) ?_).1
    intro x y _ hx hy _ _
    exact (or_self_iff.mp ((hp x).mp hx)).trans (or_self_iff.mp ((hp y).mp hy)).symm
  obtain ⟨b,hb,_,reg,hull⟩ := closedHull E C.zf C.ac (fun _ => k) () hi o ho D P laws rep
    q Fin.elim0 _ hier K hK p inj
  obtain ⟨t,_,bt,it,rt⟩ := reg b hb
  obtain ⟨_,_,_,X,R,B,f,_,_,_,_,px,_,_,_,_,hr,iso,size,_,fix,_,cl,kb,sub,Kb,minus⟩ :=
    hull t bt it rt
  have dom : Domain E k K B := ⟨iso.2.1,size,kb,sub,Kb,cl,minus⟩
  have cx := px c ((hp c).mpr (.inr rfl))
  obtain ⟨z,cz⟩ := (iso.1.1.1 c).mp cx
  obtain ⟨tr,_,_,onto,_,pres⟩ := iso.2
  have zb := (onto z).mpr ⟨_,cz⟩
  have eq : c = z := by
    apply extSet C.zf
    intro y
    constructor
    · intro yc
      have fy := fix y (hc y yc)
      exact (pres _ _ _ _ fy cz).mp ((hr y c).mpr ⟨(iso.1.1.1 y).mpr ⟨_,fy⟩,cx,yc⟩)
    · intro yz
      obtain ⟨x,xy⟩ := (onto y).mp (tr _ zb _ yz)
      have xc := ((hr x c).mp ((pres _ _ _ _ xy cz).mpr yz)).2.2
      exact (iso.1.1.2 x ((iso.1.1.1 x).mpr ⟨_,xy⟩)).unique (fix x (hc _ xc)) xy ▸ xc
  obtain ⟨_,_,_,N,_,j,_,_,_,tn,_,_,_,_,emb⟩ :=
    localEmbedding E C.zf C.ac k hi tp q Fin.elim0 _ hier K hK B dom
  exact ⟨K,B,N,j,dom,eq.symm ▸ zb,tn,emb⟩

-- Intersect with the strong-limit club before taking the hull. Thus we
-- only need to reflect the absence of short cofinal sequences.
private theorem mahloOfTree (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (hi : Core.satisfies E (stronglyInaccessible ()) (fun _ => k))
    (tp : Core.satisfies E (treeProperty ()) (fun _ => k)) :
    Core.satisfies E (mahlo ()) (fun _ => k) := by
  have h := (MahloProof.siReal (E := E) () (fun _ => k)).mp hi
  have C : Clubs.Context E k := ⟨H,ac,h.1⟩
  obtain ⟨o,ho,ok⟩ := C.reg.2.2
  obtain ⟨s,hs,cs⟩ := MahloProof.strongLimitClub C h.2.2
  obtain ⟨_,t,_,_,_,ht,_,_,mh,_⟩ := inaccessibleMahlo.2.2.2 E H ac (fun _ => k) () hi
  apply mh.mpr
  refine ⟨fun x hx => ((ht x).mp hx).1,C.lim,?_⟩
  intro a ha
  obtain ⟨c,hc,cc⟩ := Clubs.pairClub C ha cs
  obtain ⟨K,B,N,j,D,cb,tr,J⟩ := hullEmbedding C hi tp cc.2.1
  obtain ⟨d,hd,od,dc,lim,ns⟩ := reflectPoint C D tr J cb cc ok
  obtain ⟨da,ds⟩ := (hc d.val).mp dc
  obtain ⟨_,_,init,bp⟩ := (hs d.val).mp ds
  have cf := regular C D d hd lim init ns
  exact ⟨d.val,da,(ht d.val).mpr ⟨hd,(MahloProof.siReal (E := E) 0 ![d.val]).mpr
    ⟨⟨init,cf,o,ho,od⟩,init,bp⟩⟩⟩

end ClubReflection

theorem weakCompactTree_conditional
    (reverseTree : Specs.JointFoundations.FND02.compactFromTree_type.{w}) :
    Specs.JointFoundations.FND02.weakCompactTree_type.{w} := by
  intro M _ E H ac k
  have forward (wc : Core.satisfies E (Inf.weaklyCompact ()) (fun _ => k)) :
      Core.satisfies E (stronglyInaccessible ()) (fun _ => k) ∧
      Core.satisfies E (treeProperty ()) (fun _ => k) := by
    unfold Inf.weaklyCompact at wc
    exact ⟨((sat_inf _ _ _).mp wc).1,treeFromCompact E H ac (fun _ => k) () wc⟩
  exact ⟨⟨forward,fun h => reverseTree E H ac (fun _ => k) () h.1 h.2⟩,
    fun wc => ClubReflection.mahloOfTree H ac (forward wc).1 (forward wc).2⟩

end JointFoundations.FND02

universe v8_closure_d22dfb7e9a9f123d_u0
theorem _root_.«JointFoundations».«FND02».«weakCompactTree» : _root_.«Specs».«JointFoundations».«FND02».«weakCompactTree_type».{v8_closure_d22dfb7e9a9f123d_u0} :=
  @_root_.«JointFoundations».«FND02».«weakCompactTree_conditional».{v8_closure_d22dfb7e9a9f123d_u0} (@_root_.«JointFoundations».«FND02».«compactFromTree».{v8_closure_d22dfb7e9a9f123d_u0})
