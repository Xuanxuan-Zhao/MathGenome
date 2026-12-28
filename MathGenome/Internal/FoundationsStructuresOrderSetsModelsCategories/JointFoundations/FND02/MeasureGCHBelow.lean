import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureGCHBelow
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureCondensation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.Truth Core.Constructible Core.Canonical Core.Condensation Core.Omega
open Core.OrdinalRec Core.ClassRec Codes Codes.Grid
open private two extSet power unionSet graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private realInitial realRegular realMaps realTwo initialTwo binaryBound allMaps mapsTo smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private realCard selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private allFixed imageFixed reflectSubset from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CollapseMeasure
open private Edges edgesEx nextEx later from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace Below
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {l s k U o p A Y f m r θ : M} {P : Programs} {D : Machine E o}
  {q c : Form (Fin 3)}
local notation "v0" => none
local notation "v1" => some none
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))

theorem adjoin (H : modelsZF E) (hs : isSuccessorCardinal E l s) (lim : limitAt E s)
    (hp : injectsInto E p l) (a : M) :
    ∃ t, injectsInto E t l ∧ setIncl E p t ∧ E a t := by
  obtain ⟨b,hb,lb⟩ := later H hs.2.1.1 lim hs.2.2.1
  obtain ⟨u,hu⟩ := two H a a
  obtain ⟨v,hv⟩ := two H p u
  obtain ⟨t,ht⟩ := unionSet H v
  refine ⟨t,?_,fun x hx => (ht x).mpr ⟨p,(hv p).mpr (.inl rfl),hx⟩,
    (ht a).mpr ⟨u,(hv u).mpr (.inr rfl),(hu a).mpr (.inl rfl)⟩⟩
  obtain ⟨g,hg,rg,jg⟩ := hp
  let R := fun x y => (x = a ∧ y = l) ∨ (x ≠ a ∧ graphValue E g x y)
  let φ : Rel 3 := (Core.eq v1 (u2 0) ⊓ Core.eq v0 (u2 1)) ⊔
    ((Core.eq v1 (u2 0)).not ⊓ Core.eval (u2 2) v1 v0)
  have spec : ∀ x y, instanceRel E φ ![a,l,g] x y ↔ R x y := by
    intro x y
    simp only [instanceRel,φ,sat_or,sat_inf,sat_eq,sat_not,sat_eval,Option.elim]
    rfl
  refine injectionTrans H (buildInjection H t b R φ ![a,l,g] spec ?_ ?_ ?_).1
    (((successorBounds E H _ _ hs).2.2 b).mp hb).2
  · intro x hx
    by_cases e : x = a
    · exact ⟨l,.inl ⟨e,rfl⟩,fun _ h => (h.resolve_right fun h => h.1 e).2⟩
    have xp : E x p := by
      obtain ⟨w,hw,xw⟩ := (ht x).mp hx
      rcases (hv w).mp hw with rfl|rfl
      · exact xw
      exact (e ((hu x).mp xw |>.elim id id)).elim
    simpa [R,e] using hg.1.2 x xp
  · rintro x y _ (⟨_,rfl⟩|⟨_,h⟩)
    · exact lb
    exact (ordMember hs.2.1.1 hb).1 l lb y (rg x y h)
  · rintro x y z _ _ (⟨ex,rfl⟩|⟨_,hx⟩) (⟨ey,ez⟩|⟨_,hy⟩)
    · exact ex.trans ey.symm
    · exact (hs.2.1.1.2.2.1 z hs.2.2.1 (rg y z hy)).elim
    · subst z
      exact (hs.2.1.1.2.2.1 l hs.2.2.1 (rg x l hx)).elim
    · exact jg _ _ _ hx hy

theorem sequences (H : modelsZF E) (hl : HierarchyLaws E P false true U)
    (ord : Laws E P true U q c) (ot : isOrdSet E θ) :
    ∃ F G, Sequences E P q U θ F G := by
  obtain ⟨d,hd⟩ := nextEx H θ
  have oi (i) (hi : E i d) : isOrdSet E i := by
    rcases (hd i).mp hi with h|rfl
    · exact ordMember ot h
    exact ot
  have make (a : Form (Fin 3)) (ha : ∀ i, isOrdSet E i → ∃! y, satisfies E a ![U,i,y]) :
      ∃ f, graphOn E f d ∧ ∀ i, E i d → ∀ y, graphValue E f i y ↔ satisfies E a ![U,i,y] := by
    let φ : Rel 1 := a.relabel ![u2 0,v1,v0]
    have e (i y) : instanceRel E φ ![U] i y ↔ satisfies E a ![U,i,y] := by
      let _ := interpret E
      simp only [instanceRel,φ,Core.satisfies,FirstOrder.Language.Formula.realize_relabel]
      apply Iff.of_eq
      congr 1
      funext j
      fin_cases j <;> rfl
    obtain ⟨f,⟨gf,vf⟩,_⟩ := exactGraph E H φ ![U] d (by
      intro i hi
      simp only [e]
      exact ha i (oi i hi))
    exact ⟨f,gf,fun i hi y => (vf i y).trans ((and_iff_right hi).trans (e i y))⟩
  obtain ⟨F,hF,vF⟩ := make (stage P (param false 0) (param true 0) 1 2) hl.1
  obtain ⟨G,hG,vG⟩ := make q ord.1
  exact ⟨F,G,d,hd,hF,hG,fun i hi => ⟨vF i hi,vG i hi⟩⟩

theorem enlarge (C : Context D P) (ac : satisfies E choiceAx default)
    (normal : normalMeasure E k U) (lk : E l k) (sk : E s k)
    (il : isInitial E l) (ol : setIncl E o l)
    (hp : injectsInto E p l) (kp : E k p) (up : E U p) :
    ∃ Θ A X Y, E k Θ ∧ satisfies E (regularCardinal ()) (fun _ => Θ) ∧
      (∃ R V, hierarchy E R V ∧ V Θ A) ∧ internalElementary E P A Y ∧
      setIncl E p Y ∧ (∃ b, E b U ∧ ∀ x, E x b ↔ E x Y ∧ E x k) ∧
      injectsInto E X l ∧ ∀ x, E x s → E x Y → E x X := by
  have H := C.H
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp normal.1.1
  obtain ⟨r,v,hv⟩ := cumulativeHierarchy.{w}
  let u : Fin 0 → M := default
  have h := hv E H u
  obtain ⟨i,B,bi,pb⟩ := h.2.2.2.2 p
  have oi := h.2.1 i B bi
  obtain ⟨j,oj,kj,ij⟩ : ∃ j, isOrdSet E j ∧ setIncl E k j ∧ setIncl E i j := by
    rcases (ordinalComparison E H k i ik.1 oi).1 with hi|hi|hi
    · exact ⟨i,oi,oi.1 k hi,fun _ h => h⟩
    · subst i
      exact ⟨k,ik.1,fun _ h => h,fun _ h => h⟩
    exact ⟨k,ik.1,fun _ h => h,ik.1.1 i hi⟩
  obtain ⟨Θ,jt,it,inf,cof⟩ := regularAbove E H ac j oj
  have lt (x) (ox : isOrdSet E x) (xj : setIncl E x j) : E x Θ := by
    rcases (ordinalComparison E H x j ox oj).1 with h|h|h
    · exact it.1.1 j jt x h
    · exact h.symm ▸ jt
    exact (it.1.2.2.1 j jt (xj j h)).elim
  have kt := lt k ik.1 kj
  have reg : satisfies E (regularCardinal ()) (fun _ => Θ) :=
    (realRegular () (fun _ => Θ)).mpr ⟨⟨it,inf⟩,cof⟩
  obtain ⟨A,va,_⟩ := h.2.2.1 Θ it.1
  have pa : setIncl E p A := (h.2.2.2.1 Θ A va).1 p
    ((h.2.2.2.1 i B bi).2.2.2.2.1 Θ A va (lt i oi ij) p pb)
  obtain ⟨e,he,_⟩ := edgesEx H A
  have ok : StructureOK E false A e A := by
    refine ⟨fun z => z k (pa k kp),?_,fun _ x hx => hx⟩
    intro w hw
    obtain ⟨x,hx,y,hy,_,pair⟩ := (he w).mp hw
    exact ⟨x,hx,y,hy,pair⟩
  obtain ⟨X,px,xl,d,sub,ag,_⟩ := skolemHull E H ac o C.ho D P C.Lw C.R A e ok l il ol p pa hp
  have el : internalElementary E P A X := by
    refine ⟨d,e,?_,fun _ _ => edgeValue H he,
      (elementaryTruth E H o C.ho D P C.Lw C.R false X d X A e A).mpr ⟨sub,ag⟩⟩
    intro x y hx hy
    exact ((sub.2.2.2 x hx).2 y hy).trans (edgeValue H he (sub.2.2.1 x hx) (sub.2.2.1 y hy))
  obtain ⟨Y,elY,xy,big,same⟩ := internalMeasureHull E H ac o C.ho D P C.Lw C.R r v u h
    k U Θ A X normal kt reg va el (px U up) (px k kp) (smaller H ac ik lk xl) s sk
  exact ⟨Θ,A,X,Y,kt,reg,⟨_,_,h,va⟩,elY,fun x hx => xy x (px x hx),big,xl,
    fun x hx => (same x hx).mp⟩

/-- Every true predecessor of a fixed subset lifts to the same subset. -/
theorem predecessors (C : Context D P) (ord : Laws E P true U q c)
    (cond : Assertion E P q) (normal : normalMeasure E k U)
    {F G Θ a g : M} (ot : isOrdSet E θ) (lim : limitAt E θ)
    (kt : E k Θ) (reg : satisfies E (regularCardinal ()) (fun _ => Θ))
    (rank : ∃ R V, hierarchy E R V ∧ V Θ A) (seq : Sequences E P q U θ F G)
    (el : internalElementary E P A Y)
    (big : ∃ b, E b U ∧ ∀ x, E x b ↔ E x Y ∧ E x k)
    (ky : E k Y) (uy : E U Y) (ty : E θ Y) (fy : E F Y) (gy : E G Y)
    (ly : E l Y) (full : setIncl E l Y) (il : isInitial E l)
    (ay : E a Y) (al : setIncl E a l) (gh : E g Y)
    (ml : level E P false true U θ m) (ro : At E true U q θ r) (am : E a m) :
    ∀ x, setIncl E x l → graphValue E r x a →
      ∀ i, graphValue E g x i → (∀ z, graphValue E g x z → z = i) → E i Y := by
  obtain ⟨e,d,ey,ea,elem⟩ := el
  obtain ⟨B,f,iso,eqn,res⟩ := cond k U θ Θ A Y e d F G normal ot lim kt reg rank seq
    ky uy ty fy gy ey ea elem (.inr big)
  obtain ⟨R,V,hV,va⟩ := rank
  have tr := (hV.2.2.2.1 Θ A va).1
  have inc := ((elementaryTruth E C.H o C.ho D P C.Lw C.R false Y e Y A d A).mp elem).1.2.2.1
  obtain ⟨trans,dom,tot,ran,inj,rel⟩ := iso.2
  obtain ⟨b,fb,_⟩ := tot k ky
  let _ : Nonempty (carrier E A) := ⟨⟨k,inc k ky⟩⟩
  let _ : Nonempty (carrier E B) := ⟨⟨b,(ran b).mpr ⟨k,fb⟩⟩⟩
  have bridge : Bridge E Y A B f := ⟨fun x y xy hy => tr y hy x xy,
    fun x y xy hy => trans y hy x xy,inc,iso.1,ran,collapseElementary C ey ea elem iso⟩
  have eq' : Collapse.equation E (fun t => E t Y) E (graphValue E f) := by
    intro x z fx y
    rw [eqn x z fx y]
    exact exists_congr fun t => and_congr_right fun ht =>
      and_congr_left' (ey t x ht (dom x z fx))
  have mem' {x y u v} (fx : graphValue E f x u) (fy : graphValue E f y v) : E x y ↔ E u v :=
    (ey x y (dom x u fx) (dom y v fy)).symm.trans (rel x y u v fx fy)
  have fixed (x) (xy : E x Y) (xl : setIncl E x l) : graphValue E f x x :=
    imageFixed C.H eq' iso.1 xy fun t ht =>
      ⟨full t (xl t ht),allFixed C.H il.1 iso.1 eq' full t (xl t ht)⟩
  have fa := fixed a ay al
  have fl := fixed l ly (fun _ h => h)
  obtain ⟨j,n,t,_,fm,_,nl,to',_⟩ := res θ ty (.inr rfl) m r ml ro
  have an := (mem' fa fm).mp am
  intro x xl xa i gi un
  have xt := (ord.2.2.2.1 j n t nl to' a an x).mp
    ((ord.2.2.2.1 θ m r ml ro a am x).mpr xa)
  obtain ⟨w,wt,pair⟩ := xt
  obtain ⟨z,zn,y,_,p'⟩ := (ord.2.1 j t to').2 n nl |>.1 w wt
  have e1 := ((pairEquality E C.H _ _ _ _ _ _ pair p').mp rfl).1
  subst z
  obtain ⟨u,uy',_,fu⟩ := (eq' m n fm x).mp zn
  have ul := reflectSubset C tr ey ea elem u l uy' ly (by
    intro v vy vu
    obtain ⟨w,fw,_⟩ := tot v vy
    exact (mem' fw fl).mpr (xl w ((mem' fw fu).mp vu)))
  have ux := (tot u uy').unique (fixed u uy' ul) fu
  exact bridge.closed gh (ux ▸ uy') gi un

theorem powerBound (C : Context D P) (ac : satisfies E choiceAx default)
    (ord : Laws E P true U q c) (cond : Assertion E P q) (normal : normalMeasure E k U)
    (all : ∀ x, ∃ i m, level E P false true U i m ∧ E x m)
    (lk : E l k) (sk : E s k) (hs : isSuccessorCardinal E l s) (ol : setIncl E o l)
    (pow : ∀ x, E x p ↔ setIncl E x l) : injectsInto E p s := by
  have H := C.H
  have hl := hierarchyLaws C false true U
  obtain ⟨i,v,vi,pv⟩ := all p
  obtain ⟨θ,it,it',⟨w,hw,wt⟩,_⟩ := regularAbove E H ac i (hl.2.1 i v vi).1
  have lim := infiniteInitialLimit E H θ w it' hw wt
  obtain ⟨m,ml,_⟩ := hl.1 θ it'.1
  obtain ⟨r,ro,_⟩ := ord.1 θ it'.1
  have pm : setIncl E p m := (hl.2.1 θ m ml).2.1 p
    (((hl.2.1 θ m ml).2.2.2.1 i v it vi).1 p pv)
  obtain ⟨minr,irr,tri,tran⟩ := ((ord.2.1 θ r ro).2 m ml).2.1
  obtain ⟨b,g,ob,iso,_⟩ := ordinalOrderType E H p r
    (fun a sub => minr a (fun x hx => pm x (sub x hx)))
    (fun x hx => irr x (pm x hx))
    (fun x hx y hy => tri x (pm x hx) y (pm y hy))
    (fun x hx y hy z hz => tran x (pm x hx) y (pm y hy) z (pm z hz))
  obtain ⟨_,_,tot,ran,inj,rel⟩ := iso.2
  have gb : injectsInto E p b := ⟨g,iso.1,fun x y h => (ran y).mpr ⟨x,h⟩,inj⟩
  rcases (ordinalComparison E H b s ob hs.2.1.1).1 with lt|eq|sb
  · exact injectionTrans H gb (inclusionInjection H (hs.2.1.1.1 b lt))
  · exact eq ▸ gb
  obtain ⟨a,ga⟩ := (ran s).mp sb
  have ap := (iso.1.1.1 a).mpr ⟨s,ga⟩
  obtain ⟨F,G,seq⟩ := sequences H hl ord it'.1
  have ls := infiniteInitialLimit E H s o hs.2.1 C.ho
    (fun x hx => hs.2.1.1.1 l hs.2.2.1 x (ol x hx))
  obtain ⟨p₁,h₁,d₁,e₁⟩ := adjoin H hs ls (inclusionInjection H (a := l) fun _ h => h) l
  obtain ⟨p₂,h₂,d₂,e₂⟩ := adjoin H hs ls h₁ a
  obtain ⟨p₃,h₃,d₃,e₃⟩ := adjoin H hs ls h₂ g
  obtain ⟨p₄,h₄,d₄,e₄⟩ := adjoin H hs ls h₃ θ
  obtain ⟨p₅,h₅,d₅,e₅⟩ := adjoin H hs ls h₄ F
  obtain ⟨p₆,h₆,d₆,e₆⟩ := adjoin H hs ls h₅ G
  obtain ⟨p₇,h₇,d₇,e₇⟩ := adjoin H hs ls h₆ U
  obtain ⟨p₈,h₈,d₈,e₈⟩ := adjoin H hs ls h₇ k
  obtain ⟨Θ,A,X,Y,kt,reg,rank,el,py,big,xl,trace⟩ :=
    enlarge C ac normal lk sk hs.1 ol h₈ e₈ (d₈ _ e₇)
  have y₇ : setIncl E p₇ Y := fun _ h => py _ (d₈ _ h)
  have y₆ : setIncl E p₆ Y := fun _ h => y₇ _ (d₇ _ h)
  have y₅ : setIncl E p₅ Y := fun _ h => y₆ _ (d₆ _ h)
  have y₄ : setIncl E p₄ Y := fun _ h => y₅ _ (d₅ _ h)
  have y₃ : setIncl E p₃ Y := fun _ h => y₄ _ (d₄ _ h)
  have y₂ : setIncl E p₂ Y := fun _ h => y₃ _ (d₃ _ h)
  have y₁ : setIncl E p₁ Y := fun _ h => y₂ _ (d₂ _ h)
  have pred := predecessors C ord cond normal it'.1 lim kt reg rank seq el big
    (py _ e₈) (y₇ _ e₇) (y₄ _ e₄) (y₅ _ e₅) (y₆ _ e₆) (y₁ _ e₁)
    (fun _ h => y₁ _ (d₁ _ h)) hs.1 (y₂ _ e₂) ((pow a).mp ap) (y₃ _ e₃) ml ro (pm _ ap)
  exfalso
  apply (successorBounds E H l s hs).1
  refine injectionTrans H (inclusionInjection H ?_) xl
  intro j js
  obtain ⟨x,gx⟩ := (ran j).mp (ob.1 s sb j js)
  have xp := (iso.1.1.1 x).mpr ⟨j,gx⟩
  exact trace j js (pred x ((pow x).mp xp) ((rel x a j s gx ga).mpr js) j gx
    (fun _ h => (tot x xp).unique h gx))

theorem characteristic (H : modelsZF E) {z u t S : M}
    (ne : z ≠ u) (ht : twoSet E z u t)
    (hs : ∀ f, E f S ↔ mapsTo E l t f)
    (pow : ∀ x, E x p ↔ setIncl E x l) : sameSize E S p := by
  let R := fun f x => ∀ i, E i x ↔ E i l ∧ graphValue E f i u
  let φ : Rel 2 := exactSet (Core.mem v0 (u3 0) ⊓ Core.eval (u2 v0) v0 (u3 1)) v0
  have spec : ∀ f x, instanceRel E φ ![l,u] f x ↔ R f x := by
    intro f x
    simp only [φ,instanceRel,exactSet,sat_all,sat_iff,memClause,sat_inf,sat_eval,Option.elim]
    rfl
  have fn (f) (_ : E f S) : ∃! x, R f x := by
    obtain ⟨x,hx⟩ := cut H l (fun i => graphValue E f i u)
      (Core.eval (some 0) none (some 1)) ![f,u] (by intro i; exact sat_eval (E := E) (fun j => j.elim i ![f,u]) (some 0) none (some 1))
    exact ⟨x,hx,fun y hy => extSet H fun i => (hy i).trans (hx i).symm⟩
  have into (f x) (_ : E f S) (h : R f x) : E x p :=
    (pow x).mpr fun i hi => ((h i).mp hi).1
  have inj (f g x) (hf : E f S) (hg : E g S) (fx : R f x) (gx : R g x) : f = g := by
    obtain ⟨gf,mf⟩ := (hs f).mp hf
    obtain ⟨gg,mg⟩ := (hs g).mp hg
    apply graphExt H gf gg
    intro i w
    by_cases hi : E i l
    · obtain ⟨a,ha,fa⟩ := mf i hi
      obtain ⟨b,hb,gb⟩ := mg i hi
      have eq : a = b := by
        rcases (ht a).mp ha with rfl|rfl
        · rcases (ht b).mp hb with rfl|rfl
          · rfl
          exact (gf.1.2 i hi).unique fa ((fx i).mp ((gx i).mpr ⟨hi,gb⟩)).2
        exact (gg.1.2 i hi).unique ((gx i).mp ((fx i).mpr ⟨hi,fa⟩)).2 gb
      subst b
      exact ⟨fun h => (gf.1.2 i hi).unique fa h ▸ gb,fun h => (gg.1.2 i hi).unique gb h ▸ fa⟩
    exact iff_of_false (fun h => hi ((gf.1.1 i).mpr ⟨w,h⟩)) (fun h => hi ((gg.1.1 i).mpr ⟨w,h⟩))
  apply (buildInjection H S p R φ ![l,u] spec fn into inj).2
  intro x hx
  let ψ : Rel 3 := (Core.mem v1 (u2 0) ⊓ Core.eq v0 (u2 1)) ⊔
    ((Core.mem v1 (u2 0)).not ⊓ Core.eq v0 (u2 2))
  have val (i y) : instanceRel E ψ ![x,u,z] i y ↔ (E i x ∧ y = u) ∨ (¬ E i x ∧ y = z) := by
    simp only [ψ,instanceRel,sat_inf,sat_or,sat_not,sat_eq,memClause,Option.elim]
    rfl
  obtain ⟨f,⟨gf,vf⟩,_⟩ := exactGraph E H ψ ![x,u,z] l (by
    intro i _
    simp only [val]
    by_cases h : E i x
    · exact ⟨u,.inl ⟨h,rfl⟩,fun _ e => (e.resolve_right fun e => e.1 h).2⟩
    exact ⟨z,.inr ⟨h,rfl⟩,fun _ e => (e.resolve_left fun e => h e.1).2⟩)
  simp only [val] at vf
  refine ⟨f,(hs f).mpr ⟨gf,?_⟩,?_⟩
  · intro i hi
    by_cases h : E i x
    · exact ⟨u,(ht _).mpr (.inr rfl),(vf i u).mpr ⟨hi,.inl ⟨h,rfl⟩⟩⟩
    exact ⟨z,(ht _).mpr (.inl rfl),(vf i z).mpr ⟨hi,.inr ⟨h,rfl⟩⟩⟩
  intro i
  have sub := (pow x).mp hx
  exact ⟨fun h => ⟨sub i h,(vf i u).mpr ⟨sub i h,.inl ⟨h,rfl⟩⟩⟩,
    fun h => (((vf i u).mp h.2).2.resolve_right fun e => ne e.2.symm).1⟩

theorem gch (C : Context D P) (ac : satisfies E choiceAx default)
    (ord : Laws E P true U q c) (cond : Assertion E P q) (normal : normalMeasure E k U)
    (all : ∀ x, ∃ i m, level E P false true U i m ∧ E x m)
    (lk : E l k) (il : isInitial E l) (ol : setIncl E o l) :
    ∃ s, isSuccessorCardinal E l s ∧ satisfies E (Core.twoPower 0 1) ![l,s] := by
  have H := C.H
  obtain ⟨s,hs,_⟩ := hartogsSuccessor E H l il
  obtain ⟨z,zo,hz⟩ := C.ho.1.1
  obtain ⟨u,uo,hu⟩ := C.ho.1.2 z zo
  obtain ⟨t,ht,ut⟩ := C.ho.1.2 u uo
  have two' : twoSet E z u t := by
    intro x
    rw [ut,hu,or_iff_right (hz x)]
  have it := initialTwo H (ordMember il.1 (ol t ht)) hz hu two'
  obtain ⟨S,hS⟩ := allMaps H l t
  obtain ⟨p,hp⟩ := power H l
  have ne : z ≠ u := fun e => hz z (e.symm ▸ (hu z).mpr (.inr rfl) : E z z)
  have eq := characteristic H ne two' hS hp
  obtain ⟨m,⟨cm,im⟩,_⟩ := cardinalExists E H ac S
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp normal.1.1
  have mk : E m k := by
    have no := binaryBound H ik ac normal.2.1 lk two' hS
    rcases (ordinalComparison E H m k im.1 ik.1).1 with h|h|h
    · exact h
    · exact (no ((cardinalComparison E H k S k m (selfCard H ik) cm).1.mpr (.inr h.symm))).elim
    exact (no ((cardinalComparison E H k S k m (selfCard H ik) cm).1.mpr (.inl h))).elim
  have sm := (successorBounds E H l s hs).2.1 m im.1 (fun h =>
    (cantorPower E H l p hp).2.1 (injectionTrans H (sizeInjections H eq).2
      (injectionTrans H (sizeInjections H cm.2.1).1 h)))
  have sk : E s k := sm.elim (fun h => ik.1.1 m mk s h) (fun h => h.symm ▸ mk)
  have bound := powerBound C ac ord cond normal all lk sk hs ol (p := p) hp
  have ms := (cardinalComparison E H S s m s cm (selfCard H hs.2.1)).1.mp
    (injectionTrans H (sizeInjections H eq).1 bound)
  have e : m = s := ms.resolve_left fun h => (successorBounds E H l s hs).1
    (injectionTrans H (inclusionInjection H (show setIncl E s m from
      sm.elim (fun h => im.1.1 s h) (fun h => h ▸ (show setIncl E s s from fun _ h => h))))
      (((successorBounds E H l s hs).2.2 m).mp h).2)
  subst m
  refine ⟨s,hs,?_⟩
  let _ := interpret E
  simp only [Core.satisfies,Core.twoPower,Core.cardinalPow,existClause,
    FirstOrder.Language.Formula.realize_inf,realInitial,realTwo,realMaps,realCard,Option.elim]
  exact ⟨t,⟨u,⟨z,hz,hu⟩,ut⟩,⟨it,il⟩,S,hS,cm⟩

end Below

theorem measureGCHBelow : Specs.JointFoundations.FND02.measureGCHBelow_type.{w} := by
  obtain ⟨P,q,c,h⟩ := measureCondensation.{w}
  refine ⟨P,?_⟩
  intro M _ E H
  obtain ⟨mach,ord,cond⟩ := h E H
  refine ⟨mach,?_⟩
  intro ac k U normal all l lk inf
  obtain ⟨il,o,ho,ol⟩ := (sizeRealize E (fun _ => l) () ()).2.2.2.mp inf
  obtain ⟨D,law,rep,_⟩ := mach o ho
  exact Below.gch (D := D) ⟨H,ho,law,rep⟩ ac (ord U) (cond ac) normal all lk il ol

end JointFoundations.FND02
